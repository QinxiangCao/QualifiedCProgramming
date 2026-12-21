[CmdletBinding()]
param(
    [string] $AfpRoot = "",
    [string] $Archive = "",
    [string] $Isabelle = "isabelle",
    [switch] $NoRegister
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$isabelleDirectory = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
$lockPath = Join-Path $isabelleDirectory "afp.lock.json"
$lock = Get-Content -LiteralPath $lockPath -Raw | ConvertFrom-Json

function Get-FullPath([string] $Path) {
    return [IO.Path]::GetFullPath($Path)
}

# Windows PowerShell can be launched with a PSModulePath inherited from
# PowerShell 7. Verify the same bytes even if Get-FileHash is unavailable.
function Get-AfpSha256([string] $Path) {
    $hash = [Security.Cryptography.SHA256]::Create()
    try {
        $stream = [IO.File]::OpenRead($Path)
        try {
            return [BitConverter]::ToString($hash.ComputeHash($stream)).Replace("-", "").ToLowerInvariant()
        } finally {
            $stream.Dispose()
        }
    } finally {
        $hash.Dispose()
    }
}

function Convert-ToIsabellePath([string] $Path) {
    $full = Get-FullPath $Path
    if ($full -match "^([A-Za-z]):\\(.*)$") {
        return "/cygdrive/$($Matches[1].ToLowerInvariant())/$($Matches[2] -replace '\\','/')"
    }
    return $full -replace "\\", "/"
}

function Assert-ArchivePathsSafe([string] $Path) {
    $tar = Get-Command "tar.exe" -ErrorAction SilentlyContinue
    if (-not $tar) { $tar = Get-Command "tar" -ErrorAction SilentlyContinue }
    if (-not $tar) { throw "tar is required to inspect and extract the AFP archive." }
    $entries = @(& $tar.Source -tzf $Path)
    if ($LASTEXITCODE -ne 0 -or $entries.Count -eq 0) {
        throw "Cannot list AFP archive or archive is empty: $Path"
    }
    foreach ($entry in $entries) {
        $normalized = $entry -replace "\\", "/"
        if ($normalized.StartsWith("/") -or
            $normalized -match "^[A-Za-z]:" -or
            ($normalized -split "/") -contains "..") {
            throw "Unsafe path in AFP archive: $entry"
        }
    }
    return $tar.Source
}

function Assert-AfpInstallation([string] $Root) {
    $rootPath = Get-FullPath $Root
    if (-not (Test-Path -LiteralPath $rootPath -PathType Container)) {
        throw "AFP directory does not exist: $rootPath"
    }

    $versionPath = Join-Path $rootPath "etc\version"
    if (-not (Test-Path -LiteralPath $versionPath -PathType Leaf)) {
        throw "AFP version file is missing: $versionPath"
    }
    $versionText = Get-Content -LiteralPath $versionPath -Raw
    if ($versionText -notmatch "(?m)^AFP_VERSION=$([regex]::Escape([string]$lock.afp_version))\s*$") {
        throw "AFP version does not match required version $($lock.afp_version): $versionPath"
    }

    foreach ($property in $lock.files.PSObject.Properties) {
        $relative = $property.Name -replace "/", [IO.Path]::DirectorySeparatorChar
        $file = Join-Path $rootPath $relative
        if (-not (Test-Path -LiteralPath $file -PathType Leaf)) {
            throw "Required AFP file is missing: $file"
        }
        $actual = Get-AfpSha256 $file
        if ($actual -ne ([string]$property.Value).ToLowerInvariant()) {
            throw "AFP file hash mismatch: $($property.Name)"
        }
    }

    $rootsText = Get-Content -LiteralPath (Join-Path $rootPath "thys\ROOTS") -Raw
    foreach ($session in @($lock.required_sessions)) {
        $sessionRoot = Join-Path $rootPath "thys\$session\ROOT"
        if (-not (Test-Path -LiteralPath $sessionRoot -PathType Leaf) -or
            $rootsText -notmatch "(?m)^$([regex]::Escape([string]$session))\s*$") {
            throw "Required AFP session is missing: $session"
        }
    }
    return $rootPath
}

if ($AfpRoot) {
    $targetRoot = Get-FullPath $AfpRoot
} elseif ($env:QCP_AFP_ROOT) {
    $targetRoot = Get-FullPath $env:QCP_AFP_ROOT
} else {
    $targetRoot = Get-FullPath (Join-Path $isabelleDirectory ".deps\afp")
}

if (-not (Test-Path -LiteralPath $targetRoot -PathType Container)) {
    $targetParent = Split-Path -Parent $targetRoot
    New-Item -ItemType Directory -Path $targetParent -Force | Out-Null
    $temporary = Join-Path $targetParent (".afp-install-" + [guid]::NewGuid().ToString("N"))
    $downloadedArchive = $false
    $archivePath = ""
    try {
        New-Item -ItemType Directory -Path $temporary | Out-Null
        if ($Archive) {
            $archivePath = Get-FullPath $Archive
            if (-not (Test-Path -LiteralPath $archivePath -PathType Leaf)) {
                throw "AFP archive does not exist: $archivePath"
            }
        } else {
            $archivePath = Join-Path $temporary ([string]$lock.archive.file_name)
            $partial = "$archivePath.part"
            Write-Host "Downloading AFP $($lock.snapshot) from $($lock.archive.url)"
            $curl = Get-Command "curl.exe" -ErrorAction SilentlyContinue
            if ($curl) {
                & $curl.Source -L --fail --output $partial ([string]$lock.archive.url)
                if ($LASTEXITCODE -ne 0) { throw "AFP download failed." }
            } else {
                Invoke-WebRequest -Uri ([string]$lock.archive.url) -OutFile $partial
            }
            Move-Item -LiteralPath $partial -Destination $archivePath
            $downloadedArchive = $true
        }

        $archiveInfo = Get-Item -LiteralPath $archivePath
        if ($archiveInfo.Length -ne [int64]$lock.archive.size) {
            throw "AFP archive size mismatch: expected $($lock.archive.size), got $($archiveInfo.Length)."
        }
        $archiveHash = Get-AfpSha256 $archivePath
        if ($archiveHash -ne ([string]$lock.archive.sha256).ToLowerInvariant()) {
            throw "AFP archive SHA-256 mismatch."
        }

        $tarPath = Assert-ArchivePathsSafe $archivePath
        $extractRoot = Join-Path $temporary "extract"
        New-Item -ItemType Directory -Path $extractRoot | Out-Null
        & $tarPath -xzf $archivePath -C $extractRoot
        if ($LASTEXITCODE -ne 0) { throw "AFP archive extraction failed." }

        $children = @(Get-ChildItem -LiteralPath $extractRoot -Force)
        if ($children.Count -ne 1 -or -not $children[0].PSIsContainer) {
            throw "AFP archive must contain exactly one top-level directory."
        }
        $extracted = Assert-AfpInstallation $children[0].FullName
        if (Test-Path -LiteralPath $targetRoot) {
            throw "AFP target appeared while installing: $targetRoot"
        }
        Move-Item -LiteralPath $extracted -Destination $targetRoot
    } finally {
        if (Test-Path -LiteralPath $temporary) {
            Remove-Item -LiteralPath $temporary -Recurse -Force
        }
    }
}

$resolvedRoot = Assert-AfpInstallation $targetRoot
if (-not $NoRegister) {
    $isabelleCommand = Get-Command $Isabelle -ErrorAction SilentlyContinue
    if (-not $isabelleCommand) {
        throw "Could not find '$Isabelle'. Use -NoRegister in CI or pass -Isabelle."
    }
    $theoryRoot = Join-Path $resolvedRoot "thys"
    & $isabelleCommand.Source components -u (Convert-ToIsabellePath $theoryRoot) | Out-Host
    if ($LASTEXITCODE -ne 0) { throw "Isabelle component registration failed." }
    Write-Host "Registered AFP theories: $theoryRoot"
}

Write-Output $resolvedRoot
