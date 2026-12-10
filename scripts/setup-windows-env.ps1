param([string]$RepoRoot = (Join-Path $PSScriptRoot ".."))

# Keep helper functions and preferences local even when dot-sourced.
& {
    Set-StrictMode -Version Latest
    $ErrorActionPreference = "Stop"

    function Require-File([string]$Path) {
        if (-not (Test-Path -LiteralPath $Path -PathType Leaf)) {
            throw "Required file not found: $Path"
        }
        [IO.Path]::GetFullPath($Path)
    }

    function Resolve-Exe([string]$Name, [string]$Override) {
        if (!$Override) {
            return (Get-Command $Name -CommandType Application | Select-Object -First 1).Source
        }
        if ([IO.Path]::GetExtension($Override) -ine '.exe') {
            throw "Expected an .exe for $Name, got $Override"
        }
        Require-File $Override
    }

    function Resolve-RocqTool([string]$Name, [string]$Override) {
        $expected = Join-Path $rocqBin $Name
        if ($Override -and [IO.Path]::GetFullPath($Override) -ine $expected) {
            throw "Conflicting Rocq tool paths: expected $expected, got $Override"
        }
        Require-File $expected
    }

    function Invoke-Text([string]$Exe, [string[]]$Arguments) {
        $output = & $Exe @Arguments
        if ($LASTEXITCODE -ne 0) {
            throw "$Exe $Arguments failed (exit $LASTEXITCODE)"
        }
        ($output -join "`n").Trim()
    }

    function Assert-UvManagedVenv {
        $venv = Join-Path $root ".venv"
        if (!(Test-Path -LiteralPath $venv -PathType Container)) { return }

        $null = Require-File "$venv\pyvenv.cfg"
        $python = Require-File "$venv\Scripts\python.exe"
        $managed = Invoke-Text $env:UV_EXE @("python", "dir")
        $info = Invoke-Text $python @("-I", "-c",
            "import sys; print(sys.base_prefix); print('%d.%d' % sys.version_info[:2])")
        $base, $version = $info -split '\r?\n'
        $prefix = [IO.Path]::GetFullPath($managed).TrimEnd('\', '/') + '\'
        if (!$base.StartsWith($prefix, [StringComparison]::OrdinalIgnoreCase)) {
            throw "Existing .venv does not use a uv-managed Python: $base. Move it and run uv sync --frozen --python 3.12."
        }
        if ($version -ne "3.12") {
            throw "Existing .venv uses Python $version. This repository requires Python 3.12."
        }
    }

    # Include tools installed since this terminal opened.
    $paths = $env:PATH, [Environment]::GetEnvironmentVariable("Path", "Machine"),
        [Environment]::GetEnvironmentVariable("Path", "User")
    $entries = [Environment]::ExpandEnvironmentVariables($paths -join ';') -split ';' |
        ForEach-Object { $_.Trim().Trim('"') } | Where-Object { $_ }
    $env:PATH = ($entries | Select-Object -Unique) -join ';'

    $root = (Resolve-Path -LiteralPath $RepoRoot).Path
    $useDune = Test-Path -LiteralPath "$root\_build" -PathType Container
    $env:QCP_SYMEXEC_EXE = Require-File "$root\bin\windows\symexec.exe"
    $env:QCP_STRATEGYCHECK_EXE = Require-File "$root\bin\windows\StrategyCheck.exe"
    $env:QCP_LSP_EXE = Require-File "$root\bin\windows\lsp.exe"
    $env:UV_EXE = Resolve-Exe "uv.exe" $env:UV_EXE
    $env:UV_PYTHON_PREFERENCE = "only-managed"
    Assert-UvManagedVenv

    # Select one Platform even when PATH also contains an older Coq.
    $anchor = if ($useDune -and $env:DUNE_REAL) {
        Resolve-Exe "dune.exe" $env:DUNE_REAL
    } elseif ($env:COQC_EXE) {
        Resolve-Exe "coqc.exe" $env:COQC_EXE
    } else {
        Resolve-Exe "rocq.exe"
    }
    $rocqBin = Split-Path $anchor
    $rocqLib = Join-Path (Split-Path $rocqBin) "lib"
    $null = Require-File "$rocqLib\rocq-runtime\META"
    $null = Resolve-RocqTool "rocq.exe"
    $env:COQC_EXE = Resolve-RocqTool "coqc.exe" $env:COQC_EXE
    $env:COQTOP_EXE = Resolve-RocqTool "coqtop.exe" $env:COQTOP_EXE
    $env:OCAMLPATH = (@($rocqLib) + @($env:OCAMLPATH -split ';' |
        Where-Object { $_ -and $_ -ine $rocqLib })) -join ';'
    $preferred = @($rocqBin)

    # The controller invokes native executables directly, bypassing dune.cmd.
    if ($useDune) {
        $null = Require-File "$root\dune.cmd"
        $env:DUNE_REAL = Resolve-RocqTool "dune.exe" $env:DUNE_REAL
        $env:DUNE_EXE = $env:DUNE_REAL
        if (!(Get-Command ocamlc.exe -CommandType Application -ErrorAction Ignore)) {
            $shim = "$root\tools\windows\fake-ocaml"
            $null = Require-File "$shim\bin\ocamlc.exe"
            $null = Require-File "$shim\lib\ocaml\Makefile.config"
            $preferred += "$shim\bin"
            $env:OCAMLLIB = "$shim\lib\ocaml"
            $env:CAMLLIB = $env:OCAMLLIB
        }
        $env:QCP_PYTHON = & "$PSScriptRoot\find-windows-python.ps1"
    } else {
        $null = Require-File "$root\Rocq\Makefile"
        $env:COQDEP_EXE = Resolve-RocqTool "coqdep.exe" $env:COQDEP_EXE
        $make = if (Get-Command make.exe -CommandType Application -ErrorAction Ignore) {
            "make.exe"
        } else { "mingw32-make.exe" }
        $env:MAKE_EXE = Resolve-Exe $make $env:MAKE_EXE
        $preferred += Split-Path $env:MAKE_EXE
    }
    $env:PATH = (($preferred + $entries) | Select-Object -Unique) -join ';'

    foreach ($tool in $env:COQC_EXE, $env:COQTOP_EXE) {
        $version = Invoke-Text $tool @("--version")
        if ($version -notmatch '\bversion\s+9\.1\.0\b') {
            throw "Expected Rocq 9.1.0 from $tool, got $version"
        }
    }
    if ($useDune) {
        $version = Invoke-Text $env:DUNE_EXE @("--version")
        if ($version -notmatch '\d+\.\d+(?:\.\d+)?' -or [version]$Matches[0] -lt [version]"3.21.0") {
            throw "Expected Dune 3.21.0 or newer, got $version"
        }
        Write-Host "Dune $version ($env:DUNE_EXE)"
    } else {
        $version = Invoke-Text $env:MAKE_EXE @("--version")
        if ($version -notmatch '^GNU Make\s+[\d.]+') { throw "Expected GNU Make, got $version" }
        Write-Host "$($Matches[0]) ($env:MAKE_EXE)"
    }

    $codex = Get-Command codex.exe -CommandType Application -ErrorAction Ignore | Select-Object -First 1
    if ($codex) { $env:CODEX_EXE = $codex.Source }
    $key = 'HKLM:\SYSTEM\CurrentControlSet\Control\FileSystem'
    if ((Get-ItemPropertyValue $key LongPathsEnabled -ErrorAction Ignore) -ne 1) {
        Write-Warning "Enable Windows long paths to verify cases with deep directory trees."
    }
    Write-Host "Rocq 9.1.0 ($rocqBin)"
    Write-Host "uv ($env:UV_EXE)"
}
