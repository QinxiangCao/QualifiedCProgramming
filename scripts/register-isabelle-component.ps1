param(
    [string] $Isabelle = "isabelle"
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
$isabelleRoot = (Resolve-Path (Join-Path $repoRoot "Isabelle")).Path
$isabelleCommand = Get-Command $Isabelle -ErrorAction SilentlyContinue
if (-not $isabelleCommand) {
    throw "Could not find '$Isabelle'. Add Isabelle2025-2 to PATH or pass -Isabelle."
}

$homeUser = (& $isabelleCommand.Source getenv -b ISABELLE_HOME_USER).Trim()
if (-not $homeUser) {
    throw "Isabelle did not report ISABELLE_HOME_USER."
}
$components = Join-Path $homeUser "etc\components"
$componentDirectory = Split-Path -Parent $components
New-Item -ItemType Directory -Path $componentDirectory -Force | Out-Null

if ($isabelleRoot -match "^([A-Za-z]):\\(.*)$") {
    $entry = "/cygdrive/$($Matches[1].ToLowerInvariant())/$($Matches[2] -replace '\\','/')"
} else {
    $entry = $isabelleRoot -replace "\\", "/"
}

$lines = if (Test-Path -LiteralPath $components) {
    @(Get-Content -LiteralPath $components)
} else {
    @()
}
if ($lines -notcontains $entry) {
    $updated = @($lines | Where-Object { $_.Trim() }) + $entry
    [IO.File]::WriteAllText(
        $components,
        ($updated -join "`n") + "`n",
        [Text.UTF8Encoding]::new($false)
    )
}

Write-Host "Registered Isabelle component: $entry"
Write-Host "Restart existing Isabelle/jEdit or Isabelle/VS Code processes."
