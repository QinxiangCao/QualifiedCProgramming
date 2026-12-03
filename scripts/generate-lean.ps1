param(
    [ValidateSet('all', 'qcp-demos-llm', 'qcp-demos-human', 'qcp-demos-tutorial', 'llm-bench', 'stdlib', 'verification', 'test-code-verify')]
    [string]$Scope = 'all',
    [int]$Jobs = 1,
    [string]$BinDir = '',
    [string]$Report = '',
    [string]$Python = '',
    [switch]$List,
    [switch]$SyncManifest
)
$ErrorActionPreference = 'Stop'
$repoRoot = [IO.Path]::GetFullPath((Join-Path $PSScriptRoot '..'))
if (-not $Python) {
    $localPython = Join-Path $repoRoot '.venv/Scripts/python.exe'
    $Python = if (Test-Path -LiteralPath $localPython) { $localPython } else { 'python' }
}
$runnerArgs = @((Join-Path $PSScriptRoot 'generate_lean.py'), '--scope', $Scope, '--jobs', $Jobs)
if ($BinDir) { $runnerArgs += @('--bin-dir', $BinDir) }
if ($Report) { $runnerArgs += @('--report', $Report) }
if ($List) { $runnerArgs += '--list' }
if ($SyncManifest) { $runnerArgs += '--sync-manifest' }
& $Python @runnerArgs
exit $LASTEXITCODE
