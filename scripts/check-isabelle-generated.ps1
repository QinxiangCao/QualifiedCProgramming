$ErrorActionPreference = 'Stop'
$python = Get-Command python -ErrorAction SilentlyContinue
if ($python) {
    & $python.Source -B (Join-Path $PSScriptRoot 'check-isabelle-generated.py') @args
} else {
    & py -3 -B (Join-Path $PSScriptRoot 'check-isabelle-generated.py') @args
}
exit $LASTEXITCODE
