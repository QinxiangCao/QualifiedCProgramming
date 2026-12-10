$ErrorActionPreference = 'Stop'
$python = Get-Command python -ErrorAction SilentlyContinue
if ($python) {
    & $python.Source -B (Join-Path $PSScriptRoot 'generate-isabelle.py') @args
} else {
    & py -3 -B (Join-Path $PSScriptRoot 'generate-isabelle.py') @args
}
exit $LASTEXITCODE
