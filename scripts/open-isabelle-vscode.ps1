param(
    [ValidateSet("Proper_Support", "Proper_Support_Tests", "Unifysl", "Unifysl_Tests", "SimpleC_Common", "SimpleC_Common_Tests", "ListLib", "ListLib_Tests", "CompCert_Lib", "CompCert_Lib_Tests", "SetsClass", "SetsClass_Tests", "FP", "FP_Tests", "AUXLib", "AUXLib_Tests", "MonadLib", "MonadLib_Tests", "MonadLib_Examples", "MonadLib_Examples_Tests", "Library_Integration_Tests", "SimpleC_IEEE_Support", "SimpleC_SL", "SimpleC_SL_Tests")]
    [string] $Session = "Unifysl",

    [string] $Isabelle = "isabelle"
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$repoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
$isabelleRoot = Join-Path $repoRoot "Isabelle"
$properRoot = Join-Path $isabelleRoot "proper_support"
$unifyslRoot = Join-Path $isabelleRoot "unifysl"
$commonRoot = Join-Path $isabelleRoot "Common"
$listlibRoot = Join-Path $isabelleRoot "listlib"
$compcertRoot = Join-Path $isabelleRoot "compcert_lib"
$setsRoot = Join-Path $isabelleRoot "sets"
$fixedpointsRoot = Join-Path $isabelleRoot "fixedpoints"
$auxlibsRoot = Join-Path $isabelleRoot "auxlibs"
$integrationRoot = Join-Path $isabelleRoot "integration"
$monadlibRoot = Join-Path $isabelleRoot "MonadLib"
$monadExamplesRoot = Join-Path $monadlibRoot "Examples"
$simplecRoot = Join-Path $isabelleRoot "SeparationLogic"
$ieeeRoot = Join-Path $isabelleRoot "SeparationLogic\Support\ieee_support"
$isabelleCommand = Get-Command $Isabelle -ErrorAction SilentlyContinue

if (-not $isabelleCommand) {
    throw "Could not find '$Isabelle'. Add Isabelle2025-2 to PATH or pass -Isabelle."
}

$sessionRoot = switch -Regex ($Session) {
    '^Proper_Support' { $properRoot; break }
    '^Unifysl' { $unifyslRoot; break }
    '^SimpleC_Common' { $commonRoot; break }
    '^SimpleC_IEEE_Support' { $ieeeRoot; break }
    '^SimpleC_SL' { $simplecRoot; break }
    '^ListLib' { $listlibRoot; break }
    '^CompCert_Lib' { $compcertRoot; break }
    '^SetsClass' { $setsRoot; break }
    '^FP' { $fixedpointsRoot; break }
    '^AUXLib' { $auxlibsRoot; break }
    '^Library_Integration' { $integrationRoot; break }
    '^MonadLib_Examples' { $monadExamplesRoot; break }
    '^MonadLib' { $monadlibRoot; break }
    default { throw "No session root is configured for: $Session" }
}
if (-not (Test-Path -LiteralPath (Join-Path $sessionRoot "ROOT") -PathType Leaf)) {
    throw "Isabelle session root not found: $sessionRoot"
}

function Convert-ToIsabellePath([string] $Path) {
    $result = (Resolve-Path -LiteralPath $Path).Path
    if ($result -match "^([A-Za-z]):\\(.*)$") {
        $drive = $Matches[1].ToLowerInvariant()
        $tail = $Matches[2] -replace "\\", "/"
        return "/cygdrive/$drive/$tail"
    }
    return $result
}

$repoRootArg = Convert-ToIsabellePath $repoRoot
$rootArgs = @("-d", (Convert-ToIsabellePath $sessionRoot))
if ($Session -in @("MonadLib_Examples", "MonadLib_Examples_Tests")) {
    $rootArgs = @(
        "-d", (Convert-ToIsabellePath $setsRoot),
        "-d", (Convert-ToIsabellePath $fixedpointsRoot),
        "-d", (Convert-ToIsabellePath $listlibRoot),
        "-d", (Convert-ToIsabellePath $monadlibRoot)
    ) + $rootArgs
}
if ($Session -in @("MonadLib", "MonadLib_Tests")) {
    $rootArgs = @(
        "-d", (Convert-ToIsabellePath $setsRoot),
        "-d", (Convert-ToIsabellePath $fixedpointsRoot)
    ) + $rootArgs
}
if ($Session -in @("FP", "FP_Tests")) {
    $rootArgs = @("-d", (Convert-ToIsabellePath $setsRoot)) + $rootArgs
}
if ($Session -in @("AUXLib", "AUXLib_Tests")) {
    $rootArgs = @(
        "-d", (Convert-ToIsabellePath $commonRoot),
        "-d", (Convert-ToIsabellePath $listlibRoot),
        "-d", (Convert-ToIsabellePath $compcertRoot),
        "-d", (Convert-ToIsabellePath $setsRoot),
        "-d", (Convert-ToIsabellePath $fixedpointsRoot)
    ) + $rootArgs
}
if ($Session -eq "Library_Integration_Tests") {
    $rootArgs = @(
        "-d", (Convert-ToIsabellePath $commonRoot),
        "-d", (Convert-ToIsabellePath $listlibRoot),
        "-d", (Convert-ToIsabellePath $compcertRoot),
        "-d", (Convert-ToIsabellePath $setsRoot),
        "-d", (Convert-ToIsabellePath $fixedpointsRoot),
        "-d", (Convert-ToIsabellePath $auxlibsRoot),
        "-d", (Convert-ToIsabellePath $monadlibRoot),
        "-d", (Convert-ToIsabellePath $unifyslRoot)
    ) + $rootArgs
}
if ($Session -in @("SimpleC_SL", "SimpleC_SL_Tests", "SimpleC_IEEE_Support", "Library_Integration_Tests")) {
    foreach ($root in @($commonRoot,$listlibRoot,$compcertRoot,$setsRoot,$fixedpointsRoot,$auxlibsRoot,$unifyslRoot,$ieeeRoot,$simplecRoot)) {
        $rootArg = Convert-ToIsabellePath $root
        if ($rootArgs -notcontains $rootArg) { $rootArgs += @("-d", $rootArg) }
    }
}
if ($Session -in @("CompCert_Lib", "CompCert_Lib_Tests", "AUXLib", "AUXLib_Tests", "Library_Integration_Tests", "SimpleC_SL", "SimpleC_SL_Tests", "SimpleC_IEEE_Support")) {
    $afpRoot = & (Join-Path $isabelleRoot "scripts\setup-afp.ps1") `
        -Isabelle $Isabelle -NoRegister
    $rootArgs = @("-d", (Convert-ToIsabellePath (Join-Path $afpRoot "thys"))) + $rootArgs
}

Write-Host "Opening Isabelle/VS Code for session $Session"
$properRootArg = Convert-ToIsabellePath $properRoot
if ($rootArgs -notcontains $properRootArg) { $rootArgs = @("-d", $properRootArg) + $rootArgs }

Write-Host "Session root: $sessionRoot"

# The Isabelle2025 extension reads its session configuration from the
# environment prepared by `isabelle vscode`.  Starting plain `code` does not
# provide that information and makes qualified imports look like file paths.
& $isabelleCommand.Source vscode @rootArgs -R $Session $repoRootArg -- --new-window
if ($LASTEXITCODE -ne 0) {
    throw "isabelle vscode failed with exit code $LASTEXITCODE"
}
