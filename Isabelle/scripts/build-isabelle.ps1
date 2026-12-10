[CmdletBinding()]
param(
    [ValidateSet("build", "clean")]
    [string] $Task = "build",
    [string] $Isabelle = "isabelle",
    [string] $Session = "",
    [string] $AfpRoot = "",
    [string] $AfpArchive = "",
    [int] $Timeout = 0
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$isabelleRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
$unifyslRoot = Join-Path $isabelleRoot "unifysl"
$commonRoot = Join-Path $isabelleRoot "Common"
$listlibRoot = Join-Path $isabelleRoot "listlib"
$compcertRoot = Join-Path $isabelleRoot "compcert_lib"
$setsRoot = Join-Path $isabelleRoot "sets"
$maxminRoot = Join-Path $isabelleRoot "MaxMinLib"
$graphlibRoot = Join-Path $isabelleRoot "GraphLib"
$fixedpointsRoot = Join-Path $isabelleRoot "fixedpoints"
$auxlibsRoot = Join-Path $isabelleRoot "auxlibs"
$sumlibRoot = Join-Path $isabelleRoot "SumLib"
$integrationRoot = Join-Path $isabelleRoot "integration"
$monadlibRoot = Join-Path $isabelleRoot "MonadLib"
$tracelibRoot = Join-Path $isabelleRoot "tracelib"
$cdcllibRoot = Join-Path $isabelleRoot "cdcllib"
$algorithmsRoot = Join-Path $isabelleRoot "algorithms"
$monadExamplesRoot = Join-Path $monadlibRoot "Examples"
$simplecRoot = Join-Path $isabelleRoot "SeparationLogic"
$printerRoot = Join-Path $isabelleRoot "CPredInterface"
$ieeeRoot = Join-Path $isabelleRoot "SeparationLogic\Support\ieee_support"
$isabelleCommand = Get-Command $Isabelle -ErrorAction SilentlyContinue
if (-not $isabelleCommand) {
    throw "Could not find '$Isabelle'. Add Isabelle2025-2 to PATH or pass -Isabelle."
}

function Convert-ToIsabellePath([string] $Path) {
    $full = (Resolve-Path $Path).Path
    if ($full -match "^([A-Za-z]):\\(.*)$") {
        return "/cygdrive/$($Matches[1].ToLowerInvariant())/$($Matches[2] -replace '\\','/')"
    }
    return $full -replace "\\", "/"
}

function Convert-FromIsabellePath([string] $Path) {
    if ($Path -match "^/cygdrive/([A-Za-z])/(.*)$") {
        return "$($Matches[1]):\$($Matches[2] -replace '/', '\')"
    }
    return $Path
}

$needsAfp = (-not $Session) -or $Session -in @(
    "CompCert_Lib", "CompCert_Lib_Tests",
    "GraphLib", "GraphLib_Tests", "TraceLib", "TraceLib_Tests", "Algorithms", "Algorithms_Tests",
    "AUXLib", "AUXLib_Tests", "SumLib", "SumLib_Tests", "Library_Integration_Tests",
    "SimpleC_SL", "SimpleC_SL_Tests", "SimpleC_IEEE_Support",
    "SimpleC_Printer_Interface", "SimpleC_Printer_Interface_Tests",
    "IEEE_Floating_Point"
)
$afpThys = ""
if ($needsAfp) {
    $resolvedAfp = ""
    if (-not $AfpRoot -and -not $AfpArchive -and -not $env:QCP_AFP_ROOT) {
        $userComponents = Join-Path $env:USERPROFILE ".isabelle\Isabelle2025-2\etc\components"
        if (Test-Path -LiteralPath $userComponents -PathType Leaf) {
            foreach ($line in Get-Content -LiteralPath $userComponents) {
                $candidateThys = Convert-FromIsabellePath $line.Trim()
                if ((Split-Path $candidateThys -Leaf) -ne "thys") { continue }
                $candidateRoot = Split-Path $candidateThys -Parent
                try {
                    $resolvedAfp = & (Join-Path $PSScriptRoot "setup-afp.ps1") `
                        -Isabelle $Isabelle -AfpRoot $candidateRoot -NoRegister
                    break
                } catch {
                    $resolvedAfp = ""
                }
            }
        }
    }
    if (-not $resolvedAfp) {
        $setupArgs = @{ Isabelle = $Isabelle; NoRegister = $true }
        if ($AfpRoot) { $setupArgs.AfpRoot = $AfpRoot }
        if ($AfpArchive) { $setupArgs.Archive = $AfpArchive }
        $resolvedAfp = & (Join-Path $PSScriptRoot "setup-afp.ps1") @setupArgs
    }
    $afpThys = Convert-ToIsabellePath (Join-Path $resolvedAfp "thys")
}

if (-not $Session) {
    $sessionArgs = @()
    if ($afpThys) { $sessionArgs += @("-d", $afpThys) }
    $sessionArgs += @(
        "-D", (Convert-ToIsabellePath $commonRoot),
        "-D", (Convert-ToIsabellePath $listlibRoot),
        "-D", (Convert-ToIsabellePath $compcertRoot),
        "-D", (Convert-ToIsabellePath $setsRoot),
        "-D", (Convert-ToIsabellePath $maxminRoot),
        "-D", (Convert-ToIsabellePath $graphlibRoot),
        "-D", (Convert-ToIsabellePath $fixedpointsRoot),
        "-D", (Convert-ToIsabellePath $auxlibsRoot),
        "-D", (Convert-ToIsabellePath $sumlibRoot),
        "-D", (Convert-ToIsabellePath $ieeeRoot),
        "-D", (Convert-ToIsabellePath $simplecRoot),
        "-D", (Convert-ToIsabellePath $printerRoot),
        "-D", (Convert-ToIsabellePath $integrationRoot),
        "-D", (Convert-ToIsabellePath $monadlibRoot),
        "-D", (Convert-ToIsabellePath $tracelibRoot),
        "-D", (Convert-ToIsabellePath $cdcllibRoot),
        "-D", (Convert-ToIsabellePath $algorithmsRoot),
        "-D", (Convert-ToIsabellePath $monadExamplesRoot),
        "-D", (Convert-ToIsabellePath $unifyslRoot)
    )
} elseif ($Session -eq "Unifysl_Declaration_Audit") {
    $auditRoot = Join-Path $isabelleRoot "declaration_audit\isabelle"
    $sessionArgs = @(
        "-d", (Convert-ToIsabellePath $unifyslRoot),
        "-d", (Convert-ToIsabellePath $auditRoot),
        $Session
    )
} elseif ($Session -eq "IEEE_Floating_Point") {
    $sessionArgs = @("-d", $afpThys, $Session)
} elseif ($Session -in @("SimpleC_SL", "SimpleC_SL_Tests", "SimpleC_IEEE_Support", "SimpleC_Printer_Interface", "SimpleC_Printer_Interface_Tests")) {
    $sessionArgs = @("-d", $afpThys)
    foreach ($root in @($commonRoot, $listlibRoot, $compcertRoot, $setsRoot, $fixedpointsRoot, $auxlibsRoot, $unifyslRoot, $monadlibRoot, $ieeeRoot, $simplecRoot)) {
        $sessionArgs += @("-d", (Convert-ToIsabellePath $root))
    }
    if ($Session -in @("SimpleC_Printer_Interface", "SimpleC_Printer_Interface_Tests")) {
        $sessionArgs += @("-d", (Convert-ToIsabellePath $printerRoot))
    }
    $sessionArgs += $Session
} elseif ($Session -in @("SimpleC_Common", "SimpleC_Common_Tests")) {
    $sessionArgs = @("-d", (Convert-ToIsabellePath $commonRoot), $Session)
} elseif ($Session -in @("ListLib", "ListLib_Tests")) {
    $sessionArgs = @("-d", (Convert-ToIsabellePath $listlibRoot), $Session)
} elseif ($Session -in @("CDCLLib", "CDCLLib_Tests")) {
    $sessionArgs = @("-d", (Convert-ToIsabellePath $listlibRoot), "-d", (Convert-ToIsabellePath $cdcllibRoot), $Session)
} elseif ($Session -in @("CompCert_Lib", "CompCert_Lib_Tests")) {
    $sessionArgs = @("-d", $afpThys, "-d", (Convert-ToIsabellePath $compcertRoot), $Session)
} elseif ($Session -in @("SetsClass", "SetsClass_Tests")) {
    $sessionArgs = @("-d", (Convert-ToIsabellePath $setsRoot), $Session)
} elseif ($Session -in @("MaxMinLib", "MaxMinLib_Tests")) {
    $sessionArgs = @("-d", (Convert-ToIsabellePath $setsRoot), "-d", (Convert-ToIsabellePath $maxminRoot), $Session)
} elseif ($Session -in @("FP", "FP_Tests")) {
    $sessionArgs = @(
        "-d", (Convert-ToIsabellePath $setsRoot),
        "-d", (Convert-ToIsabellePath $fixedpointsRoot),
        $Session
    )
} elseif ($Session -in @("MonadLib_Examples", "MonadLib_Examples_Tests")) {
    $sessionArgs = @(
        "-d", (Convert-ToIsabellePath $setsRoot),
        "-d", (Convert-ToIsabellePath $fixedpointsRoot),
        "-d", (Convert-ToIsabellePath $listlibRoot),
        "-d", (Convert-ToIsabellePath $monadlibRoot),
        "-d", (Convert-ToIsabellePath $monadExamplesRoot),
        $Session
    )
} elseif ($Session -in @("MonadLib", "MonadLib_Tests")) {
    $sessionArgs = @(
        "-d", (Convert-ToIsabellePath $setsRoot),
        "-d", (Convert-ToIsabellePath $fixedpointsRoot),
        "-d", (Convert-ToIsabellePath $monadlibRoot),
        $Session
    )
} elseif ($Session -in @("GraphLib", "GraphLib_Tests")) {
    $sessionArgs = @("-d", $afpThys)
    foreach ($root in @($listlibRoot, $setsRoot, $maxminRoot, $graphlibRoot)) {
        $sessionArgs += @("-d", (Convert-ToIsabellePath $root))
    }
    $sessionArgs += $Session
} elseif ($Session -in @("SumLib", "SumLib_Tests", "TraceLib", "TraceLib_Tests", "Algorithms", "Algorithms_Tests")) {
    $sessionArgs = @("-d", $afpThys, "-d", (Convert-ToIsabellePath $isabelleRoot), $Session)
} elseif ($Session -in @("AUXLib", "AUXLib_Tests")) {
    $sessionArgs = @(
        "-d", $afpThys,
        "-d", (Convert-ToIsabellePath $commonRoot),
        "-d", (Convert-ToIsabellePath $listlibRoot),
        "-d", (Convert-ToIsabellePath $compcertRoot),
        "-d", (Convert-ToIsabellePath $setsRoot),
        "-d", (Convert-ToIsabellePath $fixedpointsRoot),
        "-d", (Convert-ToIsabellePath $auxlibsRoot),
        $Session
    )
} elseif ($Session -eq "Library_Integration_Tests") {
    $sessionArgs = @(
        "-d", $afpThys,
        "-d", (Convert-ToIsabellePath $commonRoot),
        "-d", (Convert-ToIsabellePath $listlibRoot),
        "-d", (Convert-ToIsabellePath $compcertRoot),
        "-d", (Convert-ToIsabellePath $setsRoot),
        "-d", (Convert-ToIsabellePath $maxminRoot),
        "-d", (Convert-ToIsabellePath $graphlibRoot),
        "-d", (Convert-ToIsabellePath $fixedpointsRoot),
        "-d", (Convert-ToIsabellePath $auxlibsRoot),
        "-d", (Convert-ToIsabellePath $sumlibRoot),
        "-d", (Convert-ToIsabellePath $monadlibRoot),
        "-d", (Convert-ToIsabellePath $tracelibRoot),
        "-d", (Convert-ToIsabellePath $cdcllibRoot),
        "-d", (Convert-ToIsabellePath $algorithmsRoot),
        "-d", (Convert-ToIsabellePath $unifyslRoot),
        "-d", (Convert-ToIsabellePath $integrationRoot),
        "-d", (Convert-ToIsabellePath $printerRoot),
        "-d", (Convert-ToIsabellePath $ieeeRoot),
        "-d", (Convert-ToIsabellePath $simplecRoot),
        $Session
    )
} else {
    $sessionArgs = @("-d", (Convert-ToIsabellePath $unifyslRoot), $Session)
}

$properRootOption = if ($Session) { "-d" } else { "-D" }
$sessionArgs = @($properRootOption, (Convert-ToIsabellePath (Join-Path $isabelleRoot "proper_support"))) + $sessionArgs

$commandArgs = if ($Task -eq "build") {
    $buildArgs = @(
        "build",
        "-o", "quick_and_dirty=false",
        "-o", "threads=1",
        "-o", "parallel_proofs=0"
    )
    if ($Timeout -gt 0) { $buildArgs += @("-o", "timeout=$Timeout") }
    $buildArgs + $sessionArgs
} else {
    @("build", "-c") + $sessionArgs
}

if ($Session -eq "Unifysl_Declaration_Audit") {
    $env:QCP_DECL_AUDIT_ISABELLE_VERSION = "Isabelle2025-2"
    $env:QCP_DECL_AUDIT_SCOPE = "unifysl"
    $env:ML_OPTIONS = "--minheap 512M --maxheap 2G"
}

$isabelleSource = $isabelleCommand.Source
$isabelleExtension = [IO.Path]::GetExtension($isabelleSource)
if (-not $isabelleExtension) {
    $isabelleHome = Split-Path (Split-Path $isabelleSource -Parent) -Parent
    $bash = Join-Path $isabelleHome "contrib\cygwin\bin\bash.exe"
    if (-not (Test-Path -LiteralPath $bash -PathType Leaf)) {
        throw "Cannot execute the Isabelle shell wrapper; Cygwin bash is missing: $bash"
    }
    & $bash -l $isabelleSource @commandArgs
} else {
    & $isabelleSource @commandArgs
}
$isabelleExitCode = $LASTEXITCODE
if ($isabelleExitCode -ne 0) {
    throw "isabelle $Task failed with exit code $isabelleExitCode"
}
