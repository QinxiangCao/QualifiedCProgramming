@echo off
setlocal DisableDelayedExpansion
set "ROCQ_BIN="
if defined DUNE_REAL (
  for %%I in ("%DUNE_REAL%") do set "ROCQ_BIN=%%~dpI"
) else (
  for %%I in (rocq.exe) do if not "%%~$PATH:I"=="" for %%J in ("%%~$PATH:I") do set "ROCQ_BIN=%%~dpJ"
)
if not defined ROCQ_BIN (
  echo Cannot find rocq.exe. Add Rocq Platform's bin directory to PATH or set DUNE_REAL. 1>&2
  exit /b 1
)
if not defined DUNE_REAL set "DUNE_REAL=%ROCQ_BIN%dune.exe"
for %%I in ("%ROCQ_BIN%..\lib") do set "ROCQ_LIB=%%~fI"
for %%I in ("%ROCQ_BIN%rocq.exe" "%DUNE_REAL%" "%ROCQ_LIB%\rocq-runtime\META") do (
  if not exist "%%~I" (
    echo Missing Rocq Platform file: "%%~I" 1>&2
    exit /b 1
  )
)
set "PATH=%ROCQ_BIN%;%PATH%"
if defined OCAMLPATH (
  set "OCAMLPATH=%ROCQ_LIB%;%OCAMLPATH%"
) else (
  set "OCAMLPATH=%ROCQ_LIB%"
)

rem Prefer the compiler from an active OCaml environment.
for %%I in (ocamlc.exe) do if not "%%~$PATH:I"=="" goto run
set "FAKE_ROOT=%~dp0tools\windows\fake-ocaml"
for %%I in ("%FAKE_ROOT%\bin\ocamlc.exe" "%FAKE_ROOT%\lib\ocaml\Makefile.config") do (
  if not exist "%%~I" (
    echo Missing OCaml shim file: "%%~I" 1>&2
    exit /b 1
  )
)
set "PATH=%FAKE_ROOT%\bin;%PATH%"
set "OCAMLLIB=%FAKE_ROOT%\lib\ocaml"
set "CAMLLIB=%OCAMLLIB%"

:run
rem Auto-discover Python for VC generation; keep the selection local to Dune.
if not defined QCP_PYTHON for /f "delims=" %%I in ('powershell.exe -NoProfile -NonInteractive -ExecutionPolicy Bypass -File "%~dp0scripts\find-windows-python.ps1"') do set "QCP_PYTHON=%%I"
"%DUNE_REAL%" %*
exit /b %ERRORLEVEL%
