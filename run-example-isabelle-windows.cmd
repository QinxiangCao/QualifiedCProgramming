@echo off
setlocal EnableExtensions
powershell -NoProfile -ExecutionPolicy Bypass -File "%~dp0scripts\generate-isabelle.ps1" %*
exit /b %errorlevel%
