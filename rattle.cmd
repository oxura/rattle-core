@echo off
rem SPDX-License-Identifier: Apache-2.0
setlocal DisableDelayedExpansion
for %%P in (py.exe) do set "launcher=%%~$PATH:P"
if not defined launcher goto python
"%launcher%" -3 -ISB "%~dp0rattle" %*
exit /b %errorlevel%
:python
python.exe -ISB "%~dp0rattle" %*
