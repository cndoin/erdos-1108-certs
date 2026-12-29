@echo off
setlocal
rem Double-click to check the existing certificates. Never start a long C++ job here.
where.exe py.exe >nul 2>nul
if errorlevel 1 goto python
py -3 -X utf8 -B "%~dp0run143.py" check
goto finish
:python
where.exe python.exe >nul 2>nul
if errorlevel 1 goto missing
python -X utf8 -B "%~dp0run143.py" check
:finish
set "rc=%errorlevel%"
echo.
if "%rc%"=="0" echo Check passed. The mathematical case d=143 remains OPEN.
if not "%rc%"=="0" echo Check failed. See LOCAL-143.zh-CN.md and the log printed above.
pause
exit /b %rc%
:missing
echo Install 64-bit Python 3.11 or newer. See LOCAL-143.zh-CN.md.
pause
exit /b 1
