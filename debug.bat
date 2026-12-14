@echo off
cd /d "%~dp0"
echo Starting Crosshair in debug mode. Errors will be shown below.
python crosshair.py
echo.
echo Program closed. If there was an error above, send it to the developer.
pause
