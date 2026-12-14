@echo off
cd /d "%~dp0"
where python >nul 2>nul
if errorlevel 1 (
  echo Python is not installed. Opening download page...
  echo Install it with the "Add python.exe to PATH" checkbox, then run this file again.
  start https://www.python.org/downloads/
  pause
  exit /b
)
python -c "import PyQt5" >nul 2>nul
if errorlevel 1 (
  echo Installing PyQt5, please wait...
  python -m pip install PyQt5
)
start "" pythonw crosshair.py
