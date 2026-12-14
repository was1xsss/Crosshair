@echo off
cd /d "%~dp0"
where python >nul 2>nul
if errorlevel 1 (
  echo Python is not installed. Install it from python.org first.
  pause
  exit /b
)
python -m pip install --upgrade pip pyinstaller PyQt5
set ICON=
if exist icon.ico set ICON=--icon icon.ico
python -m PyInstaller --noconfirm --clean --onefile --windowed --name Crosshair %ICON% crosshair.py
if exist dist\Crosshair.exe (
  echo.
  echo DONE: dist\Crosshair.exe
) else (
  echo Build failed.
)
pause
