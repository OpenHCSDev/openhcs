<#
Builds OpenHCS as one self-contained MSIX package.

Everything the app runs ships inside the package: the Python Software Foundation's
CPython (from its NuGet build) with openhcs and every dependency installed into it.
Nothing is downloaded on the user's machine, and the package signature (the Store's,
or ours) covers every file, so Smart App Control has no unsigned file to block.
#>
param(
    # The installer contract (scripts/render_installer_contract.py) owns what gets
    # installed: the pinned requirement and the packages that must come prebuilt.
    [Parameter(Mandatory = $true)][string]$ContractPath,
    [Parameter(Mandatory = $true)][string]$OutputPath,
    [Parameter(Mandatory = $true)][string]$IdentityName,
    [Parameter(Mandatory = $true)][string]$Publisher,
    [Parameter(Mandatory = $true)][string]$PublisherDisplayName,
    [string]$PythonNugetVersion = "3.12.10",
    [string]$PythonNugetSha256 = "0eb85c2dfccccf1b17352de4c397f69194035b7d37149eacc16f1147d93de3b8"
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"
$source = $PSScriptRoot
$repository = (Resolve-Path (Join-Path $source "..\..")).Path
$contract = Get-Content -LiteralPath $ContractPath -Raw | ConvertFrom-Json
$stage = Join-Path ([IO.Path]::GetTempPath()) "openhcs-msix-$([Guid]::NewGuid().ToString('N'))"
$python = Join-Path $stage "python"
New-Item -ItemType Directory -Path $stage | Out-Null

# The PSF's CPython: python.exe, pythonw.exe and the runtime DLLs carry the Python
# Software Foundation's Authenticode signature.
$nupkg = Join-Path $stage "python.nupkg"
Invoke-WebRequest -UseBasicParsing -OutFile $nupkg `
    -Uri "https://api.nuget.org/v3-flatcontainer/python/$PythonNugetVersion/python.$PythonNugetVersion.nupkg"
$actual = (Get-FileHash -LiteralPath $nupkg -Algorithm SHA256).Hash.ToLowerInvariant()
if ($actual -ne $PythonNugetSha256) {
    throw "python.$PythonNugetVersion.nupkg has SHA-256 $actual, expected $PythonNugetSha256."
}
$extracted = Join-Path $stage "nupkg"
Expand-Archive -LiteralPath $nupkg -DestinationPath $extracted
Move-Item -LiteralPath (Join-Path $extracted "tools") -Destination $python
Remove-Item -LiteralPath $extracted, $nupkg -Recurse -Force

$pythonExe = Join-Path $python "python.exe"
$bundledPython = (& $pythonExe -I -c "import sys; print('%d.%d' % sys.version_info[:2])").Trim()
if ($bundledPython -ne $contract.python_version) {
    throw "The bundled Python is $bundledPython; the installer contract requires $($contract.python_version)."
}
& $pythonExe -I -m ensurepip --upgrade
if ($LASTEXITCODE -ne 0) { throw "ensurepip failed." }
& $pythonExe -I -m pip install --no-warn-script-location `
    --only-binary $contract.binary_only_packages $contract.package_requirement
if ($LASTEXITCODE -ne 0) { throw "Installing $($contract.package_requirement) into the package failed." }
& $pythonExe -I -m pip check
if ($LASTEXITCODE -ne 0) { throw "The packaged environment has broken requirements." }
# Fail the build, not the user's first launch, when the GUI cannot import.
$env:QT_QPA_PLATFORM = "offscreen"
& $pythonExe -I -c "import sys; from importlib.metadata import entry_points; import openhcs, openhcs.pyqt_gui.main; [ep.load() for group, name in (('console_scripts', sys.argv[1]), ('gui_scripts', sys.argv[2]), ('console_scripts', 'openhcs-mcp')) for ep in entry_points(group=group, name=name)]; print('openhcs', openhcs.__version__)" $contract.entry_point $contract.gui_entry_point
if ($LASTEXITCODE -ne 0) { throw "The packaged OpenHCS does not import." }
Remove-Item Env:\QT_QPA_PLATFORM
# Launch the module behind the contract's GUI entry point directly with the signed
# pythonw.exe; the package holds no generated launcher executables.
$guiModule = (& $pythonExe -I -c "import sys; from importlib.metadata import entry_points; (ep,) = entry_points(group='gui_scripts', name=sys.argv[1]); print(ep.module.removesuffix('.__main__'))" $contract.gui_entry_point).Trim()
if (-not $guiModule) { throw "Entry point $($contract.gui_entry_point) is not installed." }
Remove-Item -LiteralPath (Join-Path $python "Scripts") -Recurse -Force -ErrorAction SilentlyContinue
# pip is a build tool; the app never runs it.
& $pythonExe -I -m pip uninstall --yes pip | Out-Null
# The installed package folder is read-only, so Python could never write its
# bytecode cache there and would recompile every module on every launch. The
# caches are hash-based and never rechecked: packing does not keep source
# timestamps, and the package contents cannot change after install.
& $pythonExe -I -m compileall -q -j 0 --invalidation-mode unchecked-hash $python | Out-Null
if ($LASTEXITCODE -gt 1) { throw "Precompiling the packaged Python failed." }

# Tiles the Store and Start menu require, drawn from the square brand icon.
Add-Type -AssemblyName System.Drawing
$assets = Join-Path $stage "Assets"
New-Item -ItemType Directory -Path $assets | Out-Null
$icon = [Drawing.Image]::FromFile((Join-Path $repository "openhcs\resources\assets\openhcs-icon-square.png"))
try {
    foreach ($tile in @(
        @{ Name = "Square150x150Logo.png"; Size = 150 },
        @{ Name = "Square44x44Logo.png"; Size = 44 },
        @{ Name = "StoreLogo.png"; Size = 50 }
    )) {
        $bitmap = [Drawing.Bitmap]::new($tile.Size, $tile.Size)
        $graphics = [Drawing.Graphics]::FromImage($bitmap)
        $graphics.InterpolationMode = [Drawing.Drawing2D.InterpolationMode]::HighQualityBicubic
        $graphics.DrawImage($icon, 0, 0, $tile.Size, $tile.Size)
        $graphics.Dispose()
        $bitmap.Save((Join-Path $assets $tile.Name), [Drawing.Imaging.ImageFormat]::Png)
        $bitmap.Dispose()
    }
}
finally {
    $icon.Dispose()
}

# MSIX versions have four numeric parts.
$openhcsVersion = & $pythonExe -I -c "import openhcs; print(openhcs.__version__)"

# The desktop launchers set the process environment before starting Python; the
# package starts its interpreter directly, so the interpreter's own startup sets
# it. Numba's cache must not live beside the kernels: the package is read-only.
Set-Content -LiteralPath (Join-Path $python "Lib\site-packages\sitecustomize.py") -Encoding UTF8 -Value @(
    '"""Startup environment of the packaged OpenHCS interpreter."""',
    "import os",
    "from openhcs.utils.environment import OpenHCSProcessEnvironment",
    "os.environ.setdefault(",
    "    OpenHCSProcessEnvironment.numba_cache_key,",
    "    str(OpenHCSProcessEnvironment.current_numba_cache_path()),",
    ")"
)
$packageVersion = (($openhcsVersion -split "[^0-9]+" | Where-Object { $_ }) + @("0", "0", "0", "0"))[0..3] -join "."
(Get-Content -LiteralPath (Join-Path $source "AppxManifest.xml.in") -Raw).
    Replace("@IDENTITY_NAME@", $IdentityName).
    Replace("@PUBLISHER@", [Security.SecurityElement]::Escape($Publisher)).
    Replace("@VERSION@", $packageVersion).
    Replace("@PUBLISHER_DISPLAY_NAME@", [Security.SecurityElement]::Escape($PublisherDisplayName)).
    Replace("@PRODUCT_NAME@", [Security.SecurityElement]::Escape($contract.product_name)).
    Replace("@GUI_MODULE@", $guiModule) |
    Set-Content -LiteralPath (Join-Path $stage "AppxManifest.xml") -Encoding UTF8

$makeappx = Get-ChildItem "${env:ProgramFiles(x86)}\Windows Kits\10\bin\*\x64\makeappx.exe" |
    Sort-Object FullName | Select-Object -Last 1
if ($null -eq $makeappx) { throw "makeappx.exe (Windows SDK) is not installed." }
& $makeappx.FullName pack /o /d $stage /p $OutputPath
if ($LASTEXITCODE -ne 0) { throw "makeappx failed." }
Remove-Item -LiteralPath $stage -Recurse -Force
"Built $OutputPath (package version $packageVersion)"
