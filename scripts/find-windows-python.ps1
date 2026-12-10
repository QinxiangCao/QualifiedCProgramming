# Auto-discover Python for VC generation. Proof-only builds need no interpreter.
if ($env:QCP_PYTHON) { return $env:QCP_PYTHON }

$probe = 'import sys; sys.version_info >= (3, 10) and print(sys.executable)'
foreach ($name in 'python3.exe', 'python.exe', 'py.exe') {
    $options = @()
    if ($name -eq 'py.exe') { $options = @('-3') }
    foreach ($tool in (Get-Command $name -All -CommandType Application -ErrorAction SilentlyContinue)) {
        # Skip Microsoft Store shortcuts.
        if ($tool.Source -like '*\Microsoft\WindowsApps\python*.exe') { continue }
        try {
            $path = & $tool.Source @options -I -c $probe 2>$null
            if ($LASTEXITCODE -eq 0 -and $path) { return $path }
        } catch { continue }
    }
}

# Ask uv for an existing interpreter without creating a project environment.
$uv = if ($env:UV_EXE) { $env:UV_EXE } else { 'uv.exe' }
if (Get-Command $uv -CommandType Application -ErrorAction SilentlyContinue) {
    try {
        $path = & $uv python find --no-project --system '>=3.10' 2>$null
        if ($LASTEXITCODE -eq 0) { return $path }
    } catch { return }
}
