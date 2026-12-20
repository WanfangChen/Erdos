$ErrorActionPreference = "Stop"

$projectDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$localLake = (Get-Command lake -CommandType Application -ErrorAction Stop).Source

Push-Location $projectDir
try {
  & $localLake build
  if ($LASTEXITCODE -ne 0) {
    throw "lake build failed"
  }

  & $localLake env lean "Erdos279/Audit.lean"
  if ($LASTEXITCODE -ne 0) {
    throw "axiom audit failed"
  }

  $sourceFiles = @(
    Get-Item -LiteralPath "Erdos279.lean"
    Get-Item -LiteralPath "Solution.lean"
    Get-ChildItem -LiteralPath "Erdos279" -Recurse -Filter "*.lean"
  )
  $forbidden = $sourceFiles |
    Select-String -Pattern "\bsorry\b|\badmit\b|sorryAx|^\s*axiom\b|^\s*opaque\b|^\s*unsafe\b"
  if ($forbidden) {
    $forbidden | ForEach-Object { Write-Error $_.Line }
    throw "forbidden proof placeholder found"
  }

  Write-Output "Verification complete: build and axiom audit passed."
}
finally {
  Pop-Location
}
