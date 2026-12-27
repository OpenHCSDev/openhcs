Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

# The downloaded runtime lives in the user's cache, outside the signed
# package (MSIX redirects it under the package's LocalCache), so on a
# Smart App Control machine Windows checks each of its own signatures.
$javas = @(Get-ChildItem -LiteralPath $env:LOCALAPPDATA -Recurse -Filter java.exe -ErrorAction SilentlyContinue)
if ($javas.Count -eq 0) {
  throw "No downloaded java.exe found under LOCALAPPDATA."
}
$failures = 0
foreach ($java in $javas) {
  $jdk = $java.Directory.Parent
  "runtime: $($jdk.FullName)"
  $binaries = @(Get-ChildItem -LiteralPath $jdk.FullName -Recurse -Include *.exe, *.dll -File)
  $results = $binaries | ForEach-Object {
    $signature = Get-AuthenticodeSignature -LiteralPath $_.FullName
    [pscustomobject]@{
      Status = $signature.Status
      Signer = $signature.SignerCertificate.Subject
      File   = $_.FullName.Substring($jdk.FullName.Length)
    }
  }
  $results | Group-Object Status, Signer | Select-Object Count, Name | Format-Table -AutoSize | Out-String -Width 300
  $unsigned = @($results | Where-Object Status -ne "Valid")
  $unsigned | Select-Object -First 30 Status, File | Format-Table -AutoSize | Out-String -Width 300
  $failures += $unsigned.Count
}
if ($failures -gt 0) {
  throw "$failures downloaded Java runtime binaries are not validly signed."
}
