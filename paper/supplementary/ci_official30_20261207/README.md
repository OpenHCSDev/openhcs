# Hosted Official30 Cross-Platform Parity Evidence (2026-12-07)

This directory archives the six Official30 headless parity artifacts produced by the full passing
GitHub Actions integration workflow run on `OpenHCSDev/openhcs` `main`.

## Hosted run identity

- Repository: `OpenHCSDev/openhcs`
- Commit: [`caed37c09c9161c835c32e315759d863dd5f7528`](https://github.com/OpenHCSDev/openhcs/commit/caed37c09c9161c835c32e315759d863dd5f7528)
- Workflow run: [47754972256](https://github.com/OpenHCSDev/openhcs/actions/runs/47754972256) (44/44 jobs passed)
- Matrix: `ubuntu-latest`, `windows-latest`, and `macos-latest` (arm64) × Python 3.12 and Python 3.14

## Summary across all six matrix environments

| Environment | Platform | Workflows | Equivalent | Zero differences |
|---|---|---:|---:|---:|
| `macos-latest-py3.12` | `macOS-26.7.2-arm64-arm-64bit` | 30 | 30/30 | 30/30 |
| `macos-latest-py3.14` | `macOS-26.7.2-arm64-arm-64bit-Mach-O` | 30 | 30/30 | 30/30 |
| `ubuntu-latest-py3.12` | `Linux-7.0.0-1020-azure-x86_64-with-glibc2.43` | 30 | 30/30 | 30/30 |
| `ubuntu-latest-py3.14` | `Linux-7.0.0-1020-azure-x86_64-with-glibc2.43` | 30 | 30/30 | 30/30 |
| `windows-latest-py3.12` | `Windows-2025Server-10.0.26100-SP0` | 30 | 30/30 | 30/30 |
| `windows-latest-py3.14` | `Windows-2025Server-10.0.26100-SP0` | 30 | 30/30 | 30/30 |

All 180 observations (30 imported CellProfiler workflows × 6 OS/Python environments) executed uncached
in OpenHCS over ZeroMQ against committed native CellProfiler references and passed with `equivalent=True`
and `difference_count=0`. In the same workflow run, real-viewer Fiji/napari smoke tests, live desktop MCP
and native installer checks (Windows, Intel macOS, Apple Silicon macOS), disk/Zarr × ImageXpress/Opera Phenix
integration tests across all three operating systems, OMERO tests (Linux Python 3.11 and 3.12), Python 3.11/3.13
boundary tests across all three operating systems, and PyPI installation checks all passed.

## SHA256 checksums

```text
3291a04c1866be46c9c611c7d15c13ec6bf824ce4920aba053f8da05cf021fa2  macos-latest-py3.12/observations.csv
5cff814d90748ea22cf9e45144a15baa102358cf0573d7a75d8f8bf1990290fe  macos-latest-py3.12/observations.jsonl
82304e9204904d9668f7569e1348019d2fb7fb69eb173768f1115d5249a4698e  macos-latest-py3.12/phase_timing.csv
4ad3b21cc4ea0524820c92809591d4046ac6628c627034ea6ca2b0afb41d2e95  macos-latest-py3.12/summary.csv
7543246b2a7c6af4a6b112fb2820ae3e58197a488c0a6039f2935af3b45e2862  macos-latest-py3.12/suite_metadata.json
92d65503e0b6955e98138d167647f983e627eff175b66b6c9d812898883aa160  macos-latest-py3.14/observations.csv
47c5e1e913afba79581707369ea2baa2ea1468a8644acfcb3cce9bc4741849a7  macos-latest-py3.14/observations.jsonl
adf4cee3032eac9fb5489306394511d211fae74c5c47774d27d86514d664028c  macos-latest-py3.14/phase_timing.csv
9d4ebc212ee70c72be15ee4265673a96d421bda440a569e00cda5832b46d663a  macos-latest-py3.14/summary.csv
a2795c7fd2f65b074ffa07c3d9edc7369ed4ccb1069872e386f94e720e406145  macos-latest-py3.14/suite_metadata.json
8daff05632716ee460227e428e08fdf80693d8fc0ab87c64756c642e0076ed2d  ubuntu-latest-py3.12/observations.csv
8fef6a22b3f2ca40862cc2ad2d96910c2a0be3dbd2c6db8caef806034ec2b35b  ubuntu-latest-py3.12/observations.jsonl
d914dfcfba2f3894e89ff65bf900d6c86c2ee7a6d07b1e4fa2f6316f073a6352  ubuntu-latest-py3.12/phase_timing.csv
c1ca00c2bd0a4c1c468e8d05d55d49129d03945db84aef116924f1173ad62d48  ubuntu-latest-py3.12/summary.csv
3b440ad9d82721b9949174a579b3fc0516b83a0eef6433f542f264e08a5d5a2f  ubuntu-latest-py3.12/suite_metadata.json
d956845ab21999d0dfe06194ad18418a7b1e2fd56f8c7f7b386a0ca66c4d9fe4  ubuntu-latest-py3.14/observations.csv
ac0140f0e7c2bc98829951f84467ccba1bc782b3fa9e4a6566af4d9b20318366  ubuntu-latest-py3.14/observations.jsonl
c9d9ba829786671a0d364e6cad1054af438788873dd398165d28889803c7a201  ubuntu-latest-py3.14/phase_timing.csv
4b81df827db126be9fc14ba022d68484296ee1e81cb54ea20348cedf1df5428f  ubuntu-latest-py3.14/summary.csv
0bdf9dc9f503f2b085b1c223625ec62c1c9abd164d5a3394602b438fc5570670  ubuntu-latest-py3.14/suite_metadata.json
b9d472d42c311d44310fffff9c1ec234057df62e89f39206d2ce7911ba22c6ab  windows-latest-py3.12/observations.csv
130bd617e1fe6e86e143c16f5fbc4dbe79c83eb4223880b845924f5283594582  windows-latest-py3.12/observations.jsonl
dac46fc2fa61c72a5337d6dff22b948ba532ba52c1ea49f9e950483c7d078be6  windows-latest-py3.12/phase_timing.csv
d66cb838be34e7483082586758e32aa778b63afa1f9cbde251edf618ca810106  windows-latest-py3.12/summary.csv
da3b0a76d5b45c88dc9cf541eb629a6f37456bb4dd89a1d8d93e88ef53b2db52  windows-latest-py3.12/suite_metadata.json
293a96627839b4c5ca7f9076fcb95b90820527ff7530fadcc7dfaeee61399978  windows-latest-py3.14/observations.csv
6a0ee3419f4449ea45a320b704cb594e15ddedca313f0c5adcfcd8caf4f7fee1  windows-latest-py3.14/observations.jsonl
ca5793fc75aa9690bbb9ec151a704d74bb03f3683231bdcfcd16a9b614ce4e94  windows-latest-py3.14/phase_timing.csv
cedeac5d02809aa70026b23d2f56c073ebff63a015ac0ca45500f5fb1d4c6fdd  windows-latest-py3.14/summary.csv
a85d16cf2198079158ddddb6af4b8a140802cb0e1130a2ba27295f673cbc40ce  windows-latest-py3.14/suite_metadata.json
```
