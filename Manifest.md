# RC4 artifact manifest

| Path | Function |
|---|---|
| README.md, Technical-Note.md | Entry point and statement-to-proof guide |
| Comparison.md, Registry.md, Comparison-RC3.md | Current review, accepted issue index and historical snapshot |
| Contribution.md, log.md, trace/README.md | Attribution, original retrospective log and evidence gaps |
| submission/ | Unchanged RC3 mathematical tree, with its own checksums, analytic notes, Lean sources, arithmetic scripts and historical logs |
| audit/ | Additional interface tests, three rejection examples and Python driver |
| Verification.md, verify.sh, reproduce.sh | Top-level instructions, isolated driver and original build |
| check_output.txt, evidence/ | Local summary, raw verification output and archived RC3 summary |
| SHA256SUMS | SHA-256 of each release file except the checksum list itself |

Original RC3 archive SHA-256 was 988e5d03f671aac403f2f767fba88036d2dd7294f25e71c68be8d2239da2d399. All files under submission/, the original log.md and reproduce.sh are preserved byte for byte. The renamed comparison and archived output are also unchanged. No compiled project objects are distributed.
