# All Cube Sections Within 15 Degrees of Every Coordinate Axis Satisfy Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TBWPP.PVWCV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25739973  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25739972

## Abstract

Hadwiger's illumination conjecture asserts that the boundary of every $`d`$-dimensional convex body can be illuminated by at most $`2^d`$ directions, and that only parallelotopes need all $`2^d`$. We prove it for all sections of cubes, in every codimension, that make a small angle with every coordinate axis. Let $`K=\{x\in[-1,1]^n : Wx=c\}`$ be a $`d`$-dimensional section meeting the open cube, where $`W`$ has $`r=n-d\ge1`$ orthonormal rows and columns $`w_1,\dots,w_n\in\mathbb{R}^r`$. Then $`\|w_j\|`$ is the sine of the angle between the $`j`$th coordinate axis and the linear space $`\ker W`$ parallel to $`K`$. We prove that the illumination number satisfies $`I(K)<2^d`$ whenever $`\max_j\|w_j\|\le 13/50`$, which allows all angles up to $`15^\circ`$. No symmetry or general position is assumed. Large columns may be exempted along a subspace: if $`P`$ is an orthogonal projection of $`\mathbb{R}^r`$ of rank $`r-t`$, $`0\le t<r`$, and $`\delta=\max_j\|Pw_j\|`$, then $`I(K)<2^d`$ whenever $`(t\le r/9, \delta\le 1/6)`$, $`(t\le r/5, \delta\le 1/8)`$, or $`(t\le r/3, \delta\le 1/17)`$. If the closed ball of radius $`\sqrt{r}\,\max_j\|w_j\|`$ around $`c`$ lies in the interior of the zonotope $`W[-1,1]^n`$, the threshold $`13/50`$ improves to $`3/10`$. In contrast, every parallelotope section satisfies $`\max_j\|w_j\|\ge 1/\sqrt{2}`$, an angle of at least $`45^\circ`$, and this is sharp. The proof rounds the vertices of $`K`$ to cube vertices by a martingale, at a cost $`M`$ given by nested least eigenvalues, repairs at most $`k`$ signs on each zonotope face of codimension $`k`$, and counts the resulting cube vertices by a geometric Gaussian product inequality and random sampling of columns. An explicit example of codimension two shows that $`M`$ can succeed where, at the same parameters, the simpler cost given by the column lengths of linearly independent sets fails. The general case $`\max_j\|w_j\|>13/50`$, and with it the full conjecture, remains open.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_hadwiger_illumination_cube_sections/tree/main/lean

The Lean 4 (`v4.37.1`, Mathlib `v4.37.1`) formalization in `lean/` proves all three main theorems and all three propositions of version 1 (`Theorem 1.1`, `Theorem 1.2`, `Theorem 1.3`, `Proposition 1.4`, `Proposition 1.5`, and `Proposition 6.1`) across `9` compared declarations checked with Lean 4, `lake comparator` against `RegistryChallenge.lean`, and `nanoda` (`0.4.32`), unconditionally using only Lean's three standard axioms with no external results assumed and no custom Lean axioms. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_cube_sections/

## Contents

- `paper/hadwiger_illumination_cube_sections_v1.pdf`: the paper (v1, 12 pages).
- `paper/hadwiger_illumination_cube_sections_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`), Lean 4 files (`lean/`), and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party adapted code (`lean/CubeSectionIllumination/CauchyBinet.lean`, adapted from `physlib`): retains its upstream Apache-2.0 terms; see [`NOTICE`](NOTICE) and [`licenses/Apache-2.0.txt`](licenses/Apache-2.0.txt).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_cube_sections/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_cube_sections/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 05:35:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982113** (`2026-12-29 05:42:52 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_cube_sections/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_cube_sections/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (27 files: Lean 4 formalization) | RFC 3161 (DigiCert): `2026-12-29 09:03:34 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 09:03 UTC`)
- **`lean_v1_r2`** — [`timestamps/lean_v1_r2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_cube_sections/blob/main/timestamps/lean_v1_r2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1_r2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_cube_sections/blob/main/timestamps/lean_v1_r2/SHA256SUMS.txt) (27 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 13:01:07 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 13:01 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
