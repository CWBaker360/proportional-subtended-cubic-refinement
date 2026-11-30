# Changelog

## Repository maintenance — 2026-11-30 (no manuscript, result or licence changes)

- `CITATION.cff` author set to the prospective convention "C. Wayne Baker". The manuscript byline is unchanged.
- Added `.gitattributes` (`* -text`) so checkouts reproduce the committed bytes on every platform.
- Preserved the previous partial `SHA256SUMS.txt` (16 entries) unchanged as `SHA256SUMS_historical_pre-2026-11-30.txt`. Generated a new, comprehensive active `SHA256SUMS.txt` over every tracked file except itself, hashing committed (index) bytes with `nseries-lean-verification/tools/make_sha256sums.py` (run unchanged). `lean/SHA256SUMS.txt` is unchanged.

## v1.0.2 — 2026-07-23

- Standardized the repository under a dual-license structure.
- Added the MIT License for executable source code, scripts, and software utilities.
- Added the Creative Commons Attribution 4.0 International License for the manuscript, LaTeX source, compiled PDF, figures, documentation, and supporting written research materials.
- Replaced the previous restrictive license notice with a detailed license-scope notice.
- Updated the README licensing section to match the new dual-license structure.
- Updated citation metadata for version 1.0.2.
- No mathematical results, theorem statements, proofs, or manuscript claims were changed.

## v1.0.1 — 2026-07-22

- Corrected GitHub mathematical display formatting.
- Corrected the README repository-tree code fence.
- Added permanent latest-release and research-triad links.
- Expanded the research-triad explanation.
- Corrected `Paper/` path capitalization throughout the documentation.
- Clarified manuscript compilation and reproducibility instructions.
- Updated citation metadata for version 1.0.1.
- Regenerated the compiled PDF and SHA-256 integrity manifest.
- No mathematical results, theorem statements, or manuscript claims were changed.

## preprint-v1 — 2026-07-13

- Created the standalone GitHub source archive.
- Added the final LaTeX manuscript and compiled PDF.
- Added explicit attribution to Rouben Rostamian's special-case error analysis.
- Added citation metadata, reproducibility instructions, integrity hashes, and repository documentation.
- Standardized public filenames and removed temporary editing suffixes.
