# A Minimal Subshift of Finite Type on a Non-Finitely Generated Group

[![Palomar Verified (PALOMAR-2026-12-13-000022)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000022&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/doucha-melleray-tsankov-2507-05474-q718i/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/doucha-melleray-tsankov-2507-05474-q718i/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-13-000022](https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000022&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24963018](https://doi.org/10.5281/zenodo.24963018)  
**Source Problem:** [arXiv:2507.05474](https://arxiv.org/abs/2507.05474)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000022&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/doucha-melleray-tsankov-2507-05474-q718i/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/doucha-melleray-tsankov-2507-05474-q718i/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.24963018)

We answer positively Question 7.18(i) of Doucha, Melleray, and Tsankov (arXiv:2507.05474v2) and Question 1 of Salo (arXiv:2507.06599) by constructing a countable non-finitely generated group G admitting a non-trivial minimal subshift of finite type X ⊆ {0, 1}^G over the discrete binary alphabet. Bypassing simulation theory, we first realize the natural Cantor action of Richard Thompson's group V directly as a binary V-SFT X_V using the finite generation of Stab_V([0]) ≅ V × V and three local Boolean-homomorphism rules. We then construct a countable non-finitely generated ping-pong subgroup D ≤ V with a wandering cylinder U_0 and a finitely generated D-shift-invariant subgroup K ≤ V^D containing ⨁_{d ∈ D} V_d via a single-coordinate commutator impulse and simplicity of V. Splitting off V_{1_D} yields a finitely generated kernel N_1 = ker(ev_{1_D} : K ↠ V), so pulling X_V back to K and co-inducing to G = K ⋊ D produces a non-trivial binary G-SFT X ≅ Ω^D on which even the K-subaction is minimal. The main result is formally verified in Lean using only standard axioms.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 8 Lean modules (4,381 lines total), including the 106-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (106 lines, SHA-256 `8aa263d784698581…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `DMT2507.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `DMT2507.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `DMT2507.shiftLeft` | Left-shift action (g · x)(h) = x(g⁻¹ h) on A^Γ |
| `DMT2507.cylinder` | Clopen cylinder C_p = {x ∈ A^Γ : x|_F = p} |
| `DMT2507.IsSubshift` | Non-empty, closed, Γ-invariant subshift X ⊆ A^Γ |
| `DMT2507.IsMinimalSubshift` | Minimal subshift (contains no proper subshift) |
| `DMT2507.IsSFT` | Subshift of finite type (Γ-SFT) defined by a finite window F and forbidden patterns P |
| `DMT2507.ExistsNonFGMinimalSFT` | Theorem 1 / Question 7.18(i) of Doucha-Melleray-Tsankov (existence of a countable non-finitely generated group admitting a non-trivial minimal SFT) |
| `DMT2507.Cantor` | Cantor space Ω = {0, 1}^ℕ (implemented as ℕ → Bool) |
| `DMT2507.V` | Thompson's group V ≤ Perm(Ω) |
| `DMT2507.H₀` | Cylinder stabilizer H_0 = Stab_V([0]) ≅ V × V (Lemma 2(3)) |
| `DMT2507.Φ` | V-equivariant indicator coding Φ : Ω → {0, 1}^V, Φ(ξ)(g) = 1_{g([0])}(ξ) |
| `DMT2507.X_V` | Binary V-SFT X_V = Φ(Ω) (Proposition 3, proved in mem_X_V_iff) |
| `DMT2507.D` | Countable non-finitely generated wandering ping-pong subgroup D (Proposition 4(1); realized as ker(χ : F_2 → ℤ) in Lean, not_fg_D) |
| `DMT2507.K` | Finitely generated D-shift-invariant subgroup K ≤ V^D containing ⨁_{d ∈ D} V_d (Proposition 4(2)-(3), fg_K and singleDV_mem_K) |
| `DMT2507.evalOne` | Evaluation homomorphism ev_{1_D} : K ↠ V at the identity coordinate (Proposition 4(4)) |
| `DMT2507.projN1` | Retraction homomorphism θ : K ↠ N_1 = ker(ev_{1_D}) proving finite generation of N_1 (Proposition 4(4)) |
| `DMT2507.G` | Countable non-finitely generated semidirect product G = K ⋊_σ D (not_fg_G) |
| `DMT2507.X_K` | Pullback binary K-SFT X_K = {Φ(ξ) ∘ ev_{1_D} : ξ ∈ Ω} (mem_X_K_iff) |
| `DMT2507.X_G` | Co-induced binary G-SFT X = {z_ξ : ξ ∈ Ω^D} (mem_X_G_iff, X_G_isSFT, X_G_isMinimalSubshift) |
| `DMT2507.answer` | Boolean resolution of Question 7.18(i) (true) |
| `DMT2507.main_target` | Specification target theorem (answer = true ∧ ExistsNonFGMinimalSFT) |

**Scope:** Verifies the full positive resolution of Question 7.18(i) (DMT2507.answer = true, DMT2507.ExistsNonFGMinimalSFT): exhibits a countable non-finitely generated group G = K ⋊ D (in Type 0), the discrete binary alphabet Bool, and a non-trivial minimal G-SFT X_G : Set (G → Bool), using only standard axioms ({propext, Quot.sound, Classical.choice}) and zero external black-box axioms (including self-contained Lean proofs of finite generation and normal generation of Thompson's group V).

**Mechanization boundary:** The entire main result (Theorem 1 / DMT2507.ExistsNonFGMinimalSFT with answer = true) is formally verified in Lean using only standard axioms, including self-contained proofs of finite generation and normal generation of Thompson's group V, non-finite generation of D and G, direct-sum containment ⨁_{d ∈ D} V_d ≤ K, the V-SFT realization X_V = Φ(Ω), the pullback K-SFT X_K, the co-induced G-SFT X_G, and minimality. There are no unformalized auxiliary theorems; only the simplified internal choice of ping-pong subgroup D ≤ V in RESEARCH_NOTE.pdf differs from the Lean subgroup D = ker(χ : F_2 → ℤ), as detailed in lean_divergences.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-13-000022`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000022&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=8 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `8aa263d784698581…`, `Defs.lean` `1e31e80b1427a760…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/doucha-melleray-tsankov-2507-05474-q718i
cd doucha-melleray-tsankov-2507-05474-q718i
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms DMT2507.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`GroupK.lean`](GroupK.lean), [`ThompsonSFT.lean`](ThompsonSFT.lean), [`ThompsonV.lean`](ThompsonV.lean), [`ThompsonVBase.lean`](ThompsonVBase.lean), [`ThompsonVGen.lean`](ThompsonVGen.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_doucha_melleray_tsankov_2507_05474_q718i,
  author       = {Linh V. H. Le},
  title        = {A Minimal Subshift of Finite Type on a Non-Finitely Generated Group},
  year         = {2026},
  doi          = {10.5281/zenodo.24963018},
  url          = {https://doi.org/10.5281/zenodo.24963018}
}
```
