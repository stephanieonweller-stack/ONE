# ONE

Publications by Stephanie L. Onweller.

## Zenodo records

### [ONE ~ Millenium ~ Riemann, BSD, Hodge, Yang Mills, Navier Stokes, P vs NP](millennium/)

- **Published:** December 23, 2026
- **DOI:** [10.5281/zenodo.25580159](https://doi.org/10.5281/zenodo.25580159)
- **Zenodo:** https://zenodo.org/records/25580159
- **Folder:** [`millennium/`](millennium/)

### Lean 4 formalization: [`millennium/lean/`](millennium/lean/)

- **Toolchain:** Lean 4.26.0 with Mathlib v4.26.0.
- **Contents:** **16 modules** in [`millennium/lean/OneMillennium/`](millennium/lean/OneMillennium/): the 10 shared-spine modules plus all 6 Millennium chapters (Riemann Hypothesis, BSD, Hodge, Yang–Mills, Navier–Stokes, P vs NP), and the two original starter files in [`millennium/lean/existing_starter/`](millennium/lean/existing_starter/).
- **Audit:** **756 audited theorem entries**; **0 `sorry`**, **0 `native_decide`**, and no custom axioms. Every audited theorem uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), or none.
- **Highlights:** Triune Codon equilibrium geometry; the coupling `γ*` and its decimal enclosure; the catenoid charge; `U(16)` characters, Walsh–Hadamard unitarity and Parseval; Mellin nonvanishing `|H(s)| > 0` on the critical strip; strict monotonicity of `λ_min` as the throat shrinks; and a kernel-verified uniform prime-spine Gram floor `G_N ⪰ 6.792337 I` for all `N`, used directly by the Minimal-Throat results and by each chapter module.
- **Scope:** The algebraic, analytic and finite results in each chapter are proved in Lean. Each chapter's unproved global, continuum or complexity step is isolated as an explicit named hypothesis parameter in that chapter's conditional bridge theorem (for example `hRayPos` and `hLandauBridge` for RH, `hContinuumScalingLimit` and `hOSReconstruction` for Yang–Mills, `hGlobalLargeData3DRegularity` for Navier–Stokes, and `hUniformLowerBoundTransfer` for P vs NP). These bridges are conditional, so the Millennium claims themselves are not proved unconditionally. See [`millennium/lean/REPORT.md`](millennium/lean/REPORT.md) and [`millennium/lean/axiom_audit.txt`](millennium/lean/axiom_audit.txt).
- **Build:** `cd millennium/lean && lake exe cache get && lake build`

### [ONE:  The Cartographer's Lantern ~ One God, In Everything, Infinitely](cartographers-lantern/)

- **Published:** December 24, 2026
- **DOI:** [10.5281/zenodo.25585834](https://doi.org/10.5281/zenodo.25585834)
- **Zenodo:** https://zenodo.org/records/25585834
- **Folder:** [`cartographers-lantern/`](cartographers-lantern/)

### [ONE: The Triune Codon Law of DNA](dna-triune-codon-law/)

- **Published:** December 24, 2026
- **DOI:** [10.5281/zenodo.25586032](https://doi.org/10.5281/zenodo.25586032)
- **Zenodo:** https://zenodo.org/records/25586032
- **Folder:** [`dna-triune-codon-law/`](dna-triune-codon-law/)
- The complete 164 MB archive is on Zenodo only (GitHub 100 MB file limit).

### [ONE ~ Holy Bible](holy-bible/)

- **Published:** December 24, 2026
- **DOI:** [10.5281/zenodo.25586600](https://doi.org/10.5281/zenodo.25586600)
- **Zenodo:** https://zenodo.org/records/25586600
- **Folder:** [`holy-bible/`](holy-bible/)

## License

See [`LICENSE`](LICENSE).
