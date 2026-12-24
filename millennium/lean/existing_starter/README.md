# The Cartographer’s Lantern · Lean review candidate

**20 November 2026.** Three companion papers, their editable LaTeX, certificate inputs, replay programs, and a theorem-by-theorem handoff. The compilation of the Lean starters and the formalization of the main theorems are pending. Publication follows the author's review.

## Read in this order

1. **transfer/Summability_and_Prime_Pair_Rotation.pdf** develops the proposed connection with prime-pair rotation. Equation (3) identifies the exact mean-square estimate that would settle a native pair. Equation (7) isolates the central elliptic residue after removing all third and higher prime powers.
2. **rh/Lantern_RH_Proof_Through_39.pdf** gives the centered prime sum, its RH equivalence, and a bounded-height curvature and zero certificate. The additional direct replay from zero to height four is described in the Lean dependency sheet.
3. **applications/ONE_Three_Applications.pdf** gives the prime Gram bound, the finite physical ladder transfer, the elliptic multiplicity formulas and the native and classical Flint Hills statements.
4. **lean/DEPENDENCIES.md** records the analytic inputs, exact certificate sizes, remaining estimates, source declarations, and two Lean starter files.

## Reproduce the certificates

Run `python3 replay.py` from the extracted package with Node.js, Python 3 and SymPy installed. It compares reproduced outputs in a temporary directory and checks the two imported eight-plaquette endpoints. The expected pass transcript is in REPLAY_OUTPUT.txt. The scripts operate independently of an external RH proof. The root file ledger indexes the package. The ledgers in the companion directories document their earlier assemblies.

## Draft publication abstract

We study the centered smoothed von Mangoldt sum and the rotation associated with a pair of prime addresses in ONE. A multiplicative dilation has a Mellin multiplier whose values at the native frequencies give the phase observable exactly. The native inverse-square series equals one half of a limiting mean-square orbit energy. For the first prime pair we certify a finite continued-fraction prefix, and the uniform orbit estimate remains open. For elliptic curves the third and higher prime powers contribute a holomorphic term throughout Re(s)>5/6, giving a residue formula for analytic rank from the jointly continued prime and prime-square contributions. Companion certificates give the finite-height contribution of the zeta zeros through 39, a uniform lower bound for the prime Gram matrix, and an eight-plaquette SU(2) ladder estimate from archived spectral bounds.

**Keywords** · smoothed von Mangoldt sums · circle rotations · small divisors · elliptic L-functions · interval arithmetic · prime Gram matrices

## Provenance and scope

Alpöge's announcement specifies the prime weight on p. 3, item 5. The public Lean mirror includes a separate summability lemma for higher prime powers. Its top-level assertions concern the Riemann zeta function and Dirichlet L-functions. The present arguments use the displayed weight and give a short independent proof of the prime-power estimate. They require no verdict on the announced proof. [Announcement](https://alpo.ge/remark.pdf) · [Main declarations](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/main/src/Main.lean) · [Prime-power lemma](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/main/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SummableNonPrimeVonMangoldtDivRpow.lean)

The finite-height result belongs to an established range. Platt and Trudgian already proved centrality and simplicity to height 3 × 10¹². The ONE evidence supplies its particular curvature certificate and the associated finite smoothed prime-sum coefficient. All-height RH for the full prime sum, the general BSD rank comparison, the four-dimensional continuum Yang–Mills construction and gap, and summability at a particular native prime pair are outside the established conclusions of this package. [Platt and Trudgian, 2021](https://doi.org/10.1112/blms.12460)

The two companions retain their original project citations. The support folders contain the working evidence for the included checks. The analytic low-height moment seed and joint symmetry calculation use archived raw moment intervals. The original physical Schur and Rayleigh bounds and the external classical Flint Hills Lean proof are identified in the handoff as imported inputs.
