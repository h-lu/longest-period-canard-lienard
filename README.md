# The longest-period canard in Liénard systems with an additive bias

[![Lean formal verification](https://github.com/h-lu/longest-period-canard-lienard/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/longest-period-canard-lienard/actions/runs/51571009843)

**Formalization scope:** Theorems 1–3 and Corollary 4, including general maximum classification, the degree-13 example, lifted Airy passage and van der Pol result; main CI passed. [verification run](https://github.com/h-lu/longest-period-canard-lienard/actions/runs/51571009843).

**Haibo Lu · Shanghai Institute of Technology · December 22, 2026**

[Read the paper (PDF)](longest-period-canard-author.pdf) · [Download the complete source and reproducibility package](longest-period-canard-author-source.zip) · [Zenodo DOI: 10.5281/zenodo.25517883](https://doi.org/10.5281/zenodo.25517883)

## The problem

Consider the classical van der Pol oscillator with a small time-scale ratio ε and a varying bias a. During the canard explosion, a tiny change in a can transform a headless periodic orbit into an orbit with a head. Which periodic orbit takes the longest to complete one circuit, and is it unique?

De Maesschalck and Desroches posed this question in 2013 in *Numerical continuation techniques for planar slow-fast systems*, SIAM Journal on Applied Dynamical Systems ([DOI](https://doi.org/10.1137/120877386)). They conjectured uniqueness and predicted the shape of the longest-period cycle both in the plane and after magnifying the upper fold.

![Headless, transitional and headed canard cycles](figures/canard-transition.png)

*Figure 1 (schematic, from the paper).* The longest-period cycle approaches the transition Γ between headless and headed canards. A geometrically longer path need not take longer: in van der Pol, replacing the slow repelling ascent with a faster attracting ascent reduces the period.

## Main results

- **Classical van der Pol (Corollary 4).** For every sufficiently small positive ε, a unique pair of bias a ≥ −1/2 and periodic orbit attains the maximum period. The planar limit agrees with the conjecture.
- **Magnified fold (Theorem 3).** The actual limiting passage has two parts: an equatorial arc joining the repelling to the attracting direction, then the attracting Airy solution. This replaces the conjectured direct interior passage. The longest-period orbit's left excursion satisfies (ℓ − min x)³ ∼ ε log(1/ε).
- **General smooth Liénard systems (Theorem 1).** Under the paper's finite-order and geometric hypotheses, the transition has at most three critical periods counted with multiplicity, hence at most two local maxima. If two maxima occur, their heights differ. Additional integral gap conditions establish global uniqueness on the prescribed bias interval.
- **A polynomial example with two peaks (Theorem 2).** Keeping the same cubic fast equation but changing only the slow equation produces exactly two local period maxima. For each fixed b in [3,4], the shallow peak wins for b < 11/3; the deeper peak wins for b ≥ 11/3, including the leading-order tie.

![Two peaks and the change of the winning peak](figures/two-period-peaks.png)

*Figure 3 (from the paper).* Left: schematic period curve for b = 3. Right: the leading scaled peak-height difference S(b) changes sign at 11/3. At that value a positive logarithmic correction decides the ordering. The graph is the analytic coefficient, not a simulation of finite-ε trajectories.

## How the proof works

The usual singular cycle limit is shared by many cycles with exponentially close biases, so comparing limiting shapes alone does not identify the maximum. We instead parameterize closed orbits by their crossing depth d near the upper fold, using a matching construction at the lower fold. A weighted blow-up resolves the upper-fold passage and gives the natural rescaled variable w = 2√2 d^(3/2)/(3ε).

The main estimate separates the period derivative into two competing terms: a positive exit-height contribution, exponentially decreasing in w, and a finite-order slow-time contribution obtained from derivatives of the slow flow at the folds. Their balance determines the number and location of the critical periods. Uniform derivative estimates allow counting even near a double root. Integrating the derivative between two peaks yields their height difference; global period-gap estimates exclude competing cycles outside the transition.

Start with the illustrated Introduction, then Section 1 (the main theorems). The proofs and precise hypotheses are in the manuscript.

## Lean formalization

**Official Palomar registration:** [PALOMAR-2026-12-24-000168 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000168&version=1). The four complete declarations (Theorems 1–3 and Corollary 4) were accepted with the three standard axioms and independent kernels. The registered source is [the preserved revision](https://github.com/h-lu/longest-period-canard-lienard/tree/f96ee0899e55c0bebc25655df246d970d3985dd0).



The paper's Theorems 1–3 and Corollary 4 are formalized in Lean 4. The four independent statements in [Challenge.lean](formalization/Challenge.lean) cover the general critical-period and maximum classification, the degree-13 two-peak example, the lifted Airy passage, and the classical van der Pol result. [Solution.lean](formalization/Solution.lean) contains the corresponding verified proofs; the independent statements are matched by [comparator.json](formalization/comparator.json).

The local frozen version passed a clean build, replay of 463 modules, 2,288 target checks with con-ron, and six-kernel comparison of all four main statements. The development contains 464 Lean source files (92,672 lines). See the [formalization guide](formalization/README.md) for reproduction, [reuse and attribution](formalization/REUSE.md), and [code license scope](formalization/LICENSE-SCOPE.md).

## Files and reproduction

- `longest-period-canard-author.pdf`: final 34-page author manuscript.
- `paper/`: editable LaTeX, figures, symbolic checks and figure-generation scripts.
- `longest-period-canard-author-source.zip`: self-contained manuscript and source package.
- `figures/`: two figures extracted from the manuscript for this README.
- `SHA256SUMS`: checksums for the published PDF and source archive.

With TeX Live, latexmk and GNU Make, run `make check` for a clean PDF rebuild and byte comparison (same toolchain). The optional calculations are `make reproduce` (SymPy algebra and conventions; NumPy/SciPy Airy figure generation). The finite computer checks complement the analytic proofs, not replace them. See [paper/README.md](paper/README.md) for the exact environment and details.

Paper: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The accompanying source and scripts are provided for inspection and reproduction; third-party dependencies retain their respective licenses.
