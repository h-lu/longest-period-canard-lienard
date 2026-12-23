# The longest-period canard in Liénard systems with an additive bias

[Paper](https://github.com/h-lu/longest-period-canard-lienard/blob/20eb7ed9eb1f1c35704efc3860faa0c243760bc5/longest-period-canard-author.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25517883)

The four main mathematical statements are formalized:
- `LongestPeriod.Paper.theorem_one`
- `LongestPeriod.Paper.theorem_two`
- `LongestPeriod.Paper.theorem_three`
- `LongestPeriod.Paper.corollary_four`

The independent Challenge imports pinned Mathlib. The Solution provides the four corresponding complete proofs. Native sandboxed Comparator and clean build accepted the exact source; the standard axioms are whitelisted. See REUSE.md for detailed attribution and LICENSE-SCOPE.md for licensing.

Run `lake exe cache get`, `lake build Challenge Solution`, and `lake comparator --config comparator.json` in an environment supporting the official sandbox.

## Mathematical content of the four compared declarations

The general results use the smooth fast and slow functions in `LocalData`: the fast function has the two prescribed folds and the stated behavior at infinity, the slow function has a unique regular equilibrium for each bias in the fixed interval, and the fold is normalized by minus the second derivative of the fast function and minus the slow function both equaling one. The divided slow-time density difference has finite order with a strictly positive leading coefficient. All asymptotic statements are for sufficiently small positive epsilon.

* **Theorem 1.** Near the limiting canard pair, cycles lie on one smooth family of pairs. The period has at most three critical points counted with multiplicity and either one or two nondegenerate maxima; the winning period is unique. For order zero there is a unique critical pair, and the leftward displacement has the stated logarithmic scaling. The stronger global maximum over the fixed bias interval requires both gap inequalities: the slow-time loss from each lower level to the fold height is positive, and the relaxation period at the lower bias endpoint is smaller than the limiting canard slow time. Without those gaps the global claim is not made.
* **Theorem 2.** As in the existential statement of Theorem 2 on pages 7–8 of the paper, there exists a family of degree-13 restoring polynomials indexed by b in [3,4] for the van der Pol cubic. For each fixed b the hypotheses and both gap inequalities hold on a suitable fixed bias interval. The two local period maxima and intervening cycles are repelling with regular bias coordinate. Their crossing depths have the logarithmic and square-root scales respectively. The shallow peak is the unique global winner for b < 11/3, the deep peak for b >= 11/3. The compared Lean declaration is existential over the polynomial family; it does not identify that family with a particular coefficient formula. This matches the quantifier in the paper's theorem, not a separate claim about every degree-13 polynomial.
* **Theorem 3.** Under the same local hypotheses, all nearby critical pairs converge uniformly to the limiting canard pair as epsilon tends to zero. After the weighted blow-up at the jump they share the same Hausdorff limit, and their periods obey a common bounded-error asymptotic model.
* **Corollary 4.** For the classical van der Pol restoring function, on the bias half-line a >= -1/2, the small-positive-epsilon global longest-period cycle is unique, hyperbolic attracting and a nondegenerate local maximum in the bias. It has the stated displacement, lifted limit, and bias and period asymptotics.

The mathematical statements, definitions, and proofs in Challenge and Solution are unchanged.
