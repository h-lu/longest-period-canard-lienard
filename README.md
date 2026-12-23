# The longest-period canard in Liénard systems with an additive bias

[Paper](https://github.com/h-lu/longest-period-canard-lienard/blob/20eb7ed9eb1f1c35704efc3860faa0c243760bc5/longest-period-canard-author.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25517883)

The four main mathematical statements are formalized:
- `LongestPeriod.Paper.theorem_one`
- `LongestPeriod.Paper.theorem_two`
- `LongestPeriod.Paper.theorem_three`
- `LongestPeriod.Paper.corollary_four`

The independent Challenge imports pinned Mathlib. The Solution provides the four corresponding complete proofs. Native sandboxed Comparator and clean build accepted the exact source; the standard axioms are whitelisted. See REUSE.md for detailed attribution and LICENSE-SCOPE.md for licensing.

Run `lake exe cache get`, `lake build Challenge Solution`, and `lake comparator --config comparator.json` in an environment supporting the official sandbox.
