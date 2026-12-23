# Mirimanoff: the two ballot correspondences and the geometry of Pascal's triangle

**Source version:** printed 1923 article, pp. 187–189. See [formalization.yaml](formalization.yaml).

## Source & Attribution

D. Mirimanoff, *A propos de l’interprétation géométrique du problème du scrutin*,
*L’Enseignement mathématique* 23 (1923), 187–189.
[Publisher's archival record (DOI)](https://doi.org/10.5169/seals-19739);
[original pages, ETH scan reproduced by Marc Renault](https://webspace.ship.edu/msrenault/ballotproblem/French%20Mirimanoff.pdf).
The 1923 work is public domain; the [University of Geneva](https://www.unige.ch/lejournal/index.php?cID=6640) records the author's dates as 1861–1945.
No scanned images, manuscript, or later translation are redistributed.
The Lean code is an independent formalization of the mathematical text under Apache 2.0.

## From the paper to Lean

| Printed passage | Construction and theorems |
| --- | --- |
| p. 187, unfavourable words beginning with A or B | `Reflection.lean`: `staysAhead_iff_nonempty_prefix` gives the strict reading of each nonempty prefix; `badBallotsEquiv` is the bijection on actual fixed-vote words. |
| pp. 187–188, André versus Aebly | `touches_iff_has_cut`, `cut_is_first`, `rotateAtTie_of_cut`, `reflect_of_cut`, and `reflect_involutive` express the first tie, André's rotation, Aebly’s transposition of the balanced prefix, and its inverse. `printed_first_tie` and `printed_comparison` check the paper's ten-vote example. |
| p. 188, paths to a square, Pascal recurrence, factorial expression | `Main.lean`: `Moves` records the original positions of the horizontal steps; `card_paths`, `pascal`, and `factorial_count` give their counts. Pascal’s recurrence is derived by cutting off the final step. |
| pp. 188–189, a specified antidiagonal and intermediate square | `mem_prefix` and `mem_suffix` identify the two segments as consecutive, order-preserving parts of the original positions. `unique_cut_box` gives the unique visit, `throughBoxEquiv` the actual path bijection and `card_through_box` the product for a specified box. |
| p. 189, summation and the sum of squares | `cut_convolution` follows by taking cardinalities of the preceding mutually disjoint fibers, and `sum_squared_row` is the square specialization. |

## Formalization Notes

An A vote is `true`. A tie means a nonempty prefix; a tie at the empty prefix is never used.
The ballot bijection includes the usual case in which A wins, as well as equal final totals: a B-first word must reach a tie before A can finish at or above B. The reflected word is transposed through and including its first tying vote, not past the tie. If no tie exists the implementation's fallback does not affect the bijection.

For the second half of the article, a path of `s+t` horizontal or vertical unit moves is recorded by its set of horizontal step positions. The split at time `s` yields both prefix and suffix, not just a numerical Vandermonde identity. Infeasible squares give empty fibers. Endpoint cuts and zeros are covered as well. Mirimanoff recalls André's correspondence to contrast the constructions; this package is not a second formalization of [André’s 1887 paper](https://github.com/google-deepmind/formal-papers-1800s/tree/main/1887/journals/andre-ballot).

## Verification

With the pinned dependencies, run `lake build` and the upstream period-package audits. The implementation adds no axioms or placeholders. Yuanhongde Wang used OpenAI GPT-6.2 Astra (Max) to produce and check this formalization; the original author did not review or endorse it.
