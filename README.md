# Erdős Problem 1008: $C_4$-Free Subgraphs (Folkman Counterexample, $m^{3/4}$ Disproof, and $m^{1/2}$ Lower Bound)

Machine-checked Lean 4 / Mathlib formalization of all three variant theorems for [Erdős Problem 1008](https://www.erdosproblems.com/1008), structured for verification by the [Palomar Registry](https://palomar-registry.org).

## Theorems Formalized

All three statements match `FormalConjectures/ErdosProblems/1008.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/1008.lean) (pinned commit `d9f6ffa8`, blob `1b8291a9`) verbatim, depending exclusively on Mathlib:

1. **`Erdos1008.erdos_1008.variants.folkman`** (Folkman):
   For every $n \in \mathbb{N}$, the complete bipartite graph $K_{n,n^2}$ has $n^3$ edges, and every subgraph $H \le K_{n,n^2}$ with $|E(H)| > n^2 + \binom{n}{2}$ contains a copy of $C_4$.
   Proved in `Erdos1008/Folkman.lean` by double-counting 2-element subsets of left-neighborhoods of right-side vertices.

2. **`Erdos1008.erdos_1008.variants.three_quarters`** (Bollobás–Erdős / Folkman):
   $$\neg\,\exists c > 0,\ \forall G,\ \exists H \le G,\ C_4\text{-free}(H) \land c\,|E(G)|^{3/4} \le |E(H)|.$$
   Proved in `Erdos1008/Folkman.lean` as an immediate consequence of Folkman's counterexample evaluated at $n = k^4$ (with $k > 2/c$, giving $|E(G)| = n^3 = k^{12}$ so $|E(G)|^{3/4} = k^9$ while $|E(H)| \le n^2 + \binom{n}{2} \le 2k^8$).

3. **`Erdos1008.erdos_1008.variants.lower_bound`** (Erdős, 1971):
   $$\exists c > 0,\ \forall G,\ \exists H \le G,\ C_4\text{-free}(H) \land c\,|E(G)|^{1/2} \le |E(H)|.$$
   Proved in `Erdos1008/LowerBound.lean` with explicit constant $c = 1/2$: if some vertex has degree $\ge \sqrt{m}$, its star is $C_4$-free with $\ge \sqrt{m}$ edges; otherwise a maximal matching is $C_4$-free and covers all $m$ edges with $2|E(H)|$ vertices of degree $< \sqrt{m}$, giving $|E(H)| \ge \frac{1}{2}\sqrt{m}$.

## Repository Layout

- `Challenge.lean` — Minimal Mathlib-only statement surface (with `sorry` placeholders).
- `Solution.lean` — Thin re-export of the completed proofs from `Erdos1008`.
- `Erdos1008.lean` — Top-level aggregator module.
- `Erdos1008/Folkman.lean` — Proofs of `erdos_1008.variants.folkman` and `erdos_1008.variants.three_quarters`.
- `Erdos1008/LowerBound.lean` — Proof of `erdos_1008.variants.lower_bound`.
- `comparator.json` — Palomar Comparator configuration targeting all three theorems under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` — `formalization.yaml` v0.4 metadata.

## Building

```bash
lake exe cache get
lake --wfail build Solution
lake build Challenge
```

## License

MIT License (see [LICENSE](LICENSE)). The verbatim upstream theorem statements originate from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1008.lean`, commit `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`, Apache-2.0).
