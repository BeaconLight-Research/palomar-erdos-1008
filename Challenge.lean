/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Drew Garman / BeaconLight Research.

The theorem statements `Erdos1008.erdos_1008.variants.three_quarters`,
`Erdos1008.erdos_1008.variants.folkman`, and `Erdos1008.erdos_1008.variants.lower_bound`
are reproduced from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1008.lean`, commit `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`,
Apache-2.0). All other material in this repository is licensed under the MIT License; see LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

/-!
# Erdős Problem 1008 — $C_4$-Free Subgraphs (Folkman Counterexample, $m^{3/4}$ Disproof, and $m^{1/2}$ Lower Bound)

This challenge module states the exact variants
`Erdos1008.erdos_1008.variants.three_quarters`,
`Erdos1008.erdos_1008.variants.folkman`, and
`Erdos1008.erdos_1008.variants.lower_bound`
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1008.lean`,
commit `d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`),
depending exclusively on Mathlib for self-contained Palomar auditing.

*References:*
- P. Erdős, *Some unsolved problems in graph theory and combinatorial analysis*,
  Combinatorial Mathematics and its Applications (Proc. Conf., Oxford, 1969) (1971), 97–109.
- Erdős Problems, Problem 1008, https://www.erdosproblems.com/1008.
-/

@[expose] public section

open SimpleGraph

namespace Erdos1008

/--
Originally asked by Bollobás and Erdős in 'a colloquium on graph theory at Tihany' with $m^{2/3}$
replaced by $m^{3/4}$. Folkman showed this is false with the counterexample $K_{n,n^2}$, which has
$n^3$ edges, and yet every subgraph with $>n^2+\binom{n}{2}$ edges contains a $C_4$.
-/
theorem erdos_1008.variants.three_quarters :
    ¬ ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  sorry

/--
Folkman's counterexample $K_{n,n^2}$, which has $n^3$ edges, and yet every subgraph with
$>n^2+\binom{n}{2}$ edges contains a $C_4$.
-/
theorem erdos_1008.variants.folkman (n : ℕ) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) ∧
      ∀ H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard → cycleGraph 4 ⊑ H := by
  sorry

/--
In [Er71] Erdős revises the conjecture to $m^{2/3}$, and notes $\gg m^{1/2}$ is trivial.
-/
theorem erdos_1008.variants.lower_bound :
    ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  sorry

end Erdos1008
