module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Folkman's Counterexample and Disproof of the $m^{3/4}$ Variant (Erdős Problem 1008)

Proves `Erdos1008.erdos_1008.variants.folkman` and `Erdos1008.erdos_1008.variants.three_quarters`.
-/

@[expose] public section

open SimpleGraph Finset

namespace Erdos1008

private lemma card_edgeSet_completeBipartite (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3 := by
  classical
  let G := completeBipartiteGraph (Fin n) (Fin (n ^ 2))
  rw [Set.ncard_eq_toFinset_card']
  have hto : G.edgeSet.toFinset = G.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [hto]
  let f : Fin n × Fin (n ^ 2) → Sym2 (Fin n ⊕ Fin (n ^ 2)) :=
    fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [f, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
    exact Prod.ext h.1 h.2
  have hf_img : (Finset.univ : Finset (Fin n × Fin (n ^ 2))).image f = G.edgeFinset := by
    ext e
    refine Sym2.ind (fun u v => ?_) e
    cases u <;> cases v <;> simp [f, G, completeBipartiteGraph_adj]
  rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  ring

private lemma cycleGraph_four_copy {n : ℕ} {H : SimpleGraph (Fin n ⊕ Fin (n ^ 2))}
    {a₁ a₂ : Fin n} {b₁ b₂ : Fin (n ^ 2)} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h11 : H.Adj (Sum.inl a₁) (Sum.inr b₁))
    (h12 : H.Adj (Sum.inl a₁) (Sum.inr b₂))
    (h21 : H.Adj (Sum.inl a₂) (Sum.inr b₁))
    (h22 : H.Adj (Sum.inl a₂) (Sum.inr b₂)) :
    cycleGraph 4 ⊑ H := by
  let f : Fin 4 → Fin n ⊕ Fin (n ^ 2)
    | 0 => Sum.inl a₁
    | 1 => Sum.inr b₁
    | 2 => Sum.inl a₂
    | 3 => Sum.inr b₂
  have hf_inj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢
    · exact absurd h ha
    · exact absurd h hb
    · exact absurd h.symm ha
    · exact absurd h.symm hb
  refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact h11
    | exact h12
    | exact h21
    | exact h22
    | exact h11.symm
    | exact h12.symm
    | exact h21.symm
    | exact h22.symm

private lemma nat_le_one_add_choose_two (k : ℕ) : k ≤ 1 + k.choose 2 := by
  match k with
  | 0 => omega
  | 1 => simp
  | k + 2 =>
    rw [Nat.choose_two_right]
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    have h : 2 * (k + 2) ≤ 2 + (k + 2) * (k + 1) := by nlinarith
    omega

/--
Folkman's counterexample $K_{n,n^2}$, which has $n^3$ edges, and yet every subgraph with
$>n^2+\binom{n}{2}$ edges contains a $C_4$.
-/
theorem erdos_1008.variants.folkman (n : ℕ) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) ∧
      ∀ H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard → cycleGraph 4 ⊑ H := by
  refine ⟨card_edgeSet_completeBipartite n, ?_⟩
  intro H hH hcard
  by_contra hfree
  classical
  have hncard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']
    have hto : H.edgeSet.toFinset = H.edgeFinset := by
      ext e
      simp [SimpleGraph.mem_edgeFinset]
    rw [hto]
  rw [hncard] at hcard
  let L : Fin (n ^ 2) → Finset (Fin n) :=
    fun b => Finset.univ.filter (fun a => H.Adj (Sum.inl a) (Sum.inr b))
  have hedges : H.edgeFinset =
      (Finset.univ : Finset (Fin (n ^ 2))).biUnion
        (fun b => (L b).image (fun a => s(Sum.inl a, Sum.inr b))) := by
    ext e
    refine Sym2.ind (fun u v => ?_) e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_image, L, Finset.mem_filter]
    constructor
    · intro huv
      have hbip := hH huv
      cases u <;> cases v <;> simp [completeBipartiteGraph_adj] at hbip
      · exact ⟨_, _, huv, rfl⟩
      · exact ⟨_, _, huv.symm, Sym2.eq_swap⟩
    · rintro ⟨b, a, hab, h⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
  have hdisj_edges :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n ^ 2))))
        (fun b => (L b).image (fun a => s(Sum.inl a, Sum.inr b))) := by
    intro b₁ _ b₂ _ hb
    simp only [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨a₂, _, h⟩
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hb (Sum.inr.inj h).symm
    · exact absurd h (by simp)
  have hcard_eq : H.edgeFinset.card = ∑ b : Fin (n ^ 2), (L b).card := by
    rw [hedges, Finset.card_biUnion hdisj_edges]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.card_image_of_injective _ ?_
    intro a₁ a₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact Sum.inl.inj h
    · exact absurd h (by simp)
  have hdisj_pairs :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (n ^ 2))))
        (fun b => (L b).powersetCard 2) := by
    intro b₁ _ b₂ _ hb
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_powersetCard] at hp₁ hp₂
    rcases Finset.card_eq_two.mp hp₁.2 with ⟨a₁, a₂, ha, rfl⟩
    have ha₁₁ : H.Adj (Sum.inl a₁) (Sum.inr b₁) :=
      (Finset.mem_filter.mp (hp₁.1 (by simp))).2
    have ha₂₁ : H.Adj (Sum.inl a₂) (Sum.inr b₁) :=
      (Finset.mem_filter.mp (hp₁.1 (by simp))).2
    have ha₁₂ : H.Adj (Sum.inl a₁) (Sum.inr b₂) :=
      (Finset.mem_filter.mp (hp₂.1 (by simp))).2
    have ha₂₂ : H.Adj (Sum.inl a₂) (Sum.inr b₂) :=
      (Finset.mem_filter.mp (hp₂.1 (by simp))).2
    exact hfree (cycleGraph_four_copy ha hb ha₁₁ ha₁₂ ha₂₁ ha₂₂)
  have hsum_choose : ∑ b : Fin (n ^ 2), (L b).card.choose 2 ≤ n.choose 2 := by
    have h1 : ∑ b : Fin (n ^ 2), (L b).card.choose 2 =
        ((Finset.univ : Finset (Fin (n ^ 2))).biUnion (fun b => (L b).powersetCard 2)).card := by
      rw [Finset.card_biUnion hdisj_pairs]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_powersetCard]
    rw [h1]
    have hsub :
        (Finset.univ : Finset (Fin (n ^ 2))).biUnion (fun b => (L b).powersetCard 2) ⊆
          (Finset.univ : Finset (Fin n)).powersetCard 2 := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨b, _, hpb⟩
      rw [Finset.mem_powersetCard] at hpb ⊢
      exact ⟨Finset.subset_univ _, hpb.2⟩
    calc
      ((Finset.univ : Finset (Fin (n ^ 2))).biUnion (fun b => (L b).powersetCard 2)).card
          ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card := Finset.card_le_card hsub
      _ = n.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hbound : H.edgeFinset.card ≤ n ^ 2 + n.choose 2 := by
    rw [hcard_eq]
    calc
      ∑ b : Fin (n ^ 2), (L b).card
          ≤ ∑ b : Fin (n ^ 2), (1 + (L b).card.choose 2) :=
            Finset.sum_le_sum fun b _ => nat_le_one_add_choose_two _
      _ = (∑ _b : Fin (n ^ 2), 1) + ∑ b : Fin (n ^ 2), (L b).card.choose 2 :=
            Finset.sum_add_distrib
      _ = n ^ 2 + ∑ b : Fin (n ^ 2), (L b).card.choose 2 := by simp
      _ ≤ n ^ 2 + n.choose 2 := Nat.add_le_add_left hsum_choose _
  omega

/--
Originally asked by Bollobás and Erdős in 'a colloquium on graph theory at Tihany' with $m^{2/3}$
replaced by $m^{3/4}$. Folkman showed this is false with the counterexample $K_{n,n^2}$, which has
$n^3$ edges, and yet every subgraph with $>n^2+\binom{n}{2}$ edges contains a $C_4$.
-/
theorem erdos_1008.variants.three_quarters :
    ¬ ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / c)
  have hm_pos : (0 : ℝ) < m := lt_trans (div_pos (by norm_num) hc) hm
  let n : ℕ := m ^ 4
  let G := completeBipartiteGraph (Fin n) (Fin (n ^ 2))
  obtain ⟨H, hHG, hHfree, hHcard⟩ := h (Fin n ⊕ Fin (n ^ 2)) G
  obtain ⟨hGedges, hfolk⟩ := erdos_1008.variants.folkman n
  have hHle : H.edgeSet.ncard ≤ n ^ 2 + n.choose 2 := by
    by_contra hgt
    push Not at hgt
    exact hHfree (hfolk H hHG hgt)
  have hchoose : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h2 : n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
    nlinarith
  have hHle2 : (H.edgeSet.ncard : ℝ) ≤ 2 * (m : ℝ) ^ 8 := by
    have hnat : H.edgeSet.ncard ≤ 2 * m ^ 8 := by
      have : n ^ 2 = m ^ 8 := by dsimp [n]; ring
      omega
    exact_mod_cast hnat
  have hGrpow : ((G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ)) = (m : ℝ) ^ 9 := by
    rw [hGedges]
    have hpow : (n ^ 3 : ℕ) = m ^ 12 := by dsimp [n]; ring
    rw [hpow, Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 12, ← Real.rpow_mul hm_pos.le]
    norm_num
  rw [hGrpow] at hHcard
  have hcm : 2 < c * (m : ℝ) := (div_lt_iff₀' hc).mp hm
  have hm8_pos : (0 : ℝ) < (m : ℝ) ^ 8 := pow_pos hm_pos 8
  have hlt : 2 * (m : ℝ) ^ 8 < c * (m : ℝ) ^ 9 := by
    calc
      2 * (m : ℝ) ^ 8 < (c * (m : ℝ)) * (m : ℝ) ^ 8 := mul_lt_mul_of_pos_right hcm hm8_pos
      _ = c * (m : ℝ) ^ 9 := by ring
  linarith

end Erdos1008
