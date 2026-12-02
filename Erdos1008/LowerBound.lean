module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Erdős's $m^{1/2}$ Lower Bound for $C_4$-Free Subgraphs (Erdős Problem 1008)

Proves `Erdos1008.erdos_1008.variants.lower_bound`: every finite graph with $m$ edges contains
a $C_4$-free subgraph with at least $\frac{1}{2} m^{1/2}$ edges (via either a star of maximum
degree or a maximal matching).
-/

@[expose] public section

open SimpleGraph Finset

namespace Erdos1008

private lemma edgeSet_ncard_eq_edgeFinset_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card']
  have hto : G.edgeSet.toFinset = G.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [hto]

private lemma star_free_cycle4 {V : Type*} (G : SimpleGraph V) (v : V) :
    let H : SimpleGraph V :=
      { Adj := fun x y => G.Adj x y ∧ (x = v ∨ y = v)
        symm := ⟨fun _ _ ⟨h, hxy⟩ => ⟨h.symm, hxy.symm⟩⟩
        loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x h⟩ }
    (cycleGraph 4).Free H := by
  intro H ⟨f⟩
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  have hf01 : H.Adj (f 0) (f 1) := f.toHom.map_rel h01
  have hf23 : H.Adj (f 2) (f 3) := f.toHom.map_rel h23
  rcases hf01.2 with h0 | h1 <;> rcases hf23.2 with h2 | h3
  · exact absurd (f.injective (h0.trans h2.symm)) (by decide)
  · exact absurd (f.injective (h0.trans h3.symm)) (by decide)
  · exact absurd (f.injective (h1.trans h2.symm)) (by decide)
  · exact absurd (f.injective (h1.trans h3.symm)) (by decide)

private lemma matching_free_cycle4 {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hdeg : ∀ v, H.degree v ≤ 1) :
    (cycleGraph 4).Free H := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h03 : (cycleGraph 4).Adj 0 3 := by decide
  have hf01 : f 1 ∈ H.neighborFinset (f 0) :=
    (SimpleGraph.mem_neighborFinset H (f 0) (f 1)).mpr (f.toHom.map_rel h01)
  have hf03 : f 3 ∈ H.neighborFinset (f 0) :=
    (SimpleGraph.mem_neighborFinset H (f 0) (f 3)).mpr (f.toHom.map_rel h03)
  have hne : f 1 ≠ f 3 := fun h => absurd (f.injective h) (by decide)
  have hpair : ({f 1, f 3} : Finset V) ⊆ H.neighborFinset (f 0) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hf01
    · exact hf03
  have hcard : 2 ≤ H.degree (f 0) := by
    calc
      2 = ({f 1, f 3} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ (H.neighborFinset (f 0)).card := Finset.card_le_card hpair
      _ = H.degree (f 0) := rfl
  have := hdeg (f 0)
  omega

/--
In [Er71] Erdős revises the conjecture to $m^{2/3}$, and notes $\gg m^{1/2}$ is trivial.
-/
theorem erdos_1008.variants.lower_bound :
    ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (1 / 2 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro V _ G
  classical
  set m : ℕ := G.edgeSet.ncard with hm_def
  by_cases hm0 : m = 0
  · refine ⟨⊥, bot_le, ?_, ?_⟩
    · rintro ⟨f⟩
      have h01 : (cycleGraph 4).Adj 0 1 := by decide
      exact f.toHom.map_rel h01
    · rw [hm0]
      simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsqrt_eq : (m : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (m : ℝ) := (Real.sqrt_eq_rpow (m : ℝ)).symm
    by_cases hstar : ∃ v : V, Real.sqrt (m : ℝ) ≤ (G.degree v : ℝ)
    · rcases hstar with ⟨v, hv⟩
      let H : SimpleGraph V :=
        { Adj := fun x y => G.Adj x y ∧ (x = v ∨ y = v)
          symm := ⟨fun _ _ ⟨h, hxy⟩ => ⟨h.symm, hxy.symm⟩⟩
          loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x h⟩ }
      have hHG : H ≤ G := fun _ _ h => h.1
      have hHfree : (cycleGraph 4).Free H := star_free_cycle4 G v
      have hHcard : H.edgeFinset.card = G.degree v := by
        let g : V → Sym2 V := fun u => s(v, u)
        have hg_inj : Set.InjOn g ↑(G.neighborFinset v) := by
          intro u₁ _ u₂ _ h
          simp only [g, Sym2.eq_iff] at h
          rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        have hg_img : (G.neighborFinset v).image g = H.edgeFinset := by
          ext e
          refine Sym2.ind (fun x y => ?_) e
          simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet, g, H, Sym2.eq_iff]
          constructor
          · rintro ⟨u, hvu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨hvu, Or.inl rfl⟩
            · exact ⟨hvu.symm, Or.inr rfl⟩
          · rintro ⟨hxy, rfl | rfl⟩
            · exact ⟨y, hxy, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨x, hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [← hg_img, Finset.card_image_of_injOn hg_inj, SimpleGraph.card_neighborFinset_eq_degree]
      refine ⟨H, hHG, hHfree, ?_⟩
      rw [edgeSet_ncard_eq_edgeFinset_card, hHcard, hsqrt_eq]
      linarith
    · push Not at hstar
      let M : Finset (SimpleGraph V) :=
        Finset.univ.filter (fun H : SimpleGraph V => H ≤ G ∧ ∀ v, H.degree v ≤ 1)
      have hM_nonempty : M.Nonempty := by
        refine ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, ?_⟩⟩
        intro v
        simp
      obtain ⟨H, hHM, hHmax⟩ := Finset.exists_max_image M (fun H => H.edgeSet.ncard) hM_nonempty
      obtain ⟨hHG, hHdeg⟩ := (Finset.mem_filter.mp hHM).2
      have hHfree : (cycleGraph 4).Free H := matching_free_cycle4 H hHdeg
      let S : Finset V := Finset.univ.filter (fun v : V => H.degree v = 1)
      have hScard : S.card = 2 * H.edgeFinset.card := by
        have hhs := H.sum_degrees_eq_twice_card_edges
        have hsum : ∑ v : V, H.degree v = S.card := by
          calc
            ∑ v : V, H.degree v
                = ∑ v ∈ S, H.degree v + ∑ v ∈ Sᶜ, H.degree v :=
                  (Finset.sum_add_sum_compl S _).symm
            _ = ∑ _v ∈ S, 1 + ∑ _v ∈ Sᶜ, 0 := by
                  congr 1
                  · refine Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
                  · refine Finset.sum_congr rfl fun v hv => ?_
                    have hne : H.degree v ≠ 1 := by
                      intro h1
                      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
                    have hle := hHdeg v
                    omega
            _ = S.card := by simp
        omega
      have hcover : G.edgeFinset ⊆ S.biUnion (fun v => G.incidenceFinset v) := by
        intro e he
        refine Sym2.ind (fun u w => ?_) e he
        intro huw
        have hadj : G.Adj u w := by simpa [SimpleGraph.mem_edgeFinset] using huw
        have hne : u ≠ w := hadj.ne
        by_contra hnot
        have hu0 : H.degree u = 0 := by
          have hu1 : H.degree u ≠ 1 := by
            intro h1
            apply hnot
            refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, ?_⟩
            rw [SimpleGraph.mem_incidenceFinset]
            exact ⟨hadj, by simp⟩
          have := hHdeg u
          omega
        have hw0 : H.degree w = 0 := by
          have hw1 : H.degree w ≠ 1 := by
            intro h1
            apply hnot
            refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, ?_⟩
            rw [SimpleGraph.mem_incidenceFinset]
            exact ⟨hadj, by simp⟩
          have := hHdeg w
          omega
        have hnu : ∀ x, ¬ H.Adj u x := fun x hux => by
          have hmem : x ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u x).mpr hux
          have hpos : 0 < H.degree u := Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        have hnw : ∀ x, ¬ H.Adj w x := fun x hwx => by
          have hmem : x ∈ H.neighborFinset w := (SimpleGraph.mem_neighborFinset H w x).mpr hwx
          have hpos : 0 < H.degree w := Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
        have hH'G : H' ≤ G := by
          refine sup_le hHG ?_
          intro x y hxy
          rw [SimpleGraph.fromEdgeSet_adj] at hxy
          rcases hxy with ⟨hmem, _⟩
          simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj
          · exact hadj.symm
        have hH'deg : ∀ v, H'.degree v ≤ 1 := by
          intro v
          by_cases hvu : v = u
          · subst hvu
            have hnb : H'.neighborFinset v ⊆ {w} := by
              intro x hx
              rw [SimpleGraph.mem_neighborFinset] at hx
              rcases hx with h1 | ⟨h2, _⟩
              · exact absurd h1 (hnu x)
              · simp only [Sym2.toRel_prop, Set.mem_singleton_iff, Sym2.eq_iff] at h2
                rcases h2 with ⟨_, rfl⟩ | ⟨hvw, _⟩
                · exact Finset.mem_singleton_self _
                · exact absurd hvw hne
            calc
              H'.degree v = (H'.neighborFinset v).card := rfl
              _ ≤ ({w} : Finset V).card := Finset.card_le_card hnb
              _ = 1 := Finset.card_singleton w
          · by_cases hvw : v = w
            · subst hvw
              have hnb : H'.neighborFinset v ⊆ {u} := by
                intro x hx
                rw [SimpleGraph.mem_neighborFinset] at hx
                rcases hx with h1 | ⟨h2, _⟩
                · exact absurd h1 (hnw x)
                · simp only [Sym2.toRel_prop, Set.mem_singleton_iff, Sym2.eq_iff] at h2
                  rcases h2 with ⟨hvu', _⟩ | ⟨_, rfl⟩
                  · exact absurd hvu'.symm hne
                  · exact Finset.mem_singleton_self _
              calc
                H'.degree v = (H'.neighborFinset v).card := rfl
                _ ≤ ({u} : Finset V).card := Finset.card_le_card hnb
                _ = 1 := Finset.card_singleton u
            · have hnb : H'.neighborFinset v = H.neighborFinset v := by
                ext x
                simp only [SimpleGraph.mem_neighborFinset, H', SimpleGraph.sup_adj,
                  SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
                constructor
                · rintro (h | ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩)
                  · exact h
                  · exact absurd rfl hvu
                  · exact absurd rfl hvw
                · exact Or.inl
              change (H'.neighborFinset v).card ≤ 1
              rw [hnb]
              exact hHdeg v
        have hH'M : H' ∈ M := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'G, ?_⟩
          intro v
          convert hH'deg v
        have hsub : H.edgeSet ⊂ H'.edgeSet := by
          rw [Set.ssubset_iff_of_subset (SimpleGraph.edgeSet_mono le_sup_left)]
          refine ⟨s(u, w), ?_, ?_⟩
          · simp [SimpleGraph.mem_edgeSet, hne]
          · simp [SimpleGraph.mem_edgeSet, hnu w]
        have hlt : H.edgeSet.ncard < H'.edgeSet.ncard :=
          Set.ncard_lt_ncard hsub (Set.toFinite _)
        have hle := hHmax H' hH'M
        omega
      have hm_le : (m : ℝ) ≤ (S.card : ℝ) * Real.sqrt (m : ℝ) := by
        have hm_nat : m ≤ ∑ v ∈ S, G.degree v := by
          rw [hm_def, edgeSet_ncard_eq_edgeFinset_card]
          calc
            G.edgeFinset.card ≤ (S.biUnion (fun v => G.incidenceFinset v)).card :=
              Finset.card_le_card hcover
            _ ≤ ∑ v ∈ S, (G.incidenceFinset v).card := Finset.card_biUnion_le
            _ = ∑ v ∈ S, G.degree v := by
              refine Finset.sum_congr rfl fun v _ => G.card_incidenceFinset_eq_degree v
        have hm_real : (m : ℝ) ≤ ∑ v ∈ S, (G.degree v : ℝ) := by exact_mod_cast hm_nat
        calc
          (m : ℝ) ≤ ∑ v ∈ S, (G.degree v : ℝ) := hm_real
          _ ≤ ∑ _v ∈ S, Real.sqrt (m : ℝ) := Finset.sum_le_sum fun v _ => (hstar v).le
          _ = (S.card : ℝ) * Real.sqrt (m : ℝ) := by simp
      refine ⟨H, hHG, hHfree, ?_⟩
      rw [edgeSet_ncard_eq_edgeFinset_card, hsqrt_eq]
      have hScast : (S.card : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by exact_mod_cast hScard
      rw [hScast] at hm_le
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt hm_pos.le
      nlinarith

end Erdos1008
