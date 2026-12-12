import GraphEvenClique
import Poisson.Odd

/-! Odd complete-graph constants from dummy-deleted perfect matchings. -/

open scoped BigOperators

namespace UnifiedPSD.GraphOddClique

open GraphPairCapacity GraphPoweredRetention GraphCliqueRetention GraphEmbeddingTransport
  PoissonGraphBridge PoissonRankTwo PoissonMatching PoissonRoute

noncomputable section

section Rank
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem matching_twice_card_le (S : MatchingState G) : 2 * S.val.card ≤ Fintype.card V := by
  have hd : (S.val : Set G.edgeSet).PairwiseDisjoint (fun e => e.val.toFinset) := S.property
  have hcard : (S.val.biUnion (fun e => e.val.toFinset)).card = S.val.card * 2 := by
    rw [Finset.card_biUnion hd]
    calc
      _ = ∑ _e ∈ S.val, 2 := Finset.sum_congr rfl (fun e _ =>
        Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property))
      _ = _ := by simp
  have hu := Finset.card_le_card (Finset.subset_univ (S.val.biUnion (fun e => e.val.toFinset)))
  rw [hcard, Finset.card_univ] at hu
  omega

end Rank

variable (s : ℕ)

abbrev Ambient (s : ℕ) := Fin s × Fin 2

def observedEdges (dummy : Ambient s) : Finset (Block s 2) :=
  Finset.univ.filter (fun e => dummy ∉ e.val)


theorem pair_profile_zero_exact (hs : 2 ≤ s) : blockProfile 2 s 0 = 2 * (s : ℝ) - 1 := by
  have hp : 1 ≤ 2 * s := by omega
  unfold blockProfile
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.reduceSub, Nat.choose_one_right]
  rw [Nat.cast_sub hp]
  push_cast
  ring

theorem observed_transform_exact (H : Finset (Block s 2)) (a : Block s 2 → ℝ) :
    transform rowWeight rowSample H a =
      ∑ σ, rowWeight σ * ∏ e ∈ oddObserved H σ, (1 + a e) := by
  unfold transform
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  calc
    _ = ∏ e ∈ H, (if e ∈ rowSample σ then 1 + a e else 1) := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ rowSample σ <;> simp [he]
    _ = _ := by rw [← Finset.prod_filter, Finset.filter_mem_eq_inter]; rfl

theorem observed_law (hs : 2 ≤ s) (dummy : Ambient s) :
    Nonempty (FinitePoissonLaw (oddObserved (observedEdges s dummy))
      (fun e : Block s 2 => if dummy ∉ e.val then 1 / (2 * (s : ℝ) - 1) else 0)) := by
  let H := observedEdges s dummy
  let p : ℝ := 1 / (2 * (s : ℝ) - 1)
  have hH (e : Block s 2) : e ∈ H ↔ dummy ∉ e.val := by simp [H, observedEdges]
  have hw (σ : Equiv.Perm (Ambient s)) : 0 ≤ (rowWeight (q := 2) σ) := by
    unfold rowWeight
    positivity
  have hn : (∑ σ : Equiv.Perm (Ambient s), rowWeight (q := 2) σ) = 1 := by
    simp [rowWeight, Nat.card_eq_fintype_card, nsmul_eq_mul, Fintype.card_ne_zero]
  have hm (e : Block s 2) :
      inclusionMass rowWeight (oddObserved H) {e} = if dummy ∉ e.val then p else 0 := by
    by_cases he : dummy ∉ e.val
    · have hh := odd_gross_marginal H e ((hH e).mpr he)
      simpa [inclusionMass, he, p, pair_profile_zero_exact s hs, mul_ite] using hh
    · have hm : ∀ σ : Equiv.Perm (Ambient s), e ∉ oddObserved H σ := by
        intro σ hh
        exact he ((hH e).mp (Finset.mem_inter.mp hh).1)
      simp [inclusionMass, he, hm]
  refine ⟨finiteLawOfSource rowWeight (oddObserved H) _ hw hn hm ?_⟩
  intro a ha
  rw [transform_univ, ← observed_transform_exact]
  have hp := odd_observed_poisson hs dummy H (fun e he => (hH e).mp he) a ha
  convert hp using 1
  congr 1
  rw [pair_profile_zero_exact s hs]
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  rfl

abbrev Survivor (dummy : Ambient s) := {v : Ambient s // v ≠ dummy}

def survivorEmbedding (dummy : Ambient s) : Survivor s dummy ↪ Ambient s :=
  ⟨Subtype.val, Subtype.val_injective⟩

theorem survivor_edge_avoids (dummy : Ambient s)
    (e : (⊤ : SimpleGraph (Survivor s dummy)).edgeSet) :
    dummy ∉ (edgeBlockEquiv ((completeEmbedding (survivorEmbedding s dummy)).mapEdgeSet e)).val := by
  intro h
  change dummy ∈ (Sym2.map Subtype.val e.val).toFinset at h
  have hm := Sym2.mem_map.mp (Sym2.mem_toFinset.mp h)
  obtain ⟨v, _, hv⟩ := hm
  exact v.property hv

theorem survivor_uniform_admissible (hs : 2 ≤ s) (dummy : Ambient s) :
    PoissonAdmissible (⊤ : SimpleGraph (Survivor s dummy))
      (fun _ => 1 / (2 * (s : ℝ) - 1)) := by
  obtain ⟨law⟩ := observed_law s hs dummy
  have hmatch (σ : Equiv.Perm (Ambient s)) :
      pairCompatible (fun e f : Block s 2 => Disjoint e.val f.val)
        (oddObserved (observedEdges s dummy) σ) :=
    rowSample_compatible σ _ Finset.inter_subset_right
  obtain ⟨glaw⟩ := graphLaw_of_pairBlocks _ _ hmatch law
  have rl := restrictEmbeddingLaw (completeEmbedding (survivorEmbedding s dummy)) _ glaw
  simp only [survivor_edge_avoids] at rl
  exact ⟨rl⟩

theorem card_survivors (dummy : Ambient s) : Fintype.card (Survivor s dummy) = 2 * s - 1 := by
  change Fintype.card {v : Ambient s // ¬v = dummy} = _
  rw [Fintype.card_subtype_compl (fun v : Ambient s => v = dummy)]
  simp [Ambient, Nat.mul_comm]

theorem card_survivor_edges (dummy : Ambient s) :
    Fintype.card (⊤ : SimpleGraph (Survivor s dummy)).edgeSet = (2 * s - 1) * (s - 1) := by
  rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    card_survivors, Nat.choose_two_right]
  have hh : 2 * s - 1 - 1 = 2 * (s - 1) := by omega
  rw [hh]
  have he : (2 * s - 1) * (2 * (s - 1)) = ((2 * s - 1) * (s - 1)) * 2 := by ring
  rw [he, Nat.mul_div_cancel]
  omega

theorem survivor_uniform_bound (hs : 2 ≤ s) (dummy : Ambient s) (t : ℝ)
    (ht : PoissonAdmissible (⊤ : SimpleGraph (Survivor s dummy)) (fun _ => t)) :
    t ≤ 1 / (2 * (s : ℝ) - 1) := by
  obtain ⟨law⟩ := ht
  have hcap (S : MatchingState (⊤ : SimpleGraph (Survivor s dummy))) :
      (S.val.card : ℝ) ≤ (s : ℝ) - 1 := by
    have hh := matching_twice_card_le _ S
    rw [card_survivors] at hh
    have hc : S.val.card + 1 ≤ s := by omega
    have hcR : (S.val.card : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hc
    linarith
  have he : (∑ S, law.weight S * (S.val.card : ℝ)) ≤ (s : ℝ) - 1 := by
    calc
      _ ≤ ∑ S, law.weight S * ((s : ℝ) - 1) :=
        Finset.sum_le_sum (fun S _ => mul_le_mul_of_nonneg_left (hcap S) (law.nonneg S))
      _ = _ := by rw [← Finset.sum_mul, law.normalized, one_mul]
  rw [law_total_mass _ _ law] at he
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_survivor_edges] at he
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_sub (by omega : 1 ≤ s)] at he
  push_cast at he
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < 2 * (s : ℝ) - 1 := by linarith
  apply (le_div_iff₀ hb).mpr
  nlinarith

theorem kappa_odd_survivor (hs : 2 ≤ s) (dummy : Ambient s) (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Survivor s dummy)) r = 1 / (2 * (s : ℝ) - 1) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hb : 0 < 2 * (s : ℝ) - 1 := by linarith
  apply le_antisymm
  · exact survivor_uniform_bound s hs dummy _ (uniform_kappa_admissible r hr)
  · apply (le_kappa_iff_uniform r _ hr (div_nonneg zero_le_one hb.le)
      ((div_le_one hb).mpr (by linarith))).mpr
    exact survivor_uniform_admissible s hs dummy

/-- The odd-order formula in (5.7) on the standard complete graph. -/
theorem kappa_odd (hs : 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin (2 * s - 1))) r = 1 / (2 * (s : ℝ) - 1) := by
  let dummy : Ambient s := (⟨0, by omega⟩, 0)
  let e : Survivor s dummy ≃ Fin (2 * s - 1) := Fintype.equivOfCardEq (by
    rw [card_survivors, Fintype.card_fin])
  rw [← kappa_eq_of_equiv e r hr]
  exact kappa_odd_survivor s hs dummy r hr

end

end UnifiedPSD.GraphOddClique
