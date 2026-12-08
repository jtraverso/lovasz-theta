module

public import ThetaSDP.TwoHubExact

/-! Chordal completion through sparse PSD elimination. The graph
hypothesis is the finite induced-subgraph simplicial-vertex property,
equivalent to a perfect elimination order. -/

@[expose] public section
noncomputable section
open Matrix Finset Set
open scoped BigOperators MatrixOrder

namespace ThetaSDP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A PSD pivot is a rank-one Gram projection; the residual is PSD. -/
theorem psd_pivot_residual (S : Matrix V V ℝ) (hp : S.PosSemidef)
    (v : V) (ha : 0<S v v) :
    (S-(S v v)⁻¹ • Matrix.vecMulVec (fun i => S i v) (fun i => S i v)).PosSemidef := by
  classical
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  have he (i j : V) : S i j=∑ k,M k i*M k j := by
    rw [hM]
    simp [Matrix.mul_apply]
  let a := S v v
  let N : Matrix V V ℝ := fun k i => M k i-(S i v/a)*M k v
  have hN : (Nᴴ*N).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self N
  have heq : Nᴴ*N=S-a⁻¹ • Matrix.vecMulVec (fun i => S i v) (fun i => S i v) := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,
      N,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec,Matrix.of_apply]
    have hterm (k : V) :
        (M k i-S i v/a*M k v)*(M k j-S j v/a*M k v) =
        M k i*M k j-(S j v/a)*(M k i*M k v)-
        (S i v/a)*(M k j*M k v)+(S i v/a*(S j v/a))*(M k v*M k v) := by ring
    simp_rw [hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← he]
    change S i j-S j v/a*S i v-S i v/a*S j v+
      (S i v/a*(S j v/a))*S v v=S i j-a⁻¹*(S i v*S j v)
    have ha' : a ≠ 0 := ne_of_gt ha
    change S i j-S j v/a*S i v-S i v/a*S j v+
      (S i v/a*(S j v/a))*a=S i j-a⁻¹*(S i v*S j v)
    field_simp
    <;> ring
  rw [heq] at hN
  exact hN

/-- The clique test applies to any vector whose nonzero support is a clique. -/
theorem clique_vector_pairing_nonneg (G : SimpleGraph V)
    (T : Matrix V V ℝ)
    (hcl : ∀ C : Finset V, (∀ i∈C,∀ j∈C,i≠j → G.Adj i j) →
      (T.submatrix (fun i : C => i.val) (fun i : C => i.val)).PosSemidef)
    (z : V → ℝ)
    (hz : ∀ i j, z i≠0 → z j≠0 → i≠j → G.Adj i j) :
    0≤pairing T (Matrix.vecMulVec z z) := by
  classical
  let C := Finset.univ.filter fun i => z i≠0
  have hc : ∀ i∈C,∀ j∈C,i≠j → G.Adj i j := by
    intro i hi j hj hne
    exact hz i j (by simpa [C] using hi) (by simpa [C] using hj) hne
  have hp := hcl C hc
  let z' : C → ℝ := fun i => z i.val
  have h := hp.dotProduct_mulVec_nonneg z'
  rw [star_trivial,← pairing_vecMulVec] at h
  have he : pairing T (Matrix.vecMulVec z z) =
      pairing (T.submatrix (fun i : C => i.val) (fun i : C => i.val))
        (Matrix.vecMulVec z' z') := by
    unfold pairing
    simp only [Matrix.vecMulVec,Matrix.of_apply,Matrix.submatrix_apply,z']
    rw [Finset.sum_subtype (s:=C) (p:=fun i => i∈C) (by simp)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : z i=0
    · simp [C,hi]
    · simp only [C,Finset.mem_filter,Finset.mem_univ,true_and,hi,ne_eq,not_false_eq_true,if_true]
      rw [Finset.sum_subtype (s:=C) (p:=fun j => j∈C) (by simp),Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : z j=0 <;> simp [C,hj]
  -- Restrict sums using the zero entries of z.
  exact he.symm ▸ h

/-- A perfect-elimination hypothesis stated on active finite sets. -/
def HasSimplicialElimination (G : SimpleGraph V) : Prop :=
  ∀ U : Finset V, U.Nonempty →
    ∃ v∈U,∀ i∈U,∀ j∈U,G.Adj v i → G.Adj v j → i≠j → G.Adj i j

/-- For a sparse PSD test on a graph with simplicial elimination,
nonnegative clique tests imply nonnegative full pairing. -/
theorem sparse_psd_pairing_of_cliques (G : SimpleGraph V)
    (hG : HasSimplicialElimination G)
    (T : Matrix V V ℝ)
    (hcl : ∀ C : Finset V, (∀ i∈C,∀ j∈C,i≠j → G.Adj i j) →
      (T.submatrix (fun i : C => i.val) (fun i : C => i.val)).PosSemidef)
    (U : Finset V) (S : Matrix V V ℝ) (hp : S.PosSemidef)
    (hs : ∀ i j,i≠j → ¬G.Adj i j → S i j=0)
    (hu : ∀ i j,i∉U ∨ j∉U → S i j=0) :
    0≤pairing S T := by
  classical
  induction U using Finset.strongInductionOn generalizing S with
  | _ U ih =>
    by_cases hem : U.Nonempty
    · obtain ⟨v,hv,hclv⟩ := hG U hem
      have hsub : U.erase v ⊂ U := Finset.erase_ssubset hv
      have ha : 0≤S v v := hp.diag_nonneg
      have hsym (i j : V) : S i j=S j i := by simpa using hp.isHermitian.apply j i
      by_cases hzero : S v v=0
      · have hrow (i : V) : S i v=0 := by
          have h := psd_entry_sq_le_diag_product hp i v
          rw [hzero,mul_zero] at h
          nlinarith
        apply ih (U.erase v) hsub S hp hs
        intro i j hij
        rcases hij with hi|hj
        · by_cases hiv : i=v
          · rw [hiv,hsym]
            exact hrow j
          · exact hu i j (Or.inl (fun h => hi (Finset.mem_erase.mpr ⟨hiv,h⟩)))
        · by_cases hjv : j=v
          · simpa [hjv] using hrow i
          · exact hu i j (Or.inr (fun h => hj (Finset.mem_erase.mpr ⟨hjv,h⟩)))
      · let a := S v v
        let z : V → ℝ := fun i => S i v
        let R : Matrix V V ℝ := a⁻¹ • Matrix.vecMulVec z z
        let Q := S-R
        have hap : 0<a := lt_of_le_of_ne ha (Ne.symm hzero)
        have hQ : Q.PosSemidef := psd_pivot_residual S hp v hap
        have hR (i j : V) : R i j=a⁻¹*(z i*z j) := rfl
        have hzcl (i j : V) (hi : z i≠0) (hj : z j≠0) (hij : i≠j) :
            G.Adj i j := by
          have hiU : i∈U := by by_contra hn; exact hi (hu i v (Or.inl hn))
          have hjU : j∈U := by by_contra hn; exact hj (hu j v (Or.inl hn))
          by_cases hiv : i=v
          · subst i
            by_contra hn
            exact hj (hs j v (Ne.symm hij) (fun h => hn h.symm))
          · by_cases hjv : j=v
            · subst j
              by_contra hn
              exact hi (hs i v hiv hn)
            · have hiA : G.Adj v i := by
                by_contra hn
                exact hi (hs i v hiv (fun h => hn h.symm))
              have hjA : G.Adj v j := by
                by_contra hn
                exact hj (hs j v hjv (fun h => hn h.symm))
              exact hclv i hiU j hjU hiA hjA hij
        have hRs (i j : V) (hne : i≠j) (hadj : ¬G.Adj i j) : R i j=0 := by
          rw [hR]
          by_cases hi : z i=0
          · simp [hi]
          · have hj : z j=0 := by by_contra hn; exact hadj (hzcl i j hi hn hne)
            simp [hj]
        have hQs (i j : V) (hne : i≠j) (hadj : ¬G.Adj i j) : Q i j=0 := by
          change S i j-R i j=0
          rw [hs i j hne hadj,hRs i j hne hadj,sub_zero]
        have hQv (i : V) : Q i v=0 := by
          change S i v-R i v=0
          rw [hR]
          change z i-a⁻¹*(z i*a)=0
          field_simp
        have hQv' (i : V) : Q v i=0 := by
          have he : Q v i=Q i v := by simpa using hQ.isHermitian.apply i v
          rw [he,hQv]
        have hQu (i j : V) (hij : i∉U.erase v ∨ j∉U.erase v) : Q i j=0 := by
          rcases hij with hi|hj
          · by_cases hiv : i=v
            · simpa [hiv] using hQv' j
            · have hiU : i∉U := fun h => hi (Finset.mem_erase.mpr ⟨hiv,h⟩)
              change S i j-R i j=0
              rw [hu i j (Or.inl hiU),hR,show z i=0 from hu i v (Or.inl hiU)]
              simp
          · by_cases hjv : j=v
            · simpa [hjv] using hQv i
            · have hjU : j∉U := fun h => hj (Finset.mem_erase.mpr ⟨hjv,h⟩)
              change S i j-R i j=0
              rw [hu i j (Or.inr hjU),hR,show z j=0 from hu j v (Or.inl hjU)]
              simp
        have hq := ih (U.erase v) hsub Q hQ hQs hQu
        have hr' := clique_vector_pairing_nonneg G T hcl z hzcl
        have hr : 0≤pairing R T := by
          change 0≤pairing (a⁻¹ • Matrix.vecMulVec z z) T
          rw [pairing_smul_left]
          have he : pairing (Matrix.vecMulVec z z) T=pairing T (Matrix.vecMulVec z z) := by
            unfold pairing
            simp_rw [mul_comm]
          rw [he]
          exact mul_nonneg (inv_nonneg.mpr ha) hr'
        have he : S=Q+R := by dsimp [Q]; abel
        rw [he,pairing_add_left]
        exact add_nonneg hq hr
    · have hS : S=0 := by
        ext i j
        exact hu i j (Or.inl (fun h => hem ⟨i,h⟩))
      simp [hS,pairing]

end ThetaSDP
