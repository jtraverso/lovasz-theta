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
    change (∑ k : V,(M k i-S i v/a*M k v)*(M k j-S j v/a*M k v)) =
      S i j-a⁻¹*(S i v*S j v)
    have hterm (k : V) :
        (M k i-S i v/a*M k v)*(M k j-S j v/a*M k v) =
        M k i*M k j-(S j v/a)*(M k i*M k v)-
        (S i v/a)*(M k j*M k v)+(S i v/a*(S j v/a))*(M k v*M k v) := by ring
    calc
      _ = (∑ k,M k i*M k j)-(S j v/a)*(∑ k,M k i*M k v)-
          (S i v/a)*(∑ k,M k j*M k v)+(S i v/a*(S j v/a))*(∑ k,M k v*M k v) := by
        simp_rw [hterm,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
      _ = _ := by
        rw [← he i j,← he i v,← he j v,← he v v]
        change S i j-S j v/a*S i v-S i v/a*S j v+
          (S i v/a*(S j v/a))*a=S i j-a⁻¹*(S i v*S j v)
        have ha' : a≠0 := ne_of_gt ha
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
    change (∑ i : V,∑ j : V,T i j*(z i*z j)) =
      ∑ i : C,∑ j : C,T i.val j.val*(z i.val*z j.val)
    calc
      (∑ i : V,∑ j : V,T i j*(z i*z j)) =
          ∑ i ∈ C,∑ j : V,T i j*(z i*z j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ C)
        intro i _ hi
        have hz0 : z i=0 := by by_contra hn; exact hi (by simp [C,hn])
        simp [hz0]
      _ = ∑ i ∈ C,∑ j ∈ C,T i j*(z i*z j) := by
        apply Finset.sum_congr rfl
        intro i _
        symm
        apply Finset.sum_subset (Finset.subset_univ C)
        intro j _ hj
        have hz0 : z j=0 := by by_contra hn; exact hj (by simp [C,hn])
        simp [hz0]
      _ = _ := by
        rw [Finset.sum_subtype C (fun _ => Iff.rfl)]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_subtype C (fun _ => Iff.rfl) (fun j => T i.val j*(z i.val*z j))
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
          · rw [hiv,hsym v j]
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
          <;> ring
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

/-- Clique-positive partial matrices of positive trace are completable
on graphs admitting simplicial elimination. -/
theorem partial_completion_of_cliques [Nonempty V] (G : SimpleGraph V)
    (hG : HasSimplicialElimination G) (T : Matrix V V ℝ)
    (hT : T.IsHermitian) (htr : 0<T.trace)
    (hcl : ∀ C : Finset V, (∀ i∈C,∀ j∈C,i≠j → G.Adj i j) →
      (T.submatrix (fun i : C => i.val) (fun i : C => i.val)).PosSemidef) :
    ∃ X : Matrix V V ℝ, X.PosSemidef ∧
      ∀ i j,i=j ∨ G.Adj i j → X i j=T i j := by
  apply (fixed_partial_completion_iff G T hT htr).mpr
  intro S hp hs
  apply sparse_psd_pairing_of_cliques G hG T hcl Finset.univ S hp hs
  intro i j hij
  simp at hij

/-- A completion of the all-negative envelope reserves a common
diagonal for the entire weighted box on an elimination graph. -/
theorem elimination_weighted_reserve [Nonempty V] (G : SimpleGraph V)
    (hG : HasSimplicialElimination G) (W A : Matrix V V ℝ)
    (hW : W.IsHermitian) (hn : ∀ i j,G.Adj i j → 0≤W i j)
    (hp : A.PosSemidef) (htr : 0<A.trace)
    (hA : ∀ i j,G.Adj i j → A i j= -W i j) :
    ∀ T : Matrix V V ℝ,T.IsHermitian →
      (∀ i j,G.Adj i j → |T i j|≤W i j) →
      ∃ X : Matrix V V ℝ,X.PosSemidef ∧ (∀ i,X i i=A i i) ∧
        ∀ i j,G.Adj i j → X i j=T i j := by
  classical
  intro T hT ht
  let U : Matrix V V ℝ := fun i j => if i=j then A i i else T i j
  have hU : U.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    by_cases he : i=j
    · subst j
      rfl
    · have h : T j i=T i j := by simpa using hT.apply i j
      simp [U,he,Ne.symm he,h]
  have hUt : U.trace=A.trace := by
    change (∑ i : V,U i i) = ∑ i : V,A i i
    simp [U]
  have hcl (C : Finset V) (hc : ∀ i∈C,∀ j∈C,i≠j → G.Adj i j) :
      (U.submatrix (fun i : C => i.val) (fun i : C => i.val)).PosSemidef := by
    let D : C → ℝ := fun i => A i.val i.val
    let W' : Matrix C C ℝ := fun i j => if i=j then 0 else W i.val j.val
    let Z : Matrix C C ℝ := fun i j => if i=j then 0 else T i.val j.val
    have hwH : W'.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      by_cases he : i=j
      · subst j
        rfl
      · have h : W j.val i.val=W i.val j.val := by simpa using hW.apply i.val j.val
        simp [W',he,Ne.symm he,h]
    have hzH : Z.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      rw [star_trivial]
      by_cases he : i=j
      · subst j
        rfl
      · have h : T j.val i.val=T i.val j.val := by simpa using hT.apply i.val j.val
        simp [Z,he,Ne.symm he,h]
    have hw (i j : C) : 0≤W' i j := by
      by_cases he : i=j
      · simp [W',he]
      · have hij : i.val≠j.val := fun h => he (Subtype.ext h)
        simpa [W',he] using hn i.val j.val (hc _ i.property _ j.property hij)
    have hab (i j : C) : |Z i j|≤W' i j := by
      by_cases he : i=j
      · simp [Z,W',he]
      · have hij : i.val≠j.val := fun h => he (Subtype.ext h)
        simpa [Z,W',he] using ht i.val j.val (hc _ i.property _ j.property hij)
    have he : Matrix.diagonal D-W'=A.submatrix (fun i : C => i.val) (fun i : C => i.val) := by
      ext i j
      change (Matrix.diagonal D) i j-W' i j=A i.val j.val
      by_cases h : i=j
      · subst j
        simp [D,W',Matrix.diagonal_apply]
      · have hij : i.val≠j.val := fun h' => h (Subtype.ext h')
        simp [D,W',Matrix.diagonal_apply,h,hA _ _ (hc _ i.property _ j.property hij)]
    have he' : Matrix.diagonal D+Z=U.submatrix (fun i : C => i.val) (fun i : C => i.val) := by
      ext i j
      change (Matrix.diagonal D) i j+Z i j=U i.val j.val
      by_cases h : i=j
      · subst j
        simp [D,Z,U,Matrix.diagonal_apply]
      · have hij : i.val≠j.val := fun h' => h (Subtype.ext h')
        simp [D,Z,U,Matrix.diagonal_apply,h,hij]
    have hP : (Matrix.diagonal D-W').PosSemidef := by
      rw [he]
      exact hp.submatrix _
    rw [← he']
    exact (robust_diagonal_center_psd_iff D W' hwH hw).mpr hP Z hzH hab
  obtain ⟨X,hX,hXe⟩ := partial_completion_of_cliques G hG U hU
    (by rwa [hUt]) hcl
  refine ⟨X,hX,?_,?_⟩
  · intro i
    simpa [U] using hXe i i (Or.inl rfl)
  · intro i j he
    simpa [U,he.ne] using hXe i j (Or.inr he)

/-- A perfect elimination order gives the finite simplicial-set hypothesis. -/
theorem simplicialElimination_of_order (G : SimpleGraph V) (ord : V → ℕ)
    (hinj : Function.Injective ord)
    (hord : ∀ v i j, ord v<ord i → ord v<ord j →
      G.Adj v i → G.Adj v j → i≠j → G.Adj i j) :
    HasSimplicialElimination G := by
  classical
  intro U hU
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image U ord hU
  refine ⟨v,hv,?_⟩
  intro i hi j hj hvi hvj hij
  exact hord v i j
    (lt_of_le_of_ne (hmin i hi) (fun h => hvi.ne (hinj h)))
    (lt_of_le_of_ne (hmin j hj) (fun h => hvj.ne (hinj h))) hvi hvj hij

end ThetaSDP
