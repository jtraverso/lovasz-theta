import RationalPairSelection
import AllocationExecutionArithmetic

/-!
# One finite scale for all masked pair values and allocation messages

The table uses sixteen vertex masks for each coordinate pair.  It depends
only on original local weights, never on a previously computed message.
The size and denominator bounds below are bounds on actual rational data;
they do not assert a running-time bound for the matching machine.
-/

open scoped BigOperators

namespace UnifiedPSD.UniformMessageScale

open PairRationalOracle RationalPairEnumeration RationalPairSelection
open RationalHeightBounds CommonDenominatorBounds
open AllocationExecutionArithmetic AllocationExecutionBounds BlockAllocationDP

abbrev PairMask := Fin 4 → Bool

def allMasks : List PairMask :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].flatMap fun c => [false,true].map fun d => ![a,b,c,d]

theorem allMasks_length : allMasks.length = 16 := rfl

theorem mem_allMasks (s : PairMask) : s ∈ allMasks := by
  have he : ![s 0,s 1,s 2,s 3] = s := by
    funext i
    fin_cases i <;> rfl
  apply List.mem_flatMap.mpr
  refine ⟨s 0,by cases s 0 <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨s 1,by cases s 1 <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨s 2,by cases s 2 <;> simp,?_⟩
  exact List.mem_map.mpr ⟨s 3,by cases s 3 <;> simp,he⟩

def masked (q : ℚ) (b : Bool) : ℚ := if b then q else 0

theorem masked_bits (q : ℚ) (b : Bool) (L : ℕ) (hq : BitsBound q L) :
    BitsBound (masked q b) L := by
  cases b
  · exact bits_zero.mono (Nat.zero_le L)
  · exact hq

def maskedPairValue {n : ℕ} (a b : Fin n → ℚ) (c : ℚ)
    (l : List (Fin n)) (s : PairMask) : ℚ :=
  match l with
  | [i,j] => (pairOracle
      (masked (a i) (s 0 && s 2)) (masked (a j) (s 0 && s 3))
      (masked (b i) (s 1 && s 2)) (masked (b j) (s 1 && s 3))
      (masked c (s 0 && s 1))).value
  | _ => 0

def pairConstants {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) : Finset ℚ :=
  ((coordinatePairs n).flatMap fun l =>
    allMasks.map (maskedPairValue a b c l)).toFinset

theorem mask_card : Fintype.card PairMask = 16 := by
  simp [PairMask]

theorem pairConstants_card {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) :
    (pairConstants a b c).card ≤ 16 * n.choose 2 := by
  apply (List.toFinset_card_le _).trans
  simp [List.length_flatMap, allMasks_length, coordinatePairs_length, Nat.mul_comm]

theorem maskedPairValue_mem {n : ℕ} (a b : Fin n → ℚ) (c : ℚ)
    (i j : Fin n) (hij : i < j) (s : PairMask) :
    maskedPairValue a b c [i,j] s ∈ pairConstants a b c := by
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  refine ⟨[i,j],pair_mem_coordinatePairs i j hij,?_⟩
  exact List.mem_map.mpr ⟨s,mem_allMasks s,rfl⟩

theorem pairConstants_bits {n : ℕ} (a b : Fin n → ℚ) (c : ℚ) (L : ℕ)
    (ha : ∀ i,BitsBound (a i) L) (hb : ∀ i,BitsBound (b i) L)
    (hc : BitsBound c L) :
    ∀ q ∈ pairConstants a b c,BitsBound q (64 * (L+1)) := by
  intro q hq
  obtain ⟨l,hl,hq⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hq)
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
  obtain ⟨i,j,_,rfl⟩ := coordinatePairs_valid hl
  exact pairOracle_bits _ _ _ _ _ L
    (masked_bits _ (s 0 && s 2) _ (ha i)) (masked_bits _ (s 0 && s 3) _ (ha j))
    (masked_bits _ (s 1 && s 2) _ (hb i)) (masked_bits _ (s 1 && s 3) _ (hb j))
    (masked_bits _ (s 0 && s 1) _ hc) _ (by simp [maskedPairValue])

/-- Any subset of leaves is represented by only four Boolean values at
the pair selected by the actual rational optimizer. -/
theorem selected_mask_mem {n : ℕ} (a b : Fin n → ℚ) (c : ℚ)
    (ha hb : Bool) (leaves : Fin n → Bool) (k : Candidate n)
    (hk : selectPair (fun i => masked (a i) (ha && leaves i))
      (fun i => masked (b i) (hb && leaves i)) (masked c (ha && hb)) = some k) :
    k.data.value ∈ pairConstants a b c := by
  obtain ⟨i,j,hij,rfl⟩ := (mem_indexedPairTable_iff _ _ _ k).mp
    (selectPair_mem _ _ _ k hk)
  simpa [maskedPairValue] using
    maskedPairValue_mem a b c i j hij ![ha,hb,leaves i,leaves j]

section Family

variable {I B : Type*}

def constants (edges : Finset I) (w : I → ℚ) (books : Finset B)
    (n : B → ℕ) (a b : (B : B) → Fin (n B) → ℚ) (c : B → ℚ) : Finset ℚ :=
  edges.image w ∪ books.biUnion (fun B => pairConstants (a B) (b B) (c B))

theorem constants_card (edges : Finset I) (w : I → ℚ) (books : Finset B)
    (n : B → ℕ) (a b : (B : B) → Fin (n B) → ℚ) (c : B → ℚ) :
    (constants edges w books n a b c).card ≤
      edges.card + 16 * ∑ B ∈ books,(n B).choose 2 := by
  apply (Finset.card_union_le _ _).trans
  apply add_le_add (Finset.card_image_le)
  apply (Finset.card_biUnion_le).trans
  calc
    (∑ B ∈ books,(pairConstants (a B) (b B) (c B)).card)
      ≤ ∑ B ∈ books,16 * (n B).choose 2 :=
        Finset.sum_le_sum (fun B _ => pairConstants_card (a B) (b B) (c B))
    _ = _ := (Finset.mul_sum ..).symm

theorem constants_bits (edges : Finset I) (w : I → ℚ) (books : Finset B)
    (n : B → ℕ) (a b : (B : B) → Fin (n B) → ℚ) (c : B → ℚ) (L : ℕ)
    (hw : ∀ i ∈ edges,BitsBound (w i) L)
    (ha : ∀ B ∈ books,∀ i,BitsBound (a B i) L)
    (hb : ∀ B ∈ books,∀ i,BitsBound (b B i) L)
    (hc : ∀ B ∈ books,BitsBound (c B) L) :
    ∀ q ∈ constants edges w books n a b c,BitsBound q (64 * (L+1)) := by
  intro q hq
  rcases Finset.mem_union.mp hq with he | hbook
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact (hw i hi).mono (by omega)
  · obtain ⟨B,hB,hq⟩ := Finset.mem_biUnion.mp hbook
    exact pairConstants_bits (a B) (b B) (c B) L (ha B hB) (hb B hB) (hc B hB) q hq

theorem pair_count_budget (books : Finset B) (n e : B → ℕ) (m : ℕ)
    (hn : ∀ B ∈ books,n B ≤ 2 * e B) (he : ∑ B ∈ books,e B ≤ m) :
    16 * (∑ B ∈ books,(n B).choose 2) ≤ 32 * m^2 := by
  have hpair (B : B) (hB : B ∈ books) : (n B).choose 2 ≤ 2 * (e B)^2 := by
    have hp := hn B hB
    rw [Nat.choose_two_right]
    have hprod : n B * (n B - 1) ≤ 4 * (e B)^2 := by
      have hsub : n B - 1 ≤ 2 * e B := (Nat.sub_le _ _).trans hp
      nlinarith [Nat.mul_le_mul hp hsub]
    omega
  have heach (B : B) (hB : B ∈ books) : e B ≤ m :=
    (Finset.single_le_sum (fun C _ => Nat.zero_le (e C)) hB).trans he
  have hs : ∑ B ∈ books,(e B)^2 ≤ m^2 := by
    calc
      _ ≤ ∑ B ∈ books,e B * m := Finset.sum_le_sum (fun B hB => by
        nlinarith [Nat.mul_le_mul_left (e B) (heach B hB)])
      _ = (∑ B ∈ books,e B) * m := (Finset.sum_mul ..).symm
      _ ≤ m^2 := by nlinarith [Nat.mul_le_mul_right m he]
  have hsum := Finset.sum_le_sum hpair
  rw [← Finset.mul_sum] at hsum
  nlinarith

/-- The claimed m + 32 m² table bound, with the edge-partition budget
and the local coordinate counts stated explicitly. -/
theorem constants_card_budget (edges : Finset I) (w : I → ℚ) (books : Finset B)
    (n : B → ℕ) (a b : (B : B) → Fin (n B) → ℚ) (c : B → ℚ)
    (e : B → ℕ) (m : ℕ) (hedges : edges.card ≤ m)
    (hn : ∀ B ∈ books,n B ≤ 2 * e B) (he : ∑ B ∈ books,e B ≤ m) :
    (constants edges w books n a b c).card ≤ m + 32 * m^2 := by
  exact (constants_card edges w books n a b c).trans
    (add_le_add hedges (pair_count_budget books n e m hn he))

end Family

/-- A power bound avoids any ambiguity about floor/ceiling conventions for
logarithms. The ordinary positive-integer binary length is one larger. -/
theorem denominator_budget (K : Finset ℚ) (L m : ℕ)
    (hcard : K.card ≤ m + 32*m^2)
    (hbits : ∀ q ∈ K,BitsBound q (64*(L+1))) :
    0 < commonDenominator K ∧
    commonDenominator K ≤ 2 ^ (64*(L+1)*(m+32*m^2)) ∧
    (commonDenominator K).size ≤ 64*(L+1)*(m+32*m^2)+1 := by
  have hpower := commonDenominator_le_pow K (64*(L+1)) hbits
  have hprod : K.card*(64*(L+1)) ≤ 64*(L+1)*(m+32*m^2) := by nlinarith
  have hbound := hpower.trans (Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) hprod)
  exact ⟨commonDenominator_pos K,hbound,
    (Nat.size_le_size hbound).trans_eq Nat.size_pow⟩

section Execution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Once every selected local value belongs to the one finite scale, the
actual execution trace, including every update, has that same denominator.
No bound depending on the depth of the block tree occurs. -/
theorem trace_uniform_denominator (K : Finset ℚ) (L m : ℕ)
    (hcard : K.card ≤ m+32*m^2)
    (hbits : ∀ q ∈ K,BitsBound q (64*(L+1)))
    {A : Finset (Finset V)} (schedule : Schedule A)
    (localValue : Finset V → Finset V → ℚ)
    (hlocal : ∀ B ∈ A,∀ S ⊆ B,ScaledIntegral (commonDenominator K) (localValue B S)) :
    ∀ q ∈ trace schedule localValue (fun _ => 0) (fun _ => 0),
      q.den ∣ commonDenominator K ∧
      q.den.size ≤ 64*(L+1)*(m+32*m^2)+1 := by
  have hD := denominator_budget K L m hcard hbits
  intro q hq
  have hscale := trace_scaled (commonDenominator K) schedule localValue hlocal
    (fun _ => 0) (fun _ => 0) (fun _ => ScaledIntegral.zero _) (fun _ => ScaledIntegral.zero _) q hq
  have hdvd := den_dvd_of_scaledIntegral hscale
  exact ⟨hdvd,(Nat.size_le_size (Nat.le_of_dvd hD.1 hdvd)).trans hD.2.2⟩

end Execution

end UnifiedPSD.UniformMessageScale
