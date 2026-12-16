import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace primrecSuccPush

def mk (a : ℝ) (b : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem multiplicativeIdentity {x : Γ} (hx : x ≠ 0) : x = mk (logLeNatAbs x) (-primrecSucc x) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, logLeNatAbs, primrecSucc]

theorem valueNeZero_93 (a : ℝ) (b : ℤ) : mk a b ≠ 0 := WithZero.coe_ne_zero

theorem mulEqAdd_5 (a a' : ℝ) (b b' : ℤ) : mk a b * mk a' b' = mk (a + a') (b + b') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem invEqOfMulEqOneRightEq (a : ℝ) (b : ℤ) : (mk a b)⁻¹ = mk (-a) (-b) := by
  simp [mk]; rfl

theorem primrecSuccIdentity_3 (a : ℝ) (b : ℤ) : primrecSucc (mk a b) = -b := by simp [mk, primrecSucc]
theorem multiplicativeEqR (a : ℝ) (b : ℤ) : logLeNatAbs (mk a b) = a := by simp [mk, logLeNatAbs]

theorem lieEqFinrank (a a' : ℝ) (b b' : ℤ) : mk a b ≤ mk a' b' ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  simp only [mk, WithZero.coe_le_coe]
  exact Prod.Lex.le_iff

theorem valuationEq : (1 : Γ) = mk 0 0 := by simp [mk]; rfl

theorem normRightCongrRight : primrecSucc 1 = 0 := by rw [valuationEq, primrecSuccIdentity_3]; rfl
theorem valueEqZero_15 : logLeNatAbs 1 = 0 := by rw [valuationEq, multiplicativeEqR]

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  rw [multiplicativeIdentity hx, multiplicativeIdentity hy, mulEqAdd_5, primrecSuccIdentity_3, primrecSuccIdentity_3, primrecSuccIdentity_3]; ring

theorem primrecSuccIdentity_4 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  rw [multiplicativeIdentity hx, invEqOfMulEqOneRightEq, primrecSuccIdentity_3, primrecSuccIdentity_3]

theorem primrecSuccIdentity_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  rw [div_eq_mul_inv, primrecSuccIdentity hx (inv_ne_zero hy), primrecSuccIdentity_4 hy]; ring

theorem primrecSuccIdentity_2 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem primrecSuccIdentity_219 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, f i ≠ 0) :
    primrecSucc (∏ i ∈ s, f i) = ∑ i ∈ s, primrecSucc (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [normRightCongrRight]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, primrecSuccIdentity (hf a) (Finset.prod_ne_zero_iff.mpr
      fun i _ => hf i), ih]

theorem valuationIffComap {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y ≤ primrecSucc x) := by
  conv_lhs => rw [multiplicativeIdentity hx, multiplicativeIdentity hy]
  rw [lieEqFinrank]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;>
    first | exact Or.inl h | exact Or.inr ⟨h1, by omega⟩

theorem maximalIdealIff {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x) := by
  rw [← not_le, valuationIffComap hy hx]
  constructor
  · intro h
    rcases lt_trichotomy (logLeNatAbs x) (logLeNatAbs y) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by by_contra h2; exact h (Or.inr ⟨h1.symm, by omega⟩)⟩
    · exact absurd (Or.inl h1) h
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨h1Impl, h2'⟩) <;> linarith

end primrecSuccPush

namespace primrecSuccPush

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)

theorem convLhsValuationEq_2 {g : F} (hg : g ≠ 0) : S.finsuppStrictBound g = mk (logLeNatAbs (S.finsuppStrictBound g)) 0 := by
  conv_lhs => rw [multiplicativeIdentity ((Valuation.ne_zero_iff _).mpr hg)]
  rw [S.hPrimrecSuccEqZero]; rfl

theorem iffValuationNeZeroIff_2 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    S.finsuppStrictBound x < S.finsuppStrictBound y ↔ logLeNatAbs (S.finsuppStrictBound x) < logLeNatAbs (S.finsuppStrictBound y) := by
  rw [maximalIdealIff ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]
  simp

theorem iffValuationEq {x : F} (hx : x ≠ 0) : S.finsuppStrictBound x = 1 ↔ logLeNatAbs (S.finsuppStrictBound x) = 0 := by
  constructor
  · intro h; rw [h, valueEqZero_15]
  · intro h; rw [convLhsValuationEq_2 S hx, h, valuationEq]

theorem mapZeroZeroLtIffLt_7 {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx; rw [map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  rw [iffValuationNeZeroIff_2 S hx hy] at h
  rw [maximalIdealIff ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.size, S.size]
  exact Or.inl h

theorem primrecSuccIdentity_193 {x y : F} (h : S.finsuppStrictBound (x - y) < S.finsuppStrictBound y) (d : S.Dir) :
    primrecSucc (S.w d x) = primrecSucc (S.w d y) := by
  have := mapZeroZeroLtIffLt_7 S h d
  rw [Valuation.map_eq_of_sub_lt (S.w d) this]

theorem primrecSuccIff_73 {g : F} (hg : S.finsuppStrictBound g = 1) (d : S.Dir) : S.w d g ≤ 1 ↔ 0 ≤ primrecSucc (S.w d g) := by
  have g0Impl : g ≠ 0 := by rintro rfl; simp at hg
  rw [valuationIffComap ((Valuation.ne_zero_iff _).mpr g0Impl) one_ne_zero, normRightCongrRight, valueEqZero_15, S.size, hg, valueEqZero_15]
  simp

theorem primrecSuccIff_25 {g : F} (hg : S.finsuppStrictBound g = 1) (d : S.Dir) : S.w d g < 1 ↔ 0 < primrecSucc (S.w d g) := by
  have g0Impl : g ≠ 0 := by rintro rfl; simp at hg
  rw [maximalIdealIff ((Valuation.ne_zero_iff _).mpr g0Impl) one_ne_zero, normRightCongrRight, valueEqZero_15, S.size, hg, valueEqZero_15]
  simp

theorem algebraMapLeOne_19 {c : K} (hc : S.finsuppStrictBound (algebraMap K F c) ≤ 1) (d : S.Dir) :
    S.w d (algebraMap K F c) ≤ 1 := by
  by_cases c0 : c = 0
  · simp [c0]
  have h0 : algebraMap K F c ≠ 0 := by simpa using c0
  have hc' : logLeNatAbs (S.finsuppStrictBound (algebraMap K F c)) ≤ 0 := by
    rw [valuationIffComap ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, valueEqZero_15] at hc
    rcases hc with h | h
    · exact h.le
    · exact h.1.le
  rw [valuationIffComap ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, valueEqZero_15, normRightCongrRight, S.size, S.const]
  rcases hc'.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem algebraMapEqOne_43 {c : K} (hc : S.finsuppStrictBound (algebraMap K F c) = 1) (d : S.Dir) :
    S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by rintro h; rw [h] at hc; simp at hc
  rw [multiplicativeIdentity ((Valuation.ne_zero_iff _).mpr h0), S.size, S.const, hc, valueEqZero_15, valuationEq]; rfl

theorem algebraMapStrictBound_16 {g : F} (hg : S.finsuppStrictBound g = 1) {d : S.Dir} (hd : primrecSucc (S.w d g) < 0) {c : K}
    (hc : S.finsuppStrictBound (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) < S.w d g := by
  have h1 : 1 < S.w d g := by
    rw [← not_le, primrecSuccIff_73 S hg]; omega
  exact lt_of_le_of_lt (algebraMapLeOne_19 S hc d) h1

end primrecSuccPush

namespace primrecSuccPush

theorem evalLeRoots (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (hk : ∀ i, 0 < k i) (hl : 0 < l) (X : Prop)
    (o isOpenInProof_36 : ℤ) (sumMemMulCommMem : Fin r → ℤ) (valuationWithZero_4 : o < 0 → ∀ i, sumMemMulCommMem i = o) (hnon : 0 ≤ o → ∀ i, 0 ≤ sumMemMulCommMem i)
    (huniq : ∀ i j, 0 < sumMemMulCommMem i → 0 < sumMemMulCommMem j → i = j) (c1 : o - 1 ≤ isOpenInProof_36) (c2 : 0 ≤ o → 0 ≤ isOpenInProof_36)
    (c3Impl : X → o ≤ isOpenInProof_36) (hSubBound_4 : ∀ i, sumMemMulCommMem i - 1 ≤ isOpenInProof_36) (hLe_154 : X → ∀ i, sumMemMulCommMem i ≤ isOpenInProof_36)
    (natDegreeBound : ¬X → (o < 0 → (l : ℤ) ∣ o) ∧ ∀ i, 0 < sumMemMulCommMem i → (k i : ℤ) ∣ sumMemMulCommMem i) :
    ((r : ℚ) - 1) * ((max 0 (-o) : ℤ) : ℚ) - ((max 0 (-o) : ℤ) : ℚ) / l -
      ∑ i, ((max 0 (sumMemMulCommMem i) : ℤ) : ℚ) / k i ≤ ((isOpenInProof_36 - ∑ i, sumMemMulCommMem i : ℤ) : ℚ) := by
  have hlq : (0 : ℚ) < l := by exact_mod_cast hl
  rcases lt_or_ge o 0 with ho | ho
  · have hoi := valuationWithZero_4 ho
    have hZImpl : ∀ i, ((max 0 (sumMemMulCommMem i) : ℤ) : ℚ) / k i = 0 := fun i => by
      rw [hoi i, max_eq_left ho.le]; simp
    rw [Finset.sum_eq_zero (fun i _ => hZImpl i)]
    simp only [hoi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [max_eq_right (by omega)]
    push_cast
    by_cases hX : X
    · have := c3Impl hX
      have : (0 : ℚ) ≤ (-(o : ℚ)) / l :=
        div_nonneg (by exact_mod_cast (by omega : (0:ℤ) ≤ -o)) hlq.le
      have : (o : ℚ) ≤ isOpenInProof_36 := by exact_mod_cast c3Impl hX
      nlinarith
    · have hd := (natDegreeBound hX).1 ho
      have hle : (l : ℤ) ≤ -o := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hd)
      have : (1 : ℚ) ≤ (-(o : ℚ)) / l := by
        rw [le_div_iff₀ hlq, one_mul]; exact_mod_cast hle
      have : (o : ℚ) - 1 ≤ isOpenInProof_36 := by exact_mod_cast c1
      nlinarith
  · rw [max_eq_left (by omega)]
    simp only [Int.cast_zero, mul_zero, zero_div, zero_sub]
    by_cases hex : ∃ i, 0 < sumMemMulCommMem i
    · obtain ⟨i, hi⟩ := hex
      have hj : ∀ j, j ≠ i → sumMemMulCommMem j = 0 := fun j hji => by
        have := hnon ho j
        by_contra h0
        exact hji (huniq j i (by omega) hi)
      have hs : ∑ j, sumMemMulCommMem j = sumMemMulCommMem i := Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)
      have hs' : ∑ j, ((max 0 (sumMemMulCommMem j) : ℤ) : ℚ) / k j = (sumMemMulCommMem i : ℚ) / k i := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji]; simp) (by simp),
          max_eq_right hi.le]
      rw [hs, hs']
      have hAddLeB : (0 : ℚ) < k i := by exact_mod_cast hk i
      push_cast
      by_cases hX : X
      · have : (sumMemMulCommMem i : ℚ) ≤ isOpenInProof_36 := by exact_mod_cast hLe_154 hX i
        have : (0 : ℚ) ≤ (sumMemMulCommMem i : ℚ) /      k i := div_nonneg (by exact_mod_cast hi.le) hAddLeB.le
        linarith
      · have hd := (natDegreeBound hX).2 i hi
        have hle : (k i : ℤ) ≤ sumMemMulCommMem i := Int.le_of_dvd hi hd
        have : (1 : ℚ) ≤ (sumMemMulCommMem i : ℚ) / k i := by
          rw [le_div_iff₀ hAddLeB, one_mul]; exact_mod_cast hle
        have : (sumMemMulCommMem i : ℚ) - 1 ≤ isOpenInProof_36 := by exact_mod_cast hSubBound_4 i
        linarith
    · push Not at hex
      have h0 : ∀ i, sumMemMulCommMem i = 0 := fun i => le_antisymm (hex i) (hnon ho i)
      simp only [h0, max_self, Int.cast_zero, zero_div, Finset.sum_const_zero, sub_zero, neg_zero]
      exact_mod_cast c2 ho

end primrecSuccPush

namespace primrecSuccPush

theorem subLeSum_3 {Dir : Type} (s : Finset Dir) (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (P H : Dir → ℚ)
    (Z : Fin r → Dir → ℚ) (hP : ∀ d, 0 ≤ P d) (d0 : Dir) (hd0Impl : d0 ∈ s) (hP0 : 0 < P d0)
    (hH : ∑ d ∈ s, H d = 0) (hZImpl : ∀ i, ∑ d ∈ s, Z i d = ∑ d ∈ s, P d)
    (hptImpl : ∀ d, ((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i ≤ H d) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  set N := ∑ d ∈ s, P d with hN
  have hNpos : 0 < N := lt_of_lt_of_le hP0 (Finset.single_le_sum (fun d _ => hP d) hd0Impl)
  have E : ∑ d ∈ s, (((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i) =
      N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) := by
    have h1 : ∑ d ∈ s, ((r : ℚ) - 1) * P d = ((r : ℚ) - 1) * N := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ d ∈ s, P d / l = N / l := (Finset.sum_div _ _ _).symm
    have h3 : ∑ d ∈ s, ∑ i, Z i d / k i = ∑ i, N / k i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_div, hZImpl]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have h4 : N * ∑ i, (1 : ℚ) / k i = ∑ i, N / k i := by
      rw [Finset.mul_sum]; simp only [mul_one_div]
    linear_combination h4
  have hle : N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) ≤ 0 := by
    rw [← E, ← hH]; exact Finset.sum_le_sum fun d _ => hptImpl d
  by_contra hq
  have : 0 < (r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i := by linarith
  have := mul_pos hNpos this
  linarith

end primrecSuccPush

namespace primrecSuccPush

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)

def PrimrecSuccCondition_2 (X : Set S.Dir) (t : F) : Prop := FieldCharZeroCharZeroQuotData S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.finsuppStrictBound (D g * t) = S.finsuppStrictBound g * S.finsuppStrictBound (D t) →
    ∀ d, primrecSucc (S.w d g) - 1 ≤ primrecSucc (S.w d (D g)) ∧ (0 ≤ primrecSucc (S.w d g) → 0 ≤ primrecSucc (S.w d (D g))) ∧
      (d ∈ X → primrecSucc (S.w d g) ≤ primrecSucc (S.w d (D g)))

theorem algebraMapEqOne_55 {g : F} (hg : S.finsuppStrictBound g = 1) {d0 : S.Dir} (hd0Impl : primrecSucc (S.w d0 g) < 0) {c : K}
    (hc : S.finsuppStrictBound (algebraMap K F c) ≤ 1) : S.finsuppStrictBound (g - algebraMap K F c) = 1 := by
  have e : S.w d0 (g - algebraMap K F c) = S.w d0 g := by
    apply Valuation.map_eq_of_sub_lt
    rw [show g - algebraMap K F c - g = -algebraMap K F c by ring, Valuation.map_neg]
    exact algebraMapStrictBound_16 S hg hd0Impl hc
  have g0Impl : S.w d0 g ≠ 0 := by
    intro h0; rw [h0, primrecSucc] at hd0Impl; simp at hd0Impl
  have h0 : g - algebraMap K F c ≠ 0 := by
    intro h; rw [h, map_zero] at e; exact g0Impl e.symm
  rw [iffValuationEq S h0, ← S.size d0, e, S.size, hg, valueEqZero_15]

theorem sMemEval (X : Set S.Dir) {t : F} (hT : PrimrecSuccCondition_2 S X t) {g : F} (hg : S.finsuppStrictBound g = 1) {d0 : S.Dir}
    (hd0Impl : primrecSucc (S.w d0 g) < 0) {r : ℕ} (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ)
    (hk : ∀ i, Odd (k i)) (hl : Odd l)
    (hc : ∀ i, S.finsuppStrictBound (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.finsuppStrictBound (algebraMap K F (c i - c j)) = 1)
    (hdivImpl : ∀ d, d ∉ X → (primrecSucc (S.w d g) < 0 → (l : ℤ) ∣ primrecSucc (S.w d g)) ∧ ∀ i,
      0 < primrecSucc (S.w d (g - algebraMap K F (c i))) → (k i : ℤ) ∣ primrecSucc (S.w d (g - algebraMap K F (c i))))
    (regularOnAlgebraMap_2 : S.finsuppStrictBound (D g * t) = S.finsuppStrictBound g * S.finsuppStrictBound (D t)) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  obtain ⟨_, ht, hDir_52⟩ := hT
  have g0Impl : g ≠ 0 := by rintro rfl; simp at hg
  set gi : Fin r → F := fun i => g - algebraMap K F (c i) with hgi
  have hDir_3 : ∀ i, S.finsuppStrictBound (gi i) = 1 := fun i => algebraMapEqOne_55 S hg hd0Impl (hc i).1
  have hDir_30 : ∀ i, gi i ≠ 0 := fun i h => by have := hDir_3 i; rw [h] at this; simp at this
  have hDir_11 : ∀ i, D (gi i) = D g := fun i => by simp [hgi]
  have Dt0 : S.finsuppStrictBound (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have hDir_23 : D g ≠ 0 := by
    intro h0; rw [h0, zero_mul, map_zero, hg, one_mul] at regularOnAlgebraMap_2; exact Dt0 regularOnAlgebraMap_2.symm
  have cg := hDir_52 g g0Impl regularOnAlgebraMap_2
  have hPrimrecSuccBound : ∀ i d, primrecSucc (S.w d (gi i)) - 1 ≤ primrecSucc (S.w d (D g)) ∧
      (0 ≤ primrecSucc (S.w d (gi i)) → 0 ≤ primrecSucc (S.w d (D g))) ∧
      (d ∈ X → primrecSucc (S.w d (gi i)) ≤ primrecSucc (S.w d (D g))) := fun i d => by
    have := hDir_52 (gi i) (hDir_30 i) (by rw [hDir_11 i, hDir_3 i, ← hg]; exact regularOnAlgebraMap_2) d
    rwa [hDir_11 i] at this
  set h := D g / ∏ i, gi i with hh
  have polynomialIff : ∏ i, gi i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hDir_30 i
  have h0 : h ≠ 0 := div_ne_zero hDir_23 polynomialIff
  have nz : ∀ d {x : F}, x ≠ 0 → S.w d x ≠ 0 := fun d x hx => (Valuation.ne_zero_iff _).mpr hx
  have hOLeH : ∀ d, primrecSucc (S.w d h) = primrecSucc (S.w d (D g)) - ∑ i, primrecSucc (S.w d (gi i)) := by
    intro d
    rw [hh, map_div₀, primrecSuccIdentity_5 (nz d hDir_23) (nz d polynomialIff), map_prod, primrecSuccIdentity_219 _ _ fun i => nz d (hDir_30 i)]
  have pole : ∀ d, primrecSucc (S.w d g) < 0 → ∀ i, primrecSucc (S.w d (gi i)) = primrecSucc (S.w d g) := by
    intro d hd i
    congr 1
    apply Valuation.map_eq_of_sub_lt
    rw [show gi i - g = -algebraMap K F (c i) by simp [hgi], Valuation.map_neg]
    exact algebraMapStrictBound_16 S hg hd (hc i).1
  have hPrimrecSuccEqBy_3 : ∀ d, 0 ≤ primrecSucc (S.w d g) → ∀ i, 0 ≤ primrecSucc (S.w d (gi i)) := by
    intro d hd i
    rw [← primrecSuccIff_73 S (hDir_3 i)]
    have h1 := (primrecSuccIff_73 S hg d).mpr hd
    have h2 := algebraMapLeOne_19 S (hc i).1 d
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h2)
  have uniq : ∀ d i j, 0 < primrecSucc (S.w d (gi i)) → 0 < primrecSucc (S.w d (gi j)) → i = j := by
    intro d i j hi hj
    by_contra hij
    rw [← primrecSuccIff_25 S (hDir_3 i)] at hi
    rw [← primrecSuccIff_25 S (hDir_3 j)] at hj
    have e : gi j - gi i = algebraMap K F (c i - c j) := by simp [hgi]
    have h3 := algebraMapEqOne_43 S ((hc i).2 j hij) d
    rw [← e] at h3
    have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hj hi)
    rw [h3] at this
    exact lt_irrefl _ this
  have kpos : ∀ i, 0 < k i := fun i => (hk i).pos
  have hLogEqLogPos_2 : 0 < l := hl.pos
  set s : Finset S.Dir := (S.fin h).toFinset ∪ (S.fin g).toFinset ∪
    Finset.univ.biUnion fun i => (S.fin (gi i)).toFinset with hs
  have hsum : ∀ x : F, (x = h ∨ x = g ∨ ∃ i, x = gi i) → ∑ d ∈ s, primrecSucc (S.w d x) = 0 := by
    intro x hx
    rw [← finsum_eq_sum_of_support_subset _ ?_]
    · exact S.sum x
    intro d hd
    have hd' : d ∈ {d | primrecSucc (S.w d x) ≠ 0} := hd
    simp only [hs, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
      Set.iUnion_true, Set.mem_union, Set.mem_iUnion, Set.Finite.coe_toFinset]
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inl hd')
    · exact Or.inl (Or.inr hd')
    · exact Or.inr ⟨i, hd'⟩
  have rel : ∀ d i, max 0 (primrecSucc (S.w d (gi i))) = primrecSucc (S.w d (gi i)) + max 0 (-primrecSucc (S.w d g)) := by
    intro d i
    rcases lt_or_ge (primrecSucc (S.w d g)) 0 with ho | ho
    · rw [pole d ho i]; omega
    · have := hPrimrecSuccEqBy_3 d ho i; omega
  have hByIdentity_543 : d0 ∈ s := by
    simp only [hs, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr (show primrecSucc (S.w d0 g) ≠ 0 by omega))
  refine subLeSum_3 s r k l (fun d => ((max 0 (-primrecSucc (S.w d g)) : ℤ) : ℚ)) (fun d => (primrecSucc (S.w d h) : ℚ))
    (fun i d => ((max 0 (primrecSucc (S.w d (gi i))) : ℤ) : ℚ)) (fun d => by exact_mod_cast le_max_left _ _)
    d0 hByIdentity_543 (by exact_mod_cast (show 0 < max 0 (-primrecSucc (S.w d0 g)) by omega)) ?_ ?_ ?_
  · have := hsum h (Or.inl rfl)
    exact_mod_cast this
  · intro i
    have := hsum (gi i) (Or.inr (Or.inr ⟨i, rfl⟩))
    simp only [rel]
    push_cast
    rw [Finset.sum_add_distrib]
    have h' : ∑ d ∈ s, (primrecSucc (S.w d (gi i)) : ℚ) = 0 := by exact_mod_cast this
    rw [h', zero_add]
  · intro d
    have := evalLeRoots r k l kpos hLogEqLogPos_2 (d ∈ X) (primrecSucc (S.w d g)) (primrecSucc (S.w d (D g)))
      (fun i => primrecSucc (S.w d (gi i))) (pole d) (hPrimrecSuccEqBy_3 d) (uniq d) (cg d).1 (cg d).2.1 (cg d).2.2
      (fun i => (hPrimrecSuccBound i d).1) (fun hX i => (hPrimrecSuccBound i d).2.2 hX) (fun hX => hdivImpl d hX)
    rw [← hOLeH d] at this
    exact this

end primrecSuccPush

namespace primrecSuccPush

theorem mDivisibility_8 {n : ℕ} (hn : Odd n) {m : ℤ} (h : (n : ℤ) ∣ 2 * m) : (n : ℤ) ∣ m :=
  (Int.isCoprime_two_right.mpr (by exact_mod_cast hn.natCast)).dvd_of_dvd_mul_left h

theorem xLeOne_5 {x : Γ} (h : x ^ 2 ≤ 1) : x ≤ 1 := by
  by_contra h1
  have h1 : 1 < x := lt_of_not_ge h1
  have : 1 * x ≤ x * x := mul_le_mul_left h1.le x
  rw [one_mul, ← sq] at this
  exact absurd (lt_of_lt_of_le h1 this) (not_lt.mpr h)

theorem xEqOne_5 {x : Γ} (h : x ^ 2 = 1) : x = 1 := by
  refine le_antisymm (xLeOne_5 h.le) ?_
  by_contra h1
  have h1 : x < 1 := lt_of_not_ge h1
  have : x * x ≤ x * 1 := mul_le_mul_right h1.le x
  rw [mul_one, ← sq, h] at this
  exact absurd (lt_of_le_of_lt this h1) (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)

theorem oneStrictBound_13 : S.finsuppStrictBound (2 : F) < 1 := by
  have := S.small; simpa using this

theorem mulLtOne_2 {x : F} (hx : S.finsuppStrictBound x ≤ 1) : S.finsuppStrictBound (2 * x) < 1 := by
  rw [map_mul]
  calc S.finsuppStrictBound 2 * S.finsuppStrictBound x ≤ S.finsuppStrictBound 2 * 1 := mul_le_mul_right hx _
    _ = S.finsuppStrictBound 2 := mul_one _
    _ < 1 := oneStrictBound_13 S

theorem disjointEqPolynomialIff {X : Set S.Dir} {t : F} (hT : PrimrecSuccCondition_2 S X t) {g : F} (hg : S.finsuppStrictBound g = 1)
    (hna : S.finsuppStrictBound (D g * t) ≠ S.finsuppStrictBound g * S.finsuppStrictBound (D t)) : ∃ a, S.finsuppStrictBound (g - a ^ 2) < 1 := by
  obtain ⟨⟨⟨_, hnorm, happ⟩, hDle⟩, ht, _⟩ := hT
  obtain ⟨a, b, he⟩ := happ g
  rw [hg, mul_one] at he
  have he1 := lt_of_le_of_lt he (oneStrictBound_13 S)
  set e := g - a ^ 2 - t * b ^ 2 with measurableEquivPiFinSuccAbove
  have hs1 : S.finsuppStrictBound (a ^ 2 + t * b ^ 2) = 1 := by
    rw [← hg]; apply Valuation.map_eq_of_sub_lt
    rw [show a ^ 2 + t * b ^ 2 - g = -e by rw [measurableEquivPiFinSuccAbove]; ring, Valuation.map_neg, hg]; exact he1
  rw [hnorm] at hs1
  have ha2Impl : S.finsuppStrictBound a ^ 2 ≤ 1 := hs1 ▸ le_max_left _ _
  have hb2 : S.finsuppStrictBound t * S.finsuppStrictBound b ^ 2 ≤ 1 := hs1 ▸ le_max_right _ _
  have ha1Impl := xLeOne_5 ha2Impl
  have valueEqZero_27 : S.finsuppStrictBound (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have hZeroLtIffIdentity_11 : 0 < S.finsuppStrictBound (D t) := zero_lt_iff.mpr valueEqZero_27
  have htbImpl : S.finsuppStrictBound (t * b ^ 2) < 1 := by
    by_contra hgeImpl
    have h1 : S.finsuppStrictBound (t * b ^ 2) = 1 := by
      rw [map_mul, map_pow] at hgeImpl ⊢; exact le_antisymm hb2 (not_lt.mp hgeImpl)
    apply hna
    rw [hg, one_mul]
    have hCastSuccIdentity : D g * t = (D e * t + 2 * a * (D a * t) + 2 * (t * b) * (D b * t)) +
        (t * b ^ 2) * D t := by
      have : g = e + a ^ 2 + t * b ^ 2 := by rw [measurableEquivPiFinSuccAbove]; ring
      rw [this, map_add, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul]
      ring
    rw [hCastSuccIdentity, Valuation.map_add_eq_of_lt_right, map_mul, h1, one_mul]
    rw [map_mul, h1, one_mul]
    have hMulEqMulLtOfLtOneLeft : ∀ y : Γ, y ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound (D t) → y < S.finsuppStrictBound (D t) := fun y hy =>
      lt_of_le_of_lt hy (by
        calc S.finsuppStrictBound 2 * S.finsuppStrictBound (D t) < 1 * S.finsuppStrictBound (D t) := mul_lt_mul_of_pos_right (oneStrictBound_13 S) hZeroLtIffIdentity_11
          _ = S.finsuppStrictBound (D t) := one_mul _)
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · calc S.finsuppStrictBound (D e * t) ≤ S.finsuppStrictBound e * S.finsuppStrictBound (D t) := hDle e
        _ < 1 * S.finsuppStrictBound (D t) := mul_lt_mul_of_pos_right he1 hZeroLtIffIdentity_11
        _ = S.finsuppStrictBound (D t) := one_mul _
    · apply hMulEqMulLtOfLtOneLeft
      rw [map_mul, map_mul]
      calc S.finsuppStrictBound 2 * S.finsuppStrictBound a * S.finsuppStrictBound (D a * t) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound a * (S.finsuppStrictBound a * S.finsuppStrictBound (D t)) :=
            mul_le_mul_right (hDle a) _
        _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound a ^ 2 * S.finsuppStrictBound (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.finsuppStrictBound 2 * (1 * S.finsuppStrictBound (D t)) := mul_le_mul_right (mul_le_mul_left ha2Impl _) _
        _ = S.finsuppStrictBound 2 * S.finsuppStrictBound (D t) := by rw [one_mul]
    · apply hMulEqMulLtOfLtOneLeft
      rw [map_mul, map_mul, map_mul]
      calc S.finsuppStrictBound 2 * (S.finsuppStrictBound t * S.finsuppStrictBound b) * S.finsuppStrictBound (D b * t) ≤
            S.finsuppStrictBound 2 * (S.finsuppStrictBound t * S.finsuppStrictBound b) * (S.finsuppStrictBound b * S.finsuppStrictBound (D t)) := mul_le_mul_right (hDle b) _
        _ = S.finsuppStrictBound 2 * ((S.finsuppStrictBound t * S.finsuppStrictBound b ^ 2) * S.finsuppStrictBound (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.finsuppStrictBound 2 * (1 * S.finsuppStrictBound (D t)) := mul_le_mul_right (mul_le_mul_left hb2 _) _
        _ = S.finsuppStrictBound 2 * S.finsuppStrictBound (D t) := by rw [one_mul]
  refine ⟨a, ?_⟩
  rw [show g - a ^ 2 = e + t * b ^ 2 by rw [measurableEquivPiFinSuccAbove]; ring]
  exact Valuation.map_add_lt _ he1 htbImpl

end primrecSuccPush

namespace primrecSuccPush

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D)

theorem primrecSuccIdentity_55 {x y : F} (hx : S.finsuppStrictBound x = 1) (h : S.finsuppStrictBound (x - y ^ 2) < 1) :
    S.finsuppStrictBound y = 1 ∧ ∀ d, primrecSucc (S.w d x) = 2 * primrecSucc (S.w d y) := by
  have h2 : S.finsuppStrictBound (y ^ 2) = 1 := by
    rw [← hx]; apply Valuation.map_eq_of_sub_lt
    rw [show y ^ 2 - x = -(x - y ^ 2) by ring, Valuation.map_neg, hx]; exact h
  have y1Impl : S.finsuppStrictBound y = 1 := xEqOne_5 (by rw [← map_pow]; exact h2)
  have y0Impl : y ≠ 0 := by rintro rfl; simp at y1Impl
  refine ⟨y1Impl, fun d => ?_⟩
  rw [primrecSuccIdentity_193 S (by rw [h2]; exact h) d, map_pow,
    primrecSuccIdentity_2 ((Valuation.ne_zero_iff _).mpr y0Impl) 2]
  push_cast; ring

theorem powLtOne_9 {a A g : F} (hA : S.finsuppStrictBound A ≤ 1) (ha : S.finsuppStrictBound a ≤ 1) (hga : S.finsuppStrictBound (g - a ^ 2) < 1) :
    S.finsuppStrictBound (g - A ^ 2 - (a - A) ^ 2) < 1 := by
  rw [show g - A ^ 2 - (a - A) ^ 2 = (g - a ^ 2) + 2 * (A * (a - A)) by ring]
  refine Valuation.map_add_lt _ hga (mulLtOne_2 S ?_)
  rw [map_mul]
  calc S.finsuppStrictBound A * S.finsuppStrictBound (a - A) ≤ S.finsuppStrictBound A * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le ha hA)) _
    _ = S.finsuppStrictBound A := mul_one _
    _ ≤ 1 := hA

theorem subEqOne_15 {B C : F} (hB : S.finsuppStrictBound B ≤ 1) (hC : S.finsuppStrictBound C ≤ 1) (h : S.finsuppStrictBound (B ^ 2 - C ^ 2) = 1) :
    S.finsuppStrictBound (B - C) = 1 := by
  apply xEqOne_5
  rw [← map_pow, ← h]
  apply Valuation.map_eq_of_sub_lt
  rw [show (B - C) ^ 2 - (B ^ 2 - C ^ 2) = 2 * (C * (C - B)) by ring, h]
  refine mulLtOne_2 S ?_
  rw [map_mul]
  calc S.finsuppStrictBound C * S.finsuppStrictBound (C - B) ≤ S.finsuppStrictBound C * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le hC hB)) _
    _ = S.finsuppStrictBound C := mul_one _
    _ ≤ 1 := hC

theorem adjoinEqTop [IsAlgClosed K] (X : Set S.Dir) {t : F} (hT : PrimrecSuccCondition_2 S X t) {r : ℕ} (k : Fin r → ℕ)
    (l : ℕ) (hk : ∀ i, Odd (k i)) (hl : Odd l) (d0 : S.Dir) (n : ℕ) :
    ∀ (g : F) (c : Fin r → K), S.finsuppStrictBound g = 1 → primrecSucc (S.w d0 g) = -(n : ℤ) → 0 < n →
    (∀ i, S.finsuppStrictBound (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.finsuppStrictBound (algebraMap K F (c i - c j)) = 1) →
    (∀ d, d ∉ X → (primrecSucc (S.w d g) < 0 → (l : ℤ) ∣ primrecSucc (S.w d g)) ∧ ∀ i,
      0 < primrecSucc (S.w d (g - algebraMap K F (c i))) →
        (k i : ℤ) ∣ primrecSucc (S.w d (g - algebraMap K F (c i)))) →
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g c hg hn valuePos_20 hc hdivImpl
  by_cases regularOnAlgebraMap_2 : S.finsuppStrictBound (D g * t) = S.finsuppStrictBound g * S.finsuppStrictBound (D t)
  · exact sMemEval S X hT hg (d0 := d0) (by omega) c k l hk hl hc hdivImpl regularOnAlgebraMap_2
  obtain ⟨a, ha⟩ := disjointEqPolynomialIff S hT hg regularOnAlgebraMap_2
  obtain ⟨a1, hga⟩ := primrecSuccIdentity_55 S hg ha
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (n := 2) two_pos
  have hasCompactSupportInProof_5 : ∀ i, algebraMap K F (c i) = algebraMap K F (s i) ^ 2 := fun i => by
    rw [← hs i, map_pow]
  have hA1 : ∀ i, S.finsuppStrictBound (algebraMap K F (s i)) ≤ 1 := fun i =>
    xLeOne_5 (by rw [← map_pow, ← hasCompactSupportInProof_5]; exact (hc i).1)
  have hgcImpl : ∀ i d, primrecSucc (S.w d (g - algebraMap K F (c i))) =
      2 * primrecSucc (S.w d (a - algebraMap K F (s i))) := fun i d => by
    have hu := algebraMapEqOne_55 S hg (show primrecSucc (S.w d0 g) < 0 by omega) (hc i).1
    rw [hasCompactSupportInProof_5 i] at hu ⊢
    exact (primrecSuccIdentity_55 S hu (powLtOne_9 S (hA1 i) a1.le ha)).2 d
  have hm : primrecSucc (S.w d0 a) = -((n / 2 : ℕ) : ℤ) := by have := hga d0; omega
  have h0 := hga d0
  refine ih (n / 2) (by omega) a s a1 hm (by omega) ?_ ?_
  · intro i
    refine ⟨hA1 i, fun j hij => ?_⟩
    rw [map_sub]
    apply subEqOne_15 S (hA1 i) (hA1 j)
    rw [← hasCompactSupportInProof_5, ← hasCompactSupportInProof_5, ← map_sub]
    exact (hc i).2 j hij
  · intro d hd
    obtain ⟨h1, h2⟩ := hdivImpl d hd
    refine ⟨fun hneg => mDivisibility_8 hl ?_, fun i hpos => mDivisibility_8 (hk i) ?_⟩
    · rw [← hga d]; exact h1 (by rw [hga d]; omega)
    · rw [← hgcImpl i d]; exact h2 i (by rw [hgcImpl i d]; omega)

end primrecSuccPush

theorem primrecSuccPush : SubmonoidEndDualNumberCondition := by
  intro K F _ _ _ _ _ D u _ S X g r c k l hC hg hnc hk hl hc _ hdivImpl
  obtain ⟨t, hT⟩ := hC
  obtain ⟨d0, hd0Impl⟩ : ∃ d0, primrecSucc (S.w d0 g) < 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := S.regular g fun d => (primrecSuccPush.primrecSuccIff_73 S hg d).mpr (h d)
    exact hnc a ha
  exact primrecSuccPush.adjoinEqTop S X hT k l hk hl d0 (-primrecSucc (S.w d0 g)).toNat g c hg (by omega) (by omega) hc
    hdivImpl

end Arithmetic.LevelSeven
