import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace mvPolynomialNeAeval_4


theorem rep {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem multiplicativeEqR (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [logLeNatAbs]

theorem primrecSuccIdentity_3 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [primrecSucc]

theorem multiplicativeIff_2 (r s : ℝ) (m n : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ m < n := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem mulBoundInProof_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, multiplicativeEqR]

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, primrecSuccIdentity_3]
  ring


section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem maxIdentity_3 (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordinateValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem unfoldLeAntisymmEq (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat a) = maxCoordinateValuation w a := by
  rw [maxIdentity_3, maxIdentity_3]; simp [existsFrameFlat, max_comm]

theorem maxIdentity_226 (w : Valuation F Γ) (a : Fin 4 → F) :
    firstPairValuationRatio w (existsFrameFlat a) = max (w (a 2)) (w (a 3)) / maxCoordinateValuation w a := by
  rw [firstPairValuationRatio, unfoldLeAntisymmEq]; simp [existsFrameFlat]

theorem aIdentity_28 (a : Fin 4 → F) : existsFrameFlat (existsFrameFlat a) = a := by
  funext i; fin_cases i <;> rfl

theorem oneBound_369 (w : Valuation F Γ) : w 2 ≤ 1 := by
  have : (2 : F) = 1 + 1 := by norm_num
  rw [this]; exact (Valuation.map_add w 1 1).trans (by simp)

theorem powIdentity_665 (w : Valuation F Γ) : w 4 = w 2 ^ 2 := by
  rw [← map_pow]; norm_num

theorem oneBound_318 (w : Valuation F Γ) : w 4 ≤ 1 := by
  rw [powIdentity_665]; exact pow_le_one₀ zero_le (oneBound_369 w)

theorem valueNeZero_157 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) : maxCoordinateValuation w a ≠ 0 := by
  rw [maxIdentity_3]; intro h0
  have : w (a 0) ≤ 0 := h0 ▸ le_max_of_le_left (le_max_left _ _)
  exact h 0 ((Valuation.zero_iff w).mp (le_antisymm this zero_le))

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aIdentity_115 (a : Fin 4 → F) : resultantIffRoots false a = a := rfl
theorem maxSelfEq_3 (a : Fin 4 → F) : resultantIffRoots true a = existsFrameFlat a := rfl

theorem maxSelfEq (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) : maxCoordinateValuation w (resultantIffRoots s a) = maxCoordinateValuation w a := by
  cases s
  · rfl
  · exact unfoldLeAntisymmEq w a

theorem zeroLtIffMaxEq (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (s : Bool)
    (hR : ToMultisetCondition D w δ (resultantIffRoots s a)) : firstPairValuationRatio w (resultantIffRoots s a) = smallerPairValuationRatio w a := by
  have hN : 0 < maxCoordinateValuation w a := zero_lt_iff.mpr (valueNeZero_157 w a ha)
  have hM : maxCoordinateValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := maxIdentity_3 w a
  have hem : firstPairValuationRatio w a = max (w (a 0)) (w (a 1)) / maxCoordinateValuation w a := rfl
  have symbolInProof_4 := maxIdentity_226 w a
  have hscImpl : smallerPairValuationRatio w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / maxCoordinateValuation w a := rfl
  set p := max (w (a 0)) (w (a 1))
  set q := max (w (a 2)) (w (a 3))
  have hplImpl : p ≤ maxCoordinateValuation w a := hM ▸ le_max_left _ _
  have algebraMapInProof_162 : q ≤ maxCoordinateValuation w a := hM ▸ le_max_right _ _
  cases s
  · rw [aIdentity_115] at hR ⊢
    rw [hem, hscImpl]; congr 1
    unfold ToMultisetCondition at hR
    split_ifs at hR with h
    · rw [hem, div_lt_one₀ hN] at h
      have : p < q := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      exact (min_eq_left this.le).symm
    · rw [hem, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [symbolInProof_4, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm hplImpl h, h1, min_self]
  · rw [maxSelfEq_3] at hR ⊢
    rw [symbolInProof_4, hscImpl]; congr 1
    unfold ToMultisetCondition at hR
    split_ifs at hR with h
    · rw [symbolInProof_4, div_lt_one₀ hN] at h
      have : q < p := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact (min_eq_right this.le).symm
    · rw [symbolInProof_4, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [aIdentity_28, hem, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm algebraMapInProof_162 h, h1, min_self]

theorem equivPermEqPow_17 (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    eighthPowerDifference a = a 2 ^ 8 - a 3 ^ 8 := by
  rw [eighthPowerDifference]; linear_combination heq

theorem maxSelfEq_2 (w : Valuation F Γ) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (s : Bool) : eighthPowerGapRatio w (resultantIffRoots s a) = eighthPowerGapRatio w a := by
  cases s
  · rfl
  · rw [maxSelfEq_3, eighthPowerGapRatio, eighthPowerGapRatio, unfoldLeAntisymmEq, equivPermEqPow_17 a heq]; rfl

theorem valuationEqOne_52 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition w a) :
    w (a 0) = w (a 1) ∧ w (a 2) = w (a 3) := by
  have hN : 0 < maxCoordinateValuation w a := zero_lt_iff.mpr (valueNeZero_157 w a ha)
  have hNDistinct : 0 < maxCoordinateValuation w a ^ 8 := pow_pos hN 8
  set m := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3)))
  have hb : w (eighthPowerDifference a) < m ^ 8 := by
    have h1 : eighthPowerGapRatio w a < (m / maxCoordinateValuation w a) ^ 8 :=
      lt_of_lt_of_le hn (mul_le_of_le_one_left zero_le (oneBound_318 w))
    rw [eighthPowerGapRatio, div_pow] at h1
    exact (div_lt_div_iff_of_pos_right hNDistinct).mp h1
  have key : ∀ x y : F, eighthPowerDifference a = x ^ 8 - y ^ 8 → m ≤ max (w x) (w y) → w x = w y := by
    intro x y hxy hm
    by_contra hNeInProof
    have hMaxEqPowLePowLeft : m ^ 8 ≤ max (w x) (w y) ^ 8 := pow_le_pow_left₀ zero_le hm 8
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow] at hb
      rw [max_eq_right h.le] at hMaxEqPowLePowLeft; exact absurd (lt_of_lt_of_le hb hMaxEqPowLePowLeft) (lt_irrefl _)
    · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow] at hb
      rw [max_eq_left h.le] at hMaxEqPowLePowLeft; exact absurd (lt_of_lt_of_le hb hMaxEqPowLePowLeft) (lt_irrefl _)
  exact ⟨key _ _ rfl (min_le_left _ _), key _ _ (equivPermEqPow_17 a heq) (min_le_right _ _)⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem finCasesEq_10 (a : Fin 4 → F) (k : Fin 4) : existsFrameFlat a k = a (![2, 3, 0, 1] k) := by
  fin_cases k <;> rfl

theorem univBound_22 (w : Valuation F Γ) (a : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat a) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
  apply Finset.sup_le
  rintro ⟨i, j⟩ -
  have : coordinateWronskian D (existsFrameFlat a) i j = coordinateWronskian D a (![2, 3, 0, 1] i) (![2, 3, 0, 1] j) := by
    simp only [coordinateWronskian, finCasesEq_10]
  rw [this]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (_, _))

theorem leAntisymmUnivBoundEq (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    maxWronskianRatio D w (resultantIffRoots s a) = maxWronskianRatio D w a := by
  cases s
  · rfl
  · rw [maxSelfEq_3, maxWronskianRatio, maxWronskianRatio, unfoldLeAntisymmEq]
    congr 1
    apply le_antisymm (univBound_22 w a)
    have := univBound_22 (D := D) w (existsFrameFlat a)
    rwa [aIdentity_28] at this

theorem nonnegativeIdentity_30 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    pairedWronskianRatio D w (resultantIffRoots s a) = pairedWronskianRatio D w a := by
  cases s
  · rfl
  · rw [maxSelfEq_3, pairedWronskianRatio, pairedWronskianRatio, unfoldLeAntisymmEq, max_comm]; rfl

theorem powBoundInProof_53 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  have hN : 0 < maxCoordinateValuation w a ^ 2 := pow_pos (zero_lt_iff.mpr (valueNeZero_157 w a ha)) 2
  rw [maxWronskianRatio, div_mul_cancel₀ _ hN.ne']
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem powEqEquivPerm_3 (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y = a 1 * a 3) :
    essFiniteTypeEqTrdeg D a ^ 2 =
      (coordinateWronskian D a 3 1 / y ^ 2) ^ 4 * (eighthPowerDifference a / y ^ 8) ^ 2 / ((x / y) ^ 4 * (4 * (x / y) ^ 8)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : essFiniteTypeEqTrdeg D a = coordinateWronskian D a 3 1 ^ 2 * eighthPowerDifference a / (2 * (a 1 * a 3) ^ 6) := by
    simp only [essFiniteTypeEqTrdeg, lam]; field_simp
  rw [e, ← hxy]; field_simp; ring

theorem xBound_32 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hz : MaxNonnegativeFullCondition D w δ a X) (hn : CondSuccCondition w a) (h2 : (2 : F) ≠ 0) : w (essFiniteTypeEqTrdeg D a) ≤ X := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have ha := aevalElim_16.ne
  have hN : 0 < maxCoordinateValuation w a := zero_lt_iff.mpr (valueNeZero_157 w a ha)
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha aevalElim_16.eq hn
  have hem := zeroLtIffMaxEq w δ a ha s hR
  have hpos : weightedWronskianRatio D w (resultantIffRoots s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [weightedWronskianRatio, hem, maxSelfEq_2 w a aevalElim_16.eq, leAntisymmUnivBoundEq] at hpos
  rw [max_eq_right hn.le] at hpos
  have hnA : maxCoordinateValuation w a = max (w (a 1)) (w (a 3)) := by rw [maxIdentity_3, h01Impl, h23, max_self, max_self]
  have hscImpl : smallerPairValuationRatio w a = min (w (a 1)) (w (a 3)) / maxCoordinateValuation w a := by
    rw [smallerPairValuationRatio, h01Impl, h23, max_self, max_self]
  have hep : w (coordinateWronskian D a 3 1) / maxCoordinateValuation w a ^ 2 ≤ maxWronskianRatio D w a := by
    rw [div_le_iff₀ (pow_pos hN 2)]; exact powBoundInProof_53 w a ha 3 1
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 1)
  have hPowIdentity_11 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 3)
  have hScNeZero : 0 < smallerPairValuationRatio w a := by
    rw [hscImpl]; apply div_pos _ hN
    rcases min_choice (w (a 1)) (w (a 3)) with h | h <;> rw [h] <;> exact zero_lt_iff.mpr ‹_›
  have hden : 0 < smallerPairValuationRatio w a ^ 4 * (w 4 * smallerPairValuationRatio w a ^ 8) := by
    have : (0 : Γ) < w 4 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2))
    exact mul_pos (pow_pos hScNeZero 4) (mul_pos this (pow_pos hScNeZero 8))
  suffices h : w (essFiniteTypeEqTrdeg D a) ^ 2 ≤ X ^ 2 from
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine le_trans ?_ hpos
  calc w (essFiniteTypeEqTrdeg D a) ^ 2
      = (w (coordinateWronskian D a 3 1) / maxCoordinateValuation w a ^ 2) ^ 4 * eighthPowerGapRatio w a ^ 2 / (smallerPairValuationRatio w a ^ 4 * (w 4 * smallerPairValuationRatio w a ^ 8)) := by
        rw [eighthPowerGapRatio, hscImpl, hnA]
        rcases le_total (w (a 1)) (w (a 3)) with h | h
        · rw [min_eq_left h, max_eq_right h, ← map_pow,
            powEqEquivPerm_3 a ha (a 1) (a 3) (ha 1) (ha 3) rfl]
          simp only [map_div₀, map_mul, map_pow]
        · rw [min_eq_right h, max_eq_left h, ← map_pow,
            powEqEquivPerm_3 a ha (a 3) (a 1) (ha 3) (ha 1) (mul_comm _ _)]
          simp only [map_div₀, map_mul, map_pow]
    _ ≤ maxWronskianRatio D w a ^ 4 * eighthPowerGapRatio w a ^ 2 / (smallerPairValuationRatio w a ^ 4 * (w 4 * smallerPairValuationRatio w a ^ 8)) := by
        rw [div_le_div_iff_of_pos_right hden]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hep 4) le_rfl
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

def tA (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 0 ^ 7 * coordinateWronskian D a 1 0 / a 1) / (2 * a 1 ^ 4 * a 3 ^ 4)
def tB (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 2 ^ 7 * coordinateWronskian D a 3 2 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)

theorem totalDegreeIdentity (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h8Impl : (8 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  apply mul_left_cancel₀ h8Impl
  norm_num at h
  linear_combination h

theorem subIdentity_303 (a : Fin 4 → F) (aevalElim_16 : SubMatrixRelEqCases D a) (h8Impl : (8 : F) ≠ 0) : essFiniteTypeEqTrdeg D a = tB D a - tA D a := by
  have h1 := aevalElim_16.ne 1
  have h3 := aevalElim_16.ne 3
  have hd := totalDegreeIdentity (D := D) a aevalElim_16.eq h8Impl
  have aevalEqEvalEval : a 1 * a 2 ^ 7 * coordinateWronskian D a 3 2 - a 0 ^ 7 * a 3 * coordinateWronskian D a 1 0 = coordinateWronskian D a 3 1 * eighthPowerDifference a := by
    simp only [coordinateWronskian, eighthPowerDifference]
    linear_combination (-(a 1 * a 3)) * hd + (a 1 * D (a 3)) * aevalElim_16.eq
  have hkeyImpl : a 2 ^ 7 * coordinateWronskian D a 3 2 / a 3 - a 0 ^ 7 * coordinateWronskian D a 1 0 / a 1 = lam D a * eighthPowerDifference a := by
    rw [lam]; field_simp
    linear_combination aevalEqEvalEval
  simp only [essFiniteTypeEqTrdeg, tA, tB]
  rw [← sub_div, ← mul_sub, hkeyImpl]; ring
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuePos_217 (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) : 0 < w 2 :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)

theorem logLeCard (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X) (i j : Fin 4) (g : F)
    (hg : w g ≤ max (w (coordinateWronskian D a 0 1)) (w (coordinateWronskian D a 2 3))) :
    w (coordinateWronskian D a i j) * w g / (w 2 * maxCoordinateValuation w a ^ 4) ≤ X := by
  have hN : 0 < maxCoordinateValuation w a := zero_lt_iff.mpr (valueNeZero_157 w a ha)
  have hN2 : 0 < maxCoordinateValuation w a ^ 2 := pow_pos hN 2
  rw [div_le_iff₀ (mul_pos (valuePos_217 w h2) (pow_pos hN 4))]
  have hg' : w g ≤ pairedWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    rw [pairedWronskianRatio, div_mul_cancel₀ _ hN2.ne']; exact hg
  calc w (coordinateWronskian D a i j) * w g ≤ (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) * (pairedWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
        mul_le_mul' (powBoundInProof_53 w a ha i j) hg'
    _ = (pairedWronskianRatio D w a * maxWronskianRatio D w a) * maxCoordinateValuation w a ^ 4 := by
        rw [show maxCoordinateValuation w a ^ 4 = maxCoordinateValuation w a ^ 2 * maxCoordinateValuation w a ^ 2 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ ≤ (w 2 * X) * maxCoordinateValuation w a ^ 4 := mul_le_mul' hnn le_rfl
    _ = X * (w 2 * maxCoordinateValuation w a ^ 4) := by simp only [mul_comm, mul_left_comm]

theorem mulBoundInProof_427 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X) (h01Impl : w (a 0) = w (a 1)) (hnA : maxCoordinateValuation w a = w (a 3)) :
    w (tA D a) ≤ X * (w (a 1) / w (a 3)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : tA D a = coordinateWronskian D a 3 1 * coordinateWronskian D a 1 0 / (2 * a 3 ^ 4) * (a 1 / a 3) * (a 0 / a 1) ^ 7 := by
    simp only [tA, lam]; field_simp
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr h1
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 0), h01Impl, div_self hw1, one_pow, mul_one,
    map_div₀ w (a 1) (a 3)]
  apply mul_le_mul' _ le_rfl
  have := logLeCard w a ha X h2 hnn 3 1 (coordinateWronskian D a 1 0) (by
    rw [show coordinateWronskian D a 1 0 = -coordinateWronskian D a 0 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
    exact le_max_left _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem mulBoundInProof_273 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X) (h23 : w (a 2) = w (a 3)) (hnA : maxCoordinateValuation w a = w (a 1)) :
    w (tB D a) ≤ X * (w (a 3) / w (a 1)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : tB D a = coordinateWronskian D a 3 1 * coordinateWronskian D a 3 2 / (2 * a 1 ^ 4) * (a 3 / a 1) * (a 2 / a 3) ^ 7 := by
    simp only [tB, lam]; field_simp
  have hPowIdentity_11 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 2), h23, div_self hPowIdentity_11, one_pow, mul_one,
    map_div₀ w (a 3) (a 1)]
  apply mul_le_mul' _ le_rfl
  have := logLeCard w a ha X h2 hnn 3 1 (coordinateWronskian D a 3 2) (by
    rw [show coordinateWronskian D a 3 2 = -coordinateWronskian D a 2 3 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
    exact le_max_right _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem xBoundSubIdentityLe (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (aevalElim_16 : SubMatrixRelEqCases D a) (h2 : (2 : F) ≠ 0) (h8Impl : (8 : F) ≠ 0) (hz : MaxNonnegativeFullCondition D w δ a X) (hn : CondSuccCondition w a)
    (hnn : pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X) :
    w (tA D a) ≤ X ∧ w (tB D a) ≤ X ∧ (w (a 1) < w (a 3) → w (tA D a) < X) ∧
      (w (a 3) < w (a 1) → w (tB D a) < X) := by
  have ha := aevalElim_16.ne
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha aevalElim_16.eq hn
  have hE := xBound_32 w δ a X aevalElim_16 hz hn h2
  have he := subIdentity_303 a aevalElim_16 h8Impl
  have hClosedBallMembership : 0 < X := zero_lt_iff.mpr hX
  have hw1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  have hPowIdentity_11 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  have hnA : maxCoordinateValuation w a = max (w (a 1)) (w (a 3)) := by rw [maxIdentity_3, h01Impl, h23, max_self, max_self]
  rcases le_total (w (a 1)) (w (a 3)) with h | h
  · have hA := mulBoundInProof_427 w a ha X h2 hnn h01Impl (by rw [hnA, max_eq_right h])
    have hA' : w (tA D a) ≤ X :=
      hA.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hPowIdentity_11).mpr h))
    have hB : w (tB D a) ≤ X := by
      rw [show tB D a = essFiniteTypeEqTrdeg D a + tA D a by rw [he]; ring]
      exact (Valuation.map_add w _ _).trans (max_le hE hA')
    refine ⟨hA', hB, fun hl => ?_, fun hl => absurd h (not_le.mpr hl)⟩
    exact lt_of_le_of_lt hA (mul_lt_of_lt_one_right hClosedBallMembership ((div_lt_one₀ hPowIdentity_11).mpr hl))
  · have hB := mulBoundInProof_273 w a ha X h2 hnn h23 (by rw [hnA, max_eq_left h])
    have hB' : w (tB D a) ≤ X :=
      hB.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hw1).mpr h))
    have hA : w (tA D a) ≤ X := by
      rw [show tA D a = tB D a - essFiniteTypeEqTrdeg D a by rw [he]; ring]
      exact (Valuation.map_sub w _ _).trans (max_le hB' hE)
    refine ⟨hA, hB', fun hl => absurd h (not_le.mpr hl), fun hl => ?_⟩
    exact lt_of_le_of_lt hB (mul_lt_of_lt_one_right hClosedBallMembership ((div_lt_one₀ hw1).mpr hl))

theorem nonnegativeLeMul_2 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hz : MaxNonnegativeFullCondition D w δ a X) (hX : X ≤ w 2 * (smallerPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) :
    pairedWronskianRatio D w a * maxWronskianRatio D w a ≤ w 2 * X := by
  obtain ⟨s, hR, hz2, hN⟩ := hz
  have hem := zeroLtIffMaxEq w δ a aevalElim_16.ne s hR
  rw [maxNonnegativeNonnegative, if_pos, nonnegativeIdentity_30, leAntisymmUnivBoundEq] at hN
  · exact hN
  · rw [hz2, hem, leAntisymmUnivBoundEq]; exact pow_le_pow_left₀ zero_le hX 2
end

theorem subEqCard_2 {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x := by
  induction n with
  | zero => simp [logLeNatAbs]; rfl
  | succ n ih => rw [pow_succ, mulBoundInProof_5 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem primrecSuccIdentity_2 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simp [primrecSucc]; rfl
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem subIdentity_293 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y := by
  have := mulBoundInProof_5 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at this; linarith

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by simp [logLeNatAbs]; rfl

theorem xLtY {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y := by
  rw [rep hx, rep hy, multiplicativeIff_2]; exact Or.inl h

theorem withZeroNeZeroIffExistsLt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) (subgroupZMod_3 : primrecSucc x = primrecSucc y) :
    logLeNatAbs x < logLeNatAbs y := by
  rw [rep hx, rep hy, multiplicativeIff_2, subgroupZMod_3] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

theorem primrecSuccNonneg_40 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) (hl : logLeNatAbs x = logLeNatAbs y)
    (subgroupZMod_3 : primrecSucc y = 0) : 0 ≤ primrecSucc x := by
  by_contra hc
  apply absurd h (not_le.mpr _)
  rw [rep hx, rep hy, multiplicativeIff_2, hl, subgroupZMod_3]
  exact Or.inr ⟨rfl, by omega⟩

theorem aEqB_16 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : logLeNatAbs x = logLeNatAbs y) (h2 : primrecSucc x = primrecSucc y) :
    x = y := by
  rw [rep hx, rep hy, h1, h2]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem mapZeroAbsurdLt_5 (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgh; exact absurd hgh (not_lt.mpr zero_le)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hh)
  have hValuationIdentity_114 := (Valuation.ne_zero_iff S.finsuppStrictBound).mpr hg
  have hValuationIdentity_105 := (Valuation.ne_zero_iff S.finsuppStrictBound).mpr hh
  have l := withZeroNeZeroIffExistsLt hValuationIdentity_114 hValuationIdentity_105 hgh (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  rw [← S.size d, ← S.size d] at l
  exact xLtY ((Valuation.ne_zero_iff _).mpr hg) ((Valuation.ne_zero_iff _).mpr hh) l

theorem xIdentity_227 (S : DualNumberInProof 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0)
    (h0 : S.finsuppStrictBound g = X) (hd : ∀ d, S.w d g ≤ X) : ∀ d, S.w d g = X := by
  have hg : g ≠ 0 := by intro h; rw [h, map_zero] at h0; exact hX h0.symm
  have nd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  have hl : ∀ d, logLeNatAbs (S.w d g) = logLeNatAbs X := fun d => by rw [S.size d, h0]
  have hnn : ∀ d, 0 ≤ primrecSucc (S.w d g) := fun d => primrecSuccNonneg_40 (nd d) hX (hd d) (hl d) subgroupZMod_3
  intro d
  have hle := single_le_finsum d (S.fin g) hnn
  rw [S.sum g] at hle
  exact aEqB_16 (nd d) hX (hl d) (by rw [subgroupZMod_3]; exact le_antisymm hle (hnn d))

theorem xStrictBound_7 (S : DualNumberInProof 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0)
    (h0 : S.finsuppStrictBound g ≤ X) (hd : ∀ d, S.w d g ≤ X) (d1 : S.Dir) (h1 : S.w d1 g < X) : S.finsuppStrictBound g < X := by
  by_contra hc
  have := xIdentity_227 S g X hX subgroupZMod_3 (le_antisymm h0 (not_lt.mp hc)) hd d1
  exact absurd h1 (by rw [this]; exact lt_irrefl _)
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem equivPermLtMin (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (hn : CondSuccCondition w a) :
    w (eighthPowerDifference a) < w 4 * min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ^ 8 := by
  have hNDistinct : 0 < maxCoordinateValuation w a ^ 8 := pow_pos (zero_lt_iff.mpr (valueNeZero_157 w a ha)) 8
  have h := hn
  rw [CondSuccCondition, eighthPowerGapRatio, smallerPairValuationRatio, div_pow, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right hNDistinct).mp h

theorem equivPermStrictBound_10 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition w a) :
    w (eighthPowerDifference a) < w (4 * a 1 ^ 8) ∧ w (eighthPowerDifference a) < w (4 * a 3 ^ 8) := by
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha heq hn
  have h := equivPermLtMin w a ha hn
  rw [h01Impl, h23, max_self, max_self] at h
  rw [map_mul, map_pow, map_mul, map_pow]
  exact ⟨h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_left _ _) 8)),
    h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_right _ _) 8))⟩

theorem powPosZeroLtIff (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (h1 : w (eighthPowerDifference a) < w (4 * a 1 ^ 8)) (h3 : w (eighthPowerDifference a) < w (4 * a 3 ^ 8)) : CondSuccCondition w a := by
  have hNDistinct : 0 < maxCoordinateValuation w a ^ 8 := pow_pos (zero_lt_iff.mpr (valueNeZero_157 w a ha)) 8
  rw [CondSuccCondition, eighthPowerGapRatio, smallerPairValuationRatio, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right hNDistinct]
  rw [map_mul, map_pow] at h1 h3
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;> rw [h]
  · exact h1.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))
  · exact h3.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))

theorem maxSelf (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition S.finsuppStrictBound a) : CondSuccCondition (S.w d) a := by
  obtain ⟨h1, h3⟩ := equivPermStrictBound_10 S.finsuppStrictBound a ha heq hn
  exact powPosZeroLtIff (S.w d) a ha (mapZeroAbsurdLt_5 S d h1) (mapZeroAbsurdLt_5 S d h3)

theorem leMaxOfLeLeftLeMaxRight (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hz : MaxNonnegativeFullCondition D w δ a X) (hscImpl : smallerPairValuationRatio w a = 1) (hX : X < w 2 * maxWronskianRatio D w a ^ 2) : CondSuccCondition w a := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have hem := zeroLtIffMaxEq w δ a aevalElim_16.ne s hR
  have hpos : weightedWronskianRatio D w (resultantIffRoots s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [weightedWronskianRatio, hem, hscImpl, maxSelfEq_2 w a aevalElim_16.eq, leAntisymmUnivBoundEq, one_pow, one_pow, mul_one, one_mul] at hpos
  by_contra hn
  rw [CondSuccCondition, hscImpl, one_pow, mul_one, not_lt] at hn
  rw [max_eq_left hn] at hpos
  have hnb : eighthPowerGapRatio w a ≠ 0 := by
    rw [eighthPowerGapRatio]; apply div_ne_zero
    · rw [Valuation.ne_zero_iff, eighthPowerDifference]; exact sub_ne_zero.mpr aevalElim_16.off.1
    · exact pow_ne_zero _ (valueNeZero_157 w a aevalElim_16.ne)
  rw [pow_two (eighthPowerGapRatio w a), ← mul_assoc, mul_div_cancel_right₀ _ hnb] at hpos
  have h1 : (w 2 * maxWronskianRatio D w a ^ 2) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow, ← powIdentity_665, ← pow_mul, mul_comm]
    exact (mul_le_mul' le_rfl hn).trans hpos
  exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ hX zero_le two_ne_zero))

theorem primrecSuccEqZero_87 (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) : primrecSucc (maxWronskianRatio D S.finsuppStrictBound a) = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (a i))
  rw [maxWronskianRatio, hq, maxCoordinateValuation, hi, ← map_pow, ← map_div₀]
  exact S.hPrimrecSuccEqZero _

theorem divEqOneIffEqMaxIdentityNe (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition S.finsuppStrictBound a) (hscImpl : smallerPairValuationRatio S.finsuppStrictBound a = 1) :
    logLeNatAbs (smallerPairValuationRatio (S.w d) a) = 0 ∧ smallerPairValuationRatio (S.w d) a ≠ 0 := by
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 S.finsuppStrictBound a ha heq hn
  obtain ⟨hPermIdentity, epsInProof_12⟩ := valuationEqOne_52 (S.w d) a ha heq (maxSelf S d a ha heq hn)
  have hN := valueNeZero_157 S.finsuppStrictBound a ha
  have h13 : S.finsuppStrictBound (a 1) = S.finsuppStrictBound (a 3) := by
    rw [smallerPairValuationRatio, div_eq_one_iff_eq hN, maxIdentity_3, h01Impl, h23, max_self, max_self] at hscImpl
    exact le_antisymm ((le_max_left _ _).trans (hscImpl ▸ min_le_right _ _))
      ((le_max_right _ _).trans (hscImpl ▸ min_le_left _ _))
  have n1 : S.w d (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have toNNRealSubmodule : S.w d (a 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 3)
  have hLogIdentity_59 : logLeNatAbs (S.w d (a 1)) = logLeNatAbs (S.w d (a 3)) := by rw [S.size, S.size, h13]
  have hScIdentity_6 : smallerPairValuationRatio (S.w d) a = min (S.w d (a 1)) (S.w d (a 3)) / max (S.w d (a 1)) (S.w d (a 3)) := by
    rw [smallerPairValuationRatio, maxIdentity_3, hPermIdentity, epsInProof_12, max_self, max_self]
  have hminImpl : logLeNatAbs (min (S.w d (a 1)) (S.w d (a 3))) = logLeNatAbs (S.w d (a 1)) := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact hLogIdentity_59.symm
  have hmax : logLeNatAbs (max (S.w d (a 1)) (S.w d (a 3))) = logLeNatAbs (S.w d (a 1)) := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact hLogIdentity_59.symm
  have scaledMinorValuationRatio : min (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  have valuationBound : max (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  rw [hScIdentity_6]
  exact ⟨by rw [subIdentity_293 scaledMinorValuationRatio valuationBound, hminImpl, hmax, sub_self], div_ne_zero scaledMinorValuationRatio valuationBound⟩

theorem xLePow_41 (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (X L : Γ) (hClosedBallMembership : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0)
    (hn : CondSuccCondition S.finsuppStrictBound a) (hscImpl : smallerPairValuationRatio S.finsuppStrictBound a = 1) (hL0Impl : inlIdentityInr D S.finsuppStrictBound a = L)
    (hDifferentiableOnStrictBound : inlIdentityInr D (S.w d) a = L) (derivInProof_3 : X < S.finsuppStrictBound 2 * L ^ 2) (h2 : (2 : F) ≠ 0) :
    X ≤ S.w d 2 * (smallerPairValuationRatio (S.w d) a * maxWronskianRatio D (S.w d) a) ^ 2 := by
  obtain ⟨hl, hs0⟩ := divEqOneIffEqMaxIdentityNe S d a ha heq hn hscImpl
  have hep : maxWronskianRatio D (S.w d) a = L * smallerPairValuationRatio (S.w d) a := by
    rw [← hDifferentiableOnStrictBound, inlIdentityInr, div_mul_cancel₀ _ hs0]
  have hL : L ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, mul_zero] at derivInProof_3; exact absurd derivInProof_3 (not_lt.mpr zero_le)
  have hPrimrecSuccEqDivOne : primrecSucc L = 0 := by rw [← hL0Impl, inlIdentityInr, hscImpl, div_one, primrecSuccEqZero_87]
  have hValuationDistinct_43 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hValuationDistinct_40 : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero _ hL
  apply le_of_lt
  rw [hep]
  have hA : smallerPairValuationRatio (S.w d) a * (L * smallerPairValuationRatio (S.w d) a) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero hL hs0)
  apply xLtY hClosedBallMembership (mul_ne_zero hValuationDistinct_43 (pow_ne_zero _ hA))
  have h1 := withZeroNeZeroIffExistsLt hClosedBallMembership (mul_ne_zero hValuationDistinct_40 hL2) derivInProof_3
    (by rw [subgroupZMod_3, primrecSuccIdentity hValuationDistinct_40 hL2, primrecSuccIdentity_2 hL, hPrimrecSuccEqDivOne, S.hPrimrecSuccEqZero]; simp)
  rw [mulBoundInProof_5 hValuationDistinct_40 hL2, subEqCard_2 hL] at h1
  rw [mulBoundInProof_5 hValuationDistinct_43 (pow_ne_zero _ hA), subEqCard_2 hA, mulBoundInProof_5 hs0 (mul_ne_zero hL hs0), mulBoundInProof_5 hL hs0, hl,
    S.size]
  linarith

theorem mulLtOne_11 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (he : w e ≤ 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x * y - c * e) < 1 := by
  have : x * y - c * e = x * (y - e) + e * (x - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hx, one_mul]; exact h2
  · rw [map_mul]
    calc w e * w (x - c) ≤ 1 * w (x - c) := mul_le_mul' he le_rfl
      _ < 1 := by rw [one_mul]; exact h1

theorem subLtOne_51 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (hy : w y = 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x / y - c / e) < 1 := by
  have he : w e = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := y) (y := e)
      (by rw [Valuation.map_sub_swap, hy]; exact h2), hy]
  have hc : w c = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := x) (y := c)
      (by rw [Valuation.map_sub_swap, hx]; exact h1), hx]
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have he0 : e ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
  have : x / y - c / e = (e * (x - c) - c * (y - e)) / (y * e) := by field_simp; ring
  rw [this, map_div₀, map_mul, hy, he, mul_one, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (by rw [map_mul, he, one_mul]; exact h1) (by rw [map_mul, hc, one_mul]; exact h2))

theorem divEqOneIffEqMaxIdentityLt (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (aevalElim_16 : SubMatrixRelEqCases D a) (hn : CondSuccCondition S.finsuppStrictBound a)
    (hscImpl : smallerPairValuationRatio S.finsuppStrictBound a = 1) (groupInProof_3 : MatrixAlgCondition S a) :
    (∃ d, S.w d (a 1) < S.w d (a 3)) ∧ ∃ d, S.w d (a 3) < S.w d (a 1) := by
  have ha := aevalElim_16.ne
  have heq := aevalElim_16.eq
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 S.finsuppStrictBound a ha heq hn
  have hN := valueNeZero_157 S.finsuppStrictBound a ha
  have h13 : S.finsuppStrictBound (a 1) = S.finsuppStrictBound (a 3) := by
    rw [smallerPairValuationRatio, div_eq_one_iff_eq hN, maxIdentity_3, h01Impl, h23, max_self, max_self] at hscImpl
    exact le_antisymm ((le_max_left _ _).trans (hscImpl ▸ min_le_right _ _))
      ((le_max_right _ _).trans (hscImpl ▸ min_le_left _ _))
  have hallImpl : ∀ k, S.finsuppStrictBound (a k) = S.finsuppStrictBound (a 1) := by
    intro k; fin_cases k
    · exact h01Impl
    · rfl
    · exact h23.trans h13.symm
    · exact h13.symm
  have n1 : S.finsuppStrictBound (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have one : ∀ i j, S.finsuppStrictBound (a i / a j) = 1 := by
    intro i j; rw [map_div₀, hallImpl i, hallImpl j, div_self n1]
  have pos : ∀ (d : S.Dir) k, 0 < S.w d (a k) :=
    fun d k => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (ha k))
  have reg : ∀ i j, (∀ d, S.w d (a i) = S.w d (a j)) →
      ∃ c : K, S.finsuppStrictBound (a i / a j - algebraMap K F c) < 1 := by
    intro i j h
    exact S.regular _ fun d => by rw [map_div₀, h d, div_self (pos d j).ne']
  obtain ⟨c0, tendstoGtAtTop⟩ := reg 0 1 fun d => (valuationEqOne_52 _ a ha heq (maxSelf S d a ha heq hn)).1
  obtain ⟨c2, r2⟩ := reg 2 3 fun d => (valuationEqOne_52 _ a ha heq (maxSelf S d a ha heq hn)).2
  have key : (∃ c : K, S.finsuppStrictBound (a 3 / a 1 - algebraMap K F c) < 1) → False := by
    rintro ⟨c3Impl, addBound⟩
    have submoduleExpSym : S.finsuppStrictBound (algebraMap K F c3Impl) ≤ 1 := by
      rw [Valuation.map_eq_of_sub_lt S.finsuppStrictBound (x := a 3 / a 1) (y := algebraMap K F c3Impl)
        (by rw [Valuation.map_sub_swap, one]; exact addBound), one]
    have happ : ∀ k, ∃ c : K, S.finsuppStrictBound (a k / a 1 - algebraMap K F c) < 1 := by
      intro k; fin_cases k
      · exact ⟨c0, tendstoGtAtTop⟩
      · refine ⟨1, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, map_one]
        rw [div_self (ha 1), sub_self, map_zero]; exact zero_lt_one
      · refine ⟨c2 * c3Impl, ?_⟩
        have : a 2 / a 1 = a 2 / a 3 * (a 3 / a 1) := by field_simp [ha 1, ha 3]
        simp only [Fin.reduceFinMk, Fin.isValue]
        rw [this, map_mul]
        exact mulLtOne_11 S.finsuppStrictBound (one 2 3) submoduleExpSym r2 addBound
      · exact ⟨c3Impl, addBound⟩
    obtain ⟨i, j, -, hj⟩ := groupInProof_3
    obtain ⟨ci, hci⟩ := happ i
    obtain ⟨cjImpl, hcj⟩ := happ j
    apply hj (cjImpl / ci)
    have : a j / a i = a j / a 1 / (a i / a 1) := by field_simp [ha 1, ha i]
    rw [this, map_div₀]
    exact subLtOne_51 S.finsuppStrictBound (one j 1) (one i 1) hcj hci
  constructor
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    apply key
    exact S.regular _ fun d => by rw [map_div₀]; exact (div_le_one₀ (pos d 1)).mpr (hno d)
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀]; exact (div_le_one₀ (pos d 3)).mpr (hno d)
    apply key
    refine ⟨1 / c, ?_⟩
    rw [show a 3 / a 1 = 1 / (a 1 / a 3) by field_simp [ha 1, ha 3], map_div₀, map_one]
    exact subLtOne_51 S.finsuppStrictBound (map_one _) (one 1 3) (by rw [sub_self, map_zero]; exact zero_lt_one) hc
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem oneStrictBound_72 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition w a) (h : w (a 1) < w (a 3)) :
    firstPairValuationRatio w a < 1 := by
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha heq hn
  have h3 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  rw [firstPairValuationRatio, maxIdentity_3, h01Impl, h23, max_self, max_self, max_eq_right h.le, div_lt_one₀ h3]
  exact h

theorem oneStrictBound_95 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : CondSuccCondition w a) (h : w (a 3) < w (a 1)) :
    firstPairValuationRatio w (existsFrameFlat a) < 1 := by
  obtain ⟨h01Impl, h23⟩ := valuationEqOne_52 w a ha heq hn
  have h1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  rw [maxIdentity_226, maxIdentity_3, h01Impl, h23, max_self, max_self, max_eq_left h.le, div_lt_one₀ h1]
  exact h
end
end mvPolynomialNeAeval_4

theorem mvPolynomialNeAeval_4 : submoduleInProof_22 ValuationBoundUltrafilterCarrier := by
  unfold submoduleInProof_22 ValuationBoundUltrafilterCarrier ForAllDataInProof
  intro _ _ _ K F _ _ _ _ _ D S a z X _ aevalElim_16 L hflatImpl hst
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  obtain ⟨hClosedBallMembership, subgroupZMod_3, hF0, finiteDimensionalInProof_43⟩ := hflatImpl
  obtain ⟨hL0Impl, hDifferentiableOnStrictBound, -⟩ := hst
  have ha := aevalElim_16.ne
  have heq := aevalElim_16.eq
  refine ⟨fun hn => ?_, fun derivInProof_3 hscImpl => ?_⟩
  · have hnd := fun d => mvPolynomialNeAeval_4.maxSelf S d a ha heq hn
    have hb0Impl := mvPolynomialNeAeval_4.xBound_32 S.finsuppStrictBound S.δ0 a X aevalElim_16 hF0.1 hn h2
    by_cases hlt : S.finsuppStrictBound (essFiniteTypeEqTrdeg D a) < X
    · exact Or.inl hlt
    · exact Or.inr (mvPolynomialNeAeval_4.xIdentity_227 S _ X hClosedBallMembership subgroupZMod_3 (le_antisymm hb0Impl (not_lt.mp hlt))
        fun d => mvPolynomialNeAeval_4.xBound_32 (S.w d) (S.δ d) a X aevalElim_16 (finiteDimensionalInProof_43 d).1 (hnd d) h2)
  · have hValueNeZero_27 : inlIdentityInr D S.finsuppStrictBound a = maxWronskianRatio D S.finsuppStrictBound a := by rw [inlIdentityInr, hscImpl, div_one]
    have hn : CondSuccCondition S.finsuppStrictBound a := mvPolynomialNeAeval_4.leMaxOfLeLeftLeMaxRight                    S.finsuppStrictBound S.δ0 a X aevalElim_16 hF0.1 hscImpl
      (by rw [← hValueNeZero_27, hL0Impl]; exact derivInProof_3)
    refine ⟨hn, fun groupInProof_3 => ?_⟩
    obtain ⟨⟨d1, hd1Impl⟩, ⟨d2, hd2Impl⟩⟩ := mvPolynomialNeAeval_4.divEqOneIffEqMaxIdentityLt            S a aevalElim_16 hn hscImpl groupInProof_3
    have hnd := fun d => mvPolynomialNeAeval_4.maxSelf S d a                          ha heq hn
    have b0Impl := mvPolynomialNeAeval_4.xBoundSubIdentityLe S.finsuppStrictBound S.δ0 a X                  hClosedBallMembership aevalElim_16 h2 h8Impl hF0.1 hn
      (mvPolynomialNeAeval_4.nonnegativeLeMul_2 S.finsuppStrictBound S.δ0 a X aevalElim_16 hF0.1
        (by rw [hscImpl, one_mul, ← hValueNeZero_27, hL0Impl]; exact derivInProof_3.le))
    have valuationLePow := fun d => mvPolynomialNeAeval_4.xBoundSubIdentityLe (S.w                       d) (S.δ d) a X hClosedBallMembership aevalElim_16 h2 h8Impl (finiteDimensionalInProof_43 d).1
      (hnd d) (mvPolynomialNeAeval_4.nonnegativeLeMul_2 (S.w d) (S.δ d) a                        X aevalElim_16 (finiteDimensionalInProof_43 d).1
        (mvPolynomialNeAeval_4.xLePow_41 S d a ha heq X L hClosedBallMembership                       subgroupZMod_3 hn hscImpl hL0Impl (hDifferentiableOnStrictBound d) derivInProof_3 h2))
    have hA := mvPolynomialNeAeval_4.xStrictBound_7 S (mvPolynomialNeAeval_4.tA                       D a) X hClosedBallMembership subgroupZMod_3 b0Impl.1 (fun d => (valuationLePow d).1) d1
      ((valuationLePow d1).2.2.1 hd1Impl)
    have hB := mvPolynomialNeAeval_4.xStrictBound_7 S (mvPolynomialNeAeval_4.tB                       D a) X hClosedBallMembership subgroupZMod_3 b0Impl.2.1 (fun d => (valuationLePow d).2.1) d2
      ((valuationLePow d2).2.2.2 hd2Impl)
    refine ⟨?_, ⟨d1, mvPolynomialNeAeval_4.oneStrictBound_72 _ a ha heq (hnd                    d1) hd1Impl⟩,
      ⟨d2, mvPolynomialNeAeval_4.oneStrictBound_95 _ a ha heq (hnd                              d2) hd2Impl⟩⟩
    rw [mvPolynomialNeAeval_4.subIdentity_303 a aevalElim_16 h8Impl]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt              hB hA)

end Arithmetic.FourTermEighthPowers
