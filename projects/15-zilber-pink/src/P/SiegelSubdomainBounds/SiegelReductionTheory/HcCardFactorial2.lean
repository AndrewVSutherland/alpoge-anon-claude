import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.ToRIsCompact
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcCardFactorial
import P.SiegelSubdomainBounds.SiegelReductionTheory.KroneckerMap

set_option autoImplicit false
namespace SiegelModularVarieties

open Matrix

private lemma kroneckerMapEqMul {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) (i j : κ) :
    (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => X p.1 p.2) (i, j) = (Q⁻¹ * Xᵀ * Q) j i := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, mul_apply, transpose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : Q k i = Q i k := by simpa using congrFun (congrFun hQ i) k
  rw [h]
  ring

private lemma kroneckerMapEqTrace_2 {κ : Type} [Fintype κ] [DecidableEq κ]
    (Q X : Matrix κ κ ℝ) (hQ : Q.IsSymm) :
    (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ (fun p : κ × κ => X p.1 p.2) =
      (Xᵀ * Q * X * Q⁻¹).trace := by
  have hinv : (Q⁻¹)ᵀ = Q⁻¹ := by rw [transpose_nonsing_inv, hQ.eq]
  have hlhs : (fun p : κ × κ => X p.1 p.2) ⬝ᵥ kroneckerMap (· * ·) Q Q⁻¹ *ᵥ
      (fun p : κ × κ => X p.1 p.2) = (X * (Q⁻¹ * Xᵀ * Q)).trace := by
    simp only [dotProduct, Fintype.sum_prod_type, kroneckerMapEqMul Q X hQ, trace, diag,
      mul_apply (M := X)]
  rw [hlhs, ← trace_transpose (Xᵀ * Q * X * Q⁻¹), trace_mul_comm]
  simp only [transpose_mul, transpose_transpose, hinv, hQ.eq, Matrix.mul_assoc]

theorem hcCardFactorial : ContainsSpecialLinearCardCondition_14 := by
  intro κ _ _ c hc R₀ hR hκ hcR
  obtain ⟨c', b1Impl, hc', hS1⟩ := cardFactorial_6 κ c hc R₀ hR hκ hcR
  set c₀ := min c c'
  have hc₀ : 0 < c₀ := lt_min hc hc'
  have b0Impl : c₀⁻¹ ≤ SiegelOptimalBounds.E 1 R₀ := SiegelOptimalBounds.minLeR (SiegelOptimalBounds.xBound_4 1 hcR) b1Impl
  obtain ⟨C₂, b2Impl, hS2⟩ := hcCardFactorial_2 (κ × κ) (c₀ ^ 2) (by positivity) _ (hR.E 2) (SiegelOptimalBounds.up (SiegelOptimalBounds.sq1Impl hR hκ))
    (SiegelOptimalBounds.xLeAdd (k := 1) hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))
  rw [SiegelOptimalBounds.addIdentity_3] at b2Impl
  refine ⟨Real.sqrt C₂ / c₀, SiegelOptimalBounds.xLeAdd (k := 4) hR (by have := SiegelOptimalBounds.castLeRBound (k := 4) b0Impl; have := SiegelOptimalBounds.castLeRBound (k := 4) b2Impl; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), ?_⟩
  clear b0Impl b1Impl b2Impl hcR hκ hR
  intro Q χ ν 𝒜 hW hν htrImpl A hA hspanImpl i j
  have hQ : Q.IsSymm := hW.1
  have hχ : ∀ k, 0 < χ k := hW.2.1
  have monicInProof_36 : submoduleInProof_3 c₀ Q χ := (kroneckerMapInProof κ κ c Q χ hc hW).1 c₀ hc₀ (min_le_left _ _)
  have hSubmoduleIdentity_65 : submoduleInProof_3 c₀ Q⁻¹ fun k => (χ k)⁻¹ :=
    (kroneckerMapInProof κ κ c' Q⁻¹ _ hc' (hS1 Q χ hW).2).1 c₀ hc₀ (min_le_right _ _)
  have hK : submoduleInProof_3 (c₀ ^ 2) (kroneckerMap (· * ·) Q Q⁻¹) fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ :=
    ((kroneckerMapInProof κ κ c₀ Q χ hc₀ monicInProof_36).2 Q⁻¹ _ hSubmoduleIdentity_65).1
  set T := ν / c₀ ^ 2 with hTdef
  have hT : 0 < T := by positivity
  have hAevalIdentity_16 : ∀ B ∈ 𝒜, ∀ k l : κ, ν * χ l < c₀ ^ 2 * χ k → B k l = 0 := by
    intro B hB k l existsDenCast
    by_contra hNeInProof
    have hs : (1 : ℝ) ≤ (B k l : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ B k l ^ 2 := by
        have := sq_pos_of_ne_zero hNeInProof
        omega
      exact_mod_cast h1
    have hlowImpl := hK.2.2.2 fun p : κ × κ => matrixInProof_33 B p.1 p.2
    rw [kroneckerMapEqTrace_2 Q (matrixInProof_33 B) hQ] at hlowImpl
    have hsingle := Finset.single_le_sum
      (f := fun p : κ × κ => χ p.1 * (χ p.2)⁻¹ * matrixInProof_33 B p.1 p.2 ^ 2)
      (fun p _ => mul_nonneg (mul_pos (hχ p.1) (inv_pos.2 (hχ p.2))).le (sq_nonneg _))
      (Finset.mem_univ (k, l))
    have hkeyImpl : c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) ≤ ν := by
      have := mul_le_mul_of_nonneg_left hsingle (sq_nonneg c₀)
      have ht := htrImpl B hB
      simp only [matrixInProof_33, map_apply] at this hlowImpl ht
      linarith
    have hl := hχ l
    have hCoeffEqLeOfMulLeMulRight : c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 ≤ ν * χ l := by
      have h := mul_le_mul_of_nonneg_right hkeyImpl hl.le
      rwa [show c₀ ^ 2 * (χ k * (χ l)⁻¹ * (B k l : ℝ) ^ 2) * χ l =
        c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 by field_simp] at h
    have : c₀ ^ 2 * χ k ≤ c₀ ^ 2 * χ k * (B k l : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity [hχ k]) hs
    linarith
  have hzeroImpl : ∀ p : κ × κ, T * (χ p.1 * (χ p.2)⁻¹) < 1 →
      (kroneckerMap (· * ·) Q Q⁻¹ *ᵥ fun p : κ × κ => matrixInProof_33 A p.1 p.2) p = 0 := by
    rintro ⟨k, l⟩ hp
    rw [kroneckerMapEqMul Q (matrixInProof_33 A) hQ]
    have existsDenCast : ν * χ k < c₀ ^ 2 * χ l := by
      have hl := hχ l
      have h := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < c₀ ^ 2 * χ l)
      rwa [show T * (χ k * (χ l)⁻¹) * (c₀ ^ 2 * χ l) = ν * χ k by
        rw [hTdef]; field_simp, one_mul] at h
    refine Submodule.span_induction (p := fun X _ => X l k = 0) ?_ ?_ ?_ ?_ hspanImpl
    · rintro _ ⟨B, hB, rfl⟩
      simp [matrixInProof_33, hAevalIdentity_16 B hB l k existsDenCast]
    · simp
    · intro X Y _ _ hX hY
      simp [hX, hY]
    · intro a X _ hX
      simp [hX]
  have hbound := hS2 _ _ (fun p : κ × κ => matrixInProof_33 A p.1 p.2) T ν hK hT
    (by rw [kroneckerMapEqTrace_2 Q (matrixInProof_33 A) hQ]; exact htrImpl A hA) hzeroImpl (i, j)
  simp only [matrixInProof_33, map_apply] at hbound
  calc |(A i j : ℝ)| ≤ Real.sqrt (C₂ * ν * T) := Real.abs_le_sqrt hbound
    _ = Real.sqrt C₂ / c₀ * ν := by
      rw [show C₂ * ν * T = C₂ * (ν / c₀) ^ 2 by rw [hTdef]; field_simp,
        Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (div_nonneg hν.le hc₀.le)]
      ring

end SiegelModularVarieties

