import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem iccEqRange {F : Type} [AddCommGroup F] (g : ℤ → F) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-n : ℤ) n, g j = g 0 + ∑ k ∈ Finset.range n, (g (k + 1) + g (-(k + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Finset.sum_Icc_succ_eq_add_endpoints, ih, Finset.sum_range_succ]
    abel

open Polynomial in
theorem eqOrNeEtaleCoordinates : GroundAvoidsCentersCondition_9 := by
  intro G hBallMembership_3 hPolynomialNodeIdentity hAnalyticAtLeMax hF L Ω F _ _ _ _ _ _ t hB Y b S M hM β a ha
  have hC := G.aevalEqAlgebraMap
  have hV := hM.toValuationAlgebraMapInjRedData
  rcases eq_or_ne a 0 with rfl | a0
  · exact ⟨0, 0, 0, 0, 1, by simp, by simp, EtaleCoordinates.oneInProof_3 hC hV β, by simp⟩
  have ga : ∀ γ, ContinuousOnPtsCondition b.1 (M.v γ.1) (M.par γ) := fun γ =>
    ((hPolynomialNodeIdentity L Ω F t hB Y b).2 S _ hV γ.1).2.2 _ (hM.par γ).1.2.1 fun l h => by
      have h1 := (hM.par γ).2.1
      rcases eq_or_ne l 0 with rfl | hl
      · rw [h, map_zero, PlaceImpl.valuationEqWithZero] at h1
        exact zero_ne_one h1
      · rw [h, hC.ratFunc _ _ _ l hl] at h1
        exact zero_ne_one h1
  have x0 := (ga β).lamNeZero
  obtain ⟨e, k, m, u, he, mvPolynomialInProof, hm, hu, singleIdentity, ho⟩ := hF L Ω F t hB Y b S M hM β a a0
  obtain ⟨p, hp⟩ : ∃ p : Polynomial Ω,
      m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = aeval (M.par β) p := by
    refine ⟨∏ ξ ∈ m.support, (X - C ξ) ^ (m ξ).toNat, ?_⟩
    rw [map_prod]
    refine Finset.prod_congr rfl fun ξ hξ => ?_
    obtain ⟨y, ⟨hy, rfl⟩, -⟩ := (hAnalyticAtLeMax L Ω F t hB Y b S M hM β).2.1 ξ (hm ξ hξ)
    rw [map_pow, map_sub, aeval_X, aeval_C, ← zpow_natCast,
      Int.toNat_of_nonneg (ho y hy ▸ (ha.1 y hy).resolve_left a0)]
  let c : ℤ → Ω := fun j => if k ≤ j then e * p.coeff (j - k).toNat else 0
  let n := k.natAbs + p.natDegree
  have z : ∀ j, k + p.natDegree < j → c j = 0 := fun j hj => by
    simp only [c, coeff_eq_zero_of_natDegree_lt (show p.natDegree < (j - k).toNat by omega), mul_zero, ite_self]
  have e1 : a = (∑ j ∈ Finset.Icc (-n : ℤ) n, c j • M.par β ^ j) * u := by
    rw [singleIdentity, hp, ← smul_mul_assoc, aeval_eq_sum_range, Finset.mul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_of_injOn (fun i : ℕ => k + i) (fun i _ j _ h => by simpa using h) (fun i hi => ?_)
      (fun j _ h => ?_) fun i _ => ?_
    · have := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr (by simp only [n]; omega)
    · rw [show c j = 0 from ?_, zero_smul]
      by_cases h1 : k ≤ j
      · exact z j (not_le.mp fun h2 => h ⟨(j - k).toNat, Finset.mem_range.mpr (by omega), by simp only; omega⟩)
      · exact if_neg h1
    · simp [c, zpow_add₀ x0, smul_smul]
  have valuationLePow : ∀ (w : Valuation F ℝ≥0) (y : F) (d : ℤ → Ω), ContinuousOnPtsCondition b.1 w y → w a ≤ 1 → w u = 1 →
      (∀ j, d j • y ^ j = c j • M.par β ^ j) → ∀ j, b.1 (d j) ≤ 1 := by
    intro w y d hy h1 h2 h3 j
    by_cases hj : j ∈ Finset.Icc (-n : ℤ) n
    · rw [e1, map_mul, h2, mul_one, ← Finset.sum_congr rfl fun j _ => h3 j, hBallMembership_3 L Ω F t hB Y b w y hy] at h1
      exact (Finset.le_sup (f := fun j => b.1 (d j)) hj).trans h1
    · have h4 := h3 j
      rw [Finset.mem_Icc] at hj
      rw [show c j = 0 from if h : k ≤ j then z j (by omega) else if_neg h, zero_smul] at h4
      simp [(smul_eq_zero.mp h4).resolve_right (zpow_ne_zero _ hy.lamNeZero)]
  have b1Impl := valuationLePow _ _ c (ga β) ha.2.1 (hu.2 β (.inl rfl)).1 fun _ => rfl
  obtain ⟨d, d1, d2⟩ : ∃ d : ℕ → Ω, (∀ i, b.1 (d i) ≤ 1) ∧
      ∀ i : ℕ, c (-(i + 1)) • M.par β ^ (-(i + 1) : ℤ) = d i • M.par (S.topInProof β) ^ (i + 1) := by
    by_cases hβ : β ∈ S.rangeBound
    · obtain ⟨r, -, -, hxy⟩ := (hM.par β).2.2 hβ
      have h : ∀ j, (c j * r ^ j) • (M.par (S.topInProof β))⁻¹ ^ j = c j • M.par β ^ j := fun j => by
        rw [mul_smul, Algebra.smul_def (r ^ j), map_zpow₀, ← mul_zpow, ← hxy, mul_inv_cancel_right₀ (ga _).lamNeZero]
      refine ⟨fun i => _, fun i => valuationLePow _ _ _ (ga _).fderivIdentity ha.2.2 hu.topEqOne_3 h (-(i + 1)), fun i => ?_⟩
      rw [← h, inv_zpow', neg_neg, ← Nat.cast_succ, zpow_natCast]
      rfl
    · refine ⟨0, by simp, fun i => ?_⟩
      rw [show c (-(i + 1)) = 0 from if_neg (by have := mvPolynomialInProof hβ; omega)]
      simp
  refine ⟨n, c 0, fun i => c (i + 1), d, u, b1Impl 0, fun i => ⟨b1Impl _, d1 i⟩, hu, ?_⟩
  rw [e1, iccEqRange, zpow_zero]
  simp only [d2]
  simp only [← Nat.cast_succ, zpow_natCast]

end Arithmetic.FunctionFieldCurves.LocalImpl
