import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.UncountableBaseFields.FinSuccEquivOver

set_option autoImplicit false
noncomputable section
namespace UniformPoints.PowLePowRightPowLePowLeftTheory
open MvPolynomial Set

theorem uniformPointsCardCondition (pderivGt : UniformPoints.MvPolynomialCardCondition) (uniformPoints_13 : UniformPoints.IsAlgClosedMvPolynomialCondition_3) (matrixInProof_23 : SmoothHypersurfaces.EffectiveFormImpl.PrimrecFactorialCondition) : UniformPoints.CardCondition_49 := by
  rintro ⟨c, cc, hc⟩ uniformPoints_60 ⟨B, cBImpl, hB⟩
  obtain ⟨R, matrixInProof_11, hR⟩ := pderivGt
  have c1 : Computable fun s => (s + 1) * (c s + 1) := ((matrixInProof_23 _ _).2 Computable.succ (Computable.succ.comp cc)).2.1
  refine ⟨fun s => B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1))), cBImpl.comp ((matrixInProof_23 _ _).2 c1 (matrixInProof_11.comp c1)).1, ?_⟩
  rintro s K _ _ - n evalEqOne z D l u n0 isHomogeneousIdentity top ⟨P, P0, Ps, MatrixRootCondition⟩ ⟨analyticAtInProof, u0, isUnitDet_2, existsAnalyticAtMulPos⟩ normedFieldEqNorm
  obtain ⟨χ, ir, hENNRealIdentity_7, id⟩ := gen uniformPoints_13 isHomogeneousIdentity.tb.1 P0 MatrixRootCondition
  obtain ⟨b, toAffinePoint, submoduleInProof_2⟩ := hc s n evalEqOne χ (hENNRealIdentity_7.trans Ps) ir
  obtain ⟨M, ArithmeticActionDenCondition, A, dA, smImpl, inlEqPow, φ, toOverBaseChange, hφ⟩ := uniformPoints_60 K n b z χ id submoduleInProof_2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (s + 1) * (c s + 1) := ⟨_, rfl⟩
  have t1 : s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have t2 : c s + 1 ≤ τ := hτ ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have t3Impl : s * (c s + 1) ≤ τ := hτ ▸ Nat.mul_le_mul_right _ (Nat.le_succ s)
  have univPiFinset : b * (n + 1) ≤ τ := hτ ▸ (Nat.mul_comm _ _).trans_le (Nat.mul_le_mul (Nat.succ_le_succ evalEqOne) (toAffinePoint.trans (Nat.le_succ _)))
  have A0Impl : aeval z (A 0) ≠ 0 := fun e => (smImpl 0).1 (div_eq_zero_iff.2 (.inl e))
  have hHasFDerivAtContinuousLinear : ∀ i, (A i).totalDegree ≤ c s + 1 := fun i => (dA i).trans (by omega)
  have r := hR τ ℂ (n + 1) (by omega) _ K z (fun i => if h : i.1 < M + 1 then A ⟨i, h⟩ else 0) (A 0) ⟨{χ}, fun Q q => (mem_singleton_iff.1 q).symm ▸ by omega, rfl⟩ (spanBound id)
    (fun i => by
      split_ifs
      · exact (hHasFDerivAtContinuousLinear _).trans t2
      · exact totalDegree_zero.trans_le (Nat.zero_le _)) ((hHasFDerivAtContinuousLinear _).trans t2)
  show l ≤ B ((s + 1) * (c s + 1) + R ((s + 1) * (c s + 1)))
  rw [← hτ]
  refine (Nat.le_mul_of_pos_right l (Nat.succ_pos (c s))).trans (hB (τ + R τ) ℂ K isHomogeneousIdentity.fg (Fin n) _ D isHomogeneousIdentity inferInstance ⟨⟨0, n0⟩⟩ (M + 1) (by omega) _ (l * (c s + 1))
    (aeval z (A 0) * u ^ (c s + 1)) ⟨0, div_self A0Impl⟩ (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 inlEqPow)))) smImpl
    (rel r (Nat.le_add_left _ _) (range_subset_iff.2 fun i => ⟨⟨i, by omega⟩, by simp only [i.2, dif_pos]⟩) (by rw [Fintype.card_fin, Fintype.card_fin]; omega))
    ⟨Nat.mul_pos analyticAtInProof (Nat.succ_pos _), mul_ne_zero A0Impl (pow_ne_zero _ u0), valuationLtOne isUnitDet_2 _ _ fun O o => isHomogeneousEqEval o z hHasFDerivAtContinuousLinear (hHasFDerivAtContinuousLinear 0), fun j j0Impl => ?_⟩ fun m m0 => ?_)
  · rw [mul_assoc]
    refine (existsAnalyticAtMulPos _ (Nat.mul_pos (Nat.succ_pos _) j0Impl)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (t3Impl.trans (Nat.le_add_right _ _))
  · obtain ⟨g, g0Impl, hg⟩ := normedFieldEqNorm trivial m m0
    have := valuationLtOne hg (φ ^ (n + 1)) 1 (w' := fun O => UniformBounds.ht (fun i => aeval z (A i) / aeval z (A 0)) O ^ (τ + R τ)) fun O o => by
      rw [pow_one, map_pow, ← mul_pow]
      refine (pow_le_pow_left' (hφ O o) _).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right' (ackMembership _ O) (univPiFinset.trans (Nat.le_add_right _ _))
    rw [mul_one] at this
    exact ⟨_, mul_ne_zero (pow_ne_zero _ toOverBaseChange) (pow_ne_zero _ g0Impl), this⟩
end UniformPoints.PowLePowRightPowLePowLeftTheory
