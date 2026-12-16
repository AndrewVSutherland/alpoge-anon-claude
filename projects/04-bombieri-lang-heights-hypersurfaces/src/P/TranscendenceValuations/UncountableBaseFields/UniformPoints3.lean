import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
import P.TranscendenceValuations.CurvePlaces.Box
import P.TranscendenceValuations.ValuationHeightBounds.MvPolynomialMemP
set_option autoImplicit false
namespace UniformPoints.ValueGroupValuationLeOneIffTheory.W
open UniformPoints.W UniformBounds

theorem uniformPoints_69 (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) : UniformPoints.W.SubmoduleCardCondition_14 := by
  refine ⟨fun s => (s + 1) * ((s * (s + 1)) ^ s + 1), fun s => Bd.mono (j := 5) (.mul (.succImpl .subInProof_2) (.succImpl (.pow (.mul .subInProof_2 (.succImpl .subInProof_2)) .subInProof_2))), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity ι _ x top hs l u ⟨_, u0, valuationLtOne, integralIdentity⟩ t _ w hw dep
  obtain ⟨A, A0Impl, d, e⟩ := sMemEval (n := Fintype.card σ) (s := s) x top (by rw [← isHomogeneousIdentity.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]) (fun b b0Impl =>
    ⟨ratFuncSubmodule D (l * b), u ^ b, pow_ne_zero _ u0, (uniformBounds_3 k K fg σ z D isHomogeneousIdentity _).1, integralIdentity b b0Impl, fun τ _ y a hy ha => submoduleIff_5.2 fun O hO => by
      have b1Impl := (UniformPoints.ValueGroupValuationLeOneIffTheory.heightLogHeight (b := x) (O := O)).1 le_rfl
      rw [mul_comm l, mul_comm (u ^ b)]
      refine ((valuationLtOne O hO).pow b).smul ?_
      rw [inv_pow, mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans_le b1Impl.1) _), one_mul, map_prod]
      refine (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left₀ zero_le (UniformPoints.ValueGroupValuationLeOneIffTheory.valuationBound_58 O hO.2 b1Impl.2 (hy i)) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ b1Impl.1 ha⟩) w hw dep
  refine ⟨A, A0Impl, d.trans (Nat.mul_le_mul (by omega) (Nat.succ_le_succ ?_)), e⟩
  rcases Nat.eq_zero_or_pos s with rfl | p
  · rw [Nat.le_zero.1 hs]
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _).trans (Nat.pow_le_pow_right (Nat.mul_pos p s.succ_pos) hs)

end UniformPoints.ValueGroupValuationLeOneIffTheory.W
