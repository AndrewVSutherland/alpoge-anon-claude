module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ENNRealLeRel

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework
namespace TsubLeIffRightOfRealSubTheory

theorem eNNRealLeRel_7 {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : T.Sub ι}
    (hX : T.IsPure X) (hY : T.IsPure Y) (hYX : Y ≤ X) (t : Matrix κ ι ℤ) {q : ℝ} (hq : 0 ≤ q)
    (hK : X ⊓ SubmoduleSystem.Sub.comap t ⊥ ≤ Y ⊔ T.scale q X) :
    ENNReal.ofReal (q * (T.localRank X - T.localRank Y)) ≤ T.rel (X.map t) (Y.map t) := by
  rw [MeasuredSubmoduleSystem.relIdentity_32 T.toMeasuredSubmoduleSystem t hYX]
  refine le_trans ?_ (MeasuredSubmoduleSystem.relBound T.toMeasuredSubmoduleSystem X (sup_le le_sup_left hK))
  have hrel : ENNReal.ofReal (q * T.localRank X) ≤ T.rel X (Y ⊔ T.scale q X) + ENNReal.ofReal (q * T.localRank Y) := by
    rw [← PadicValIntPureTheory.relEqENNReal_5 hX hYX hq, ← T.toMeasuredSubmoduleSystem.rel_inf Y (T.scale q (T.o.pow ι)), hY.2.2 q hq, hY.relEqENNReal hq]
  have hrk : 0 ≤ q * T.localRank Y := mul_nonneg hq (by unfold ClosedSubmoduleSystem.localRank; exact ENNReal.toReal_nonneg)
  rw [mul_sub, ENNReal.ofReal_sub _ hrk]
  exact tsub_le_iff_right.2 hrel


theorem padicValIntBound_5 {A : ArithmeticGaussianGeometry} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq ι]
    [DecidableEq ι'] (ℓ : Nat.Primes) (ev : Matrix κ ι ℤ) (l l' : Matrix ι ι' ℤ) (u : ℤ) (hu : u ≠ 0)
    (s : Matrix ι' ι ℤ) (hs : s * (l - u • l') = 1) {S S' : A.M.Sub ι}
    (K : A.M.Sub ι') (extInProof_4 : S ≤ S') (himgImpl : ArithmeticGaussianGeometry.rationalImage ev S = ArithmeticGaussianGeometry.rationalImage ev S')
    (hkerImpl : ArithmeticGaussianGeometry.restrictedKernel ev S' = ArithmeticGaussianGeometry.rationalImage (l - u • l') K) (hl : ArithmeticGaussianGeometry.rationalImage l K ≤ S) (hl' : ArithmeticGaussianGeometry.rationalImage l' K ≤ S') :
    A.localImageDefectENNReal ℓ ev S' + (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (FiniteMassSubmoduleSystem.rank S' - FiniteMassSubmoduleSystem.rank S) ≤ A.localImageDefectENNReal ℓ ev S := by
  have hX := A.isPure_and_localRank_eq_rank ℓ S'
  have hY := A.isPure_and_localRank_eq_rank ℓ S
  have hK0 := (A.isPure_and_localRank_eq_rank ℓ K).1
  have hYX : A.realize ℓ S ≤ A.realize ℓ S' := (A.realize ℓ).monotone extInProof_4
  have hbkImpl : A.realize ℓ S' ⊓ SubmoduleSystem.Sub.comap ev ⊥ = (A.realize ℓ K).map (l - u • l') := by
    rw [← ArithmeticGaussianGeometry.submoduleSystemIdentity_4, hkerImpl, ArithmeticGaussianGeometry.grpOverIdentity_3 ℓ hs]
  have h1 : (A.realize ℓ K).map l ≤ A.realize ℓ S := (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone hl)
  have h2 : (A.realize ℓ K).map l' ≤ A.realize ℓ S' := (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone hl')
  have submoduleMatrix_8 : (A.realize ℓ K).map l' ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.map_mem_C _ _ hK0.1
  have hu0 : -u ≠ 0 := neg_ne_zero.2 hu
  have hvalImpl : padicValInt ℓ (-u) = padicValInt ℓ u := by simp [padicValInt]
  have h2' : (A.realize ℓ K).map ((-u) • l') ≤ (A.pl ℓ).T.scale (padicValInt ℓ u) (A.realize ℓ S') := by
    have hsmImpl : (-u) • l' = ((-u) • (1 : Matrix ι ι ℤ)) * l' := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hsmImpl, ← SubmoduleSystem.Sub.hIdentity, A.map_smul_eq_scale_padicValInt ℓ _ submoduleMatrix_8 _ hu0, hvalImpl]
    exact (ClosedSubmoduleSystem.monotoneInProof _ submoduleMatrix_8 hX.1.1).2 h2
  have hsplit : l - u • l' = l + (-u) • l' := by rw [neg_smul, sub_eq_add_neg]
  have hK : A.realize ℓ S' ⊓ SubmoduleSystem.Sub.comap ev ⊥ ≤ A.realize ℓ S ⊔ (A.pl ℓ).T.scale (padicValInt ℓ u) (A.realize ℓ S') := by
    rw [hbkImpl, hsplit]
    exact (PadicValIntPureTheory.addBound_21 _ _ _).trans (sup_le_sup h1 h2')
  have hmainImpl := eNNRealLeRel_7 hX.1 hY.1 hYX ev (Nat.cast_nonneg _) hK
  rw [hX.2, hY.2] at hmainImpl
  have hB : (A.realize ℓ S').map ev ≤ A.realize ℓ (S.map (intMatrixCast ℚ ev)) := by
    have := A.map_realize_le ℓ ev S'
    have e : S.map (intMatrixCast ℚ ev) = S'.map (intMatrixCast ℚ ev) := himgImpl
    rw [e]; exact this
  have hm : (A.realize ℓ S).map ev ≤ (A.realize ℓ S').map ev := SubmoduleSystem.Sub.monoIdentity ev hYX
  unfold ArithmeticGaussianGeometry.localImageDefectENNReal
  have hS : S'.map (intMatrixCast ℚ ev) = S.map (intMatrixCast ℚ ev) := himgImpl.symm
  rw [hS]
  have hch := MeasuredSubmoduleSystem.relIdentity_29 (A.pl ℓ).T.toMeasuredSubmoduleSystem (hm.trans hB) ((A.realize ℓ S').map ev)
  rw [sup_eq_left.2 hB, sup_eq_right.2 hm, inf_eq_right.2 hB, inf_eq_left.2 hm] at hch
  rw [hch]
  have hq : ENNReal.ofReal ((padicValInt ℓ u : ℝ) * (FiniteMassSubmoduleSystem.rank S' - FiniteMassSubmoduleSystem.rank S)) =
      (padicValInt ℓ u : ℝ≥0∞) * ENNReal.ofReal (FiniteMassSubmoduleSystem.rank S' - FiniteMassSubmoduleSystem.rank S) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [← hq]
  exact add_le_add_right hmainImpl _

end TsubLeIffRightOfRealSubTheory
end ZeroFreeHalfPlane.Field
