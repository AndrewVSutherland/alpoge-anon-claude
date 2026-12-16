import P.PureShimuraBounds.ZariskiClosureBounds.ContainsSpecialLinearDetCondition
import P.PureShimuraBounds.ZariskiClosureBounds.IterateAddApplySubmatrix
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries
open Matrix PureShimuraBounds PureShimuraBounds.AckLeAckLtAckRightTheory

theorem detInProof_15 (R n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) (b : ContainsSpecialLinearImpl R) (c : n ≤ R) (h : ∀ i j, IsAlgebraicSubringCondition R (P i j)) :
    IsAlgebraicSubringCondition (A 9 R) P.det⁻¹ ∧ ∀ i j, IsAlgebraicSubringCondition (A 9 R) (P⁻¹ i j) := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have c' : Fintype.card (Fin n) ≤ R := by simpa using c
  have hd : IsAlgebraicSubringCondition (finrankEqSubmodule^[12] R) P.det := PureShimuraBounds.K.dualNumber.submoduleDet t c' h
  have hadj : ∀ i j, IsAlgebraicSubringCondition (finrankEqSubmodule^[12] R) (P.adjugate i j) := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine PureShimuraBounds.K.dualNumber.submoduleDet t c' fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · simpa using subringInProof_14 (K := ℂ) (c := 1) (R := R) (by norm_num; omega) (by omega)
      · simpa using subringInProof_14 (K := ℂ) (c := 0) (R := R) (by norm_num) (by omega)
    · exact h _ _
  have up : finrankEqSubmodule^[16] R ≤ A 9 R := (powBoundUnfold b).trans (monotoneInProof_5 (by norm_num) R)
  have up' : finrankEqSubmodule^[12] R ≤ A 9 R := (powBoundInProof_27 (by norm_num) R).trans up
  refine ⟨PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono (PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.subringFderivIdentity hd) up', fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have m := subringCard_2 (PureShimuraBounds.K.OptMemAlgebraicClosureIffTheory.subringFderivIdentity hd) (hadj i j) (t.trans (xLePow_2 12 R))
  rw [← Function.iterate_add_apply] at m
  exact PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono m up

theorem detInProof_10 : ContainsSpecialLinearDetCondition := fun R n P b c h => detInProof_15 R n P b c h

end PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries
