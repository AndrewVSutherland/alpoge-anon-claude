import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.MaxLeFinitePlace
import P.PureShimuraBounds.EffectiveWitnesses.ValuationLePow
import P.PureShimuraBounds.ZariskiClosureBounds.AddNotMemInsert

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.TopHidingTheory.Q
open Matrix PureShimura PureShimura.L
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)

variable {B j R : ℕ} {q : ℚ}
theorem unfoldLogHeightEq (h : matrixInProof_38 B q) : matrixInProof_38 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem heightLeMul {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, matrixInProof_38 B (f i)) : matrixInProof_38 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact matrixInProof_264 (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : ContainsSpecialLinearImpl R) (l : Fintype.card κ ≤ R) (h : ProjectiveVarietiesCondition_4 j R M)
include g l h
theorem subgroupDet : subgroupInProof_24 (j + 5) R M.det := by
  rw [det_apply]
  refine subgroupInProof_24.mprInProof g (Fintype.card_perm (α := κ) ▸ (Le.subInProof_2 l).primrecGtFactorial) fun σ => ?_
  have : subgroupInProof_24 (j + 2) R (∏ i, M (σ i) i) := ⟨_, heightLeMul _ fun i => (h _ i).matrixAckMembership g, Le.pow (fun _ => le_rfl) (.subInProof_2 l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.existsCharZeroIsAlgClosed
theorem invDefInverseEqInv : ProjectiveVarietiesCondition_4 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine ProjectiveVarietiesCondition_4.smul ((subgroupDet g l h).imp fun _ a => ⟨unfoldLogHeightEq a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ subgroupDet g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [subgroupInProof_24.ackMembership, subgroupInProof_24.computableGt_2 False subgroupInProof_24.ackMembership, h u v]
end
theorem natDegreeNeEval : PureShimura.MulLeftRightNsmulMemTheory.MatrixContainsSpecialLinearCondition_4 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := cardEqA A
  have m : ∀ j, ProjectiveVarietiesCondition_4 j R (A.submatrix id f) := fun j x y => .subInProof_2 (h _ _) le_rfl
  have t : ∀ j, ProjectiveVarietiesCondition_4 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => subgroupInProof_24.polynomialIdentity_2 (k := 0) g (ProjectiveVarietiesCondition_4.mul g (l.trans lb) (ProjectiveVarietiesCondition_4.mul g (l.trans lb) (fun x y => ProjectiveVarietiesCondition_4.ackMembership x (f y))
    (invDefInverseEqInv g (l.trans lb) (ProjectiveVarietiesCondition_4.mul g la (t 0) (m 0)))) (t _) x y)⟩
end PureShimuraBounds.B.TopHidingTheory.Q
