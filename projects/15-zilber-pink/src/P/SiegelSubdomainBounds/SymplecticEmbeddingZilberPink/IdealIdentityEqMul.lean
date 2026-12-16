import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
open Matrix Complex SubdomainZilberPink SubdomainZilberPink.ColIdentityBallData SymplecticEmbeddingZilberPink.B
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity submoduleInProof_2 normLeSingle SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition matrixInProof_17 SubSubmoduleCondition submoduleSubmodule)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

theorem castEqToC (x : Fin n → ℝ) : (ad L ℝ x).map ofReal = ad L ℂ fun i => x i := by
  ext p q; simp [ad, Matrix.sum_apply]

theorem ofRealIdentity_11 {γ : GL (Fin n) ℤ} (h : ArithmeticActionCondition_2 L J₀ γ) {x : Fin n → ℝ} {F : FrameMatrix L J₀} (f : IsFrame L J₀ x F) :
    IsFrame L J₀ (PureShimura.arithmeticAction γ x) (idealIdentity ℂ γ * of F :) := by
  refine ⟨h.2.subset ⟨x, f.1, rfl⟩, ?_, (rank_mul_eq_right_of_isUnit_det (idealIdentity ℂ γ) (of F)
    (isUnit_det_of_right_inverse (idealIdentityIdentity γ).1)).trans f.2.2⟩
  show (ad L ℝ (PureShimura.arithmeticAction γ x)).map ofReal * (idealIdentity ℂ γ * of F) = I • (idealIdentity ℂ γ * of F)
  rw [castEqToC, show (fun i => ((PureShimura.arithmeticAction γ x i : ℝ) : ℂ)) = idealIdentity ℂ γ *ᵥ fun i => (x i : ℂ) from
    funext fun i => by simp [PureShimura.arithmeticAction, mulVec, dotProduct], ← Matrix.mul_assoc, ← idealIdentityIdentity_3 h, Matrix.mul_assoc, ← castEqToC, f.2.1,
    Matrix.mul_smul]

theorem consSpace {x : Fin n → ℝ} {F : FrameMatrix L J₀} (f : IsFrame L J₀ x F) {u : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ}
    (h : u.det ≠ 0) : IsFrame L J₀ x (of F * u :) := by
  refine ⟨f.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) h.isUnit).trans f.2.2⟩
  show (ad L ℝ x).map ofReal * (of F * u) = I • (of F * u)
  rw [← Matrix.mul_assoc, f.2.1, Matrix.smul_mul]

theorem equivEqZero {k : ℕ} {F : Matrix (Fin n) (Fin k) ℂ} (h : F.rank = k) {u v : Matrix (Fin k) (Fin k) ℂ}
    (e : F * u = F * v) : u = v := by
  have a := F.mulVecLin.finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ F.mulVecLin.range = k from h, Module.finrank_fin_fun] at a
  have b := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (show Module.finrank ℂ F.mulVecLin.ker = 0 by omega))
  exact mvPolynomialIdentity_4 fun x y => congrArg _ (b (show F *ᵥ u *ᵥ y = F *ᵥ v *ᵥ y by rw [mulVec_mulVec, mulVec_mulVec, e]))

theorem cardEqT {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    ‖((F * u)ᴴ * isKillingDistinct L ℂ * (F * u)).det‖ = ‖u.det‖ ^ 2 * ‖(Fᴴ * isKillingDistinct L ℂ * F).det‖ := by
  rw [show (F * u)ᴴ * isKillingDistinct L ℂ * (F * u) = uᴴ * (Fᴴ * isKillingDistinct L ℂ * F) * u by
    simp only [conjTranspose_mul, Matrix.mul_assoc], det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
  ring

theorem idealIdentityEqMul {γ : GL (Fin n) ℤ} (h : ArithmeticActionCondition_2 L J₀ γ) {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) :
    (idealIdentity ℂ γ * F)ᴴ * isKillingDistinct L ℂ * (idealIdentity ℂ γ * F) = Fᴴ * isKillingDistinct L ℂ * F := by
  conv_rhs => rw [← idealIdentityIdentity_4 h]
  rw [conjTranspose_mul, show (idealIdentity ℂ γ)ᴴ = (idealIdentity ℂ γ)ᵀ from Matrix.ext fun i j => by simp]
  simp only [Matrix.mul_assoc]

end SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
