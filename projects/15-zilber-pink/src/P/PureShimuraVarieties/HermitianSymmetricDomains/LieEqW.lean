import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Dt} {y b : MatrixMvPolynomialCondition D.n ℝ} {w : MatrixMvPolynomialCondition D.n ℂ}

theorem iffMvPolynomialComapIdentity (h : y ∈ pts D.L) : D.natDegreeNeEval_2 y *ᵥ w = w ↔ D.ofRealIdentity_2 y *ᵥ w = I • w := ⟨fun e => by
  have := mvPolynomialInProof_6.wt (comapIdentity_5 h) (v := w) (comapIdentityIdentity_2 D y ▸ e :)
  rw [homogeneousComponentEqBind, smul_mulVec, ← Dt.ofRealIdentity_2] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.ofRealIdentity_2 y *ᵥ w, fun e => (continuousInProof_10 e).2⟩
theorem comapIdentityMulVecMulVecEq (h : y ∈ pts D.L) (e : D.pm y *ᵥ w = w) : D.ofRealIdentity_2 y *ᵥ w = -I • w := by
  have : homogeneousComponentEqBind D.L (comapIdentity y) *ᵥ D.pm y *ᵥ w = D.pm y *ᵥ w := by rw [mulVec_mulVec, comapIdentityIdentity_5, mulIdentity_212 (comapIdentity_5 h)]
  rw [e, homogeneousComponentEqBind, smul_mulVec, ← Dt.ofRealIdentity_2] at this
  linear_combination (norm := module) -I • this + I_mul_I • D.ofRealIdentity_2 y *ᵥ w
theorem lieEqW (e : D.ofRealIdentity_2 y *ᵥ w = -I • w) : PpImpl D.L y (fun i => (w i).re) ∧ Lie.xiImpl D.L y (fun i => (w i).re) = w := by
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = comapIdentity u + I • comapIdentity v := ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by
    simp [comapIdentity, mul_comm I]⟩
  rw [mulVec_add, mulVec_smul, comapIdentityIdentity_4, comapIdentityIdentity_4] at e
  have a : ad D.L ℝ y *ᵥ u = v := funext fun i => by simpa [comapIdentity] using congrArg re (congrFun e i)
  have c : ad D.L ℝ y *ᵥ v = -u := funext fun i => by simpa [comapIdentity] using congrArg im (congrFun e i)
  rw [show (fun i => ((comapIdentity u + I • comapIdentity v) i).re) = u from funext fun i => by simp [comapIdentity], iffMatrixAddMulVec, Lie.xiImpl, Lie.colIdentity, a]
  exact ⟨c, rfl⟩

end PureShimura.L
