import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleFieldHscalarCondition
import P.PureShimuraVarieties.GaloisActionOnPoints.EvalEqProdRootsGrw
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.PureShimuraVarieties.SiegelSets.BijLie
import P.PureShimuraVarieties.HermitianSymmetricDomains.CenterInvariant
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.submonoidCondition
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT)
open NormedSpace (exp)
variable {D : Dt} {g g' : FlipCondition D.n ℝ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem rangeLeStar : N.NumberFieldSubmoduleCondition := N.MatchScalarsInterMemTheory.fixedFieldMemIcc continuousContinuous comapIdentityConnectedComponentIn
theorem ofRealIdentity_16 (g g' : FlipCondition D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem ofRealEqOne_2 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← ofRealIdentity_16, e]; exact Matrix.map_one _ ofReal_zero ofReal_one
theorem ofRealInProof (a : IsUnitCondition D g) : IsUnitCondition D (g.map ofReal) := by
  refine ⟨isUnit_det_of_right_inverse (ofRealEqOne_2 (mul_nonsing_inv g a.1)), fun x => ?_⟩
  have h1 : ∀ v, g.map ofReal * ad D.L ℂ (comapIdentity v) = ad D.L ℂ (g.map ofReal *ᵥ comapIdentity v) * g.map ofReal := fun v => by
    rw [← comapIdentityEqOfReal, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, ← ofRealIdentity_16, ← ofRealIdentity_16, a.2]
  rw [show x = comapIdentity (fun i => (x i).re) + I • comapIdentity fun i => (x i).im from funext fun i => by simp [comapIdentity, mul_comm I]]
  simp only [mulVec_add, mulVec_smul, addIdentity_2, matrixMapSmulEq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]
theorem ofRealInProof_2 (a : StarCastGtCondition D g) (hy : y ∈ D.X) : ComapIdentitySubmoduleCondition D (g.map ofReal) y (g *ᵥ y) :=
  ⟨a.2 y hy, by rw [comapIdentityEqOfReal, sub_self, mulVec_zero]⟩
theorem detMulMulVecMulVec (h : StarCastGtCondition D g) (h' : StarCastGtCondition D g') : StarCastGtCondition D (g * g') :=
  ⟨N.AddEqOfEqSubTransposePowTheory.mulAssocMulNonsingInvCancelLeft h.1 h'.1, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem mulIdentity_64 (hy : y ∈ D.X) : ∃ g g', StarCastGtCondition D g ∧ StarCastGtCondition D g' ∧ g * g' = 1 ∧ g *ᵥ D.y₀ = y := by
  obtain ⟨Y, -, -, e⟩ := (lieInProof_3 _ D.L _ D.mem).2.2.2.2.2.1 y hy
  exact ⟨_, _, expMembership_2 D Y, expMembership_2 D (-Y), by rw [matrixMapNegEq]; exact expEqOne_2 _, e.symm⟩
theorem idealIdentity_7 {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : StarCastGtCondition D (idealIdentity ℝ γ) :=
  ⟨⟨isUnit_det_of_right_inverse (idealIdentityIdentity γ).1, idealIdentityIdentity_3 h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩
theorem idealIdentity_28 {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : StarCastGtCondition D (idealIdentity ℝ γ⁻¹) :=
  inv_eq_right_inv (idealIdentityIdentity (R := ℝ) γ).1 ▸ AutomorphicForms.P.fderivIdentityMulNonsingInv (idealIdentity_7 h)
theorem mulIdentity_309 {G G' : FlipCondition D.n ℂ} (a : IsUnitCondition D G) (e : G * G' = 1) (Z : MatrixMvPolynomialCondition D.n ℂ) : D.e2 (G *ᵥ Z) = G * (D.e2 Z * G') := by
  have e' := mul_eq_one_comm.1 e
  rw [Dt.e2, Dt.e2, MvPolynomialIsHomogeneousCondition.singleIdentity_3 a.2 e]
  simp only [sq, mul_add, add_mul, one_mul, e, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc G' G, e', one_mul]
theorem sumLeMul_2 {n : ℕ} {M : FlipCondition n ℝ} {K : ℝ} (h : ∀ i j, |M i j| ≤ K) (v : MatrixMvPolynomialCondition n ℝ) (i : Fin n) : |(M *ᵥ v) i| ≤ n * (K * ‖v‖) := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => |M i k * v k|) (K * ‖v‖) fun k _ => by
    rw [abs_mul]
    exact mul_le_mul (h i k) (norm_le_pi_norm v k) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Finset.abs_sum_le_sum_abs (fun k => M i k * v k) Finset.univ).trans this
theorem arithmeticActionIdentity_31 {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {M : ℕ} (hb : D.Base M θ 𝒯) (hy : y ∈ D.X)
    {γ : memPts D.n} (h : γ ∈ D.subMembership M) : H.castSubsemiringDep D θ 𝒯 (arithmeticAction γ y) = H.castSubsemiringDep D θ 𝒯 y := by
  obtain ⟨s, s0, e⟩ := (hb.sep y hy _ (MonodromyFramework.AlgImpl.arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg h) hy)).2 ⟨γ, h, rfl⟩
  simp only [H.castSubsemiringDep, e, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

end PureShimura.Z.submonoidCondition
