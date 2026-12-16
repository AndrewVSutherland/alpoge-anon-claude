import P.SpecialClosureComplexity.HilbertFunctionBounds.TrueMinimal
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealIdentity
import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ReplaceNormAddLeOfLeTheory
open PureShimura ValInvImpTheory K Matrix
variable {D : Dt} {R b : ℕ}

theorem isPrincipalInProof (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem comapIdentityLeAdd (s : mvPowerSeries_3 D R) : ‖comapIdentity D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  obtain ⟨P, a, b, c, d⟩ := s.2.2 (i, ())
  exact (ForAllDataInProof.denIsIntegral R _ ⟨P, a, b, c, (Polynomial.aeval_algebraMap_apply ℂ (D.y₀ i) P).trans ((congrArg _ d).trans (map_zero _))⟩).1

set_option synthInstance.maxSize 9999 in
theorem mulEqOne_8 (s : mvPowerSeries_3 D R) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (h : MvPolynomialMatrixCondition ℂ R c.B) :
    ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * c.B = 1 ∧ ∀ i j, ‖G i j‖ ≤ A 35 R + 1 := by
  obtain ⟨F, hcoordEach, -⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  have : mulIdentity (sAImpl s.1) D.n 0 := ⟨s.2.1.1⟩
  have : mulIdentity (sAImpl s.1) c.N 0 := ⟨(isPrincipalInProof c).trans s.2.1.1⟩
  have : CsImpl ℂ (sAImpl s.1) c.B 0 := ⟨h⟩
  obtain ⟨G, submonoidInProof, G2⟩ := (SiegelSetBounds.ncardBound_3 (factorialBound (j := 30) s.1) (S := fun G : Matrix (Fin c.N) (Fin D.n) ℂ => G * c.B = 1) (subgroupEquivEval (sAImpl s.1) _ 30)
    (aMembership_2 (sAImpl s.1) 30) (x := LinearMap.toMatrix' F) (ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hcoordEach, one_mulVec])).1
  rw [addIdentity_4] at G2
  exact ⟨G, submonoidInProof, fun i j => (ForAllDataInProof.denIsIntegral _ _ (G2 (i, j, ()))).1⟩

theorem submonoidLeRfl (s : mvPowerSeries_3 D R) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (h : MvPolynomialMatrixCondition ℂ R c.B) (l : A 50 R ≤ b) : EvalGtCondition D b c := by
  have factorialBoundIdentity := s.1
  have n := s.2.1.1
  obtain ⟨G, submonoidInProof, G2⟩ := mulEqOne_8 s c h
  have : R ≤ R := le_rfl
  have : A 35 R ≤ A 35 R := le_rfl
  exact ofRealIdentity_21 c R.cast_nonneg (by positivity) (fun i j k => by exact_mod_cast s.2.1.2 i j k) (comapIdentityLeAdd s) submonoidInProof G2 rfl (by
    exact_mod_cast le_trans (show 200 * (D.n * (D.n * R * (D.n * (R + 1))) + D.n * (A 35 R + 1) + (R + 1)) ^ 4 ≤ A 50 R from by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity) l)

variable {F : ℕ → ℕ} (g : submoduleCompletion F)
include g
theorem leTransImpRight (h : SiegelSetBounds.MatrixIsHomogeneousCondition_2 F) : SubringLieCondition_4 F := fun D R b s l =>
  have := (J.idLeG g R).trans l
  singleSubmoduleIdentity (le_trans (by decide) (s.1.trans this)) (s.2.1.1.trans this) fun y m => ((h D R b s l).1 y m).imp_right (·.1)
theorem submoduleCard_18 : submoduleCard_17 (casesZero F) := fun _ R _ s l c h => submonoidLeRfl s c h.1 ((SiegelSetBounds.powBoundInProof_22 g R (i := 0) (k := 9)).trans (SiegelSetBounds.powBoundInProof_31 g l))
end PureShimuraBounds.ReplaceNormAddLeOfLeTheory
