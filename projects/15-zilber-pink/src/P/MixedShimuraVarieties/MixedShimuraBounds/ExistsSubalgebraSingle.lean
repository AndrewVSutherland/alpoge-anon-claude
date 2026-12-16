import P.MixedShimuraVarieties.LieAlgebraLifts.NatAbsLePow
import P.PureShimuraVarieties.SiegelSets.MemConnectedComponentInTop

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.OfNatLeMemConnectedComponentInTheory
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimuraBounds PureShimuraBounds.K
open PureShimuraBounds.SiegelSetBounds (castLeMatrix subringMonoMatrix)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : Dt}
theorem existsSubalgebraSingle (l1 : SiegelModularVarieties.coefficientNormImpl) (logLeMul : SiegelModularVarieties.ModelSequenceOfBlowupsCondition) (pt : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) {k : ℕ} (l : k ≤ R) (s : ContainsSpecialLinearImpl R) :
    ∃ (G : Dt) (ρ : MatrixMvPolynomialCondition G.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup k ℚ) (π : _), InjectiveLinearMapCondition G ρ π ∧ mvPowerSeries_3 G (A 74 R) ∧ ∀ i, subalgebraInProof_3 (A 74 R) (ρ (Pi.single i 1)) := by
  obtain ⟨n, n1, L, b, h, b1Impl, c1⟩ := arithmeticActionSubring.natAbsLePow_9 k
  obtain ⟨y, m, π, t⟩ := arithmeticActionSubring.existsRangeInclusion l1 logLeMul pt on h
  have : mulIdentity (sAImpl s) k 0 := ⟨l⟩
  obtain ⟨T, t0, t1, t2, t3Impl, univPiFinset⟩ : ∃ T, ContainsSpecialLinearImpl T ∧ (k + k) * (k + k) ≤ T ∧ 2 * (k + k) ^ 4 ≤ T ∧ k + k ≤ T ∧ A 65 T ≤ A 74 R :=
    ⟨(sAImpl s).mvPolynomialInProof_3 9, (sAImpl s).factorialBoundIdentity 9, subgroupEquivEval (sAImpl s) _ 9, subgroupEquivEval (sAImpl s) _ 9, subgroupEquivEval (sAImpl s) _ 9, (Function.iterate_add_apply (ack 6) 65 9 R).ge⟩
  have c : ∀ {x : ℤ} {Z : ℕ}, x.natAbs ≤ Z → |x| ≤ Z := fun h => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 h)
  obtain ⟨z, o, a⟩ := SiegelSetBounds.OfNatLeMemConnectedComponentInTheory.existsForAllDataSubmodule ⟨n, L, y, m⟩ t0 ⟨n1.trans t1, fun i j l => c ((c1 i j l).trans t2)⟩
  replace a := subringMonoMatrix a univPiFinset
  replace univPiFinset := (P.rBound_3 65 T).trans univPiFinset
  generalize A 74 R = Z at *
  exact ⟨⟨n, L, z, yMemPts o⟩, arithmeticActionSubring.rangeInclusion ℚ b, π, ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, (congrArg (Set.BijOn π _) (connectedComponentInEqPtsEq o)).mpr t.2.2.2.2.1, t.2.2.2.2.2⟩,
    ⟨t0.trans univPiFinset, ⟨n1.trans (t1.trans univPiFinset), fun i j l => c ((c1 i j l).trans (t2.trans univPiFinset))⟩, a⟩, fun i p q =>
      (congrArg (IsAlgebraicSubringCondition Z) (congrFun₂ (arithmeticActionSubring.rangeInclusionEqDerivation i) p q)).mpr (AckLeAckLtAckRightTheory.subringInProof_14 (c ((b1Impl i p q).trans (t3Impl.trans univPiFinset))) (P.starIdentity (t0.trans univPiFinset)))⟩
end MixedShimuraBounds.OfNatLeMemConnectedComponentInTheory
