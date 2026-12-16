module
public import P.GaloisPrimeEstimates.WitnessContexts.Submodule
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.ResidueVariableParts.Submodule
public import P.RationalPointApproximation.StepIntegrals.MatrixBound
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MemConsSelfFoldrConsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane

theorem valueEqZero_651 {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, MixedSampleSpace → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (normLeBoundedContinuousFunction W Z t).firstMoment = 0 := by
  have key : ∀ l : List W.M.F, (∀ x ∈ l, x.firstMoment = 0) → (l.foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using L2Filtration.valueEqZero_6
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, L2Filtration.addIdentity, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold normLeBoundedContinuousFunction boxSum
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [L2Filtration.mulIdentity_2, ZeroFreeHalfPlane.valueEqZero_44 W (hL j), mul_zero]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MemConsSelfFoldrConsTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisLetITheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem valuationSubringBound (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {κ : Type} [Fintype κ] [DecidableEq κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (hX : IsUniformLocal fun o α => X α o) (y : w.W.M.F) (s t : κ → ℝ≥0) (valuationSubringInProof_6 : ℝ≥0)
    (hst : s = valuationSubringInProof_6 • t) :
    (w.surjectiveIffValuation p).b y ((w.surjectiveIffValuation p).isUnitIffEval (submoduleInProof_115 w p X s)) ≤
      valuationSubringInProof_6 * conePairing (w.resInProof p y) (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (X α)) t) + 2 * radius y.shiftByNegFirstMoment := by
  have hU := iffCardSubmoduleIndep.mp hX
  have hL : ∀ α, Loc (submoduleInProof_48 p (X α)) := fun α => (hU.1 α).1.comp fun x => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) x)
  have hC : MutuallyIndependent fun α => submoduleInProof_48 p (X α) := locLocGt hU.2 fun _ x => p.1.ι (lieLeNorm (w.linearIndependentMemSubmodule 1) x)
  have hs : submoduleInProof_115 w p X s = valuationSubringInProof_6 • submoduleInProof_115 w p X t := by
    rw [hst]
    exact spanIdentitySmulApplyEq w.W valuationSubringInProof_6 t
  have hred : w.resInProof p (submoduleInProof_115 w p X t) = normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (X α)) t :=
    resIdentity_21 w p hC hL t
  have hm : (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (X α)) t).firstMoment = 0 :=
    MemConsSelfFoldrConsTheory.valueEqZero_651 _ hL t
  have hENNRealGt : ArithmeticProofFramework.totalRank ((w.A.res p.1.P).M.Sub Unit) = 1 := FiniteMassSubmoduleSystem.matrixEqRange.trans (w.A.res p.1.P).mass
  rw [hs]
  refine (ZeroFreeHalfPlane.Field.PairCondition.matrixBound_21 (w.res p) y (submoduleInProof_115 w p X t) valuationSubringInProof_6).trans (le_of_eq ?_)
  change valuationSubringInProof_6 * conePairing (w.resInProof p y).shiftByNegFirstMoment (w.resInProof p (submoduleInProof_115 w p X t)).shiftByNegFirstMoment + 2 * radius y.shiftByNegFirstMoment = _
  rw [hred, L2Filtration.matrixIdentity_23 hENNRealGt, hm, mul_zero, sub_zero]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisLetITheory
