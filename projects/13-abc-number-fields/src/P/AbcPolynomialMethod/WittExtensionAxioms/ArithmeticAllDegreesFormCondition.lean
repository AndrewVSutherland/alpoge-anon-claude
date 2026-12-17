import P.AbcPolynomialMethod.WittExtensionAxioms.MatrixFinrankIdentity

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm RadialMetricAction

def PrimeSubfieldCondition_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] {m : ℕ} {Ω M : FiniteMassSubmoduleSystem.{0} (ResidueGeometry.PrimeFieldClosure p)} {κ : ℝ}
  (X : SubfieldActSubgroupZModModulesData m Ω κ) {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ), p ≠ 2 →
    ∃ c : ℝ, ∀ᶠ D in atTop, ∃ u : PrimeZModWittVectorStabData (n := m + 1) (fun z => (X.finsuppEqAdd z).map h) D c,
      ∀ ξ, u.U ξ = ofFnTorUnits (fun z => (X.finsuppEqAdd z).map h) D ξ

def PrimeNeZeroCondition_77 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n)
  (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) (d : CardSubMembershipCondition ζ κ j E)
  (D c : ℕ) (u : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D c),
    ∃ w : SubalgebraEndPolyMeasurableSetCell d.aMemIntermediateField D (Fintype.card σ * c), ∀ ξ, (w.U ξ).1 = univToList fun β => ((u β).U (ξ β)).1

def PrimeDepCondition_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → WittVectorSubfieldCarrier p), OrthonormalCondition (Matrix.of (G.finrankIdentity dep y fun α : G.matrixInProof_2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p)))

def PrimeNeZeroCondition_78 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n)
  (ξ : SubmoduleZModCarrier W n) (κ : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n))
  (y : ι → WittVectorSubfieldCarrier p) (hj : ∀ β : WittCoordinatePolynomials.elimInr dep, β.1.2 < n), BaseSubmoduleZModBotData ζ ξ κ → IsUniformLocal (fun ω α => E α ω) →
    OrthonormalCondition (Matrix.of (G.finrankIdentity dep y fun α : G.matrixInProof_2 dep => Pi.single α (1 : WittVectorSubfieldCarrier p))) →
    matrixFinrankIdentity ξ E y ∅ = 0 ∧ ∀ (β : WittCoordinatePolynomials.elimInr dep) (T : Finset (WittCoordinatePolynomials.elimInr dep)), β ∉ T →
      matrixFinrankIdentity ξ E y (insert β T) =
        ξ E (matrixInProof_177 β (y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1) ⊞₂ matrixFinrankIdentity ξ E y T

def PrimeNeZeroCondition_79 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (κ : ℝ)
  {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → MixedSampleSpace → ZMod (p ^ n)) (d : CardSubMembershipCondition ζ κ j E) (D : ℕ)
  (c : ℝ) (u : ∀ β, PrimeZModWittVectorStabData (d.prodIdentity_5 β) D c) (ξ : WittCoordinatePolynomials.Pt p σ (intermediateFieldAlgebraicClosure p)) (t : σ → W.M.F) (cone : Finset σ → W.M.F)
  (ε : ℝ), cone ∅ = 0 → (∀ β T, β ∉ T → cone (insert β T) = t β ⊞₂ cone T) →
    (∀ β, LocSubmoduleCondition_2 ((u β).U (ξ β)).1 (d.prodIdentity_5 β 0).up (t β) ε) →
    ∀ T, LocSubmoduleCondition_2 (univToList fun β => ((u β).U (ξ β)).1) (fractionRingSubring ζ j E 0 (aevalIdentity_3 T) 0) (cone T) (T.card * ε)

def ArithmeticAllDegreesFormCondition_84 : Prop :=
  PrimeSubfieldCondition_29 → PrimeNeZeroCondition_77 → PrimeDepCondition_16 → PrimeNeZeroCondition_78 → PrimeNeZeroCondition_79 → PrimeNeZeroCondition_57

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
