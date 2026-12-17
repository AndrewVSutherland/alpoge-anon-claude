import P.AbcPolynomialMethod.ArtinHasseExponentials.DepConstantFamilyCondition
import P.AbcPolynomialMethod.GeneralPosition.DepEx

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry)

def ConstantFamilyComparisonConstant : Prop := DepConstantFamilyCondition → DepCardCondition_3 E.ConstantFamily.comparisonConstantDiagonal

def ArithmeticAllDegreesFormCondition_82 : Prop := PrimeNeZeroCondition_58 → DepConstantFamilyCondition_2 → DepConstantFamilyCondition

def DepPrimeCondition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n)),
  ModFibreTransportBotData ζ ξ κ l → IsUniformLocal (fun ω α => E α ω) → ∀ (σ : ℝ) (s : UltrafilterTendstoAtTopRepData),
    (G.UltrafilterTendstoAtTopRepData.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UltrafilterTendstoAtTopRepData.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt_2 ζ E σ) ∧
    (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt_2 ζ E σ) ∧
    relDep_2 ξ E (valuationDistinct_6 dep p) σ s = G.relDep s ζ E σ ∧
    ∀ (ω : ι → ℝ≥0) (γ : ℝ), (G.UltrafilterTendstoAtTopRepData.S dep s (V := ι → WittVectorSubfieldCarrier p) (.c ω γ)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UltrafilterTendstoAtTopRepData.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (G.prodGt_2 ζ E σ)

def DepPrimeCondition_3 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n))
  (d : CardSubMembershipCondition ζ κ (fIff dep) E) (P : IdealIndRenameBindData) (s : UltrafilterTendstoAtTopRepData) (σ : ℝ), ModFibreTransportBotData ζ ξ κ l → Nonempty (G.FamElimInrDepNilData dep) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → ∀ (z : ι → WittVectorSubfieldCarrier p) (T : Finset ι) (θ : ℝ),
    (G.UltrafilterTendstoAtTopRepData.S dep s (.t z T θ)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) =
      d.aMemIntermediateField.M P ⊓ subInProof_105 ξ E z T ((aevalEqZero_3 dep T).card * P.A - θ * P.N) ⊔ d.aMemIntermediateField.idealMvPowerSeries P

def DepPrimeCondition_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]
  (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : MatrixMvPolynomialMatrixZeroLocus p Ω (fIff dep) κ) (P : IdealIndRenameBindData) (D : ℕ) (m : distLeAdd X P D), PrimeDepCondition_14 →
  P.SubringLamCondition (fIff dep) κ → P.R + P.Δ + 3 ≤ p →
  ∃ (h : PrimeDepDepData p (dep := dep) m.a.T D P.N) (χ : (ι → WittVectorSubfieldCarrier p) → idealMvPowerSeries (PrimeFieldClosure p) dep),
    (∀ y, MvPolynomialConstantCoeffCondition h.π (χ y) y) ∧ ∀ x y, AlgebraMapDefsCondition D x y → MatrixValueZModIntCastData D m.a.T h.ϱ (χ y) x

def DepPrimeCondition_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n))
  (P : IdealIndRenameBindData) (s : Finset (ι → WittVectorSubfieldCarrier p)), PrimeSubfieldCondition_20 → PrimeNeZeroCondition_57 → p ≠ 2 → (∀ i, dep i ≤ n) →
  ModFibreTransportBotData ζ ξ κ l → IsUniformLocal (fun ω α => E α ω) → P.SubringLamCondition (fIff dep) κ →
  ∃ (d : CardSubMembershipCondition ζ κ (fIff dep) E) (D : ℕ) (m : distLeAdd d.aMemIntermediateField P D), ∀ y ∈ s, ∀ x, AlgebraMapDefsCondition D x y → ∀ T : Finset ι,
    (aevalEqZero_3 dep T).Nonempty → ∀ d' (a : ℝ), a ≤ ∑ β ∈ aevalEqZero_3 dep T, (P.A + P.Δ - 3 - WittCellGeometry.comapInProof p (fIff dep) D d' β) →
      (m.a.G.intermediateFieldGt {d'}).subInProof_3 (idealSpan m.a.T x) ≤
        m.lift (subInProof_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T a)

def DepPrimeCondition_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n))
  (d : CardSubMembershipCondition ζ κ (fIff dep) E) (P : IdealIndRenameBindData), PrimeNeZeroCondition_58 → ModFibreTransportBotData ζ ξ κ l → P.SubringLamCondition (fIff dep) κ →
  ∀ (z : ι → WittVectorSubfieldCarrier p) (T : Finset ι) (a : ℝ), (aevalEqZero_3 dep T).Nonempty →
    FiniteMassSubmoduleSystem.rank (d.aMemIntermediateField.M P ⊓ subInProof_105 ξ E z T a ⊔ d.aMemIntermediateField.idealMvPowerSeries P) =
      FiniteMassSubmoduleSystem.rank (d.aMemIntermediateField.M P ⊓ d.aMemIntermediateField.Y 0 (aevalIdentity_3 (aevalEqZero_3 dep T)) 0 a ⊔ d.aMemIntermediateField.idealMvPowerSeries P)

def DepPrimeCondition_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] (D : ℕ)
  (y : ι → WittVectorSubfieldCarrier p), ∃ x : elimInr dep → WittVectorSubfieldCarrier p, AlgebraMapDefsCondition D x y

def DepPrimeCondition_8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n))
  (P : IdealIndRenameBindData) (ok : P.SubringLamCondition (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (s : Finset (ι → WittVectorSubfieldCarrier p)), p ≠ 2 →
  (∀ i, dep i ≤ n) → ModFibreTransportBotData ζ ξ κ l → IsUniformLocal (fun ω α => E α ω) →
  ∃ (d : CardSubMembershipCondition ζ κ (fIff dep) E) (D : ℕ) (m : distLeAdd d.aMemIntermediateField P D) (h : PrimeDepDepData p (dep := dep) m.a.T D P.N), ∀ y ∈ s,
    ∀ T : Finset ι, (aevalEqZero_3 dep T).Nonempty →
      SubLenAevalIdentityDepData (G.depInProof_50 d ok hCutEqMin h) y T (subInProof_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y i)) T)

def ArithmeticAllDegreesFormCondition_81 : Prop := PrimeDepCondition_14 → PrimeSubfieldCondition_20 → PrimeNeZeroCondition_58 → PrimeNeZeroCondition_57 → DepPrimeCondition_7 →
  DepPrimeCondition_4 → DepPrimeCondition_2 → DepPrimeCondition_6 → DepPrimeCondition_8

def DepPrimeCondition_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime] [NeZero p]
  (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n) (κ : ℝ) (l : ℝ≥0) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n))
  (d : CardSubMembershipCondition ζ κ (fIff dep) E) (P : IdealIndRenameBindData) (ok : P.SubringLamCondition (fIff dep) κ) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (D : ℕ) (m : distLeAdd d.aMemIntermediateField P D)
  (h : PrimeDepDepData p (dep := dep) m.a.T D P.N) (s : UltrafilterTendstoAtTopRepData) (σ : ℝ) (k : ℕ) {V : Type} (y : V → ι → WittVectorSubfieldCarrier p) (a : IhCases ι V),
  DepPrimeCondition → DepPrimeCondition_3 → ModFibreTransportBotData ζ ξ κ l → (∀ i, 0 < dep i ∧ dep i ≤ n) →
  P.A = s.A * σ → P.N = s.N * σ → P.Δ = s.ε * P.N → a.SubringLamCondition k →
  (∀ v T θ, a = .t v T θ → (aevalEqZero_3 dep T).Nonempty → SubLenAevalIdentityDepData (G.depInProof_50 d ok hCutEqMin h) (y v) T
      (subInProof_105 ξ E (fun i => (WittVector.frobenius)^[dep i - 1] (y v i)) T)) →
  ExpAlgebraMapCondition (G.depInProof_50 d ok hCutEqMin h)
    ((G.UltrafilterTendstoAtTopRepData.S dep s (G.pointInProof (fun v i => (WittVector.frobenius)^[dep i - 1] (y v i)) a)).eval
      (subInProof_29 ξ E (valuationDistinct_6 dep p) σ)) (submoduleSubfield_13 p dep P.N y a)

def ArithmeticAllDegreesFormCondition_80 : Prop := DepPrimeCondition_8 → DepPrimeCondition → DepPrimeCondition_3 → DepPrimeCondition_5 → DepDepConditionCondition_5 → DepConstantFamilyCondition_2

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
