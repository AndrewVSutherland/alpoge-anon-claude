import P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticComparisonConstant2
import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.E.ConstantFamily
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry)

section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def AlgebraMapDefsCondition (D : ℕ) (x : elimInr dep → WittVectorSubfieldCarrier p) (y : ι → WittVectorSubfieldCarrier p) : Prop :=
  ∀ β : elimInr dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)

def MvPolynomialConstantCoeffCondition (π : ∀ N : ℝ, idealMvPowerSeries (PrimeFieldClosure p) dep →ₗ[PrimeFieldClosure p] DualSubmoduleDepCarrier p dep (PrimeFieldClosure p) N) (e : idealMvPowerSeries (PrimeFieldClosure p) dep) (y : ι → WittVectorSubfieldCarrier p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((submoduleDep_10 p dep (PrimeFieldClosure p) (valuationLtOne_2 T) θ).map (LinearMap.mulLeft (PrimeFieldClosure p) e)).map (π N) =
      natDegreeEqPolynomial p dep (PrimeFieldClosure p) N (submoduleDep_4 dep (PrimeFieldClosure p) y (valuationLtOne_2 T) θ)

def MatrixValueZModIntCastData {A : Type} [Ring A] [Algebra (PrimeFieldClosure p) A] (D : ℕ) (t : ProjectiveVarietiesCondition (WittCoordinatePolynomials.elimInrDep dep) →₀ A)
    (ϱ : idealMvPowerSeries (PrimeFieldClosure p) dep →ₐ[PrimeFieldClosure p] A) (e : idealMvPowerSeries (PrimeFieldClosure p) dep) (x : elimInr dep → WittVectorSubfieldCarrier p) : Prop :=
  ∃ J ∈ iteratedPreimage p (PrimeFieldClosure p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ iteratedPreimage p (PrimeFieldClosure p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra

def PrimeDepCondition_14 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → WittVectorSubfieldCarrier p) → idealMvPowerSeries (PrimeFieldClosure p) dep, DepSurjSurjectiveDepData p dep (PrimeFieldClosure p) π e ∧ (∀ y, MvPolynomialConstantCoeffCondition π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (PrimeFieldClosure p) A] (D : ℕ) (t : ProjectiveVarietiesCondition (WittCoordinatePolynomials.elimInrDep dep) →₀ A), SubmoduleFinrankBoundCondition p (PrimeFieldClosure p) t →
      (∀ I (β : elimInr dep), p ^ (D + β.1.2 + 1) ≤ mapDomainEqDegree p I β → t I = 0) →
      ∃ ϱ ν, Lift p (PrimeFieldClosure p) D t e ϱ ν ∧ ∀ x y, AlgebraMapDefsCondition D x y → MatrixValueZModIntCastData D t ϱ (χ y) x

def PrimeSubfieldCondition_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData), P.SubringLamCondition j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : SubalgebraEndPolyMeasurableSetCell X D c,
    ∃ m : distLeAdd X P D, ∀ (x : B → WittVectorSubfieldCarrier p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (aevalIdentity_3 T) 0 a).subInProof_3 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - WittCellGeometry.comapInProof p j D d β) → (m.a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan m.a.T x) ≤ m.lift (Y a)

section PrimeDepDepthDepData
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SubringGenEvalCanData dep)
structure SubLenAevalIdentityDepData (y : ι → WittVectorSubfieldCarrier S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, FiniteMassSubmoduleSystem.rank (S.X.M S.P ⊓ Y a ⊔ S.X.idealMvPowerSeries S.P) = FiniteMassSubmoduleSystem.rank (S.X.M S.P ⊓ S.X.Y 0 (aevalIdentity_3 (aevalEqZero_3 dep T)) 0 a ⊔ S.X.idealMvPowerSeries S.P)
  move : ∃ (x : elimInr dep → WittVectorSubfieldCarrier S.p) (e : idealMvPowerSeries (PrimeFieldClosure S.p) dep), MvPolynomialConstantCoeffCondition S.h.π e y ∧ MatrixValueZModIntCastData S.ddImpl S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ aevalEqZero_3 dep T, (S.P.A + S.P.Δ - 3 - WittCellGeometry.comapInProof S.p (fIff dep) S.ddImpl d β) →
      (S.m.a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan S.m.a.T x) ≤ S.m.lift (Y a)
def ExpAlgebraMapCondition (Z : S.Ω.Sub Unit) (b : Submodule (PrimeFieldClosure S.p) (DualSubmoduleDepCarrier S.p dep (PrimeFieldClosure S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (aevalEqZero_3 dep T).Nonempty ∧ SubLenAevalIdentityDepData S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((aevalEqZero_3 dep T).card * S.P.A - θ) ⊔ S.X.idealMvPowerSeries S.P ∧
    b = natDegreeEqPolynomial S.p dep (PrimeFieldClosure S.p) S.P.N (submoduleDep_4 dep (PrimeFieldClosure S.p) y (valuationLtOne_2 T) θ)) ∨ S.Pair Z b
end PrimeDepDepthDepData

def DepDepConditionCondition_8 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondition_16 dep (maxInProof_22 (subgroupEquivEval dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ y T Y θ, (aevalEqZero_3 dep T).Nonempty → SubLenAevalIdentityDepData S y T Y →
    RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t (S.X.M S.P ⊓ Y ((aevalEqZero_3 dep T).card * S.P.A - θ) ⊔ S.X.idealMvPowerSeries S.P))
      (S.subDep t (natDegreeEqPolynomial S.p dep (PrimeFieldClosure S.p) S.P.N (submoduleDep_4 dep (PrimeFieldClosure S.p) y (valuationLtOne_2 T) θ))) ≤ C * S.P.ε * S.X.analyticAtInProof S.P

def DepDepConditionCondition_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCondition_16 dep (maxInProof_15 (subgroupEquivEval dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : submoduleInProof_6 α),
    (x.ForAllDataInProof fun a => ExpAlgebraMapCondition S (Z a) (b a)) → (y.ForAllDataInProof fun a => ExpAlgebraMapCondition S (Z a) (b a)) →
    |RealValuedLattice.rel (x.eval Z) (y.eval Z) - S.X.analyticAtInProof S.P * (finrankInProof (x.eval b) (y.eval b) /
      Module.finrank (PrimeFieldClosure S.p) (DualSubmoduleDepCarrier S.p dep (PrimeFieldClosure S.p) S.P.N))| ≤ C * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * S.P.ε * S.X.analyticAtInProof S.P

def PrimeNeZeroCondition_58 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → MixedSampleSpace → ZMod (p ^ n)) (w : G.matrixInProof_2 dep → A → WittVectorSubfieldCarrier p) (Z' : A' → MixedSampleSpace → ZMod (p ^ n))
  (w' : G.matrixInProof_2 dep → A' → WittVectorSubfieldCarrier p) (x : submoduleInProof_6 (G.DepTightData dep (ι → WittVectorSubfieldCarrier p))), ModFibreTransportBotData ζ ξ κ l → IsUniformLocal (fun ω α => Z α ω) →
    OrthonormalCondition (Matrix.of w) → IsUniformLocal (fun ω α => Z' α ω) → OrthonormalCondition (Matrix.of w') →
    RealValuedLattice.val (x.eval (subInProof_29 ξ Z w σ)) = RealValuedLattice.val (x.eval (subInProof_29 ξ Z' w' σ))

def PrimeNeZeroCondition_57 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (ξ : SubmoduleZModCarrier W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n))
  (s : Finset (ι → WittVectorSubfieldCarrier p)), p ≠ 2 → (∀ i, dep i ≤ n) → ModFibreTransportBotData ζ ξ κ l → IsUniformLocal (fun ω α => E α ω) →
    ∃ (d : CardSubMembershipCondition ζ κ (fIff dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : SubalgebraEndPolyMeasurableSetCell d.aMemIntermediateField D c, ∀ y ∈ s, ∀ x, AlgebraMapDefsCondition D x y →
      ∀ (T : Finset (elimInr dep)) (a : ℝ), (d.aMemIntermediateField.Y 0 (aevalIdentity_3 T) 0 a).subInProof_3 (u.U x).1 ≤
        subInProof_29 ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), aevalIdentity_3 T, 0, a - c / (p : ℝ) ^ D⟩

def ComparisonConstantDiagonalCondition : Prop := DepMaxCondition_2 → DepElimInrCondition → DepGeneralPositionCondition → DepDepConditionCondition_8
def ComparisonConstantDiagonalCondition_2 : Prop := DepDepConditionCondition_6 → DepDepConditionCondition_8 → DepDepConditionCondition_2 → DepDepConditionCondition_3 → DepMaxCondition_2 → DepDepConditionCondition_4 → DepDepConditionCondition_5
def ArithmeticCondition_53 : Prop := PrimeDepCondition_14 → PrimeSubfieldCondition_20 → PrimeNeZeroCondition_58 → PrimeNeZeroCondition_57 → DepDepConditionCondition_5 →
  DepCardCondition_3 comparisonConstantDiagonal

end Arithmetic.AllDegreesForm
