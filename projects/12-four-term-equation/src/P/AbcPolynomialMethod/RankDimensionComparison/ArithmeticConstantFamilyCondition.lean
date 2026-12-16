import P.NumberFieldHouses.EffectiveCurveHeights.ComparisonConstant
import P.AbcPolynomialMethod.GeneralPosition.MulPosIffOfPosLeft

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

abbrev eighthPowerGapRatio {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) : ℕ := Fintype.card (WittCoordinatePolynomials.elimInr dep)

def DepCondition_16 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) (Q : SubringGenEvalCanData dep → ℝ → Prop) : Prop :=
  ∀ S : SubringGenEvalCanData dep, S.P.ε ≤ ε₀ → Q S C

def VolumeRealCondition : Prop := ∀ (B : Type) [Fintype B], ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (coeffCondition B (N + s)) ≤ (1 + cVImpl (Fintype.card B) * (s / N)) * volume.real (coeffCondition B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (CoeffEvalCondition τ (c + s) (N + s)) ≤ volume.real (CoeffEvalCondition τ c N) + cVImpl (Fintype.card B) * (s / N) * volume.real (coeffCondition B N)

def DepDepConditionCondition_6 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  DepCondition_16 dep (coeffEqF (eighthPowerGapRatio dep)) 1 fun S C => ∃ t, S.GeneralPositionImpl t C

def DepVolumeCondition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SubringGenEvalCanData dep),
  S.elimInrDep_6 * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤
    (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
  ((pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
    S.elimInrDep_6 * ((1 + isAdicCompleteIdeal_2 (eighthPowerGapRatio dep) * S.P.ε) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N))

def DepPtsCondition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SubringGenEvalCanData dep), ∃ V' : ℝ,
  S.elimInrDep_6 * V' ≤ (pts (fun β : WittCoordinatePolynomials.elimInr dep => (S.p : ℝ) ^ β.1.2) 0 0
    (S.P.N - 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
  V' ≤ volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ∧
  (1 - maxInProof_40 (eighthPowerGapRatio dep) * S.P.ε) * volume.real (coeffCondition (WittCoordinatePolynomials.elimInr dep) S.P.N) ≤ V'

def DepElimInrCondition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (S : SubringGenEvalCanData dep)
  (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c : ℝ), ProbabilityTheoryMeasureRealMonoTheory.submoduleInProof_3 τ →
  ProbabilityTheoryMeasureRealMonoTheory.zMod_7 S τ (c + 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ) ≤
    ProbabilityTheoryMeasureRealMonoTheory.zMod_7 S τ c S.P.N + maxInProof_26 (eighthPowerGapRatio dep) * S.P.ε * S.X.analyticAtInProof S.P

def DepGeneralPositionCondition : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ) (S : SubringGenEvalCanData dep) t,
  S.GeneralPositionImpl t C₀ → ∀ (τ : WittCoordinatePolynomials.elimInr dep → ℝ) (c c' : ℝ), ProbabilityTheoryMeasureRealMonoTheory.submoduleInProof_3 τ →
  c + Fintype.card (WittCoordinatePolynomials.elimInr dep) ≤ c' + 4 * Fintype.card (WittCoordinatePolynomials.elimInr dep) * S.P.Δ →
  ProbabilityTheoryMeasureRealMonoTheory.logLeFinrank S τ c * rank (S.oneLeValuation t) ≤ ProbabilityTheoryMeasureRealMonoTheory.zMod_7 S τ c' S.P.N + maxInProof_35 (eighthPowerGapRatio dep) C₀ * S.P.ε * S.X.analyticAtInProof S.P

def DepDepConditionCondition_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondition_16 dep (maxInProof_30 (eighthPowerGapRatio dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionImpl t C₀ →
    |Fintype.card (toLexInProof S.p dep S.P.N) * rank (S.oneLeValuation t) - S.X.analyticAtInProof S.P| ≤ C * S.P.ε * S.X.analyticAtInProof S.P

def DepDepConditionCondition_7 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondition_16 dep (maxInProof_45 (eighthPowerGapRatio dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionImpl t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeValuation t).pow _).subInProof_34 S.matrixDep_2 ⊔ S.m.lift (S.X.idealMvPowerSeries S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtInProof S.P

def DepConditionDepCondition_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ C ε₀ : ℝ) : Prop :=
  DepCondition_16 dep C ε₀ fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ Z, S.X.idealMvPowerSeries S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgebraicIndepOnInjective t Z) - (rank Z - rank (S.X.idealMvPowerSeries S.P))| ≤ C * S.P.ε * S.X.analyticAtInProof S.P

def DepMaxCondition_2 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepConditionDepCondition_2 dep C₀ (maxInProof_28 (eighthPowerGapRatio dep) C₀) 1

def DepDepConditionCondition_2 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondition_16 dep (maxInProof_22 (eighthPowerGapRatio dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ z T θ, (aevalEqZero_3 dep T).Nonempty →
    RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t (S.subInProof_73 z T θ)) (S.subDep t (S.submoduleDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtInProof S.P

def DepDepConditionCondition_3 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  DepCondition_16 dep (maxInProof_37 (eighthPowerGapRatio dep) C₀) 1 fun S C => ∀ t, S.GeneralPositionImpl t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittCoordinatePolynomials.elimInr dep, 1 / 2 ≤ ω β.1.1) →
    RealValuedLattice.rankDistance (S.existsAlgebraicIndepOnInjective t (S.subInProof_74 ω γ)) (S.subDep t (S.submoduleDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtInProof S.P

def DepConditionDepCondition {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C ε₀ : ℝ) : Prop :=
  DepCondition_16 dep C ε₀ fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : submoduleInProof_6 α),
    (x.ForAllDataInProof fun a => S.Pair (Z a) (b a)) → (y.ForAllDataInProof fun a => S.Pair (Z a) (b a)) →
    |RealValuedLattice.rel (x.eval Z) (y.eval Z) - S.X.analyticAtInProof S.P * (finrankInProof (x.eval b) (y.eval b) /
      Module.finrank (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N))| ≤ C * (subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y) * S.P.ε * S.X.analyticAtInProof S.P

def DepMaxCondition : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ), DepConditionDepCondition dep (maxInProof_15 (eighthPowerGapRatio dep)) 1

def CardMaxSqrtCondition : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (n : ℕ) (ε : ℝ), 0 < ε →
  100 * (Fintype.card B + 1) * ε ≤ 1 → 1 ≤ n → (∀ β, j β + 1 ≤ n) →
  0 < maxSqrt (Fintype.card B) n ε ∧ 0 < maxMaxSqrt (Fintype.card B) n ε ∧
  ∀ σ, maxMaxSqrt_2 (Fintype.card B) n ε ≤ σ → ∃ P : IdealIndRenameBindData, P.A = maxSqrt (Fintype.card B) n ε * σ ∧
    P.N = ε / maxSqrt (Fintype.card B) n ε * σ ∧ P.R = maxSqrt_2 (Fintype.card B) n ε * σ ∧ P.ε = ε ∧
    P.SubringLamCondition j (σ ^ 2) ∧ maxMaxSqrt (Fintype.card B) n ε ≤ P.r * volume.real (coeffCondition B P.N)

def ArithmeticConstantFamilyCondition_5 : Prop := VolumeRealCondition
def ArithmeticConstantFamilyCondition_11 : Prop := DepDepConditionCondition_6
def ArithmeticConstantFamilyCondition_4 : Prop := VolumeRealCondition → DepVolumeCondition
def ArithmeticConstantFamilyCondition_9 : Prop := VolumeRealCondition → DepPtsCondition
def ArithmeticConstantFamilyCondition_10 : Prop := VolumeRealCondition → DepElimInrCondition
def ArithmeticConstantFamilyCondition_6 : Prop := DepElimInrCondition → DepGeneralPositionCondition
def ArithmeticConstantFamilyCondition_13 : Prop := DepVolumeCondition → DepDepConditionCondition_4
def ArithmeticConstantFamilyCondition_8 : Prop := DepPtsCondition → DepDepConditionCondition_7
def ArithmeticConstantFamilyCondition : Prop := DepDepConditionCondition_4 → DepDepConditionCondition_7 → DepMaxCondition_2
def ArithmeticConstantFamilyCondition_2 : Prop := DepMaxCondition_2 → DepElimInrCondition → DepGeneralPositionCondition → DepDepConditionCondition_2
def ArithmeticConstantFamilyCondition_3 : Prop := DepMaxCondition_2 → DepDepConditionCondition_4 → DepGeneralPositionCondition → DepDepConditionCondition_3
def ArithmeticConstantFamilyCondition_7 : Prop := DepDepConditionCondition_6 → DepDepConditionCondition_2 → DepDepConditionCondition_3 → DepMaxCondition_2 → DepDepConditionCondition_4 → DepMaxCondition

end Arithmetic.E.ConstantFamily
