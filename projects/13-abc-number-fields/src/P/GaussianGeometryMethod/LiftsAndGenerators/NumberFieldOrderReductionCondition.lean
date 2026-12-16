import P.GaussianGeometryMethod.LiftsAndGenerators.Over
import P.GaussianGeometryMethod.LiftsAndGenerators.CardCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.Liouville
import P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
def maxConstantFamily (n : ℕ) : ℕ := 12000 * n * (E.WidthExponentTheory.maxInProof_5 n * 530) ^ 2
def constantFamilyComparisonConstant (n m : ℕ) : ℕ := (200 * m ^ 3) ^ maxConstantFamily n
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField Module
open Arithmetic.E (PrimesPminLogPminData PowBoundAddBoundLamSqLeData ContainsSpecialLinearImpl maxInProof_2)

def logFinrank_9 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * (cfInProof F + (1 + Real.log (finrank ℚ F)) ^ E)
abbrev IndicatorIdentityNumberFieldCarrier (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  NumberFieldRLeIndicatorIdentityData F n (U ^ 13) (indicatorIdentityLog F n (U ^ 13)) (indicatorIdentity_3 F n)
structure NumberFieldDepthCountPminData (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  hLe_4 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * indicatorIdentity_2 F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : indicatorIdentity_2 F ≤ U ∧ logFinrank_5 F ≤ t
  size : 4 * indicatorIdentityLog F n (U ^ 13) ≤ V * J ∧ 0 ≤ logInProof_4 F ∧ cfInProof F ≤ logFinrank_2 F ∧
    (Q : ℝ) ^ 100 * (logInProof_4 F + logFinrank_2 F + indicatorIdentity_3 F n) ≤ J
  level : 10 ^ 6 * ((maxInProof_2 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.WidthExponentTheory.maxInProof_5 n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
def insertRange (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ =>
        LiftData.cardMembership (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : SubmoduleMaskElimMaskData} {n : ℕ}
def expLogFinrank (S : SubReadSurjReadData A n) (V U : ℕ) (J t : ℝ) : LiftData A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
def insertRangeSubmodule (S : SubReadSurjReadData A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : ValuationIdentityElimCondition A.F) : RealDepData A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  hMonEqOne := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realInProof_2 := t ^ 2
  realInProof_5 := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expLogFinrank S V U J t).ρ
  ρ₁ := (expLogFinrank S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure submoduleInProof_22 (S₀ : PrimesPminLogPminData A.d₀ n) (S : SubReadSurjReadData A n) (b C Q V U p j₀ : ℕ) (J t : ℝ)
    (G : IndicatorIdentityNumberFieldCarrier A.F n U) (Ω : ValuationIdentityElimCondition A.F) :
    Prop where
  par : NumberFieldDepthCountPminData A.F n Q V U p j₀ J t
  num : PowBoundAddBoundLamSqLeData S₀ b J t
  factorialBound : ContainsSpecialLinearImpl n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = insertRange p G.r (V * J) G.ℓ t
  elimInProof_3 : FinSupportMonomialMvPolynomialData A 2000

def NumberFieldLogFinrankCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  logFinrank_9 (maxConstantFamily n) (constantFamilyComparisonConstant n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ constantFamilyComparisonConstant n m ∧ ∃ V U p j₀ t, NumberFieldDepthCountPminData F n (100 * m ^ 3) V U p j₀ J t
def ContainsSpecialLinearCardCondition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ)
    (G : IndicatorIdentityNumberFieldCarrier F n U),
  NumberFieldDepthCountPminData F n Q V U p j₀ J t → (∀ z ∈ insertRange p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤
      V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (insertRange p G.r (V * J) G.ℓ t).card ≤ t ^ 3
def LamExpCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {S₀ : PrimesPminLogPminData A.d₀ n} {S : SubReadSurjReadData A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorIdentityNumberFieldCarrier A.F n U} {Ω : ValuationIdentityElimCondition A.F}, submoduleInProof_22 S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.lamBinEntropy ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.lamBinEntropy_2 ≤
        24 * J ^ 5 ∧ S.algebraicIndependentEqZero ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.ratFuncSubmodule ∧ (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def SubmoduleCondition_19 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {S₀ : PrimesPminLogPminData A.d₀ n} {S : SubReadSurjReadData A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorIdentityNumberFieldCarrier A.F n U} {Ω : ValuationIdentityElimCondition A.F}, submoduleInProof_22 S₀ S b C Q V U p j₀ J t G Ω →
      (expLogFinrank S V U J t).FieldIdentitySubmatrixCondition
def SubmoduleInsertRangeCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {S₀ : PrimesPminLogPminData A.d₀ n} {S : SubReadSurjReadData A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorIdentityNumberFieldCarrier A.F n U} {Ω : ValuationIdentityElimCondition A.F}, submoduleInProof_22 S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ insertRange p G.r (V * J) G.ℓ t, (expLogFinrank S V U J t).Base z
def SubmoduleCondition_21 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {S₀ : PrimesPminLogPminData A.d₀ n} {S : SubReadSurjReadData A n}
    {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : IndicatorIdentityNumberFieldCarrier A.F n U} {Ω : ValuationIdentityElimCondition A.F}, submoduleInProof_22 S₀ S b C Q V U p j₀ J t G Ω →
  SignIdentityWittVectorCondition (expLogFinrank S V U J t) G (6 * n * (p + 1) ^ n)
def LogFinrankSubmoduleCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {S₀ : PrimesPminLogPminData A.d₀ n} {S : SubReadSurjReadData A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorIdentityNumberFieldCarrier A.F n U} {Ω : ValuationIdentityElimCondition A.F}, submoduleInProof_22 S₀ S b C Q V U p j₀ J t G Ω →
      (insertRangeSubmodule S Q V U j₀ J t Ω).LamLowDepData
def LogFinrankSubmoduleCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {S₀ : PrimesPminLogPminData A.d₀ n} {S : SubReadSurjReadData A n} {b C Q V U p j₀ : ℕ}
    {J t : ℝ}
  {G : IndicatorIdentityNumberFieldCarrier A.F n U} {Ω : ValuationIdentityElimCondition A.F}, submoduleInProof_22 S₀ S b C Q V U p j₀ J t G Ω →
  (insertRangeSubmodule S Q V U j₀ J t Ω).SubmoduleLamCondition_3 ∧ (insertRangeSubmodule S Q V U j₀ J t Ω).CardExpCondition
def NumberFieldOrderReductionCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : FinDecDepRulesData) (s : PrimePowerModules.UltrafilterTendstoAtTopRepData)
    (m : ℕ) (J : ℝ),
  E.AtomRulesTheory.OrderReductionHypotheses T s m → RulesCondition T → logFinrank_9 (maxConstantFamily T.n) (constantFamilyComparisonConstant T.n m) F ≤ J →
    NormFinrankPrimeCondition F T s m (constantFamilyComparisonConstant T.n m) J

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
