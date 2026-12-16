import P.AbcPolynomialMethod.AtomRules.Liouville2

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
def logBoundLtOfLtOfLe (m : ℕ) : ℕ := (200 * m ^ 3) ^ (6000 * m * E.maxSubmodule 2000 m ^ 2)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField
open Arithmetic.E (PrimesPminLogPminData PowBoundAddBoundLamSqLeData ContainsSpecialLinearImpl maxInProof_2 maxSubmodule)

structure NumberFieldDepthCountPminData (F : Type) [Field F] [NumberField F] (n Q U p j₀ : ℕ) (J t : ℝ) : Prop where
  hLe_4 : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ Q ^ 100 ≤ U ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (Module.finrank ℚ F)) → 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
  size : (U : ℝ) ^ 36 * (logFinrank_11 F n (U ^ 13) + t ^ 2) ≤ J ∧ logFinrank_2 F ≤ logFinrank_11 F n (U ^ 13) ∧
    1 ≤ logFinrank_11 F n (U ^ 13) ∧ cfInProof F ≤ J
  level : 10 ^ 6 * ((maxInProof_2 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ maxSubmodule 2000 n ≤ J ∧ Real.log J ≤ t
def insertRange_2 (Q r : ℕ) (J t : ℝ) : ℝ := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * t ^ 2 * r
open Classical in
def insertRange (Q p r : ℕ) (J t : ℝ) : Finset ℝ :=
  insert (t ^ 2 + 2 * t ^ 2 * r) ((Finset.range (Q ^ 13 + 2)).biUnion fun i : ℕ =>
    (LiftData.cardMembership (t ^ 2) p (insertRange_2 Q r J t + i * (J / (Q : ℝ) ^ 13))).biUnion fun z =>
      (Finset.range (r + 1)).image fun c : ℕ => z + 2 * t ^ 2 * c)
variable {A : SubmoduleMaskElimMaskData} {n : ℕ}
structure Over (S₀ : PrimesPminLogPminData A.d₀ n) (S : SubReadSurjReadData A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * cfInProof A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.memOfValuationLeOne = S₀.memOfValuationLeOne ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.ratFuncSubmodule = S₀.ratFuncSubmodule ∧ S.TrdegOverCondition = S₀.TrdegOverCondition ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
def expLogFinrank (S : SubReadSurjReadData A n) (U r : ℕ) (J t : ℝ) : LiftData A n :=
  ⟨S, J, U, Real.exp (-10 * t), t ^ 2, logFinrank_11 A.F n (U ^ 13), J ^ (11 / 2 : ℝ), 2 * 2 ^ r⟩
def insertRangeSubmodule (S : SubReadSurjReadData A n) (Q U j₀ : ℕ) (J t : ℝ) (G : ComputableMatrixCondition_4 A.F n (U ^ 13) (logFinrank_11 A.F n (U ^ 13))) : RealDepData A n where
  S := S
  r := G.r
  s := G.s
  x := t ^ 2
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  realInProof_2 := t ^ 2
  realInProof_5 := insertRange_2 Q G.r J t
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (expLogFinrank S U G.r J t).ρ
  ρ₁ := (expLogFinrank S U G.r J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure submoduleInProof_22 (S₀ : PrimesPminLogPminData A.d₀ n) (S : SubReadSurjReadData A n) (b C Q U p j₀ r : ℕ) (J t : ℝ) : Prop where
  par : NumberFieldDepthCountPminData A.F n Q U p j₀ J t
  num : PowBoundAddBoundLamSqLeData S₀ b J t
  factorialBound : ContainsSpecialLinearImpl n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = insertRange Q p r J t
  count : 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U

def ContainsSpecialLinearCardCondition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q U p j₀ r : ℕ) (J t : ℝ), NumberFieldDepthCountPminData F n Q U p j₀ J t →
  30 * (r + 1) ^ n * (p + 1) ^ n ≤ U → (∀ z ∈ insertRange Q p r J t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (insertRange Q p r J t).card ≤ t ^ 3
def PrimesResCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S₀ : PrimesPminLogPminData A.d₀ n) (ξ : ∀ P : Nat.Primes, SubmoduleZModCarrier (p := P) (A.A₀.res P) n),
  ModelCondition A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, ModFibreTransportBotData (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : SubReadSurjReadData A n, Over S₀ S
def LamExpCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S₀ : PrimesPminLogPminData A.d₀ n) (S : SubReadSurjReadData A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  submoduleInProof_22 S₀ S b C Q U p j₀ r J t → t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    r + 1 ≤ U ∧ S.lamBinEntropy ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.lamBinEntropy_2 ∧ S.lamBinEntropy_2 ≤ 24 * J ^ 5 ∧ S.algebraicIndependentEqZero ≤ 1 / t ∧ J ^ 8 ≤ S.card ∧
    J ^ (1 / 5 : ℝ) ≤ S.ratFuncSubmodule ∧ (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def SubmoduleInsertRangeCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S₀ : PrimesPminLogPminData A.d₀ n) (S : SubReadSurjReadData A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  submoduleInProof_22 S₀ S b C Q U p j₀ r J t → (expLogFinrank S U r J t).LamLowDepData
def SubmoduleInsertRangeCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S₀ : PrimesPminLogPminData A.d₀ n) (S : SubReadSurjReadData A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  submoduleInProof_22 S₀ S b C Q U p j₀ r J t → ∀ z ∈ insertRange Q p r J t, (expLogFinrank S U r J t).Base z
def LogFinrankSubmoduleCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S₀ : PrimesPminLogPminData A.d₀ n) (S : SubReadSurjReadData A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : ComputableMatrixCondition_4 A.F n (U ^ 13) (logFinrank_11 A.F n (U ^ 13))), submoduleInProof_22 S₀ S b C Q U p j₀ G.r J t → (insertRangeSubmodule S Q U j₀ J t G).LamLowDepData
def LogFinrankSubmoduleCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} (S₀ : PrimesPminLogPminData A.d₀ n) (S : SubReadSurjReadData A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : ComputableMatrixCondition_4 A.F n (U ^ 13) (logFinrank_11 A.F n (U ^ 13))), submoduleInProof_22 S₀ S b C Q U p j₀ G.r J t →
  (insertRangeSubmodule S Q U j₀ J t G).SubmoduleLamCondition_3 ∧ (insertRangeSubmodule S Q U j₀ J t G).CardExpCondition

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
