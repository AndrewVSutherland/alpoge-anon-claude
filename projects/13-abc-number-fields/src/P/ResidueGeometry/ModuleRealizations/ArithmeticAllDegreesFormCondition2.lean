import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition
import P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

noncomputable section
namespace Arithmetic.AllDegreesForm
open scoped NNReal BigOperators
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)

def PrimeNeZeroCondition_68 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → ResidueGeometry.hiEnd η l ≤ ResidueGeometry.lo η l') → 7 ≤ p →
    ∃ 𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ, (𝒥.SubmoduleZModCondition_2 ∧ LamCondition_5 𝒥) ∧ ∀ l : Λ, ∃ S : ResidueGeometry.LamDenseIsDenseLamData W n l η,
      E.DenseGeometryEstimates.CoeffConditionCondition_2 S ∧ ∀ (j : Fin n) E, IsUniformLocal E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.evalEqZero_2 (S.T.G (j + 1) E)

def MaxLogCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((maxInProof_2 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.WidthExponentTheory.maxInProof_5 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : PrimesPminLogPminData d n, PowBoundAddBoundLamSqLeData S (E.WidthExponentTheory.maxInProof_5 n) J t ∧ ContainsSpecialLinearImpl n (E.WidthExponentTheory.maxInProof_5 n) (E.WidthExponentTheory.maxInProof_5 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, SubmoduleZModCarrier (p := P) (A.res P) n, ∀ P ∈ S.W, ModFibreTransportBotData (S.ζ' P) (ξ P) S.κ' S.lam

def ArithmeticAllDegreesFormCondition_91 : Prop := PrimeNeZeroCondition_68 → MaxLogCondition_4

end Arithmetic.AllDegreesForm
