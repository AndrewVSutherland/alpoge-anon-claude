import P.MilnorWoodMethod.NormalCrossingCharts.System
import P.MilnorWoodMethod.NormalCrossingCharts.TopologicalSpaceTowerConstants
import P.MilnorWoodMethod.NormalCrossingCharts.ContainsSpecialLinear

noncomputable section

open Module Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds
open Hyperbolic (detIdentity DominatesImpl)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

structure FilterCondition_2 (K : Type) where
  len : ℕ
  w : Fin 5 → Fin len → K
  m : ℕ

namespace FilterCondition_2
variable (P : FilterCondition_2 K) {R : Subalgebra k K}

def vEqAlgebraicIndependent (i : Fin 5) (φ : MvPolynomialAevalCondition R) : ℝ := Real.log (detIdentity (φ.inlIdentity (P.w i)))
def ψ : MvPolynomialAevalCondition R → ℝ := (P.m : ℝ)⁻¹ • (P.vEqAlgebraicIndependent 0 - P.vEqAlgebraicIndependent 1)
def θ : MvPolynomialAevalCondition R → ℝ := P.vEqAlgebraicIndependent 2 - P.vEqAlgebraicIndependent 3

variable (k) in
def DominatesDerivationCondition (E : ℕ) : Prop := 0 < P.m ∧ (∀ i, ∃ l, P.w i l ≠ 0) ∧ (∀ l, DominatesImpl k (P.w 2) (P.w 3 l)) ∧
  ∀ (n : ℕ) (ξ : Fin n → K), ∃ T : Finset K, ∀ (D : Fin n → Derivation k K K) (R : Subalgebra k K) (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n),
    DerivationDimKerIsClopenFormallyData U ξ D → IsTranscendenceBasis k ξ → (∀ a ∈ T, a ∈ R) → (∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R) →
      (∃ A : TowerConstantsImpl (MvPolynomialAevalCondition R), A.PlaceIsOfFinOrderCondition U P.ψ ∧ A.LogConditionCondition_2 U P.θ) ∧ U.CoeffFrameCondition P.θ ∧
        ∀ ε > (0 : ℝ), U.EffectiveFormImpl ((E : ℝ) • P.ψ - P.vEqAlgebraicIndependent 4 + ε • U.α)

end FilterCondition_2

def FilterConditionBasisCondition : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n E j e : ℕ) (P : FilterCondition_2 K)
  (D : Basis (Fin n) K (Derivation k K K)), 0 < n → FiniteDimensional (IntermediateField.adjoin k (Set.range (P.w 4))) K →
  P.DominatesDerivationCondition k E → ∃ f ≠ (0 : K), ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
    ((∃ l', ∀ l, O.valuation (P.w 2 l) ≤ O.valuation (P.w 3 l')) → ∀ i, O.valuation (u i) = 1) ∧
      ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l', O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        O.valuation (P.w 1 l') ^ j * B ^ (n + 2) * O.valuation (eNNReal_2 D u) ^ (j * P.m + e * E + 1)

def System.CharZeroIsPointCondition (Q : System) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.IsPointInProof x → gen x = ⊤ → Q.LowOrbitRangeActionData (algebraMap K L ∘ x) →
  (Q.formsImpl (algebraMap K L ∘ x)).encard ≤ c → ∃ P : FilterCondition_2 K, P.m ∣ Q.existsLogCard c ∧ P.DominatesDerivationCondition ℚ Q.E ∧
    insert 0 (Set.range (P.w 4)) = insert 0 (Set.range (Q.pow x)) ∧ ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
      (∀ a, Q.BelowInProof (algebraMap K L ∘ x) O a → ∀ l', ∃ l,
        O.valuation (a ^ P.m * algebraMap K L (P.w 1 l')) ≤ O.valuation (algebraMap K L (P.w 0 l))) ∧
      (Q.ValuationCondition (algebraMap K L ∘ x) O → ∃ l', ∀ l,
        O.valuation (algebraMap K L (P.w 2 l)) ≤ O.valuation (algebraMap K L (P.w 3 l')))

def SystemCondition_2 : Prop := ∀ Q : System, Q.ModelCondition → Q.CharZeroIsPointCondition → Q.SubgroupCoreConditionCondition

end Arithmetic.MilnorWood.Cone
