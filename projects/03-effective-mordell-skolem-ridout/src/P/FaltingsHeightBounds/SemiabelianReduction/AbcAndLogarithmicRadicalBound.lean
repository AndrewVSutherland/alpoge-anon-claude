import Mathlib

noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open Function

abbrev ValuationSubringIdealCondition_2 (k : Type) [Field k] : Type := AlgebraicClosure (RatFunc k)

def existsArithmeticAbelianHeights (k : Type) [Field k] : ValuationSubringIdealCondition_2 k := algebraMap (RatFunc k) (ValuationSubringIdealCondition_2 k) RatFunc.X

variable {k : Type} [Field k]

abbrev abc_and_logarithmicRadicalBound (u : ValuationSubringIdealCondition_2 k) : Subalgebra (Algebra.adjoin k {u}) (ValuationSubringIdealCondition_2 k) :=
  integralClosure (Algebra.adjoin k {u}) (ValuationSubringIdealCondition_2 k)

def subgroupInProof_28 (s : Set (ValuationSubringIdealCondition_2 k)) : Subgroup (ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k) :=
  fixingSubgroup _ (insert (existsArithmeticAbelianHeights k) s ∪ {x | IsAlgebraic k x})

def ArithmeticActionToGrpCondition {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ τ : Ω → Ω) : Prop :=
  ∀ x ∈ O, σ x ∈ O ∧ τ x ∈ O ∧ σ x - τ x ∈ O.nonunits

def CoeffEvalCondition_2 {s : Set (ValuationSubringIdealCondition_2 k)} {M : Type} [Group M] (χ : subgroupInProof_28 s →* M) : Prop :=
  (∃ s' : Set (ValuationSubringIdealCondition_2 k), s'.Finite ∧ ∀ σ, (∀ x ∈ s', σ.1 x = x) → χ σ = 1) ∧
    ∀ σ (O : ValuationSubring (ValuationSubringIdealCondition_2 k)), (∀ c, algebraMap k _ c ∈ O) → ArithmeticActionToGrpCondition O σ.1 id → χ σ = 1

def EssFiniteTypeDualNumberCondition : Prop := ∀ (E K : Type) [Field E] [Field K] [Algebra E K], Algebra.EssFiniteType E K →
  (∀ s : K →ₐ[E] DualNumber K, (∀ x, (s x).fst = x) → ∀ x, (s x).snd = 0) → Algebra.IsAlgebraic E K

def NumberFieldIsAlgClosureCondition : Prop := ∀ (R K Ω : Type) [CommRing R] [Field K] [Field Ω] [IsAlgClosed Ω] (j : R →+* K)
  (f : R →+* Ω), Injective j → ∃ (O : ValuationSubring K) (e : O →+* Ω) (h : ∀ a, j a ∈ O), ∀ a, e ⟨j a, h a⟩ = f a

def IsFractionRingEssFiniteTypeCondition : Prop := ∀ (k R K : Type) [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] (g : R →ₐ[k] K), Algebra.EssFiniteType k K →
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range g)) K → Injective g

def PermEquivPermPhaseData : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] [Field F] (S : Subring Ω)
  (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F), (∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) →
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ x : S, e' x = e ⟨σ x, h σ x x.2⟩

def IdealAbcAndLogarithmicRadicalBound : Prop := ∀ (k : Type) [Field k] (u : ValuationSubringIdealCondition_2 k) (P : Ideal (abc_and_logarithmicRadicalBound u)),
  u = existsArithmeticAbelianHeights k ∨ u = (existsArithmeticAbelianHeights k)⁻¹ → P.IsMaximal → (∀ x : abc_and_logarithmicRadicalBound u, ∃ c : abc_and_logarithmicRadicalBound u, IsAlgebraic k c.1 ∧ x - c ∈ P) ∧
    ∃ O : ValuationSubring (ValuationSubringIdealCondition_2 k), (∀ x, x ∈ O ↔ ∃ a b : abc_and_logarithmicRadicalBound u, b ∉ P ∧ x * b = a) ∧
      ∀ x : abc_and_logarithmicRadicalBound u, x.1 ∈ O.nonunits ↔ x ∈ P

def FlatIntermediateFieldCondition : Prop := ∀ (k : Type) [Field k] (y : ValuationSubringIdealCondition_2 k), y ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) → y ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹ →
  IsAlgebraic k y

def CorollariesCondition_43 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (ValuationSubringIdealCondition_2 k))
  (χ : subgroupInProof_28 s →* Multiplicative (ZMod p)) (u : ValuationSubringIdealCondition_2 k), u = existsArithmeticAbelianHeights k ∨ u = (existsArithmeticAbelianHeights k)⁻¹ → CoeffEvalCondition_2 χ →
    ∃ y ∈ abc_and_logarithmicRadicalBound u, ∀ σ : subgroupInProof_28 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ)

def PrimeCharPCondition_114 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (ValuationSubringIdealCondition_2 k)), s.Finite →
  ∃ v : Finset (ValuationSubringIdealCondition_2 k), ∀ y ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), ∀ y' ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹,
    (∀ σ ∈ subgroupInProof_28 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), ∃ a' ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹,
      (∀ σ ∈ subgroupInProof_28 s, σ a = a) ∧
        (y - y') ^ p ^ i - a - a' ∈ Submodule.span (algebraicClosure k (ValuationSubringIdealCondition_2 k)) (v : Set (ValuationSubringIdealCondition_2 k))

def PrimeCharPCondition_135 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (ValuationSubringIdealCondition_2 k)), s.Finite →
  ∃ r : ℕ, ∀ (M : Type) [CommGroup M] (χ : subgroupInProof_28 s →* M), (∀ σ, χ σ ^ p = 1) → CoeffEvalCondition_2 χ →
    (Set.range χ).encard ≤ r

def ValuationSubringInjectiveCondition_2 : Prop := ∀ (k : Type) [Field k] [Fintype k] (s : Set (ValuationSubringIdealCondition_2 k)) (N : ℕ), s.Finite →
  ∃ (m : ℕ) (a : Fin N → ValuationSubringIdealCondition_2 k) (O : Fin N → ValuationSubring (ValuationSubringIdealCondition_2 k))
    (φ : Fin N → ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k), 0 < m ∧ Injective a ∧ ∀ i, IsAlgebraic k (a i) ∧
      (∀ y ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), y ∈ O i) ∧ existsArithmeticAbelianHeights k - a i ∈ (O i).nonunits ∧ (∀ x ∈ insert (existsArithmeticAbelianHeights k) s, φ i x = x) ∧
        ArithmeticActionToGrpCondition (O i) (φ i) (· ^ Fintype.card k ^ m)

def ArithmeticAbelianHeightsCondition_115 : Prop := PermEquivPermPhaseData → IdealAbcAndLogarithmicRadicalBound → CorollariesCondition_43
def ArithmeticAbelianHeightsCondition_198 : Prop := FlatIntermediateFieldCondition → CorollariesCondition_43 → PrimeCharPCondition_114 → PrimeCharPCondition_135
def ArithmeticAbelianHeightsCondition_114 : Prop := PermEquivPermPhaseData → IdealAbcAndLogarithmicRadicalBound → ValuationSubringInjectiveCondition_2

end Arithmetic.AbelianHeights.Semiabelian
