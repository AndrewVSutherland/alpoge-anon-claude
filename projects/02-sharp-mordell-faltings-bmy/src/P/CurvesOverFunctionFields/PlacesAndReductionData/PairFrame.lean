import P.CurvesOverFunctionFields.PlacesAndReductionData.Count
import P.CurvesOverFunctionFields.PlacesAndReductionData.CardInjectiveSupportMonomialPrimes

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module IntermediateField
open scoped NNReal Classical

def LeadInlCarrier {k F : Type} [Field k] [Field F] [Algebra k F] (U : Submodule k F) (E : EqnLocallyOpensToBaseData k F) : Prop :=
  U ≤ pImpl k E ∧ ∀ P : PlaceImpl k F, ∃ u ∈ U, u ≠ 0 ∧ P.valuationIdentity u = -E P

structure MeasureProdCondition {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] (X : Frame k F)
    (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')) : Prop where
  genusImpl : genusImpl k F = g ∧ genusImpl k F' = g
  matrixInProof_15 : IsEmpty (F ≃ₐ[k] F')
  le : U ≤ (X.R 2 0).prod (X'.R 2 0)
  inj : ∀ u ∈ U, u.1 = 0 ∨ u.2 = 0 → u = 0

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : GenElimCondition L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)

def arithmeticPair (b : FieldPointAbsoluteValueStrictData L t) : ℝ := if ∀ c ∈ N.1, b.1 (σ c) = b.1 c then b.mvPolynomialIdentity N else 0

variable {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

def totalDegreeEqAeval (e : Fin r → V) : Set V := {v | ∃ g : Fin r → Ω, (∀ i, g i ∈ N.1) ∧ v = ∑ i, g i • e i}

structure ValuationFilterCondition_2 (j : V ≃+ V') (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (e : Fin r → V) : Prop where
  atTopAlgebraMap : ∃ c ∈ N.1, σ c ≠ c
  heightConjectureIffRoot : ∀ (c : Ω) v, j (c • v) = σ c • j v
  conj : ∀ b b', b.MatrixAlgCondition σ b' → ∀ v, ν' b (j v) = ν b' v
  ind : LinearIndependent Ω e
  spanRange_3 : SubmoduleSpanCondition_2 ν (.span Ω (Set.range e))
  mvPolynomialDistinct : AlgOfSizeQuotOfSizeCondition N ν e
  value : ∀ b, ∀ v ∈ totalDegreeEqAeval N e, ∃ c ∈ N.1, ν b v = b.1 c

def tagIdentity_2 (j : V ≃+ V') (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (e : Fin r → V) (b : FieldPointAbsoluteValueStrictData L t) :
    Set (V × V') :=
  {p | p.1 ∈ totalDegreeEqAeval N e ∧ p.2 = j p.1 ∧ ν b p.1 ≤ 1 ∧ ν' b p.2 ≤ 1} ∪
    {p | p.1 ∈ Submodule.span Ω (Set.range e) ∧ p.2 ∈ Submodule.span Ω (Set.range (j ∘ e)) ∧
      (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) ≤ Real.exp (-arithmeticPair N σ b)}

def expLenTagIdentity (j : V ≃+ V') (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (ν' : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0) (e : Fin r → V) (b : FieldPointAbsoluteValueStrictData L t) :
    V × V' → ℝ≥0 := expLen b.1 (tagIdentity_2 N σ j ν ν' e b)

def both (Ω : Type) [Field Ω] [Module Ω V] [Module Ω V'] (j : V ≃+ V') (e : Fin r → V) : Submodule Ω (V × V') :=
  (Submodule.span Ω (Set.range e)).prod (.span Ω (Set.range (j ∘ e)))

def ArithmeticPairCondition (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (_ : GenElimCondition L t) (_ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (_ : V ≃+ V')
    (_ : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) (_ : FieldPointAbsoluteValueStrictData L t → V' → ℝ≥0), (Fin r → V) → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ (N : GenElimCondition L t) (σ : Ω ≃ₐ[L⟮t⟯] Ω)
    (V V' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (r : ℕ) (j : V ≃+ V') ν ν'
    (e : Fin r → V), ValuationFilterCondition_2 N σ j ν ν' e → p L Ω t N σ V V' r j ν ν' e

end Arithmetic.FunctionFieldCurves.Pair
