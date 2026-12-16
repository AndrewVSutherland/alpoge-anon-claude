module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Point

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField

section Defs
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def IsCurveFunctionField : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def regularDifferentials : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}

def functionFieldGenus : ℕ := finrank k (regularDifferentials k K)

def pointsImpl : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

variable {k K}

structure IsModel (G : k[X][X]) (t y : K) : Prop where
  transcendental : Transcendental k t
  adjoin_eq : k⟮t, y⟯ = ⊤
  root : G.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y = 0
  natDegree_pos : 0 < G.natDegree
  natDegree_eq : G.natDegree = finrank k⟮t⟯ K

def DegreeLe (G : k[X][X]) (n : ℕ) : Prop := G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n
end Defs

def height {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ :=
  ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support, AbcStatement.ht ((G.coeff i).coeff j)

def NumberFieldGenusCondition_5 : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → functionFieldGenus F K = g → (pointsImpl F K).encard ≤ B

def NumberFieldFinrankCondition_67 : Prop := ∀ g, 2 ≤ g → ∃ N n : ℕ, ∀ d, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → functionFieldGenus F K = g → N < (pointsImpl F K).encard →
      ∃ (G : F[X][X]) (t y : K), IsModel G t y ∧ DegreeLe G n ∧ height G ≤ C * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldGenusCondition_6 : Prop := ∀ g, 2 ≤ g → ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Fin (B + 1) → Type) [∀ i, Field (K i)] [∀ i, Algebra F (K i)],
    (∀ i, IsCurveFunctionField F (K i) ∧ functionFieldGenus F (K i) = g ∧ N < (pointsImpl F (K i)).encard) →
      ∃ i j, i ≠ j ∧ Nonempty (K i ≃ₐ[F] K j)

def NumberFieldFinrankCondition_33 : Prop := ∀ g, 2 ≤ g → ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → functionFieldGenus F K = g → (pointsImpl F K).encard ≤ B

def NumberFieldFinrankCondition_63 : Prop := ∀ n d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K), IsCurveFunctionField F K → 2 ≤ functionFieldGenus F K → IsModel G t y →
    DegreeLe G n → G.IsPrimitive → {p : F × F | G.evalEval p.1 p.2 = 0}.encard ≤ B

def CharZeroSquarefreeCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → IsModel (X ^ 2 - C f) t y → IsCurveFunctionField k K ∧ functionFieldGenus k K = (f.natDegree - 1) / 2

def CharZeroTranscendentalCondition_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + functionFieldGenus k K = n * finrank k⟮t⟯ K + 1

open Arithmetic.V in
def CMFieldPropertiesRangeSumCondition : Prop :=
  ((∀ d, PairNumberFieldCondition_2 {d} fun C L => C * (1 + L)) → NumberFieldGenusCondition_5) ∧
  ((PairNumberFieldCondition_2 Set.univ fun C L => C * (1 + L)) → NumberFieldFinrankCondition_67 ∧ NumberFieldGenusCondition_6) ∧
  ((∀ d, PairNumberFieldCondition_2 {d} fun C L => L + C) → NumberFieldFinrankCondition_33 ∧ NumberFieldFinrankCondition_63)

end Corollaries.Curves
