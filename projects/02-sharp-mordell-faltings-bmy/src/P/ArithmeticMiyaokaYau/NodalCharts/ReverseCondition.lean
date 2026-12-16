import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition4
import P.ArithmeticMiyaokaYau.NodalCharts.IsForm

noncomputable section

namespace Arithmetic.Parshin

open SmoothCurve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

def SmoothCurveValuationSubringCondition : Prop := ∃ (C : SmoothCurve ℚ) (O : ValuationSubring ℚ) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳)
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳), O ≠ ⊤ ∧ 3 ≤ C.genus ∧ IsProperGeometricallyReduced C O 1 t i ∧ ¬IsProperGeometricallyReduced C O 0 t i

namespace ToLinearMapSmulEqZModAddRightData

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

structure FinAdjoinIntegralClosureReverseData (ψ : K) (a : O[X]) : Prop where
  fin : Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)
  mvPolynomialEqEval : IsFractionRing (existsCharZeroIsAlgClosed_2 O ψ) K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] existsCharZeroIsAlgClosed_2 O ψ)
  aevalEqPolynomial : ∃ δ : Derivation O (existsCharZeroIsAlgClosed_2 O ψ) (existsCharZeroIsAlgClosed_2 O ψ), δ ≠ 0 ∧ IsDualising δ ∧ IsNodal δ ∧
    ∀ (k : Type) [Field k] [Algebra O k], Nonempty ({p : existsCharZeroIsAlgClosed_2 O ψ →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0})

def TranscendentalAdjoinCondition (x y : K) (a : F[X]) : Prop := Transcendental F x ∧ adjoin F {x, y} = ⊤ ∧ y ^ 2 = aeval x a ∧ y ∉ F⟮x⟯

end

def ValuationSubringIsDiscreteCondition_3 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → TranscendentalAdjoinCondition x y (a.map O.subtype) → Squarefree a →
    ∀ z : K, z ∈ existsCharZeroIsAlgClosed_2 O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y

def ValuationSubringIsDiscreteCondition_5 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (x y : K) (a : O[X]), IsUnit (2 : O) → TranscendentalAdjoinCondition x y (a.map O.subtype) → Squarefree a →
  (∃ n, IsUnit (a.coeff n)) → Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) → FinAdjoinIntegralClosureReverseData O x a

def NumberFieldAevalCondition_5 : Prop := ∀ a : ℚ[X], Squarefree a → a.natDegree = 8 → ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K)
  (x y : K), TranscendentalAdjoinCondition x y a ∧ TranscendentalAdjoinCondition x⁻¹ (y / x ^ 4) a.reverse ∧ IsFunctionFieldImpl ℚ K ∧
    LinearIndependent ℚ (fun i : Fin 3 => (x ^ i.1 / y) • D ℚ K x) ∧
      ∀ i : Fin 3, (x ^ i.1 / y) • D ℚ K x ∈ submoduleInProof_56 ℚ K

def ValuationSubringIsDiscreteCondition : Prop := ∃ (O : ValuationSubring ℚ) (_ : IsDiscreteValuationRing O) (a : O[X]), O ≠ ⊤ ∧ IsUnit (2 : O) ∧
  a.Monic ∧ a.natDegree = 8 ∧ Squarefree (a.map O.subtype) ∧ Squarefree a ∧ Squarefree a.reverse ∧
  Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}) ∧ IsCoprime a.reverse a.reverse.derivative ∧
  (∀ (k : Type) [Field k] [Algebra O k] (c : k), aeval c a = 0 → aeval c a.derivative = 0 → c = 0) ∧
  ¬IsUnit (a.coeff 0) ∧ ¬IsUnit (a.coeff 1)

def ProjectiveVarietiesCondition_6 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  IsDualising δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime],
    Algebra.FormallySmooth A (Localization.AtPrime p) ↔ ∃ b, δ b ∉ p

def cardCharZero : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] [Nontrivial B] (𝒳 : Scheme.{0})
  [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (j : Spec (.of B) ⟶ 𝒳) [IsOpenImmersion j] (δ : Derivation O B B),
  CategoryTheory.CategoryStruct.comp j t = spec (algebraMap O B) → δ ≠ 0 → IsDualising δ → IsNodal δ →
    ∃ θ, IsNodalChart t j.opensRange θ

def PerfectFieldValuationSubring : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (O : ValuationSubring F)
  (x : K) (a a' : O[X]), IsFunctionFieldImpl F K → Transcendental F x → FinAdjoinIntegralClosureReverseData O x a → FinAdjoinIntegralClosureReverseData O x⁻¹ a' →
  IsCoprime a' a'.derivative → ∃ (C : SmoothCurve F) (𝒳 : Scheme.{0}) (_ : IsIntegral 𝒳) (t : 𝒳 ⟶ Spec (.of O))
    (i : C.X ⟶ 𝒳), Nonempty (C.field ≃ₐ[F] K) ∧ ∀ ν : ℕ, IsProperGeometricallyReduced C O ν t i ↔
      ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ ν

def IntegralConditionCondition_2 : Prop := ValuationSubringIsDiscreteCondition_3
def IntegralConditionCondition_4 : Prop := NodalFamilyLemmas.PresentationDerivationCondition → ValuationSubringIsDiscreteCondition_3 → ValuationSubringIsDiscreteCondition_5
def ArithmeticConditionCondition_19 : Prop := IndependentGeneratorDimensionData → NumberFieldAevalCondition_5
def IntegralConditionCondition_3 : Prop := ValuationSubringIsDiscreteCondition
def IntegralConditionCondition : Prop := NodalFamilyLemmas.ComplexCarrier → NodalFamilyLemmas.MatrixMvPolynomialCondition_2 → NodalFamilyLemmas.DerivationConditionIdealCondition → ProjectiveVarietiesCondition_6
def IntegralCondition_3 : Prop := NodalFamilyLemmas.MatrixMvPolynomialCondition_2 → cardCharZero
def ReverseCondition : Prop := IndependentGeneratorDimensionData → ProjectiveVarietiesCondition_6 → cardCharZero → PerfectFieldValuationSubring
def ReverseCondition_2 : Prop := IndependentGeneratorDimensionData → ValuationSubringIsDiscreteCondition_5 → NumberFieldAevalCondition_5 → ValuationSubringIsDiscreteCondition → PerfectFieldValuationSubring → SmoothCurveValuationSubringCondition

end ToLinearMapSmulEqZModAddRightData

end Arithmetic.Parshin
