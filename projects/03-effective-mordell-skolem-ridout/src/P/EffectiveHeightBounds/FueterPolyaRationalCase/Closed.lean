module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

def NoRatPairing : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f

def RatInjective (N : ℕ) : Prop := ∀ n : ℕ, Odd n → N < n → Function.Injective fun z : ℚ × ℚ => z.1 ^ n + 3 * z.2 ^ n

abbrev BinaryPolynomialImpl : Type := ℚ[X][X]

def ev (f : BinaryPolynomialImpl) (z : ℚ × ℚ) : ℚ := f.evalEval z.1 z.2

structure ComputableIrreducibleCondition (K : Type) [Field K] [CharZero K] where
  x : K
  y : K
  D₁ : Derivation ℚ K K
  D₂ : Derivation ℚ K K
  independent : AlgebraicIndependent ℚ ![x, y]
  isAlgebraicAdjoin : ∀ z : K, IsAlgebraic ℚ⟮x, y⟯ z
  dual : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1

section Defs
variable {K : Type} [Field K] [CharZero K]

def ComputableIrreducibleCondition.arithmeticEqMvPolynomial (P : ComputableIrreducibleCondition K) (u v : K) : K := P.D₁ u * P.D₂ v - P.D₂ u * P.D₁ v

def ComputableIrreducibleCondition.instMulIdentityCard (P : ComputableIrreducibleCondition K) (g : BinaryPolynomialImpl) : K := aevalAeval P.x P.y g

def LeadInlCarrier (O : ValuationSubring K) (z : K) : Prop := ∀ p : ℚ[X], p ≠ 0 → O.valuation (aeval z p) = 1

def MvPolynomialPrimeCondition (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ z, LeadInlCarrier O z

def ComputableIrreducibleCondition.ChartAsIdealCondition (P : ComputableIrreducibleCondition K) (O : ValuationSubring K) (m : ℕ) (φ : K) : Prop :=
  ∃ u ∈ O, ∃ v ∈ O, ∃ c ∈ O, φ = c * P.arithmeticEqMvPolynomial u v ^ m

def ComputableIrreducibleCondition.MvPolynomialIsHomogeneousCondition_10 (P : ComputableIrreducibleCondition K) (O : ValuationSubring K) (φ : K) : Prop := ∃ (n : ℕ) (c u v : Fin n → K),
  (∀ i, O.valuation (c i) < 1) ∧ φ = ∑ i, c i * (P.arithmeticEqMvPolynomial (u i) (v i) / (u i * v i))
end Defs

def diagonalEqSubmoduleZMod (G : BinaryPolynomialImpl) : BinaryPolynomialImpl := ∑ n ∈ G.support, monomial n (derivative (G.coeff n))

def SmoothImpl (G : BinaryPolynomialImpl) : Prop := ∃ p q r : BinaryPolynomialImpl, p * diagonalEqSubmoduleZMod G + q * derivative G + r * G = 1

def TopologicalSpaceSpaceCondition_2 (G A : BinaryPolynomialImpl) : Prop := A.natDegree < G.natDegree ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω]
  (O : ValuationSubring Ω) (x ρ : Ω), (∀ q : ℚ, (q : Ω) ∈ O) → x ∉ O → aevalAeval x ρ G = 0 →
    O.valuation (x * aevalAeval x ρ A / aevalAeval x ρ (derivative G)) < 1

def ValuationCondition (f : BinaryPolynomialImpl) (a : ℚ) : Prop := SmoothImpl (f - C (C a)) ∧ ∃ A₁ A₂ : BinaryPolynomialImpl, TopologicalSpaceSpaceCondition_2 (f - C (C a)) A₁ ∧
  TopologicalSpaceSpaceCondition_2 (f - C (C a)) A₂ ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (x ρ : Ω), aevalAeval x ρ f = (a : Ω) ∧
    Transcendental ℚ (aevalAeval x ρ A₂ / aevalAeval x ρ A₁)

abbrev E : Type := FractionRing BinaryPolynomialImpl

def ι (g : BinaryPolynomialImpl) : E := algebraMap BinaryPolynomialImpl E g

def ClosedImpl (f : BinaryPolynomialImpl) : Prop := ∀ z : E, IsAlgebraic ℚ⟮ι f⟯ z → z ∈ ℚ⟮ι f⟯

def UpdateCondition_2 (f : BinaryPolynomialImpl) (O : ValuationSubring E) : Prop := (∀ c ∈ ℚ⟮ι f⟯, c ∈ O) ∧ ι (C X) ∉ O

def NumberFieldGermCondition_5 (f : BinaryPolynomialImpl) (φ : Fin f.natDegree → BinaryPolynomialImpl) : Prop := LinearIndependent ℚ⟮ι f⟯ (fun i => ι (φ i)) ∧
  (∃ i, φ i = C X) ∧ ∀ i O, UpdateCondition_2 f O → ι (φ i) / ι (C X) ∈ O

def UpdateConditionValuationCondition_2 (f A : BinaryPolynomialImpl) : Prop := ∀ O, UpdateCondition_2 f O → O.valuation (ι (C X) * ι A / ι (derivative f)) < 1

def ArithmeticDeductionCondition_22 (f : BinaryPolynomialImpl) (a b : ℚ) (H : BinaryPolynomialImpl) : Prop := ∀ c : ℚ, c ≠ 0 →
  {z : ℚ × ℚ | ev H z ≠ 0 ∧ ∃ s : ℚ, c * s ^ 3 * (ev f z - b) = ev f z - a}.Finite

def CharZeroAlgebraicIndependent_7 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : ComputableIrreducibleCondition K) (s : K) (m : ℕ) (φ : Fin 3 → K),
  ℚ⟮P.x, P.y, s⟯ = ⊤ → AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0] →
  (∀ i O, MvPolynomialPrimeCondition O → P.ChartAsIdealCondition O m (φ i)) → ∃ H : BinaryPolynomialImpl, H ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F],
    {p : Fin 3 → F | (∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 →
      MvPolynomial.aeval p R = 0) ∧ aevalAeval (p 0) (p 1) H ≠ 0}.Finite

def CharZeroIsAlgClosedCondition_38 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M)
  (K₀ : IntermediateField ℚ M) (D : Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → (∀ g ∈ K₀, D g / g ∈ O) →
    ∀ z : M, IsAlgebraic K₀ z → D z / z ∈ O

def CastPosDefCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (x : K), Transcendental k x →
  FiniteDimensional k⟮x⟯ K → (∀ z : K, IsAlgebraic k z → ∃ c : k, algebraMap k K c = z) →
  (∃ φ : Fin (Module.finrank k⟮x⟯ K) → K, LinearIndependent k φ ∧ (∃ i, φ i = x) ∧ ∀ i,
    IsIntegral (Algebra.adjoin k {x}) (φ i) ∧ IsIntegral (Algebra.adjoin k {x⁻¹}) (φ i / x)) ∨
  ∃ α : Fin 2 → K, LinearIndependent k α ∧ ∀ i, (∀ g : K, IsIntegral (Algebra.adjoin k {x}) g →
    (Algebra.trace k⟮x⟯ K (α i * g) : K) ∈ Algebra.adjoin k {x}) ∧ ∀ O : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ O) → x ∉ O → O.valuation (x * α i) < 1

def UnivGcdCondition (A : ℕ) : Prop := ∀ (r : ℕ) (x : Fin r → ℤ), r = 3 ∨ r = 4 → ∑ i, x i = 0 →
  (∀ I : Finset (Fin r), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) → Finset.univ.gcd x = 1 →
    ∀ i, |(x i : ℝ)| ≤ Real.exp A * (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ 4

def RatInjectiveCondition : Prop := ∀ A : ℕ, UnivGcdCondition A → RatInjective (24 + 2 * A)

def ValuationFilterCondition : Prop := ∀ f : MvPolynomial (Fin 2) ℚ, (Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) →
  ∃ g : BinaryPolynomialImpl, g.Monic ∧ 2 ≤ g.natDegree ∧ Function.Bijective (ev g)

def PrimeWittVectorCondition_3 : Prop := ∀ R : BinaryPolynomialImpl, R.Monic → (R.map (evalRingHom 0)).Separable →
  ∃ η : Fin R.natDegree → PowerSeries ℂ, (∀ i, aevalAeval PowerSeries.X (η i) R = 0) ∧ ∀ M : ℕ, ∃ B δ : ℝ, 0 < δ ∧
    ∀ s θ : ℂ, ‖s‖ ≤ δ → aevalAeval s θ R = 0 → ∃ i, ‖θ - (PowerSeries.trunc M (η i)).eval s‖ ≤ B * ‖s‖ ^ M ∧
      ∀ θ' : ℂ, aevalAeval s θ' R = 0 → ‖θ' - θ‖ ≤ δ → θ' = θ

def SubReadSurjReadData : Prop := ∀ (η : PowerSeries ℂ) (e D W : ℕ), 0 < D → (∃ j, e < j ∧ PowerSeries.coeff j η ≠ 0) →
  ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ T ⊆ Finset.Icc n (n + W), (∀ l ∈ T, ∃ m : ℤ,
    ‖(m : ℂ) / (D * l ^ e) - (PowerSeries.trunc M η).eval (1 / l : ℂ)‖ ≤ B * (1 / l : ℝ) ^ M) → T.card ≤ e + 1

def BinaryPolynomialMonicCondition_2 : Prop := ∀ R : BinaryPolynomialImpl, R.Monic → (∀ q : ℚ[X], R.eval q ≠ 0) → {s : ℚ | ∀ θ, R.evalEval s θ ≠ 0}.Infinite

def ArithmeticDeductionCondition_2 : Prop := PrimeWittVectorCondition_3 → SubReadSurjReadData → BinaryPolynomialMonicCondition_2

def ClosedCondition_4 : Prop := BinaryPolynomialMonicCondition_2 → ∀ f : BinaryPolynomialImpl, Function.Surjective (ev f) → ClosedImpl f

def SubmoduleCondition_12 : Prop := ∀ f : BinaryPolynomialImpl, f.Monic → 1 ≤ f.natDegree → ClosedImpl f → (∃ φ, NumberFieldGermCondition_5 f φ) ∨
  ∃ A : Fin 2 → BinaryPolynomialImpl, LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) ∧ ∀ i, UpdateConditionValuationCondition_2 f (A i)

def LiftBoundConditionCondition : Prop := CastPosDefCondition → SubmoduleCondition_12

def FrameGenusCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (n : ℕ) (φ : Fin n → K),
  (∀ c : Fin n → K, (∀ i, D (c i) = 0) → ∑ i, c i * φ i = 0 → c = 0) ↔
    (Matrix.of fun j i : Fin n => D^[j] (φ i)).det ≠ 0

def BinaryPolynomialNatDegreeCondition_2 : Prop := ∀ f : BinaryPolynomialImpl, 1 ≤ f.natDegree → ClosedImpl f → ∃ D : Derivation ℚ E E, D (ι (C X)) = 1 ∧
  (∀ g, D (ι g) * ι (derivative f) = ι (diagonalEqSubmoduleZMod g * derivative f - derivative g * diagonalEqSubmoduleZMod f)) ∧ ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯

def GermDerivationCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K) (k : IntermediateField ℚ K) (n : ℕ)
  (φ : Fin (n + 1) → K), (∀ z, D z = 0 ↔ z ∈ k) → LinearIndependent k φ → ∃ c : Fin (n + 1) → K,
    (∀ j < n, ∑ i, c i * D^[j] (φ i) = 0) ∧ ∑ i, c i * D^[n] (φ i) ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [Algebra K Ω]
      (γ : Fin (n + 1) → Ω), γ ≠ 0 → (∀ i, IsAlgebraic k (γ i)) → ∑ i, algebraMap K Ω (c i) * γ i ≠ 0

def GermCondition_2 : Prop := FrameGenusCondition → GermDerivationCondition

def BinaryPolynomialMonicCondition : Prop := ∀ (f φ : BinaryPolynomialImpl), f.Monic → 1 ≤ f.natDegree → (∀ O, UpdateCondition_2 f O → ι φ / ι (C X) ∈ O) →
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : E, algebraMap E Ω c ∈ O) → x ∉ O → aevalAeval x ρ f = algebraMap E Ω (ι f) →
      ∃ γ : Ω, IsAlgebraic ℚ⟮ι f⟯ γ ∧ O.valuation (aevalAeval x ρ φ / x - γ) < 1

def CharZeroMonicCondition_3 : Prop := ∀ (K : Type) [Field K] [CharZero K] (F Φ : K[X][X]), F.Monic →
  (∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] (O : ValuationSubring Ω) (x ρ : Ω),
    (∀ c : K, algebraMap K Ω c ∈ O) → x ∉ O → aevalAeval x ρ F = 0 → O.valuation (aevalAeval x ρ Φ / x) = 1) →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = F.natDegree

def TaylorExpansionImpl : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K), ∃ τ : K →+* PowerSeries K,
  ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial

def PowerSeriesAevalAevalCondition : Prop := ∀ (K : Type) [Field K] (F Φ : K[X][X]) (x : K) (η : PowerSeries K) (n : ℕ),
  aevalAeval (PowerSeries.C x + PowerSeries.X) η F = 0 →
  (derivative F).evalEval x (PowerSeries.constantCoeff η) ≠ 0 →
  (aevalAeval (PowerSeries.C x + PowerSeries.X) η Φ).order = n →
  Module.finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 →
  ∃ x' y' : K, F.evalEval x' y' = 0 ∧ (x', y') ≠ (x, PowerSeries.constantCoeff η)

def BinaryPolynomialNatDegreeCondition : Prop := ∀ (f : BinaryPolynomialImpl) (φ : Fin f.natDegree → BinaryPolynomialImpl), f.Monic → ClosedImpl f → NumberFieldGermCondition_5 f φ →
  ¬ Function.Injective (ev f)

def TaylorExpansionCondition_3 : Prop := BinaryPolynomialNatDegreeCondition_2 → GermDerivationCondition → BinaryPolynomialMonicCondition → CharZeroMonicCondition_3 → TaylorExpansionImpl → PowerSeriesAevalAevalCondition → BinaryPolynomialNatDegreeCondition

def BinaryPolynomialSmoothCondition : Prop := ∀ f : BinaryPolynomialImpl, {a : ℚ | ¬ SmoothImpl (f - C (C a))}.Finite

def SubmoduleColIdentityCondition : Prop := ∀ G : BinaryPolynomialImpl, G.Monic → SmoothImpl G → ∃ (w : ℚ[X]) (p q : BinaryPolynomialImpl), w ≠ 0 ∧ p * G + q * derivative G = C w

def CharZeroAlgebraicClosureCondition : Prop := ∀ f A : BinaryPolynomialImpl, f.Monic → 1 ≤ f.natDegree → UpdateConditionValuationCondition_2 f A →
  {a : ℚ | ¬ TopologicalSpaceSpaceCondition_2 (f - C (C a)) (A %ₘ (f - C (C a)))}.Finite

def BinaryPolynomialMonicCondition_4 : Prop := ∀ (f : BinaryPolynomialImpl) (A : Fin 2 → BinaryPolynomialImpl), f.Monic → 1 ≤ f.natDegree → ClosedImpl f →
  LinearIndependent ℚ⟮ι f⟯ (fun i => ι (A i)) → (∀ i, UpdateConditionValuationCondition_2 f (A i)) → {a : ℚ | ¬ ValuationCondition f a}.Finite

def ArithmeticDeductionCondition_15 : Prop := BinaryPolynomialNatDegreeCondition_2 → BinaryPolynomialSmoothCondition → SubmoduleColIdentityCondition → CharZeroAlgebraicClosureCondition → BinaryPolynomialMonicCondition_4

def Lift : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : ComputableIrreducibleCondition K) (O : ValuationSubring K),
  ∃ (P' : ComputableIrreducibleCondition (AlgebraicClosure K)) (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧
    P'.y = algebraMap K _ P.y ∧ O'.comap (algebraMap K _) = O ∧ ∀ z, P'.D₁ (algebraMap K _ z) = algebraMap K _ (P.D₁ z) ∧
      P'.D₂ (algebraMap K _ z) = algebraMap K _ (P.D₂ z)

def NumberFieldFinitePlaceCondition_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : ComputableIrreducibleCondition K) (O : ValuationSubring K) (z : K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → O ≠ ⊤ → LeadInlCarrier O z → ∃ π : K, π ≠ 0 ∧ O.valuation π < 1 ∧
    (∀ w, O.valuation w < 1 → w / π ∈ O) ∧ ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w

def Frame : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : ComputableIrreducibleCondition K) (O : ValuationSubring K),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → MvPolynomialPrimeCondition O → ∃ u ∈ O, ∃ v ∈ O, ∃ (P' : ComputableIrreducibleCondition (AlgebraicClosure K))
    (O' : ValuationSubring (AlgebraicClosure K)), P'.x = algebraMap K _ P.x ∧ P'.y = algebraMap K _ P.y ∧
      O'.comap (algebraMap K _) = O ∧ ∀ φ : K, P'.MvPolynomialIsHomogeneousCondition_10 O' (algebraMap K _ φ) → ∃ c ∈ O, φ = c * P.arithmeticEqMvPolynomial u v

def PlaceConditionCondition_2 : Prop := CharZeroIsAlgClosedCondition_38 → Lift → NumberFieldFinitePlaceCondition_2 → Frame

def EndCondition : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (P : ComputableIrreducibleCondition M) (O : ValuationSubring M)
  (G A : BinaryPolynomialImpl), G.Monic → SmoothImpl G → TopologicalSpaceSpaceCondition_2 G A → (∀ q : ℚ, (q : M) ∈ O) → ¬ LeadInlCarrier O P.x → P.MvPolynomialIsHomogeneousCondition_10 O (P.instMulIdentityCard A / P.instMulIdentityCard G)

def EndConditionCondition : Prop := SubmoduleColIdentityCondition → EndCondition

def CharZeroValuationSubringCondition_27 : Prop := ∀ (M : Type) [Field M] [CharZero M] (P : ComputableIrreducibleCondition M) (O : ValuationSubring M) (G A : BinaryPolynomialImpl),
  G.Monic → SmoothImpl G → TopologicalSpaceSpaceCondition_2 G A → O ≠ ⊤ → LeadInlCarrier O P.x → 1 ≤ O.valuation (P.instMulIdentityCard G) → P.MvPolynomialIsHomogeneousCondition_10 O (P.instMulIdentityCard A / P.instMulIdentityCard G)

def ArithmeticDeductionCondition_10 : Prop := SubmoduleColIdentityCondition → CharZeroValuationSubringCondition_27

def CharZeroBinaryPolynomialCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (P : ComputableIrreducibleCondition K) (s : K) (f A₁ A₂ B : BinaryPolynomialImpl) (a b : ℚ),
  FiniteDimensional ℚ⟮P.x, P.y⟯ K → f.Monic → a ≠ b → s ^ 3 * (P.instMulIdentityCard f - b) = P.instMulIdentityCard f - a → SmoothImpl (f - C (C a)) →
  SmoothImpl (f - C (C b)) → TopologicalSpaceSpaceCondition_2 (f - C (C a)) A₁ → TopologicalSpaceSpaceCondition_2 (f - C (C a)) A₂ → TopologicalSpaceSpaceCondition_2 (f - C (C b)) B →
  ∀ O, MvPolynomialPrimeCondition O → P.ChartAsIdealCondition O 3 (P.instMulIdentityCard (A₁ * A₂ * B) / ((P.instMulIdentityCard f - a) ^ 2 * (P.instMulIdentityCard f - b)))

def FrameEndConditionCondition : Prop := SubmoduleColIdentityCondition → Frame → EndCondition → CharZeroValuationSubringCondition_27 → CharZeroBinaryPolynomialCondition

def UniformlyEncardCondition : Prop := ∀ (f : BinaryPolynomialImpl) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → SmoothImpl (f - C (C a)) →
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (P : ComputableIrreducibleCondition K) (s : K), ℚ⟮P.x, P.y, s⟯ = ⊤ ∧
    FiniteDimensional ℚ⟮P.x, P.y⟯ K ∧ s ^ 3 * (P.instMulIdentityCard f - b) = P.instMulIdentityCard f - a ∧ ∀ (F : Type) [Field F] [CharZero F]
      (p : Fin 3 → F), p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a →
        ∀ R : MvPolynomial (Fin 3) ℚ, MvPolynomial.aeval ![P.x, P.y, s] R = 0 → MvPolynomial.aeval p R = 0

def LinearIndependentAdjoinCondition : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [CharZero Ω] (P : ComputableIrreducibleCondition K) (x ρ : Ω)
  (U V W : BinaryPolynomialImpl), U ≠ 0 → aevalAeval x ρ U = 0 → Transcendental ℚ (aevalAeval x ρ V / aevalAeval x ρ W) →
    AlgebraicIndependent ℚ ![P.instMulIdentityCard U / P.instMulIdentityCard W, P.instMulIdentityCard V / P.instMulIdentityCard W]

def FrameSubmoduleCondition_3 : Prop := ∀ (f : BinaryPolynomialImpl) (a b : ℚ), f.Monic → 1 ≤ f.natDegree → a ≠ b → ValuationCondition f a → ValuationCondition f b →
  ∃ H : BinaryPolynomialImpl, H ≠ 0 ∧ ArithmeticDeductionCondition_22 f a b H

def TowerConstantsFinrankCondition_2 : Prop := CharZeroAlgebraicIndependent_7 → CharZeroBinaryPolynomialCondition → UniformlyEncardCondition → LinearIndependentAdjoinCondition → FrameSubmoduleCondition_3

def FamIsAlgebraicCondition : Prop := ∀ (f G : BinaryPolynomialImpl) (a b : ℚ), Irreducible G → a ≠ b → (ev f '' {z | ev G z = 0}).Finite ∨
  (ev f '' {z | ev G z = 0})ᶜ.Finite ∨ ∃ R : BinaryPolynomialImpl, R.Monic ∧ Irreducible R ∧ 2 ≤ R.natDegree ∧
    {z | ev G z = 0 ∧ ∀ θ, R.evalEval ((ev f z - a) / (ev f z - b)) θ ≠ 0}.Finite

def BinaryPolynomialMonicCondition_3 : Prop := ∀ (R : BinaryPolynomialImpl) (c c' : ℚ) (q q' : ℚ[X]), R.Monic → Irreducible R → 2 ≤ R.natDegree → c ≠ 0 →
  c' ≠ 0 → aevalAeval (C c * X ^ 3) q R = 0 → aevalAeval (C c' * X ^ 3) q' R = 0 → ∃ r : ℚ, c = c' * r ^ 3

def ValuationSubringSubalgebraCondition : Prop := ∀ (f H : BinaryPolynomialImpl) (a b : ℚ), a ≠ b → H ≠ 0 → ArithmeticDeductionCondition_22 f a b H → ¬ Function.Bijective (ev f)

def ArithmeticConditionCondition_20 : Prop := BinaryPolynomialMonicCondition_2 → FamIsAlgebraicCondition → BinaryPolynomialMonicCondition_3 → ValuationSubringSubalgebraCondition

structure BirationalData : Prop where
  mvPolynomialDvdAeval : ValuationFilterCondition
  wittVectorCoeff : PrimeWittVectorCondition_3
  logPos : SubReadSurjReadData
  reduceShiftInProof : ArithmeticDeductionCondition_2
  closedCondition_13 : ClosedCondition_4
  shortPrimes : LiftBoundConditionCondition
  addZeroUnfold : FrameGenusCondition
  derivationSubalgebraOpens : BinaryPolynomialNatDegreeCondition_2
  matrixDet_15 : GermCondition_2
  transcendentalIsFractionRing : BinaryPolynomialMonicCondition
  algebraicClosureRatFunc : CharZeroMonicCondition_3
  taylor : TaylorExpansionImpl
  pushNotInProof_14 : PowerSeriesAevalAevalCondition
  hcomapEqNatDegree : TaylorExpansionCondition_3
  polynomialFiniteSetOfPredIsRoot : BinaryPolynomialSmoothCondition
  simple : SubmoduleColIdentityCondition
  specialiseImpl : CharZeroAlgebraicClosureCondition
  hcomapEqHSpec : ArithmeticDeductionCondition_15
  lift : Lift
  hoverSubmodule : NumberFieldFinitePlaceCondition_2
  frameInProof_18 : PlaceConditionCondition_2
  indicatorIdentity_7 : EndConditionCondition
  ratFunc_52 : ArithmeticDeductionCondition_10
  arithmeticDeduction_4 : FrameEndConditionCondition
  cover : UniformlyEncardCondition
  independent : LinearIndependentAdjoinCondition
  hsHcard : TowerConstantsFinrankCondition_2
  residueNeEval : FamIsAlgebraicCondition
  hcInProof : BinaryPolynomialMonicCondition_3
  aevalAevalDerivative : ArithmeticConditionCondition_20

theorem BirationalData.top (h : BirationalData) (L : CharZeroAlgebraicIndependent_7) (I : CharZeroIsAlgClosedCondition_38) (R : CastPosDefCondition) : NoRatPairing := by
  intro f hf
  obtain ⟨g, hm, hd, hb⟩ := h.mvPolynomialDvdAeval f hf
  have hd' : 1 ≤ g.natDegree := by omega
  have hH := h.reduceShiftInProof h.wittVectorCoeff h.logPos
  have hc := h.closedCondition_13 hH g hb.2
  rcases h.shortPrimes R g hm hd' hc with ⟨φ, hφ⟩ | ⟨A, hA, hA'⟩
  · exact h.hcomapEqNatDegree h.derivationSubalgebraOpens (h.matrixDet_15 h.addZeroUnfold) h.transcendentalIsFractionRing h.algebraicClosureRatFunc h.taylor h.pushNotInProof_14
      g φ hm hc hφ hb.1
  · have hfin := h.hcomapEqHSpec h.derivationSubalgebraOpens h.polynomialFiniteSetOfPredIsRoot h.simple h.specialiseImpl g A hm hd' hc hA hA'
    obtain ⟨a, ha⟩ := hfin.exists_notMem
    obtain ⟨b, hb'⟩ := (hfin.insert a).exists_notMem
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, not_or, not_not] at ha hb'
    obtain ⟨H, h0, hHImpl⟩ := h.hsHcard L (h.arithmeticDeduction_4 h.simple (h.frameInProof_18 I h.lift h.hoverSubmodule)
      (h.indicatorIdentity_7 h.simple) (h.ratFunc_52 h.simple)) h.cover h.independent g a b hm hd' (Ne.symm hb'.1) ha hb'.2
    exact h.aevalAevalDerivative hH h.residueNeEval h.hcInProof g H a b (Ne.symm hb'.1) h0 hHImpl hb

end Arithmetic.Deduction.RationalValues
