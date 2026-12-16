module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Polynomial IntermediateField
open Corollaries.Curves Corollaries.IsSquareCosphericalTheory

def PowerSeriesConstantCoeffCondition_2 : Prop :=
  ∀ (k : Type) [Field k] (g : (PowerSeries k)[X]) (b : k),
    PowerSeries.constantCoeff (g.eval (PowerSeries.C b)) = 0 →
      PowerSeries.constantCoeff (g.derivative.eval (PowerSeries.C b)) ≠ 0 →
        ∃ s : PowerSeries k, PowerSeries.constantCoeff s = b ∧ g.eval s = 0

def CorollariesCondition_483 : Prop := PowerSeriesConstantCoeffCondition_2 → PolynomialEvalEvalCondition_2

def CharZeroLaurentSeriesCondition : Prop :=
  ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (φ : K →ₐ[k] LaurentSeries k) (f : K) (r : E)
    (s : PowerSeries k) (q : k), K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
      φ f = (s : LaurentSeries k) → PowerSeries.constantCoeff s = q ^ 2 → q ≠ 0 →
        ∃ ψ : E →ₐ[k] LaurentSeries k, ∀ x : K, ψ (algebraMap K E x) = φ x

def CorollariesCondition_448 : Prop := PowerSeriesConstantCoeffCondition_2 → CharZeroLaurentSeriesCondition

def LaurentSeriesIsAlgebraicCondition : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (ψ : E →ₐ[k] LaurentSeries k),
    (∀ x : E, IsAlgebraic k x → ∃ c : k, algebraMap k E c = x) ∧
      ∃ O ∈ pointsImpl k E, ∀ (x : E) (s : PowerSeries k), ψ x = (s : LaurentSeries k) →
        O.valuation (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1

def IsOpenImmersionIsIntegralCondition : Prop :=
  ∀ (k : Type) [Field k] (G : k[X][X]), Irreducible G → 0 < G.natDegree →
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t y : K), IsModel G t y

def EvalRingHomNatDegreeCondition {k : Type} [Field k] (G : k[X][X]) (x : k) : Prop :=
  (G.map (evalRingHom x)).natDegree = G.natDegree ∧ (G.map (evalRingHom x)).Separable

def CharZeroIrreducibleCondition : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (G : k[X][X]) (n : ℕ), Irreducible G → 2 ≤ G.natDegree →
    DegreeLe G n → (∀ x : k, {y : k | G.evalEval x y = 0}.encard ≤ n) ∧
      (∀ y : k, {x : k | G.evalEval x y = 0}.encard ≤ n) ∧
      {x : k | ¬ EvalRingHomNatDegreeCondition G x}.encard ≤ (3 * n ^ 2 : ℕ)

def IrreducibleNatDegreeCondition : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y : K) (x : k) (h : k[X]), IsModel G t y →
      Irreducible G → 0 < h.natDegree → h ∣ G.map (evalRingHom x) →
        ∃ O : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ O) ∧ algebraMap K E y ∈ O ∧
          O.valuation (algebraMap K E t - algebraMap k E x) < 1 ∧
          O.valuation (aeval (algebraMap K E y) h) < 1

def NumberFieldHeightOneSpectrum_27 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K),
    (∀ l, IsIntegral (Algebra.adjoin k {𝓑.t}) (𝓑.ω l)) ∧
      ∃ Δ : k[X], Δ ≠ 0 ∧ Δ.natDegree ≤ 2 * ∑ l, 𝓑.d l ∧ ∀ s : K,
        (∀ l, (Algebra.trace k⟮𝓑.t⟯ K (s * 𝓑.ω l) : K) ∈ Algebra.adjoin k {𝓑.t}) →
          ∃ c : Fin (𝓑.m + 1) → k[X], aeval 𝓑.t Δ * s = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l

def CharZeroTranscendentalCondition_18 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (p : k[X]),
    Transcendental k t → FiniteDimensional k⟮t⟯ K →
      (∀ s : K, (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
          (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}) →
        IsIntegral (Algebra.adjoin k {t}) (aeval t p * s)) →
      ∀ (c : k) (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) →
        O.valuation y < 1 → O.valuation (t - algebraMap k K c) < O.valuation y → p.eval c = 0

def CorollariesCondition_402 : Prop :=
  CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → NumberFieldHeightOneSpectrum_27 → CharZeroTranscendentalCondition_18 → AtTopPullCondition

def CharZeroTranscendentalCondition_22 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K), Transcendental k t →
    FiniteDimensional k⟮t⟯ K → Function.Surjective fun s : K => s • KaehlerDifferential.D k K t

def CharZeroTranscendentalCondition_26 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (ι : Type) [Fintype ι]
    (b : ι → K) (N : ℕ), Transcendental k t → Submodule.span k⟮t⟯ (Set.range b) = ⊤ →
      (∀ i, IsIntegral (Algebra.adjoin k {t}) (b i)) →
      (∀ i, IsIntegral (Algebra.adjoin k {t⁻¹}) (b i / t ^ N)) → functionFieldGenus k K ≤ Fintype.card ι * N

def CorollariesCondition_336 : Prop := NumberFieldIsIntegralCondition → CharZeroTranscendentalCondition_22 → CharZeroTranscendentalCondition_26

def subalgebraMetric {k K : Type} [Field k] [Field K] [Algebra k K] (φ : k[X][X]) (t y : K) : K :=
  φ.eval₂ (aeval t : k[X] →ₐ[k] K).toRingHom y

def NatDegreeAlgebraMapCondition_2 : Prop :=
  ∀ (k K E : Type) [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] (G : k[X][X]) (t y f : K) (r : E) (n : ℕ), IsModel G t y →
      G.natDegree ≤ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E f →
        Transcendental k (algebraMap K E t) ∧
          Submodule.span k⟮algebraMap K E t⟯ (Set.range fun p : Fin n × Fin 2 =>
            algebraMap K E y ^ (p.1 : ℕ) * r ^ (p.2 : ℕ)) = ⊤

def DegreeLeSubalgebraMetricCondition : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (G φ : k[X][X]) (t y r : E) (n i j : ℕ),
    t ≠ 0 → G ≠ 0 → DegreeLe G n → DegreeLe φ n → subalgebraMetric G t y = 0 → r ^ 2 = subalgebraMetric φ t y →
      i < n → j < 2 →
        IsIntegral (Algebra.adjoin k {t})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j) ∧
          IsIntegral (Algebra.adjoin k {t⁻¹})
            ((aeval t G.leadingCoeff * y) ^ i * (aeval t G.leadingCoeff ^ n * r) ^ j /
              t ^ (2 * n ^ 2))

def CharZeroDegreeLeCondition : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G φ : k[X][X]) (t y : K) (r : E), IsModel G t y →
      DegreeLe G n → DegreeLe φ n → K⟮r⟯ = ⊤ → r ^ 2 = algebraMap K E (subalgebraMetric φ t y) →
        functionFieldGenus k E ≤ 4 * n ^ 3

def CorollariesCondition_353 : Prop := NatDegreeAlgebraMapCondition_2 → DegreeLeSubalgebraMetricCondition → CharZeroTranscendentalCondition_26 → CharZeroDegreeLeCondition

def EvalEvalCondition_2 {k : Type} [Field k] {b : ℕ} (G : k[X][X]) (p : Fin b → k × k) : Prop :=
  (∀ i, G.evalEval (p i).1 (p i).2 = 0 ∧ EvalRingHomNatDegreeCondition G (p i).1) ∧
    ∀ i j, i ≠ j → G.evalEval (p i).1 (p j).2 ≠ 0

def PerfectFieldFinsuppMembership : Prop :=
  ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E] [Algebra k E]
    [Algebra K E] [IsScalarTower k K E] (G : k[X][X]) (t y : K) (r : E)
    (p : Fin (4 * n + 1) → k × k), IsModel G t y → Irreducible G → 2 ≤ G.natDegree →
      G.natDegree ≤ n → EvalEvalCondition_2 G p → IsCurveFunctionField k E → K⟮r⟯ = ⊤ →
        r ^ 2 = algebraMap K E
          (∏ i, (t - algebraMap k K (p i).1) * (y - algebraMap k K (p i).2)) → 2 ≤ functionFieldGenus k E

def GcdConditionCondition : Prop := NatDegreeAlgebraMapCondition_2 → IrreducibleNatDegreeCondition → AtTopPullCondition → PerfectFieldFinsuppMembership

def NumberFieldFinrankCondition_196 (c d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (K : Type) [Field K] [Algebra F K],
    IsCurveFunctionField F K → 2 ≤ functionFieldGenus F K → functionFieldGenus F K ≤ c → (pointsImpl F K).encard ≤ U

def NumberFieldFinrankCondition_336 (n d U : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (p : Fin (4 * n + 1) → F × F),
    finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → DegreeLe G n → EvalEvalCondition_2 G p →
      {z : F × F | G.evalEval z.1 z.2 = 0 ∧ G.derivative.evalEval z.1 z.2 ≠ 0 ∧
        ∃ q : F, q ≠ 0 ∧ ∏ i, (z.1 - (p i).1) * (z.2 - (p i).2) = q ^ 2}.encard ≤ U

def CorollariesCondition_312 : Prop :=
  IsOpenImmersionIsIntegralCondition → PolynomialEvalEvalCondition_2 → CharZeroLaurentSeriesCondition → LaurentSeriesIsAlgebraicCondition → NatDegreeAlgebraMapCondition_2 → PerfectFieldFinsuppMembership →
    CharZeroDegreeLeCondition → ∀ n d U : ℕ, NumberFieldFinrankCondition_196 (4 * (4 * n + 1) ^ 3) d U →
      NumberFieldFinrankCondition_336 n d U

def NumberFieldPolynomialCondition_6 (n d N : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : F[X][X]) (T : Set (F × F)), finrank ℚ F = d →
    Irreducible G → 2 ≤ G.natDegree → DegreeLe G n → (∀ p ∈ T, G.evalEval p.1 p.2 = 0) →
      (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def corollariesInProof_107 (n U : ℕ) : ℕ := 3 * n ^ 3 + (4 * n + 1) * (2 * n ^ 2) + U

def LiftCondition_153 : Prop :=
  CharZeroIrreducibleCondition → ∀ n d U : ℕ, NumberFieldFinrankCondition_336 n d U → NumberFieldPolynomialCondition_6 n d (corollariesInProof_107 n U)

end Corollaries.RationalDistanceSets
