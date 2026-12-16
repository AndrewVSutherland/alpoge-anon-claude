import P.PointedCurveHeights.CurvesDiscsAndForms.NumberFieldFinitePlaceCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.SmoothCurve

noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module IntermediateField NumberField
open scoped LaurentSeries

section
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def TranscendentalFiniteDimensional : Prop := ∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K

def IsFunctionFieldImpl : Prop := TranscendentalFiniteDimensional k K ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x

def submoduleInProof_56 : Submodule k Ω[K⁄k] := ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O), formsOn k O

def maximalIdealEqLog : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}

end

def OrderLocalRingCondition {F : Type} [Field F] {C : SmoothCurve F} (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ localRing x.valuationLtOne_4

def FunctionFieldGenusAndPoints : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F), IsFunctionFieldImpl F C.field ∧
  C.forms = submoduleInProof_56 F C.field ∧ AlgebraMapRangeCondition F C.field C.genus ∧
    ∃ e : C.Point ≃ maximalIdealEqLog F C.field, ∀ x, (e x).1.toSubring = localRing x.valuationLtOne_4

def PerfectFieldSmoothCurveCondition : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurve F),
  (∀ x : C.Point, ∃ j, OrderLocalRingCondition x j) ∧ (∀ j : C.field →ₐ[F] F⸨X⸩, (∃ t, (j t).order = 1) → ∃ x, OrderLocalRingCondition x j) ∧
    ∀ x : C.Point, ∃ U : C.X.Opens, (U : Set C.X) = {x.valuationLtOne_4}ᶜ ∧
      ∀ j, OrderLocalRingCondition x j → (regularOff j : Set F⸨X⸩) = j '' specialisesLeLogHeight U

def NumberFieldSmoothCurveCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (C.GrpOverCondition O ↔ ValuationSubringAlgebraMapCondition_6 C.field C.genus w.1)

def InjectiveSupportMonomialCondition : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K], IsFunctionFieldImpl F K →
  ∃ C : SmoothCurve F, Nonempty (C.field ≃ₐ[F] K)

def NumberFieldSmoothCurveCondition_46 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurve F) (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩)
  (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))), finrank ℚ F ≤ r → C.genus = g → OrderLocalRingCondition x j →
  C.PrimeIsDedekindDomainCondition S → ∀ m : ℕ, 0 < m → InfinitePlaceFinitePlaceCondition_5 m (extend (regularOff j) E) (m * finrank F E *
    ((1 + ε) * (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)|) + B))

end Arithmetic.SmoothCurve
