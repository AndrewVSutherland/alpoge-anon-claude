import P.NumberFieldHouses.SlopeTwoReduction.SymbolUse
import P.NumberFieldHouses.SlopeTwoReduction.UseExt
import P.NumberFieldHouses.SlopeTwoReduction.AllFieldsAt

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

section Defs
variable {F : Type} [Field F] [NumberField F]
def multiplicityAsIdeal (v : HeightOneSpectrum (𝓞 F)) : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
structure ElimInrCondition (x : F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : x * ((a + b : 𝓞 F) : F) = a ∧ a * b * (a + b) ≠ 0
  mem : a ∈ idealInProof_15 F ∧ b ∈ idealInProof_15 F
  le : varLocalHeight a ≤ θ ∧ varLocalHeight b ≤ θ ∧ varLocalHeight (a + b) ≤ θ ∧ logFinrank_4 2 F ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 3) ≤ max (v a) (v b)
def elimValueValue {r : ℕ} (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : IhCases r → 𝓞 F := Sum.elim ![a, b] fun x => t x.2
structure ExpBoundCondition {r : ℕ} (f : FrameTopSideSideData r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : Prop where
  flat : t 3 = 1 ∧ ∀ i, RedBaseCondition 2 (t i) ∧ varLocalHeight (t i) ≤ f.expBound i * θ
  rel : aeval (elimValueValue a b t) f.hNeBoundedDegree = 0
  form : ∀ s, aeval (elimValueValue a b t) (f.natDegreeIdentity s) ≠ 0 ∧ varLocalHeight (aeval (elimValueValue a b t) (f.natDegreeIdentity s)) ≤ f.inlInProof_13 s * θ
def valuationIdentityAeval {r : ℕ} (f : FrameTopSideSideData r) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (s : Fin 6) : ℝ :=
  valuationIdentity v (aeval (elimValueValue a b t) (f.natDegreeIdentity s))
def inlLog_2 {r : ℕ} (f : FrameTopSideSideData r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : InfinitePlace F) (s : Fin 6) : ℝ :=
  f.inlInProof_13 s * θ - Real.log (v ((aeval (elimValueValue a b t) (f.natDegreeIdentity s) : 𝓞 F) : F))
end Defs
def SignIdentityWittVectorCondition {r : ℕ} (f : FrameTopSideSideData r) (m δ y : ℕ) : Prop := f.isLeft ∧ δ + 1 ≤ f.e * y ∧ y ≤ max m (δ + 1) ∧
  if f.shift then m = 0 ∧ f.e = δ + 1 ∧ f.k = 1 ∧ y = 1 else f.k * y ≤ m
def logInProof {r : ℕ} (f : FrameTopSideSideData r) (m δ y : ℕ) : ℕ := if f.shift then δ else max (f.e * y) (δ + 1 + m - f.k * y)

def MvPolynomialNatDegreeCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ∃ a b, ElimInrCondition x (AbcStatement.ht x + logFinrank_4 2 F) a b
def ModelNumberFieldCondition : Prop := ∀ (r m δ : ℕ) (j : Fin 3), 2 ≤ r → ∃ (f : FrameTopSideSideData r) (y : ℕ), f.fieldIdentity = j ∧ SignIdentityWittVectorCondition f m δ y ∧
  r * logInProof f m δ y ≤ r * min m 1 + (r + 2) * δ + m
def NumberFieldIdealCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (c : HeightOneSpectrum (𝓞 F) → 𝓞 F) (e : HeightOneSpectrum (𝓞 F) → ℕ) (I : Ideal (𝓞 F)) (η : F) (ν : ℝ), I ≠ ⊥ →
  ∑ v ∈ S, e v * eNNRealLeMetric v + Real.log (Ideal.absNorm I) + ∑ v : InfinitePlace F, v.mult * Real.posLog (v η) ≤ finrank ℚ F * ν →
  ∃ z : 𝓞 F, z ≠ 0 ∧ (∀ v ∈ S, z - c v ∈ v.asIdeal ^ e v) ∧ (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z ∈ v.asIdeal ^ j) ∧
    ∀ v : InfinitePlace F, v z * max 1 (v η) ≤ 3 * finrankExp F * Real.exp ν
def NumberFieldHeightOneSpectrum_44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : FrameTopSideSideData r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m y : HeightOneSpectrum (𝓞 F) → ℕ), ElimInrCondition x θ a b → f.isLeft →
  (∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ valuationIdentity v (![a, b, a + b] f.fieldIdentity) = valuationIdentity v (![b, a, a] f.fieldIdentity) + m v ∧
    SignIdentityWittVectorCondition f (m v) (multiplicityAsIdeal v) (y v)) → ∃ t, ExpBoundCondition f θ a b t ∧ ∀ v ∈ S,
    f.LeastShiftRelSymbolData (valuationIdentityAeval f a b t v) (valuationIdentityAeval f a b t v 0 + valuationIdentityAeval f a b t v 1 - logInProof f (m v) (multiplicityAsIdeal v) (y v)) ∧
    ∑ s, valuationIdentityAeval f a b t v s ≤ 6 * valuationIdentity v (a * b * (a + b)) + 3 * logInProof f (m v) (multiplicityAsIdeal v) (y v)
def NumberFieldInfinitePlaceCondition_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3), 2 ≤ r →
  4 * r ≤ θ → ElimInrCondition x θ a b → ∃ t, ExpBoundCondition (.inr j : FrameTopSideSideData r) θ a b t ∧ ∀ v : InfinitePlace F,
    (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
    let o := inlLog_2 (.inr j : FrameTopSideSideData r) θ a b t v
    FrameTopSideSideData.LeastShiftRelSymbolData (.inr j : FrameTopSideSideData r) o (o 0 + o 1 - (o 0 / r + 6 * r)) ∧ o 1 ≤ 4 ∧ ∑ s, o s ≤ 3 * o 0 + 20 * r
def NumberFieldHeightOneSpectrum_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (m : HeightOneSpectrum (𝓞 F) → ℕ)
  (j' : InfinitePlace F → Fin 3), ElimInrCondition x θ a b → (∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal) →
  (∀ v ∈ S, (∀ i, valuationIdentity v (![a, b, a + b] i) ≤ valuationIdentity v (![a, b, a + b] (j v))) ∧
    valuationIdentity v (![a, b, a + b] (j v)) = valuationIdentity v (![b, a, a] (j v)) + m v) →
  (∀ (v : InfinitePlace F) i, v ((![a, b, a + b] (j' v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
  let P := ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((![a, b, a + b] (j' v) : 𝓞 F) : F)))
  finrank ℚ F * (θ - AbcStatement.ht x - 4) ≤ ∑ v ∈ S, valuationIdentity v (![b, a, a] (j v)) * eNNRealLeMetric v ∧
  finrank ℚ F * (3 * AbcStatement.ht x - 8) ≤ ∑ v ∈ S, m v * eNNRealLeMetric v + P ∧
  ∑ v ∈ S, valuationIdentity v (a * b * (a + b)) * eNNRealLeMetric v + P ≤ finrank ℚ F * (3 * θ) ∧
  ∑ v ∈ S, (min (m v) 1 : ℕ) * eNNRealLeMetric v ≤ finrank ℚ F * AbcStatement.logarithmicRadical x ∧
  ∑ v ∈ S, multiplicityAsIdeal v * eNNRealLeMetric v ≤ finrank ℚ F * cfInProof F

def existsSubalgebraAlgebraicIndependent (r : ℕ) : ℕ := 10 ^ 5 * r
def numberFieldAbcStatement (r : ℕ) : ℕ := (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1) ^ 6
def SubmonoidCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ), 10 ≤ r →
  ElimInrCondition x θ a b → θ ≤ 500 * AbcStatement.ht x → 40 * r ^ 2 ≤ AbcStatement.ht x →
  AbcStatement.logarithmicRadical x + (1 + 2 / r) * cfInProof F ≤ (1 / 2 - 4 / r) * AbcStatement.ht x →
  ∃ c : UniformlyEncardCondition F 2 (numberFieldAbcStatement r) (IhCases r) (FrameTopSideSideData r) (FrameTopSideSideData r) (Fin 6 → Fin (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1)),
    c.θ = θ ∧ (∀ i, c.z (.inl i) = ![a, b] i ∧ c.w (.inl i) = 1) ∧ ∀ (p : ℕ) [Fact p.Prime], numberFieldAbcStatement r < p →
      ∀ (B A : Fin 3 → MvPolynomial (Fin 2) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (P : ExpSymSubmoduleValuationSubringData p 2 (IhCases r)), (∀ v, EtaleCoordinatesCondition_8 (B v) (A v)) →
      (∀ f : FrameTopSideSideData r, natDegreeLtDerivative (B f.fieldIdentity) (A f.fieldIdentity) (symbol p 2 f.computableGt) (symbol p 2 f.snd) = P) → c.ClassesCondition p (P ^ existsSubalgebraAlgebraicIndependent r)
def cellInProof (t : ℕ) : ℕ := 30 * (t + 1)
def cellInProof_3 (C : ℕ → ℕ → ℕ) (t : ℕ) : ℕ := C (numberFieldAbcStatement (cellInProof t)) (numberFieldAbcStatement (cellInProof t)) + 40 * cellInProof t ^ 2

def ArithmeticCondition_30 : Prop := NumberFieldFractionalIdealCondition → MvPolynomialNatDegreeCondition_2
def SubmonoidConditionCondition_2 : Prop := NumberFieldFractionalIdealCondition_2 → NumberFieldIdealCondition
def FactorialOrderCondition_2 : Prop := ArithmeticAllDegreesFormCondition_7 → KaehlerDifferentialCondition → NumberFieldHeightOneSpectrum_11 → NumberFieldIdealCondition → NumberFieldHeightOneSpectrum_44
def FactorialOrderCondition_3 : Prop := ArithmeticAllDegreesFormCondition_7 → KaehlerDifferentialCondition → NumberFieldHeightOneSpectrum_11 → NumberFieldFractionalIdealCondition → NumberFieldInfinitePlaceCondition_18
def FactorialOrderCondition : Prop := KaehlerDifferentialCondition → NumberFieldHeightOneSpectrum_11 → ModelNumberFieldCondition → NumberFieldHeightOneSpectrum_44 → NumberFieldInfinitePlaceCondition_18 → NumberFieldHeightOneSpectrum_6 → ModelAlgIccCondition →
  NumberFieldFinrankCondition_27 → PrimeMvPolynomialCondition_32 → SubmonoidCondition_3
def SlopeTwoWithCondition : Prop := PrimeMvPolynomialCondition_9 → MvPolynomialNatDegreeCondition_2 → SubmonoidCondition_3 → SpacePtsConditionCondition → ∀ (E : ℕ) (C : ℕ → ℕ → ℕ), 2 ≤ E →
  (∀ a, 3 ≤ a → NumberFieldCardCondition_26 E 2 a (C a)) → SlopeTwoWith (cellInProof_3 C) E

end Arithmetic.Flat.SlopeTwoReduction
