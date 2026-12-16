import P.NumberFieldHouses.SlopeTwoReduction.Omega
import P.NumberFieldHouses.SlopeTwoReduction.SlopeTwoWithCondition
import P.NumberFieldHouses.CandidateOrderBounds.MaxCandidateOrder
import P.AbcPolynomialMethod.DerivativeIdealElimination.Factorial

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

abbrev FrameTopSideSideData (r : ℕ) : Type := Fin 3 × Option (Fin (r ^ 2))
abbrev IhCases (r : ℕ) : Type := Fin 2 ⊕ FrameTopSideSideData r × Fin 3
def pNeNatDegree : Fin 3 → ℤ := ![0, 1, -1]
def aevalNeIdeal {R : Type} [CommRing R] (j : Fin 3) (a b : R) : R := b - pNeNatDegree j * a
namespace FrameTopSideSideData
variable {r : ℕ} (f : FrameTopSideSideData r)
def e : ℕ := f.2.elim r (· + 1)
def expBound : Fin 3 → ℕ := f.2.elim ![1, 2, r + 1] fun _ => ![4, 8 * f.e + 9, 12 * f.e + 8]
def hNeBoundedDegree : MvPolynomial (IhCases r) ℤ :=
  X (.inr (f, 2)) * aevalNeIdeal f.1 (X (.inl 0)) (X (.inl 1)) - X (.inr (f, 0)) ^ f.e * X (.inr (f, 1))
def mvPolynomialInProof_4 (s l m : ℕ) : ℕ := submoduleInProof_26 m * ((f.e - 1) * l - s * f.e) - (f.e + m + 1)
end FrameTopSideSideData
def expBound (r : ℕ) : IhCases r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.expBound x.2
structure ElimInrCondition {F : Type} [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : 2 * x * b = (b - a : 𝓞 F) ∧ ∀ j, aevalNeIdeal j a b ≠ 0
  mem : Δ ∣ a ∧ Δ ∣ b ∧ Δ ≠ 0 ∧ 32 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ θ
  le : varLocalHeight a ≤ θ ∧ ∀ j, varLocalHeight (aevalNeIdeal j a b) ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)
def ExpBoundCondition {F : Type} [Field F] [NumberField F] {r : ℕ} (f : FrameTopSideSideData r) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (t : Fin 3 → 𝓞 F) :
    Prop := (∀ i, t i ≠ 0 ∧ Δ ∣ t i ∧ varLocalHeight (t i) ≤ f.expBound i * θ) ∧ t 2 * aevalNeIdeal f.1 a b = t 0 ^ f.e * t 1

def PrimeSubfieldCondition_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (f : FrameTopSideSideData r) (P : idealMvPowerSeries (PrimeFieldClosure p) (depInProof 2 (m + 1))), 1 ≤ r →
  4 * (r ^ 2 + 2) * submoduleMaxBeta_4 s l m + 1 ≤ k → P ∈ submoduleInProof_78 p (PrimeFieldClosure p) m (fun j => (pNeNatDegree j : WittVectorSubfieldCarrier p)) (r ^ 2) l (submoduleInProof_26 m) s →
  InfinitePlaceFinitePlaceCondition p (m + 1) k FrameTopSideSideData.hNeBoundedDegree (expBound r) (X (.inr (f, 2)) ^ submoduleMaxBeta_4 s l m)
    (fun _ : Unit => X (.inr (f, 0)) ^ f.mvPolynomialInProof_4 s l m) (fun _ => f.mvPolynomialInProof_4 s l m * f.expBound 0) Finset.univ
    (totalDegreeNatDegree s l m + submoduleMaxBeta_4 s l m * f.expBound 2)
    (ev (PrimeFieldClosure p) (depInProof 2 (m + 1)) (fun i => aevalIdentity p (fun _ : IhCases r => m + 1) (PrimeFieldClosure p) (.inl i)) P)
def MvPolynomialNatDegreeCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (ν : ℝ), x ≠ 0 → x ≠ 1 → Δ ≠ 0 →
  4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ ν → 8 * ν ≤ AbcStatement.ht x → ∃ a b, ElimInrCondition x Δ (AbcStatement.ht x + ν) a b ∧
    Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * (ν + 1)
def NumberFieldHeightOneSpectrum_44 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : FrameTopSideSideData r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (y : HeightOneSpectrum (𝓞 F) → ℕ), ElimInrCondition x Δ θ a b → f.2.isSome →
  (∀ v ∈ S, 0 < y v ∧ valuationIdentity v Δ ≤ y v ∧ f.e * y v ≤ valuationIdentity v (aevalNeIdeal f.1 a b)) →
  ∃ t, ExpBoundCondition f Δ θ a b t ∧ ∀ v ∈ S, valuationIdentity v (t 0) = y v ∧ valuationIdentity v (t 2) = valuationIdentity v Δ
def NumberFieldInfinitePlaceCondition_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3),
  2 ≤ r → 4 * r ≤ θ → ElimInrCondition x Δ θ a b → ∃ t, ExpBoundCondition ((j, none) : FrameTopSideSideData r) Δ θ a b t ∧ ∀ v : InfinitePlace F,
    r * Real.log (v (t 0)) ≤ (r - 1) * θ + Real.log (v ((aevalNeIdeal j a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (t 2))
def NumberFieldHeightOneSpectrum_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F), ElimInrCondition x Δ θ a b →
  ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (j' : InfinitePlace F → Fin 3),
    let G := ∑ v ∈ S, valuationIdentity v (aevalNeIdeal (j v) a b) * eNNRealLeMetric v +
      ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((aevalNeIdeal (j' v) a b : 𝓞 F) : F)))
    finrank ℚ F * (3 * AbcStatement.ht x - 20) ≤ G ∧ G ≤ finrank ℚ F * (3 * θ) ∧
    ∑ v ∈ S, eNNRealLeMetric v ≤ finrank ℚ F * AbcStatement.logarithmicRadical x ∧ ∑ v ∈ S, valuationIdentity v Δ * eNNRealLeMetric v ≤ finrank ℚ F * varLocalHeight Δ

def cellInProof (t : ℕ) : ℕ := maxCandidateOrder 3 t
def computableGt_3 (t : ℕ) : ℕ := cardMaxCandidateOrder (arithmeticMonicCondition 3) 3 t
def order (t : ℕ) : ℕ := sizeDepthFactorial 3 (computableGt_3 t) + 1
def countImpl (t : ℕ) : ℕ := max (10 * cellInProof t ^ 2) (order t)
def transcendentalEqFinrank (t : ℕ) : ℕ :=
  20 * cellInProof t ^ 2 * submoduleMaxBeta_4 (arithmeticMonicCondition 3) (computableGt_3 t) (sizeDepthFactorial 3 (computableGt_3 t)) + factorialInProof_7 3 (computableGt_3 t)
def matrixIdentity_3 (t : ℕ) : ℕ := cellInProof t * (cellInProof t ^ 2 + order t)
def SubmonoidCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (t : ℕ), x ≠ 0 → x ≠ 1 →
  matrixIdentity_3 t * logFinrank_4 (order t) F ≤ AbcStatement.ht x → AbcStatement.logarithmicRadical x ≤ (1 - 1 / (t + 1)) * AbcStatement.ht x →
  ∃ c : UniformlyEncardCondition F (order t) (transcendentalEqFinrank t) (IhCases (cellInProof t)) (FrameTopSideSideData (cellInProof t)) (FrameTopSideSideData (cellInProof t)) Unit,
    AbcStatement.ht x ≤ c.θ ∧ c.DerivationPosLastInclusionData .inl ∧ ∀ (p : ℕ) [Fact p.Prime], transcendentalEqFinrank t < p →
      ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ transcendentalEqFinrank t ∧
        grpOver p (fun _ : IhCases (cellInProof t) => order t) (PrimeFieldClosure p) (rename .inl h) ∈
          Submodule.span (PrimeFieldClosure p) {P | c.ClassesCondition p P} * submoduleDep p _ (PrimeFieldClosure p) 1 (transcendentalEqFinrank t)
def orderMatrixIdentity (t : ℕ) : ℕ := 40 * order (t + 1) ^ 3 * matrixIdentity_3 (t + 1)

def ArithmeticCondition_30 : Prop := NumberFieldFractionalIdealCondition → MvPolynomialNatDegreeCondition_2
def FactorialOrderCondition_2 : Prop := SlopeTwoReduction.NumberFieldIdealCondition → NumberFieldHeightOneSpectrum_44
def FactorialOrderCondition_3 : Prop := NumberFieldFractionalIdealCondition → NumberFieldInfinitePlaceCondition_18
def FactorialOrderCondition : Prop := NumberFieldLogCondition_31 → MvPolynomialNatDegreeCondition_2 → NumberFieldHeightOneSpectrum_44 → NumberFieldInfinitePlaceCondition_18 → NumberFieldHeightOneSpectrum_6 → PrimeSubfieldCondition_9 →
  IhCasesCondition 3 (arithmeticMonicCondition 3) (sizeDepthFactorial 3) (factorialInProof_7 3) → SubmonoidCondition_3
def OrderCountCondition : Prop := SubmonoidCondition_3 → ∀ (E : ℕ → ℕ) (C : ℕ → ℕ → ℕ), (∀ t, 2 ≤ E t) →
  (∀ t, NumberFieldCardCondition_32 (E t) (order (t + 1)) (countImpl (t + 1)) (C t)) →
  SlopeOneWith orderMatrixIdentity (fun t => C t (transcendentalEqFinrank (t + 1)) + orderMatrixIdentity t) E
def OrderCondition_4 : Prop := ∀ t, orderMatrixIdentity t ≤ 2 ^ (2 ^ 13 * (t + 2))

end Arithmetic.Flat.One
