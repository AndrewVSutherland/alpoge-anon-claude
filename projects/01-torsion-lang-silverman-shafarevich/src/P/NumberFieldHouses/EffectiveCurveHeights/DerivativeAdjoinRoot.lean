import P.NumberFieldHouses.EffectiveCurveHeights.WittVectorLam

noncomputable section
namespace Arithmetic.D
open Polynomial

section
variable {K : Type} [Field K]
def submoduleInProof_3 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def vandermondeGtDet (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def finrankStrictBound (G u : K[X][X]) : K[X][X] := derivative G * vandermondeGtDet u - vandermondeGtDet G * derivative u
abbrev evalEqSuccAbove (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure MonicMonicDegDerivativeData (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  mvPolynomialEval_5 : submoduleInProof_3 a (a * N) G
  vanishingIdealEqIdeal : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  hNatDegreeEqMul : Δ.natDegree = a * N * (N - 1)
  wbImpl : submoduleInProof_3 a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  analyticAtEqDet : submoduleInProof_3 a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  addBound_2 : vandermondeGtDet c = vandermondeGtDet G ^ p * evalEqSuccAbove p - G ^ (p - 1) * vandermondeGtDet G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * vandermondeGtDet G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def InlCondition (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs cardLeIntermediateField R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * cardLeIntermediateField - b ^ p * vandermondeGtDet G ^ p * qs - R'

def subringInProof_5 (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  submoduleInProof_3 a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ submoduleInProof_3 a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def k1Impl (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def MvPolynomialCondition_3 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), submoduleInProof_3 a n u → submoduleInProof_3 a m v → submoduleInProof_3 a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), submoduleInProof_3 a n u → submoduleInProof_3 a n v → submoduleInProof_3 a n (u + v) ∧ submoduleInProof_3 a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → submoduleInProof_3 a n u → submoduleInProof_3 a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), submoduleInProof_3 a n u → submoduleInProof_3 a (n - 1) (vandermondeGtDet u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), submoduleInProof_3 a n u → submoduleInProof_3 a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → submoduleInProof_3 a (a * N) G → submoduleInProof_3 a n u →
    submoduleInProof_3 a n (u %ₘ G) ∧ submoduleInProof_3 a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (submoduleInProof_3 a (n + h.natDegree) (C h * u) ↔ submoduleInProof_3 a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), submoduleInProof_3 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def PrimeCharPCondition_25 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  MonicMonicDegDerivativeData p a N G b c Δ →
  (∀ q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' →
    InlCondition p G b c Δ (finrankStrictBound G q - derivative G * evalEqSuccAbove p * cardLeIntermediateField + vandermondeGtDet G * X ^ (p - 1) * qs) (finrankStrictBound G qs) (finrankStrictBound G cardLeIntermediateField)
      (finrankStrictBound G R - derivative G * evalEqSuccAbove p * R') (finrankStrictBound G R')) ∧
  (∀ w q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' → InlCondition p G b c Δ (w * q) (w * qs) (w * cardLeIntermediateField) (w * R) (w * R')) ∧
  (∀ q qs cardLeIntermediateField R R' q₂ inlCondition_41 inlCondition_40 R₂ R₂' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' → InlCondition p G b c Δ q₂ inlCondition_41 inlCondition_40 R₂ R₂' →
    InlCondition p G b c Δ (q + q₂) (qs + inlCondition_41) (cardLeIntermediateField + inlCondition_40) (R + R₂) (R' + R₂')) ∧
  InlCondition p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def IsAlgClosedPrimeCondition_4 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * finrankStrictBound G R - R * finrankStrictBound G R' - derivative G * evalEqSuccAbove p * R' ^ 2

def MonicNatDegreeCondition_4 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → submoduleInProof_3 a (a * N : ℕ) G → submoduleInProof_3 a (a * G₁.natDegree : ℕ) G₁ ∧ submoduleInProof_3 a (a * G₂.natDegree : ℕ) G₂

end Arithmetic.D
