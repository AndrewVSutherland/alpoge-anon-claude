module
public import P.DiophantineApplications.SuperellipticHeights.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

def CharZeroAevalCondition_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (v : Fin (𝓑.m + 1) → K),
    (∀ l l', v l * 𝓑.ω l' + 𝓑.ω l * v l' = ∑ a, aeval 𝓑.t (𝓑.table l l' a) * v a) → v = 0

def CharZeroMatrixCondition_5 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K),
  (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 ∧ ∀ l',
    aeval 𝓑.t (Matrix.of fun l l' => 𝓑.table l l' 0).det * 𝓑.dual l' =
      ∑ c, aeval 𝓑.t (C ((𝓑.m + 1 : k)⁻¹) * (Matrix.of fun l l' => 𝓑.table l l' 0).adjugate c l') * 𝓑.ω c

def NumberFieldMatrixCondition_29 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r e : ℕ) (A : Matrix (Fin r) (Fin r) F[X])
  (H : ℝ), 0 ≤ H → (∀ i j, (A i j).natDegree ≤ e) → (∀ i j n, ht ((A i j).coeff n) ≤ H) →
    A.det.natDegree ≤ r * e ∧ (∀ n, ht (A.det.coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)) ∧
      ∀ i j, (A.adjugate i j).natDegree ≤ r * e ∧ ∀ n, ht ((A.adjugate i j).coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)

def NumberFieldNatDegreeCondition_5 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p p' : F[X]) (e e' : ℕ) (H H' : ℝ), 0 ≤ H →
  0 ≤ H' → p.natDegree ≤ e → p'.natDegree ≤ e' → (∀ n, ht (p.coeff n) ≤ H) → (∀ n, ht (p'.coeff n) ≤ H') →
    ∀ n, ht ((p * p').coeff n) ≤ (e + e' + 2) ^ 2 * (1 + H + H')

def corollariesCurves_5 (n : ℕ) : ℕ := (n + 2) ^ 12

def NumberFieldTableCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ corollariesCurves_5 n ∧ (∀ j, ht (q.coeff j) ≤ corollariesCurves_5 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ corollariesCurves_5 n ∧ ∀ j, ht ((c l b).coeff j) ≤ corollariesCurves_5 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.D (𝓑.ω l) = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def NumberFieldTableCondition_2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ corollariesCurves_5 n ∧ (∀ j, ht (q.coeff j) ≤ corollariesCurves_5 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ corollariesCurves_5 n ∧ ∀ j, ht ((c l b).coeff j) ≤ corollariesCurves_5 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.dual l = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def CorollariesCurvesCondition_4 : Prop := CharZeroAevalCondition_3 → NumberFieldMatrixCondition_29 → NumberFieldTableCondition

def CorollariesCurvesCondition_16 : Prop := CharZeroMatrixCondition_5 → NumberFieldMatrixCondition_29 → NumberFieldTableCondition_2

def CharZeroDualCondition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K),
  ∃ (tableInProof_18 : MatrixIsSymmHermiteHermiteData k K) (e : Fin (tableInProof_18.m + 1) ≃ Fin (𝓑.m + 1)), tableInProof_18.t = 𝓑.t⁻¹ ∧
    (∀ l, tableInProof_18.ω l = 𝓑.ω (e l) / 𝓑.t ^ 𝓑.d (e l)) ∧ (∀ l, tableInProof_18.d l = 𝓑.d (e l)) ∧
    (∀ f, tableInProof_18.D f = -(𝓑.t ^ 2 * 𝓑.D f)) ∧ (∀ l, tableInProof_18.dual l = 𝓑.t ^ 𝓑.d (e l) * 𝓑.dual (e l)) ∧
    ∀ l l' a j, ∃ j', (tableInProof_18.table l l' a).coeff j = (𝓑.table (e l) (e l') (e a)).coeff j'

def CorollariesCurvesCondition_12 : Prop := CharZeroAevalCondition_3 → CharZeroMatrixCondition_5 → NumberFieldMatrixCondition_29 →
  NumberFieldNatDegreeCondition_5 → CorollariesCurvesCondition_4 → CorollariesCurvesCondition_16 → CharZeroDualCondition → ValuationConditionCondition_24

end Corollaries.Curves
