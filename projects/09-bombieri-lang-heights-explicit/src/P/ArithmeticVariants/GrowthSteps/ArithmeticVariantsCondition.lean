module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.SizeCalculus

variable {ι : Type} [DecidableEq ι]

def inrInl_33 (T : Finset ι) : Option ι → {i // i ∉ T} ⊕ Option T
  | none => .inr none
  | some i => if hi : i ∈ T then .inr (some ⟨i, hi⟩) else .inl ⟨i, hi⟩

def mvPolynomialInProof_317 (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) :
    MvPolynomial {i // i ∉ T} (MvPolynomial (Option T) ℤ) :=
  sumAlgEquiv ℤ _ _ (rename (inrInl_33 T) W)

def matrixMvPolynomial_13 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix {i // i ∉ T} {i // i ∉ T} (MvPolynomial ι ℤ) :=
  Matrix.of fun i j => pderiv (j : ι) (ρ i)

end Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition

namespace Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.SizeCalculus

def MvPolynomialAevalCondition_36 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), AevalPderivCondition T ρ x → aeval x (matrixMvPolynomial_13 T ρ).det ≠ 0

def MvPolynomialDerivationCondition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j, D k (ρ j) = if k = j then (matrixMvPolynomial_13 T ρ).det else 0

def CharZeroDerivationCondition_6 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N] [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0

def MvPolynomialBoundedDegreeCondition_15 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (W : MvPolynomial (Option ι) ℤ) (g : ℕ),
  W ≠ 0 → Bounded g W → ∃ β : {i // i ∉ T} →₀ ℕ, (mvPolynomialInProof_317 T W).coeff β ≠ 0 ∧ Bounded g ((mvPolynomialInProof_317 T W).coeff β) ∧
    ∀ β' ∈ (mvPolynomialInProof_317 T W).support, β.degree ≤ β'.degree

def MvPolynomialEvalCondition_28 : Prop := ∀ (ι : Type) [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (h : MvPolynomial ι ℤ) (W : MvPolynomial (Option ι) ℤ),
  eval (fun j : {i // i ∉ T} => ρ j) (map (aeval fun o : Option T => o.elim h fun t => X (t : ι)).toRingHom (mvPolynomialInProof_317 T W)) =
    aeval (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) W

def ArithmeticVariantsCondition_97 : Prop := MvPolynomialAevalCondition_36 → MvPolynomialDerivationCondition_3 → CharZeroDerivationCondition_6 → MvPolynomialBoundedDegreeCondition_15 →
  MvPolynomialEvalCondition_28 → PrimeCharPCondition_26

end Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
