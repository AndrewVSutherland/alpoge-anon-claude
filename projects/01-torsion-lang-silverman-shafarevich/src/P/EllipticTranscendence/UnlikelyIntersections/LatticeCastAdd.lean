import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ExpConditionCondition_2

open NumberField MvPolynomial

noncomputable section

def aevalPderiv_2 {K σ : Type} [Field K] (F : MvPolynomial (Option σ) ℤ) (x y : Option σ → K) (i : Option σ) : K :=
  y i * aeval x (pderiv i F) / (y none * aeval x (pderiv none F))

def NumberFieldMvPolynomialCondition_127 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (l : k), l ≠ 0 → l ≠ 1 →
    ∀ (σ : Type) [Fintype σ] (F : MvPolynomial (Option σ) ℤ) (ε : ℝ), 0 < ε →
    ∃ (G : MvPolynomial σ ℤ) (A : ℝ) (B : ℕ), G ≠ 0 ∧
      ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] (x y : Option σ → K),
        (∀ i, y i ^ 2 = x i * (x i - 1) * (x i - algebraMap k K l)) → aeval x F = 0 →
        y none * aeval x (pderiv none F) ≠ 0 → aeval (fun s => x (some s)) G ≠ 0 → ∀ i,
          IsogenyEstimates.affineHeightImpl (aevalPderiv_2 F x y i) ≤ ε * ∑ j, IsogenyEstimates.affineHeightImpl (x j) +
            A * (IsogenyEstimates.logNumberField_2 K + (Module.finrank ℚ K : ℝ) ^ B)

structure PeriodPairAlgIsAlgebraicLatticeData where
  l : ℂ
  L : PeriodPair
  alg : IsAlgebraic ℚ l
  mvPolynomialNeZero_2 : l ≠ 0
  castAddNeNatAdd_2 : l ≠ 1
  g2 : L.g₂ = 4 / 3 * (l ^ 2 - l + 1)
  continuousLinearMapInProof : L.g₃ = 4 / 27 * ((l + 1) * (l - 2) * (2 * l - 1))

variable (E : PeriodPairAlgIsAlgebraicLatticeData)

def inlEqValueNonpos (z : ℂ) : ℂ := E.L.weierstrassP z + (1 + E.l) / 3

def derivWeierstrassPInProof (z : ℂ) : ℂ := E.L.derivWeierstrassP z / 2

def primrecGtEncode {n : ℕ} (z : Fin n → ℂ) : Fin (n + n) → ℂ := Fin.append (fun i => inlEqValueNonpos E (z i)) fun i => derivWeierstrassPInProof E (z i)

def LatticeCondition_8 {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) (α : Fin n → ℂ) : Prop :=
  (∀ i, ∀ w ∈ E.L.lattice, α i * w ∈ E.L.lattice) ∧
    ∀ z : Fin n → ℂ, (∀ i, z i ∉ E.L.lattice) → primrecGtEncode E z ∈ Y → ∑ i, α i * z i ∈ E.L.lattice

def finrankSubmodule_2 {n : ℕ} (Y : Set (Fin (n + n) → ℂ)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {α : Fin n → ℂ | LatticeCondition_8 E Y α})

def Sub (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, X (Fin.natAdd n i) ^ 2 -
    X (Fin.castAdd n i) * (X (Fin.castAdd n i) - 1) * (X (Fin.castAdd n i) - C E.l) ∈ q

def polynomialMvPolynomial_2 (n : ℕ) (q : Ideal (MvPolynomial (Fin (n + n)) ℂ)) : ℤ :=
  (n : ℤ) - (finrankSubmodule_2 E (JInvariantUnlikelyIntersections.mvPolynomialAeval_3 q) : ℤ) - (UnlikelyIntersections.trdegMvPolynomial q : ℤ)

def IdealMvPolynomialCondition_25 : Prop :=
  NumberFieldMvPolynomialCondition_127 → ∀ (E : PeriodPairAlgIsAlgebraicLatticeData) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (n + n)) ℂ)),
      (∀ q ∈ Qs, Sub E n q ∧ p ≤ q ∧ polynomialMvPolynomial_2 E n q < e) ∧
        ∀ q, Sub E n q → p ≤ q → polynomialMvPolynomial_2 E n q < e → ∃ q' ∈ Qs, q' ≤ q

def IdealMvPolynomialCondition_18 : Prop :=
  NumberFieldMvPolynomialCondition_127 → ∀ (E : PeriodPairAlgIsAlgebraicLatticeData) (n : ℕ) (p : Ideal (MvPolynomial (Fin (n + n)) ℂ)), Sub E n p →
    {q | Sub E n q ∧ p ≤ q ∧ ∀ q', Sub E n q' → p ≤ q' → q' < q → polynomialMvPolynomial_2 E n q < polynomialMvPolynomial_2 E n q'}.Finite

def IsAlgebraicCondition_8 : Prop := ∀ l : ℂ, IsAlgebraic ℚ l → l ≠ 0 → l ≠ 1 → ∃ E : PeriodPairAlgIsAlgebraicLatticeData, E.l = l

end

end ExpConditionCondition_2
