import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.UnlikelyIntersections.RingKrullDimRingKrullDimEqOfRingEquiv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections

noncomputable section

def trdegMvPolynomial {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ :=
  (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q)).toNat

def CardIsCMCondition {n : ℕ} (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, JInvariantUnlikelyIntersections.IsCMImpl c ∧ ∀ x ∈ Y, x i = c) ∨
      ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, JInvariantUnlikelyIntersections.DiscriminantCondition N (x a) (x i)

def polynomialMvPolynomial_2 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | CardIsCMCondition (JInvariantUnlikelyIntersections.mvPolynomialAeval_3 q) r} : ℕ) : ℤ) - (trdegMvPolynomial q : ℤ)

def upperHalfPlaneOfComplex (z : ℂ) : ℂ := if h : 0 < z.im then JInvariantUnlikelyIntersections.discriminantInProof ⟨z, h⟩ else 0

def ballInProof {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => upperHalfPlaneOfComplex (z i)

def mvPolynomialEval_6 {n : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ F ∈ subgroupInProof_8, MvPolynomial.eval y F = 0}

def SubgroupDetCondition {n : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (subgroupEquiv_3 : Finset (Fin n))
    (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin n → ℂ) : Prop :=
  ballInProof z ∈ mvPolynomialEval_6 subgroupInProof_8 ∧ ∀ i : Fin n,
    |(z i).re| ≤ 1 / 2 ∧ 1 ≤ ‖z i‖ ∧ 0 < (z i).im ∧ 0 < (g i).det ∧
      ((g i 0 0 : ℝ) : ℂ) * z (a i) + ((g i 0 1 : ℝ) : ℂ) =
        z i * (((g i 1 0 : ℝ) : ℂ) * z (a i) + ((g i 1 1 : ℝ) : ℂ)) ∧
      (i ∈ subgroupEquiv_3 → a i = i ∧ g i 1 0 ≠ 0)

def MetricBallCondition {n : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (subgroupEquiv_3 : Finset (Fin n))
    (p : Fin n → ℂ) : Prop :=
  ∃ (g : ℂ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ → Fin n → ℂ),
    (∀ (i : Fin n) (r s : Fin 2), AnalyticOnNhd ℂ (fun w => g w i r s) (Metric.ball 0 2)) ∧
    (∀ i : Fin n, AnalyticOnNhd ℂ (fun w => z w i) (Metric.ball 0 2)) ∧
    z 0 = p ∧ (∃ w ∈ Metric.ball (0 : ℂ) 2, z w ≠ z 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 2, ballInProof (z w) ∈ mvPolynomialEval_6 subgroupInProof_8 ∧ ∀ i : Fin n,
      0 < (z w i).im ∧ (g w i).det ≠ 0 ∧
        g w i 0 0 * z w (a i) + g w i 0 1 = z w i * (g w i 1 0 * z w (a i) + g w i 1 1) ∧
        (i ∈ subgroupEquiv_3 → g w i 1 0 ≠ 0)) ∧
    ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 2, MvPolynomial.eval ![g w i r s, g w i' r' s'] H = 0

def SubgroupMvPolynomialCondition_8 : Prop :=
  ∀ (n : ℕ) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (subgroupEquiv_3 : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ subgroupEquiv_3 → i ∈ subgroupEquiv_3) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (subringMvPolynomial : Finset (Fin n → ℂ)),
      (∀ z ∈ subringMvPolynomial, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ SubgroupDetCondition subgroupInProof_8 a subgroupEquiv_3 g z) →
      c * T ^ ε < (subringMvPolynomial.card : ℝ) → ∃ p ∈ subringMvPolynomial, MetricBallCondition subgroupInProof_8 a subgroupEquiv_3 p

def IdealMvPolynomialCondition_25 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ polynomialMvPolynomial_2 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → polynomialMvPolynomial_2 q < e →
            ∃ q' ∈ Qs, q' ≤ q

def IdealMvPolynomialCondition_18 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
        ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
          polynomialMvPolynomial_2 q < polynomialMvPolynomial_2 q'}.Finite

def IdealMvPolynomialCondition_12 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ polynomialMvPolynomial_2 q ≤ 0) ∧
          ∀ x ∈ JInvariantUnlikelyIntersections.mvPolynomialAeval_3 p, (∀ i : Fin n, JInvariantUnlikelyIntersections.IsCMImpl (x i)) → ∃ q ∈ Qs, x ∈ JInvariantUnlikelyIntersections.mvPolynomialAeval_3 q

def setTrdeg (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def jInvariant {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

def RamanujanTrdegSum : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      (Fintype.card ι : ℕ∞) + 1 ≤ setTrdeg C (Set.range t) + setTrdeg C (Set.range (jInvariant Q R)) ∨
        ∃ i k : ι, i ≠ k ∧ setTrdeg C {t i, t k} ≤ 1 ∧ setTrdeg C {jInvariant Q R i, jInvariant Q R k} ≤ 1

end

end UnlikelyIntersections
