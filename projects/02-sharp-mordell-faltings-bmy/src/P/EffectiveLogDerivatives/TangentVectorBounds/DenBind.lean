import P.EffectiveLogDerivatives.TangentVectorBounds.PowIdentity
import P.EffectiveLogDerivatives.TangentVectorBounds.SupportCoeff

noncomputable section

namespace Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory

open MvPolynomial Arithmetic.V.EffectiveForm

abbrev OverSpecOpensData (ι κ μ ν : Type) : Type := (ι × ι) ⊕ ((κ × μ) × ι) ⊕ ν

structure DataImpl (ι κ μ ν F : Type) [Field F] where
  p : κ → μ → MvPolynomial ι ℤ
  e : κ → ℕ
  f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ
  n : ν → ℕ
  y : ι → F
  b₀ : ι
  hb₀ : y b₀ ≠ 0

namespace DataImpl

variable {ι κ μ ν F : Type} [Field F] (D : DataImpl ι κ μ ν F)

def ackBound : OverSpecOpensData ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.1) (Sum.elim (fun c => D.p c.1.1 c.1.2) fun i => (D.f i).1)

def den : OverSpecOpensData ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.2) (Sum.elim (fun c => X c.2 ^ D.e c.1.1) fun i => (D.f i).2)

def asIdealEqP : OverSpecOpensData ι κ μ ν → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun c => D.e c.1.1) D.n)

def T : Type := {c : OverSpecOpensData ι κ μ ν // aeval D.y (D.ackBound c) ≠ 0 ∧ aeval D.y (D.den c) ≠ 0}

open Classical in
instance [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] : Fintype D.T := Subtype.fintype _

def x (l : D.T) : F := aeval D.y (D.ackBound l.1) / aeval D.y (D.den l.1)

theorem valueNeZero_67 (l : D.T) : D.x l ≠ 0 := div_ne_zero l.2.1 l.2.2

theorem aevalIdentity_309 (l : D.T) : D.x l * aeval D.y (D.den l.1) = aeval D.y (D.ackBound l.1) :=
  div_mul_cancel₀ _ l.2.2

def t : ι → F := (D.y D.b₀)⁻¹ • D.y

theorem smulInvSmulEq_2 : D.y D.b₀ • D.t = D.y := smul_inv_smul₀ D.hb₀ D.y

theorem divEqInvMulEq (a : ι) : D.t a = D.y a / D.y D.b₀ := by
  simp [t, div_eq_inv_mul]

def matrixIdentity_3 (a : ι) (h : D.y a ≠ 0) : D.T := ⟨.inl (a, D.b₀), by simp [ackBound, den, h, D.hb₀]⟩

theorem matrixIdentityIdentity_23 (a : ι) (h : D.y a ≠ 0) : D.x (D.matrixIdentity_3 a h) = D.t a := by
  simp [x, matrixIdentity_3, ackBound, den, divEqInvMulEq]

open Classical in
def φ (a : ι) : MvPolynomial D.T ℤ := if h : D.y a ≠ 0 then X (D.matrixIdentity_3 a h) else 0

theorem unfoldInrEq (a : ι) : D.φ a = 0 ∨ ∃ l, D.φ a = X l := by
  unfold φ
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem aevalIdentity_730 (a : ι) : aeval D.x (D.φ a) = D.t a := by
  unfold φ
  split_ifs with h
  · rw [aeval_X, matrixIdentityIdentity_23]
  · rw [map_zero, divEqInvMulEq, not_not.mp h, zero_div]

def valuationInProof_2 [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) (a : ι) : F := differentiableOnGtFderiv D.x V (D.φ a)

def v [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) : ι → F := D.y D.b₀ • D.valuationInProof_2 V

def rel (l : D.T) : MvPolynomial D.T ℤ := X l * bind₁ D.φ (D.den l.1) - bind₁ D.φ (D.ackBound l.1)

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem valuationEqMatrixIdentity_2 (V : D.T → F) (a : ι) (h : D.y a ≠ 0) : D.valuationInProof_2 V a = V (D.matrixIdentity_3 a h) := by
  unfold valuationInProof_2 φ
  rw [dif_pos h, mvPolynomialIdentity_109]

theorem valuationEqZero_5 (V : D.T → F) (a : ι) (h : D.y a = 0) : D.valuationInProof_2 V a = 0 := by
  unfold valuationInProof_2 φ
  rw [dif_neg (not_not.mpr h), ← C_0, mvPolynomialEqZero_24]

theorem aevalIdentity_594 (P : MvPolynomial ι ℤ) : aeval D.x (bind₁ D.φ P) = aeval D.t P := by
  rw [aeval_bind₁, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aevalIdentity_730]

theorem bindEqValuation (V : D.T → F) (P : MvPolynomial ι ℤ) : differentiableOnGtFderiv D.x V (bind₁ D.φ P) = differentiableOnGtFderiv D.t (D.valuationInProof_2 V) P := by
  rw [bindEqAeval_3, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aevalIdentity_730]
  rfl

theorem aevalIdentity_338 {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    aeval D.y P = D.y D.b₀ ^ m * aeval D.t P := by
  have h := mvPolynomialIdentity_14 hP (D.y D.b₀) D.t
  rw [D.smulInvSmulEq_2] at h
  exact h

theorem valuationIdentity_133 (V : D.T → F) {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    differentiableOnGtFderiv D.y (D.v V) P = D.y D.b₀ ^ m * differentiableOnGtFderiv D.t (D.valuationInProof_2 V) P := by
  have h := powIdentity_305 hP (D.y D.b₀) D.t (D.valuationInProof_2 V)
  rw [D.smulInvSmulEq_2] at h
  exact h

theorem ackBoundIsHomogeneous (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i)) (c : OverSpecOpensData ι κ μ ν) :
    (D.ackBound c).IsHomogeneous (D.asIdealEqP c) ∧ (D.den c).IsHomogeneous (D.asIdealEqP c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨isHomogeneous_X ℤ a, isHomogeneous_X ℤ b⟩
  · have h := (isHomogeneous_X ℤ b).pow (D.e j)
    rw [one_mul] at h
    exact ⟨hp j k, h⟩
  · exact hf i

theorem boundedDegreeAckBound {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded g (D.p j k))
    (hf : ∀ i, Bounded g (D.f i).1 ∧ Bounded g (D.f i).2) (c : OverSpecOpensData ι κ μ ν) (hc : D.ackBound c ≠ 0) :
    Bounded g (D.ackBound c) ∧ Bounded g (D.den c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨boundedDegreeMvPolynomial a hg, boundedDegreeMvPolynomial b hg⟩
  · refine ⟨(hp j k).2, boundedDegreeMvPolynomial_8 b ?_⟩
    have h := (hp j k).1.totalDegree hc
    rw [← h]
    exact (hp j k).2.1
  · exact hf i

theorem ackBoundNeZero (l : D.T) : D.ackBound l.1 ≠ 0 := fun h => l.2.1 (by rw [h, map_zero])

theorem boundedDegreeRel {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded g (D.p j k))
    (hf : ∀ i, Bounded g (D.f i).1 ∧ Bounded g (D.f i).2) (l : D.T) : Bounded (g + 1) (D.rel l) :=
  have h := D.boundedDegreeAckBound hg hp hf l.1 (D.ackBoundNeZero l)
  boundedDegreeCard_7 (boundedDegreeBind h.1 D.φ D.unfoldInrEq) (boundedDegreeBind h.2 D.φ D.unfoldInrEq) l

theorem aevalPolynomial (hom : ∀ c, (D.ackBound c).IsHomogeneous (D.asIdealEqP c) ∧ (D.den c).IsHomogeneous (D.asIdealEqP c)) (l : D.T) :
    aeval D.x (D.rel l) = 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  unfold rel
  rw [map_sub, map_mul, aeval_X, D.aevalIdentity_594, D.aevalIdentity_594]
  have h : D.y D.b₀ ^ D.asIdealEqP l.1 * (D.x l * aeval D.t (D.den l.1) - aeval D.t (D.ackBound l.1)) = 0 := by
    have hx := D.aevalIdentity_309 l
    rw [D.aevalIdentity_338 hD, D.aevalIdentity_338 hN] at hx
    linear_combination hx
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ D.hb₀)

theorem tangentImpl (hom : ∀ c, (D.ackBound c).IsHomogeneous (D.asIdealEqP c) ∧ (D.den c).IsHomogeneous (D.asIdealEqP c)) {g : ℕ}
    (V : D.T → F) (hV : DerivationPderivCondition g D.x V) (hrel : ∀ l, Bounded g (D.rel l)) (l : D.T) :
    V l = (differentiableOnGtFderiv D.y (D.v V) (D.ackBound l.1) * aeval D.y (D.den l.1) -
      aeval D.y (D.ackBound l.1) * differentiableOnGtFderiv D.y (D.v V) (D.den l.1)) / aeval D.y (D.den l.1) ^ 2 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have h0 := hV _ (hrel l) (D.aevalPolynomial hom l)
  unfold rel at h0
  rw [subIdentity_185, mulEqAeval_3, mvPolynomialIdentity_109, aeval_X, D.aevalIdentity_594, D.bindEqValuation, D.bindEqValuation] at h0
  have h1 : V l * aeval D.y (D.den l.1) + D.x l * differentiableOnGtFderiv D.y (D.v V) (D.den l.1) -
      differentiableOnGtFderiv D.y (D.v V) (D.ackBound l.1) = 0 := by
    rw [D.aevalIdentity_338 hD, D.valuationIdentity_133 V hD, D.valuationIdentity_133 V hN]
    linear_combination D.y D.b₀ ^ D.asIdealEqP l.1 * h0
  rw [eq_div_iff (pow_ne_zero 2 l.2.2)]
  linear_combination aeval D.y (D.den l.1) * h1 - differentiableOnGtFderiv D.y (D.v V) (D.den l.1) * D.aevalIdentity_309 l

theorem valueEqZero_505 {g : ℕ} (V : D.T → F) (hV : DerivationPderivCondition g D.x V) {r : MvPolynomial ι ℤ} {m : ℕ}
    (hr : r.IsHomogeneous m) (hb : Bounded g r) (h0 : aeval D.y r = 0) : differentiableOnGtFderiv D.y (D.v V) r = 0 := by
  have h1 : aeval D.x (bind₁ D.φ r) = 0 := by
    rw [D.aevalIdentity_594]
    have h := D.aevalIdentity_338 hr
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ D.hb₀)
  have h2 := hV _ (boundedDegreeBind hb D.φ D.unfoldInrEq) h1
  rw [D.bindEqValuation] at h2
  rw [D.valuationIdentity_133 V hr, h2, mul_zero]

end Fin

end DataImpl

end Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory
