import P.AbcPolynomialMethod.Specialization.Preimage
import P.AbcPolynomialMethod.Specialization.RootCondition

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module _root_.AbcStatement
open ExplicitBounds.SharpInequalityReduction (ExplicitBoundsCarrier_2 InlDenCondition preimageImpl aevalIdentityInl_4 aevalIdentityInl_7
    aevalIdentityInl_5)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def SubmoduleDenCondition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (ExplicitBoundsCarrier_2 K n (α ⊕ β)), 𝒳 ≤ submoduleDep p _ K 1 k ∧ 𝒳 ≤ submoduleDep p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 k,
      aevalIdentityInl_4 p K n den ^ E * (Q - aevalIdentityInl_7 p K n u ^ a * B) ∈
        Arithmetic.submoduleInProof_15 p K n k (aevalIdentityInl_5 p K n den num) * submoduleDep p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      aevalIdentityInl_4 p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ Arithmetic.submoduleInProof_15 p K n k (aevalIdentityInl_5 p K n den num)) * submoduleDep p _ K 1 k

def SizedFibreCondition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → ExplicitBoundsCarrier_2 K n (α ⊕ β)) (A : Fin m → ExplicitBoundsCarrier_2 K n α)
      (h : MvPolynomial σ K),
    (∀ i, P i ∈ submoduleDep p _ K τ γ ∧ P i ∈ submoduleDep p _ K 1 k ∧ R i ∈ submoduleDep p _ K 1 k ∧ A i ∈ submoduleDep p _ K 1 k ∧
      InlDenCondition p K n den num (P i - aevalIdentityInl_7 p K n u * R i)) ∧
    h ≠ 0 ∧ h.IsHomogeneous κ ∧
    InlDenCondition p K n den num
      (aevalIdentityInl_4 p K n den * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) -
        ∑ i, preimageImpl p K n .inl (A i) * P i)

structure NumberFieldDenMvPolynomialCofData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) : Prop where
  discr : Arithmetic.modularFormCard.logDiscr F ≤ ρ * J
  small : ∀ g, Arithmetic.modularFormCard.varLocalHeight (c g) ≤ ρ * J
  size : ∀ l, Arithmetic.modularFormCard.varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  denNeZero : mvPolynomialInProof_13 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, mvPolynomialInProof_13 c (z ∘ .inl) den * z (.inr l) = mvPolynomialInProof_13 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ Arithmetic.intLogHeight M ≤ k * J

def MvPolynomialIsHomogeneousCondition_24 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧
    (∀ a, Arithmetic.modularFormCard.varLocalHeight (H.coeff a) ≤ r) ∧ eval y H = 0

abbrev ExplicitBoundsCarrier_6 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def mvPolynomialInProof_28 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    β ⊕ Bool ⊕ μ × μ → MvPolynomial (ExplicitBoundsCarrier_6 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev ArithmeticFixedDegreeCarrier (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2

abbrev ExplicitBoundsCarrier_7 (ζ φ : Type) : Type := Option (φ × Bool × ζ)

def ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 {ι φ : Type} (f : φ) (s : Bool) : ArithmeticFixedDegreeCarrier ι φ :=
  .inr (.inl (f, if s then 1 else 0))

def ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity {σ ν φ : Type} (o : Option σ) : ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def inrInl_2 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : ArithmeticFixedDegreeCarrier ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4) (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f s) ^ A * D *
    ∏ f' ∈ Finset.univ.erase f, β f'

def XIdentityGetCondition {γ ι ζ φ : Type} [Fintype φ] (𝒜 : MvPolynomialPolynomialMonicRootData γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ ArithmeticFixedDegreeCarrier ι φ) ℤ)
    (num : ExplicitBoundsCarrier_7 ζ φ → MvPolynomial (Option γ ⊕ ArithmeticFixedDegreeCarrier ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : ArithmeticFixedDegreeCarrier ι φ → R),
    (IsUnit (mvPolynomialInProof_13 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalMvPolynomial c t Θ 𝒜.W = 0 →
      let D := mvPolynomialInProof_13 c t 𝒜.D
      let β := fun f => evalMvPolynomial c t Θ (𝒜.β f)
      (IsUnit (mvPolynomialInProof_13 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
        (∀ f, IsUnit (β f)) ∧ (∀ f s, IsUnit (x (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f s))) ∧
        (∀ j, IsUnit (x (.inr (.inr j)))) ∧ IsUnit (inrInl_2 A x D β 2 true)) ∧
      mvPolynomialInProof_13 c' x den * x (.inl none) ^ e * ∏ f, β f =
        mvPolynomialInProof_13 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) *
          inrInl_2 A x D β 2 true ∧
      (IsUnit (mvPolynomialInProof_13 c' x den) → ∀ w : ExplicitBoundsCarrier_7 ζ φ → R,
        (∀ l, mvPolynomialInProof_13 c' x den * w l = mvPolynomialInProof_13 c' x (num l)) ↔
          (∀ f s i, D * w (some (f, s, i)) =
              x (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f s) * evalMvPolynomial c t Θ (𝒜.z f i)) ∧
          x (.inr (.inr 1)) * inrInl_2 A x D β 2 true =
            x (.inr (.inr 0)) *
              (inrInl_2 A x D β 3 false + w none * inrInl_2 A x D β 2 true))

def NumberFieldIdealCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * Arithmetic.modularFormCard.logDiscr F

def NumberFieldLogCondition_13 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ Arithmetic.modularFormCard.varLocalHeight (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
