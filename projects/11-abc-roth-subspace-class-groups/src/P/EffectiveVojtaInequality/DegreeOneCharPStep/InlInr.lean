import P.AbcPolynomialMethod.Specialization.Specialize

section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem renameEqAeval_3 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem evalEqDerivation_5 (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c P) = ExplicitBounds.mvPolynomialInProof_13 (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize, ExplicitBounds.mvPolynomialInProof_13]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize, ExplicitBounds.mvPolynomialInProof_13]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize, ExplicitBounds.mvPolynomialInProof_13]

theorem evalEqDerivation_3 (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c P) = ExplicitBounds.mvPolynomialInProof_13 c y P := by
  exact evalEqDerivation_5 (RingHom.id S) c y P

theorem mvPolynomialInductionOnEq (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c P) = ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize]
  | add P Q hP hQ => simp_all [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize]

theorem wittVectorEqDerivation (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (ExplicitBounds.mvPolynomialInProof_13 c x P) = ExplicitBounds.mvPolynomialInProof_13 (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds.mvPolynomialInProof_13]
  | add P Q hP hQ => simp_all [ExplicitBounds.mvPolynomialInProof_13]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [ExplicitBounds.mvPolynomialInProof_13]

theorem renameIdentity (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (rename (Sum.map id k) P) = rename k (ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c P) := by
  simp only [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize, aeval_rename, renameEqAeval_3]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem renameIdentity_5 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize]
  | add P Q hP hQ => simp_all [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize]
  | mul_X P i hP => simp_all [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize]

end Substitution

section BGtPrimePrimeSetoidData
variable {γ α β σ μ R : Type} [CommRing R]

def mvPolynomialInProof_71 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem mvPolynomialIdentity_36 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (mvPolynomialInProof_71 den num e u a E mon q) =
      ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.mvPolynomialInProof_28 (ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c den) (fun l => ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β μ, ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β μ) ℤ) = X v := fun v => by
    simp [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β μ) ℤ, ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (P - Q) = ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c P - ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddImpl : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β μ) ℤ, ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (P + Q) = ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c P + ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β μ) ℤ, ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (P * Q) = ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c P * ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c Q :=
    fun P Q => map_mul _ P Q
  have hpowImpl : ∀ (P : MvPolynomial (γ ⊕ ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β μ) ℤ) (m : ℕ), ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c (P ^ m) = ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvPolynomialInProof_71, ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.mvPolynomialInProof_28, hsub, hmul, hX, renameIdentity]
  · cases b <;> simp only [mvPolynomialInProof_71, ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.mvPolynomialInProof_28, hsub, hmul, hpowImpl, hX, renameIdentity]
  · simp only [mvPolynomialInProof_71, ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.mvPolynomialInProof_28, hsub, haddImpl, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      renameIdentity_5]
    simp

def inlInr_47 (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem evalEqZero_37 (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (inlInr_47 z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.mvPolynomialInProof_28 den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.mvPolynomialInProof_28, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.mvPolynomialInProof_28, eval_rename, inlInr_47, Function.comp_def]
  · simp [ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.mvPolynomialInProof_28, eval_rename, inlInr_47, Function.comp_def]

end BGtPrimePrimeSetoidData

end Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory
