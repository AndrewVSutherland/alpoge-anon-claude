module

public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData
open MvPolynomial
open Arithmetic.WittVectorMethod.Core (ModelInProof)

variable {A R : Type} [CommRing A] [CommRing R]

private theorem wittVectorEqDerivation (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    g (derivationInProof_2 c x f) = derivationInProof_2 (g ∘ c) (g ∘ x) f := by
  unfold derivationInProof_2
  rw [MvPolynomial.map_eval₂Hom, show g.comp (Int.castRingHom A) = Int.castRingHom R from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom R) y f) (funext fun i => by cases i <;> rfl)

private theorem elimIdentity (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (Θ : A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : g (evalDerivation c x Θ a) = evalDerivation (g ∘ c) (g ∘ x) (g Θ) a := by
  unfold evalDerivation
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (wittVectorEqDerivation g c x)

private theorem argIdentity_3 {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (g : A → R) (v : Φ → A) (β : B) :
    𝓜.arg (g ∘ v) β = g ∘ 𝓜.arg v β := by
  funext o
  cases o <;> rfl

private theorem elimIdentityArgIdentity {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (e : Φ) (g : A →+* R) {c : γ → A}
    {T : Fin s → A} {Θ : A} {v : Φ → A} (h : EvalDerivationPolynomialCondition 𝓜 e c T Θ v) :
    EvalDerivationPolynomialCondition 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, fun f => ?_, fun i => ?_, ?_, fun β hβ => ?_⟩
  · simpa [elimIdentity] using congrArg g h₁
  · simpa using congrArg g (h₂ f)
  · simpa using congrArg g (h₃ i)
  · simpa using congrArg g h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [argIdentity_3, wittVectorEqDerivation] using congrArg g k₁
    · simpa [argIdentity_3, wittVectorEqDerivation] using congrArg g k₂
    · simpa [argIdentity_3, wittVectorEqDerivation] using congrArg g k₃
    · simpa using congrArg g k₄

private theorem elimIdentityMapProd {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (e : Φ) (g : A →+* R)
    (hg : Function.Injective g) {c : γ → A} {T : Fin s → A} {Θ : A} {v : Φ → A}
    (h : EvalDerivationPolynomialCondition 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v)) : EvalDerivationPolynomialCondition 𝓜 e c T Θ v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hg ?_, fun f => hg ?_, fun i => hg ?_, hg ?_, fun β hβ => ?_⟩
  · simpa [elimIdentity] using h₁
  · simpa using h₂ f
  · simpa using h₃ i
  · simpa [map_prod] using h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨hg ?_, hg ?_, hg ?_, hg ?_⟩
    · simpa [argIdentity_3, wittVectorEqDerivation] using k₁
    · simpa [argIdentity_3, wittVectorEqDerivation] using k₂
    · simpa [argIdentity_3, wittVectorEqDerivation] using k₃
    · simpa using k₄

theorem mvPolynomialAeval_6 : ModelAevalConditionCondition := by
  intro K S γ Φ B _ _ s 𝓜 e c T ϑ v c' T' Θ v' hsatImpl hidImpl
  let φ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* K := (aeval (elimInProof_21 c T ϑ v)).toRingHom
  let ψ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* S := (aeval (elimInProof_21 c' T' Θ v')).toRingHom
  let φ' := RingHom.kerLift φ
  let ψ' := Ideal.Quotient.lift (RingHom.ker φ) ψ fun p hp => hsatImpl p hp
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  let countableAlgebraicNumbers : γ → _ := fun g => q (X (.inl (.inl g)))
  let logBound_19 : Fin s → _ := fun i => q (X (.inl (.inr i)))
  let inrInProof_43 := q (X (.inr none))
  let inrInProof_40 : Φ → _ := fun f => q (X (.inr (some f)))
  have hAevalIdentity_17 : ∀ p, φ' (q p) = φ p := fun p => RingHom.kerLift_mk φ p
  have hIdealIdentity_7 : ∀ p, ψ' (q p) = ψ p := fun p => Ideal.Quotient.lift_mk _ _ _
  have hQ : EvalDerivationPolynomialCondition 𝓜 e countableAlgebraicNumbers logBound_19 inrInProof_43 inrInProof_40 := by
    refine elimIdentityMapProd 𝓜 e φ' (RingHom.kerLift_injective φ) ?_
    have hc : φ' ∘ countableAlgebraicNumbers = c := funext fun g => by
      show φ' (q (X (.inl (.inl g)))) = c g
      rw [hAevalIdentity_17]
      exact aeval_X _ _
    have hT : φ' ∘ logBound_19 = T := funext fun i => by
      show φ' (q (X (.inl (.inr i)))) = T i
      rw [hAevalIdentity_17]
      exact aeval_X _ _
    have hΘ : φ' inrInProof_43 = ϑ := by
      show φ' (q (X (.inr none))) = ϑ
      rw [hAevalIdentity_17]
      exact aeval_X _ _
    have hvImpl : φ' ∘ inrInProof_40 = v := funext fun f => by
      show φ' (q (X (.inr (some f)))) = v f
      rw [hAevalIdentity_17]
      exact aeval_X _ _
    rw [hc, hT, hΘ, hvImpl]
    exact hidImpl
  have hc : ψ' ∘ countableAlgebraicNumbers = c' := funext fun g => by
    show ψ' (q (X (.inl (.inl g)))) = c' g
    rw [hIdealIdentity_7]
    exact aeval_X _ _
  have hT : ψ' ∘ logBound_19 = T' := funext fun i => by
    show ψ' (q (X (.inl (.inr i)))) = T' i
    rw [hIdealIdentity_7]
    exact aeval_X _ _
  have hΘ : ψ' inrInProof_43 = Θ := by
    show ψ' (q (X (.inr none))) = Θ
    rw [hIdealIdentity_7]
    exact aeval_X _ _
  have hvImpl : ψ' ∘ inrInProof_40 = v' := funext fun f => by
    show ψ' (q (X (.inr (some f)))) = v' f
    rw [hIdealIdentity_7]
    exact aeval_X _ _
  have := elimIdentityArgIdentity 𝓜 e ψ' hQ
  rwa [hc, hT, hΘ, hvImpl] at this

end Arithmetic.V.MvPolynomialPolynomialRootClsData
