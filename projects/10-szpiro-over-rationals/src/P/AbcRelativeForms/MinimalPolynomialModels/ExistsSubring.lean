module
public import P.AbcRelativeForms.MinimalPolynomialModels.EmptyConj

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide.SpecIntCastMemTheory
open Arithmetic.WittVectorMethod.Core MvPolynomial

section
variable {K S ι : Type} [CommRing K] [CommRing S] {Γ : Subring (K × S)}

theorem cIdentity_17 (h : SubringProdCondition Γ) {a : K} {c c' : S} (h₁ : (a, c) ∈ Γ) (h₂ : (a, c') ∈ Γ) : c = c' :=
  sub_eq_zero.1 (h _ (by simpa using Γ.sub_mem h₁ h₂))

theorem mvPolynomialMemA_2 {x : ι → K} {y : ι → S} (h : ∀ i, (x i, y i) ∈ Γ) (P : MvPolynomial ι ℤ) :
    (aeval x P, aeval y P) ∈ Γ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eq_intCast, map_intCast, map_intCast]
    exact intCast_mem Γ a
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact Γ.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact Γ.mul_mem hP (h i)

theorem zModEqAddMonoidAlgebra {A : Type} [CommRing A] (e : A →+* K) (he : Function.Injective e) (ρ : A →+* S) :
    ∃ Γ : Subring (K × S), SubringProdCondition Γ ∧ ∀ a, (e a, ρ a) ∈ Γ := by
  refine ⟨(e.prod ρ).range, ?_, fun a => ⟨a, rfl⟩⟩
  rintro c ⟨a, ha⟩
  obtain rfl : a = 0 := he ((congrArg Prod.fst ha).trans (map_zero e).symm)
  exact (congrArg Prod.snd ha).symm.trans (map_zero ρ)

theorem emptyEqAeval_2 (T : ι → S) :
    (polynomialAlgebraicNumbers Empty.elim T).comp (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom = (aeval T).toRingHom :=
  MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by simp [polynomialAlgebraicNumbers]

theorem emptyEqAeval (T : ι → S) (P : MvPolynomial ι ℤ) : polynomialAlgebraicNumbers Empty.elim T (rename .inr P) = aeval T P :=
  DFunLike.congr_fun (emptyEqAeval_2 T) P

theorem emptyEqEval (T : ι → S) (Θ : S) (q : Polynomial (MvPolynomial ι ℤ)) :
    subInProof_4 Empty.elim T Θ (q.map (rename .inr).toRingHom) = q.eval₂ (aeval T).toRingHom Θ := by
  rw [subInProof_4, Polynomial.eval₂_map, emptyEqAeval_2]
end

theorem existsSubring_7 {X b s : ℕ} {Φ : Type} {Θ : integralClosureIntermediateField s} {f : Φ → intermediateFieldInProof_38 Θ}
    (R : PolynomialSmallMinpolyMinpolyData X b Θ f) {S : Type} [CommRing S] {T : Fin s → S} {ϑ : S} {v : Φ → S}
    (h₁ : IsUnit (aeval T R.dl)) (h₂ : (minpoly (mvPolynomialFractionRing_2 s) Θ).eval₂ (aeval T).toRingHom ϑ = 0)
    (h₃ : ∀ φ, aeval T R.dl * v φ = (R.el φ).eval₂ (aeval T).toRingHom ϑ) :
    ∃ Γ : Subring (intermediateFieldInProof_38 Θ × S), SubringProdCondition Γ ∧ (∀ i, (algebraMapMvPolynomial _ i, T i) ∈ Γ) ∧ ∀ φ, (f φ, v φ) ∈ Γ := by
  obtain ⟨-, -, ρ, hT, hvImpl⟩ := R.spec S T ϑ v h₁ h₂ h₃
  obtain ⟨Γ, h, hΓ⟩ := @zModEqAddMonoidAlgebra _ _ _ _ R.A R.ring R.ι R.inj ρ
  exact ⟨Γ, h, fun i => R.lift.1 i ▸ hT i ▸ hΓ _, fun φ => R.lift.2 φ ▸ hvImpl φ ▸ hΓ _⟩

end Arithmetic.WittVectorMethod.NumberFieldSide.SpecIntCastMemTheory
