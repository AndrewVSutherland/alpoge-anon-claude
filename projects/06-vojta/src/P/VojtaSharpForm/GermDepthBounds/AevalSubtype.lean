import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial

private lemma mvPolynomialIdentity_26 {R S γ : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : γ → R)
    (P : MvPolynomial γ ℤ) : f (aeval x P) = aeval (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aevalSubtype : GermMvPolynomialCondition_2 := by
  intro F _ 𝒢 γ c P hc
  let c' : γ → 𝒢.z.A := fun k => ⟨c k, hc k⟩
  have hsub : (aeval c' P : 𝒢.K) = aeval c P := by
    exact mvPolynomialIdentity_26 𝒢.z.A.subtype c' P
  have hmem : aeval c P ∈ 𝒢.z.A := hsub ▸ (aeval c' P).2
  refine ⟨hmem, ?_, fun K' _ j => mvPolynomialIdentity_26 j c P⟩
  have hvalImpl : ∀ y (h : y ∈ 𝒢.z.A), 𝒢.z.val y = 𝒢.z.φ ⟨y, h⟩ := fun y h => by
    simp [Arithmetic.V.PointImpl.val, h]
  have hcomp : 𝒢.z.val ∘ c = 𝒢.z.φ ∘ c' := funext fun k => hvalImpl (c k) (hc k)
  rw [hcomp, hvalImpl _ hmem, ← mvPolynomialIdentity_26 𝒢.z.φ c' P]
  congr 1
  exact Subtype.ext hsub.symm

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
