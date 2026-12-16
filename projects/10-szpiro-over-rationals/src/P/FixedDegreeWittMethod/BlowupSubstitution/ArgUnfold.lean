module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Specialises

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core MvPolynomial

namespace BivariateMapAddLtTheory
variable {γ ι S : Type} [CommRing S] (c : γ → ℤ)

theorem emptyEqAeval_2 (x : ι → S) : (polynomialAlgebraicNumbers Empty.elim x).comp (specialiseImpl c) = polynomialAlgebraicNumbers c x :=
  ringHom_ext (fun r => by simp) fun l => by
    rw [RingHom.comp_apply, specialiseImpl, polynomialAlgebraicNumbers, polynomialAlgebraicNumbers, eval₂Hom_X', eval₂Hom_X']
    rcases l with g | i
    · exact eval₂Hom_C _ _ _
    · exact eval₂Hom_X' _ _ _

theorem emptyIdentity_15 (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) : polynomialAlgebraicNumbers Empty.elim x (specialiseImpl c F) = polynomialAlgebraicNumbers c x F :=
  DFunLike.congr_fun (emptyEqAeval_2 c x) F

theorem emptyIdentity_16 (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    subInProof_4 Empty.elim x Θ (a.map (specialiseImpl c)) = subInProof_4 c x Θ a := by
  rw [subInProof_4, Polynomial.eval₂_map, emptyEqAeval_2, subInProof_4]

theorem pderivEqAeval_6 (o : ι) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (.inr o) (specialiseImpl c F) = specialiseImpl c (pderiv (.inr o) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => rw [specialiseImpl, eval₂Hom_C, pderiv_C, pderiv_C, map_zero]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F l hF =>
    have : pderiv (.inr o) (specialiseImpl c (X l)) = specialiseImpl c (pderiv (.inr o) (X l)) := by
      rw [specialiseImpl, eval₂Hom_X']
      rcases l with g | i
      · rw [Sum.elim_inl, pderiv_C, pderiv_X_of_ne Sum.inl_ne_inr, map_zero]
      · rcases eq_or_ne i o with rfl | h
        · rw [Sum.elim_inr, pderiv_X_self, pderiv_X_self, map_one]
        · rw [Sum.elim_inr, pderiv_X_of_ne (Sum.inr_injective.ne h), pderiv_X_of_ne (Sum.inr_injective.ne h), map_zero]
    simp only [map_mul, map_add, pderiv_mul, hF, this]

end BivariateMapAddLtTheory
open BivariateMapAddLtTheory

theorem argUnfold : ModelEmptyCondition := by
  rintro γ Φ B s 𝓖 c 𝓜 ⟨⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl⟩, hdl, hW, hOneIdentity_13, hP⟩
  refine ⟨fun h S _ T Θ v hu hw hvImpl => ?_, fun S _ t => ?_, fun L _ _ t ϑ => funext fun f => ?_⟩
  · have arg : ∀ β, 𝓜.arg v β = 𝓖.arg v β := fun β => by
      unfold ModelInProof.arg
      rw [h2, h4, h5]
    have := h S T Θ v (by rwa [← hdl, emptyIdentity_15]) (by rwa [← hW, emptyIdentity_16])
      fun f => by rw [← hdl, emptyIdentity_15, ← (hOneIdentity_13 f).1, emptyIdentity_16, hvImpl]
    simpa only [← hW, Polynomial.derivative_map, emptyIdentity_16, ← fun f => (hOneIdentity_13 f).1, ← fun f => (hOneIdentity_13 f).2, ← hP,
      pderivEqAeval_6, emptyIdentity_15, arg, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6Impl, ← h7, ← h8Impl] using this
  · exact ⟨by rw [← hdl, emptyIdentity_15], by rw [← hW, Polynomial.map_map, emptyEqAeval_2],
      fun f => by rw [← (hOneIdentity_13 f).2, Polynomial.map_map, emptyEqAeval_2]⟩
  · rw [ModelInProof.val, ModelInProof.val, ← hdl, emptyIdentity_15, ← (hOneIdentity_13 f).1, emptyIdentity_16]

end Arithmetic.WittVectorMethod.NumberFieldSide
