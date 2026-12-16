import P.MilnorWoodMethod.FiberDiscriminants.EvalIdentity

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : ComputableIrreducibleCondition k d}

theorem subalgebraIdentity_24 (hF : SubalgebraCoeffConditionCondition) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B) (hA : OrderEncardCondition A γ)
    (hB : OrderEncardCondition B γ') (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) (h : Fin k → A) :
    ∀ᶠ T in cofinite, cardEqT (Subalgebra.inclusion i φ) (fun a => Subalgebra.inclusion i (h a)) T = cardEqT φ h T := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := hF A γ k φ f hA hk hφ hf
  obtain ⟨-, -, -, hu'⟩ := hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf
  have hc' : existsMvPolynomialAeval_2 c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 :=
    Subtype.ext ((sumIdentity_162 c _ _).trans ((sumIdentity_162 c φ f).symm.trans (congrArg Subtype.val hc)))
  obtain ⟨hsep, hT⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hs => ?_
  have h₁ := (hT T).2.2 hs
  have h₂ := ((hu' 0 (c, Fin.elim0) hc').2 T).2.2 hs
  have hr : BijOn (fun w : B →ₐ[ℂ] ℂ => w.comp (Subalgebra.inclusion i)) (pts (Subalgebra.inclusion i φ) T)
      (pts φ T) := by
    refine ⟨fun _ hw => hw, fun w hw w' hw' e => h₂.injOn hw hw' (DFunLike.congr_fun e f), fun x hx => ?_⟩
    obtain ⟨w, hw, e⟩ := h₂.surjOn (h₁.mapsTo hx)
    exact ⟨w, hw, h₁.injOn hw hx e⟩
  unfold cardEqT
  congr 1
  ext a a'
  exact finsum_mem_eq_of_bijOn _ hr fun _ _ => rfl

end Arithmetic.MilnorWood.PointedCurveAlgebra
