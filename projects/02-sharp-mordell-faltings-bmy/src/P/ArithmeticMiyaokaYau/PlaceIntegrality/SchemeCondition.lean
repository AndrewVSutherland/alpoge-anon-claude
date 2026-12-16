import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace schemeCondition_2

theorem existsSmoothCurveEmbedding (hS : Scheme.CMFieldPropertiesCentreSmoothCurve) (E K : Type) [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier]
    [Field K] [Algebra AlgebraicClosureCarrier K] (C : SmoothCurve E) (j : C.field →+* K) (hj : SrcSubMembershipConstSrcData C j)
    (σ : AlgebraicClosureCarrier →+* ℂ) :
    ∃ e : SmoothCurve.EmbeddingInProof K σ ≃ SmoothCurve.EmbeddingInProof C.field (σ.comp (algebraMap E AlgebraicClosureCarrier)),
      ∀ χ, (e χ).1 = χ.1.comp j := by
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap AlgebraicClosureCarrier K).comp (algebraMap E AlgebraicClosureCarrier)).toAlgebra
  have _ : IsScalarTower E AlgebraicClosureCarrier K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hj.1 a).symm
  have _ : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  have _ : Algebra.IsAlgebraic E AlgebraicClosureCarrier := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  have hfunImpl : SmoothCurve.IsFunctionFieldImpl E C.field := (hS.uniformMordellCountSharpEqRoot E C).1
  obtain ⟨hpushImpl, -, -⟩ := hS.fieldInProof E C.field AlgebraicClosureCarrier K hfunImpl inferInstance hj.2
  have _ := hpushImpl
  let _ : Algebra E ℂ := (σ.comp (algebraMap E AlgebraicClosureCarrier)).toAlgebra
  have back : ∀ ψ : SmoothCurve.EmbeddingInProof C.field (σ.comp (algebraMap E AlgebraicClosureCarrier)),
      ∃ χ : K →+* ℂ, χ.comp (algebraMap AlgebraicClosureCarrier K) = σ ∧ χ.comp j = ψ.1 := by
    intro ψ
    have hc : ∀ a : E, ψ.1 (algebraMap E C.field a) = algebraMap E ℂ a :=
      fun a => congrArg (fun g : E →+* ℂ => g a) ψ.2
    let f : C.field →ₐ[E] ℂ := { ψ.1 with commutes' := hc }
    let g : AlgebraicClosureCarrier →ₐ[E] ℂ := { σ with commutes' := fun a => rfl }
    refine ⟨(Algebra.pushoutDesc K f g fun x y => mul_comm _ _).toRingHom, ?_, ?_⟩
    · ext a
      exact Algebra.pushoutDesc_right K f g (fun x y => mul_comm _ _) a
    · ext a
      exact Algebra.pushoutDesc_left K f g (fun x y => mul_comm _ _) a
  have inj : ∀ χ₁ χ₂ : K →+* ℂ, χ₁.comp (algebraMap AlgebraicClosureCarrier K) = χ₂.comp (algebraMap AlgebraicClosureCarrier K) →
      χ₁.comp j = χ₂.comp j → χ₁ = χ₂ := by
    intro χ₁ χ₂ h₁ h₂
    ext x
    have hx : x ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range j) := by
      rw [hj.2]; exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun g : C.field →+* ℂ => g y) h₂
    | algebraMap a => exact congrArg (fun g : AlgebraicClosureCarrier →+* ℂ => g a) h₁
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨{ toFun := fun χ => ⟨χ.1.comp j, ?_⟩
            invFun := fun ψ => ⟨(back ψ).choose, (back ψ).choose_spec.1⟩
            left_inv := ?_
            right_inv := ?_ }, fun χ => rfl⟩
  · ext a
    change χ.1 (j (algebraMap E C.field a)) = σ (algebraMap E AlgebraicClosureCarrier a)
    rw [hj.1 a]
    exact congrArg (fun g : AlgebraicClosureCarrier →+* ℂ => g (algebraMap E AlgebraicClosureCarrier a)) χ.2
  · intro χ
    apply Subtype.ext
    exact inj _ _ ((back _).choose_spec.1.trans χ.2.symm) (back _).choose_spec.2
  · intro ψ
    apply Subtype.ext
    exact (back ψ).choose_spec.2

end schemeCondition_2

theorem schemeCondition_2 : SchemeCondition_2 := by
  intro hS E K _ _ _ _ _ _ C j hj σ m φ t
  obtain ⟨e, he⟩ := schemeCondition_2.existsSmoothCurveEmbedding hS E K C j hj σ
  have key : ∀ T : ℂ,
      (∑' χ : {χ : SmoothCurve.EmbeddingInProof K σ // χ.1 (j t) = T}, ‖χ.1.1 (j φ)‖ₑ ^ (2 / m : ℝ)) =
        ∑' ψ : {ψ : SmoothCurve.EmbeddingInProof C.field (σ.comp (algebraMap E AlgebraicClosureCarrier)) // ψ.1 t = T},
          ‖ψ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
    intro T
    rw [← (e.subtypeEquiv (p := fun χ => χ.1 (j t) = T) (q := fun ψ => ψ.1 t = T)
      fun χ => by rw [he, RingHom.comp_apply]).tsum_eq]
    refine tsum_congr fun χ => ?_
    rw [Equiv.subtypeEquiv_apply, he, RingHom.comp_apply]
  simp only [SmoothCurve.embeddingInProof]
  exact MeasureTheory.lintegral_congr fun T => key T

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
