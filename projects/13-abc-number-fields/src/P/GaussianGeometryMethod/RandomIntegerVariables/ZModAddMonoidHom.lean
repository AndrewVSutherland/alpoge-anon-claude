import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

theorem addBound_33 (A B : MixedSampleSpace → Prop) : eventProbability (fun ω => A ω ∨ B ω) ≤ eventProbability A + eventProbability B := by
  show productUniformMeasure.real {ω | A ω ∨ B ω} ≤ productUniformMeasure.real {ω | A ω} + productUniformMeasure.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)

theorem zModAddBound : NeZeroSubmoduleCondition_4 := by
  intro σ _ _ q _ Z Z' E p π h hZImpl
  refine ⟨h.1, ?_⟩
  refine (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((addBound_33 _ _).trans (add_le_add h.2 hZImpl))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem locZMod_2 : NeZeroSubmoduleCondition_7 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.evalEqZero (ResidueGeometry.Loc.productSubmodules hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.locInProof g, (ResidueGeometry.locIdentity_2 g hA).le.trans h.2⟩

theorem zModCongrF : NeZeroSubmoduleCondition_8 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hZImpl
  refine ⟨h.1.comp (ResidueGeometry.cardEqFintypeCardCardSubtype Φ hs), ?_⟩
  refine (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun hNeInProof => hcon ⟨α, hNeInProof⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (hZImpl ω)) β)

theorem polynomialZMod_2 : NeZeroSubmoduleCondition_5 := by
  intro σ _ _ q _ Z E p α γ β χ h hNeInProof hu
  have hZImpl : ∀ ω, IndexOfDiscreteTheory.polynomialInProof_8 α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (submoduleInProof_42 Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IndexOfDiscreteTheory.polynomialInProof_8, submoduleInProof_42]
    · simp [IndexOfDiscreteTheory.polynomialInProof_8, submoduleInProof_42, Function.update_apply, hδ]
  have H := zModCongrF q Z E p (submoduleInProof_42 Z α γ β χ) _ h (IndexOfDiscreteTheory.surjectivePolynomial hNeInProof hu _) hZImpl
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => IndexOfDiscreteTheory.polynomialInProof_8 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [IndexOfDiscreteTheory.polynomialInProof_8]
    · simp [IndexOfDiscreteTheory.polynomialInProof_8, Function.update_apply, hδ]
  rw [hE]
  exact H

theorem hbExistsRightInv_2 : NeZeroSubmoduleCondition_10 := by
  intro σ _ _ q _ Z E' p α γ β χ hNeInProof hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hIsUnitEqIsUnitIffExistsInv : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have hZImpl : ∀ ω, IndexOfDiscreteTheory.polynomialInProof_8 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (submoduleInProof_42 Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IndexOfDiscreteTheory.polynomialInProof_8, submoduleInProof_42, Function.update_apply, hNeInProof.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [IndexOfDiscreteTheory.polynomialInProof_8, submoduleInProof_42, Function.update_apply, hδ]
  refine ⟨fun δ ω => IndexOfDiscreteTheory.polynomialInProof_8 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    zModCongrF q (submoduleInProof_42 Z α γ β χ) E' p Z _ h (IndexOfDiscreteTheory.surjectivePolynomial hNeInProof hIsUnitEqIsUnitIffExistsInv _) hZImpl, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [IndexOfDiscreteTheory.polynomialInProof_8, Function.update_apply, hNeInProof.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [IndexOfDiscreteTheory.polynomialInProof_8, Function.update_apply, hδ]

theorem zModAddMonoidHom_3 : NeZeroSubmoduleCondition_11 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact zModCongrF q Z E p (Z ∘ e) Φ h hs fun ω => rfl

end Arithmetic.E.elimInr
