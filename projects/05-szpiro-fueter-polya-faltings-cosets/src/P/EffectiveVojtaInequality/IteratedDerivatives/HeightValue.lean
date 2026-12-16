module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open NumberField Module AbcStatement Filter

section Slow
variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private lemma aLeMul (hJImpl : Tendsto J U atTop) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, C ≤ ε * J i := by
  filter_upwards [hJImpl.eventually_ge_atTop (C / ε)] with i hi
  calc C = ε * (C / ε) := by field_simp
    _ ≤ ε * J i := mul_le_mul_of_nonneg_left hi hε.le

private lemma filterUpwardsValAdd (height : NumberFieldAlgebraMapCondition) (hJImpl : Tendsto J U atTop) (𝔸 : UltrafilterNumberFieldFieldCharData U J F) {x y : 𝔸.L}
    (hx : 𝔸.CharZeroCondition x) (hy : 𝔸.CharZeroCondition y) : 𝔸.CharZeroCondition (x + y) := by
  intro ε hε
  filter_upwards [hx (ε / 3) (by positivity), hy (ε / 3) (by positivity), 𝔸.val_add x y,
    aLeMul hJImpl 1 (show 0 < ε / 3 by positivity)] with i h₁ h₂ h₃ h₄
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.1
  linarith

private lemma filterUpwardsValMul (height : NumberFieldAlgebraMapCondition) (𝔸 : UltrafilterNumberFieldFieldCharData U J F) {x y : 𝔸.L}
    (hx : 𝔸.CharZeroCondition x) (hy : 𝔸.CharZeroCondition y) : 𝔸.CharZeroCondition (x * y) := by
  intro ε hε
  filter_upwards [hx (ε / 2) (by positivity), hy (ε / 2) (by positivity), 𝔸.val_mul x y]
    with i h₁ h₂ h₃
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.2.1
  linarith

private lemma filterUpwardsValue_2 (height : NumberFieldAlgebraMapCondition) (value : DerivationValuationCondition) (𝔸 : UltrafilterNumberFieldFieldCharData U J F) {x : 𝔸.L}
    (hx : 𝔸.CharZeroCondition x) : 𝔸.CharZeroCondition (-x) := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.1]
  exact h₁

private lemma filterUpwardsValue (height : NumberFieldAlgebraMapCondition) (value : DerivationValuationCondition) (𝔸 : UltrafilterNumberFieldFieldCharData U J F) {x : 𝔸.L}
    (hx : 𝔸.CharZeroCondition x) : 𝔸.CharZeroCondition x⁻¹ := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.2]
  exact h₁

private lemma heightFilterUpwards (height : NumberFieldAlgebraMapCondition) (value : DerivationValuationCondition) (hJImpl : Tendsto J U atTop)
    (𝔸 : UltrafilterNumberFieldFieldCharData U J F) (q : ℚ) : 𝔸.CharZeroCondition (q : 𝔸.L) := by
  intro ε hε
  obtain ⟨C, hC⟩ := height.2 q
  filter_upwards [(value U J F 𝔸).1 q, aLeMul hJImpl C hε] with i h₁ h₂
  rw [h₁]
  exact (hC (F i)).trans h₂

end Slow

theorem heightValue : DualConditionCondition_16 := by
  intro height value U J F _ _ 𝔸 hJImpl
  refine ⟨{ carrier := {x | 𝔸.CharZeroCondition x}
            mul_mem' := fun hx hy => filterUpwardsValMul height 𝔸 hx hy
            one_mem' := by simpa using heightFilterUpwards height value hJImpl 𝔸 1
            add_mem' := fun hx hy => filterUpwardsValAdd height hJImpl 𝔸 hx hy
            zero_mem' := by simpa using heightFilterUpwards height value hJImpl 𝔸 0
            algebraMap_mem' := fun q => by
              rw [eq_ratCast (algebraMap ℚ 𝔸.L) q]
              exact heightFilterUpwards height value hJImpl 𝔸 q
            inv_mem' := fun _ hx => filterUpwardsValue height value 𝔸 hx }, fun _ => Iff.rfl⟩

end Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
