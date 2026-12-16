import P.PointedCurveHeights.FunctionFieldModels.HahnSeriesCoeffSmulEq

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem coeffIdentity_46 {x y : k⸨X⸩} (hx : 0 ≤ x.order) (hy : 0 ≤ y.order) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have h1 := HahnSeries.coeff_mul_order_add_order x y
    rwa [← h, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, show x.order = 0 by omega,
      show y.order = 0 by omega] at h1
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [HahnSeries.coeff_eq_zero_of_lt_order (HahnSeries.order_mul hx0 hy0 ▸ h)]
  rcases show 0 < x.order ∨ 0 < y.order by omega with h | h <;> simp [HahnSeries.coeff_eq_zero_of_lt_order h]

def valuationSubringInProof_16 (j : K →ₐ[k] k⸨X⸩) : ValuationSubring K := (orderIff j).choose

theorem valuationSubringIffOrder {j : K →ₐ[k] k⸨X⸩} {y : K} : y ∈ valuationSubringInProof_16 j ↔ 0 ≤ (j y).order :=
  (orderIff j).choose_spec y

def valuationSubringInProof_49 (j : K →ₐ[k] k⸨X⸩) : valuationSubringInProof_16 j →+* k where
  toFun y := (j y).coeff 0
  map_one' := by simp
  map_mul' a b := by simpa using coeffIdentity_46 (valuationSubringIffOrder.1 a.2) (valuationSubringIffOrder.1 b.2)
  map_zero' := by simp
  map_add' a b := by simp

@[simp] theorem valuationSubringEqCoeff_4 (j : K →ₐ[k] k⸨X⸩) (y : valuationSubringInProof_16 j) : valuationSubringInProof_49 j y = (j y).coeff 0 := rfl

theorem algebraMapEqA_6 (j : K →ₐ[k] k⸨X⸩) (a : k) :
    algebraMap k K a ∈ valuationSubringInProof_16 j ∧ (j (algebraMap k K a)).coeff 0 = a :=
  ⟨valuationSubringIffOrder.2 (algebraMapEqZero_4 j a).ge, by rw [j.commutes, algebraMapEqHahnSeries, HahnSeries.coeff_single_same]⟩

theorem orderIffCoeff_2 {y : k⸨X⸩} (h : 0 ≤ y.order) : 0 < y.order ↔ y ≠ 0 ∧ y.coeff 0 = 0 :=
  ⟨fun h' => ⟨fun h0 => by simp [h0] at h', HahnSeries.coeff_eq_zero_of_lt_order h'⟩,
    fun h' => h.lt_of_ne fun h0 => h'.1 (HahnSeries.coeff_order_eq_zero.1 (h0 ▸ h'.2))⟩

theorem coeffDistinct_4 (j : K →ₐ[k] k⸨X⸩) (R : Subring K) {s u : K} (hR : ∀ f ∈ R, 0 ≤ (j f).order)
    (hValuationIdentity : ∀ y : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ y = a / b) (hs : 0 < (j s).order) (hu : u ∈ R)
    (hu0 : (j u).coeff 0 ≠ 0) (hdivImpl : ∀ f ∈ R, (j f).coeff 0 = 0 → u * f / s ∈ R) {y : K} (hy : 0 ≤ (j y).order) :
    ∃ a ∈ R, ∃ b ∈ R, (j b).coeff 0 ≠ 0 ∧ y = a / b := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact ⟨0, R.zero_mem, 1, R.one_mem, by simp, by simp⟩
  obtain ⟨a, ha, b, hb, hb0Impl, hab⟩ := hValuationIdentity y
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hu1 : u ≠ 0 := fun h => by simp [h] at hu0
  have huo : (j u).order = 0 := (HahnSeries.order_le_of_coeff_ne_zero hu0).antisymm (hR u hu)
  induction hn : (j b).order.toNat using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases h : (j b).coeff 0 = 0
    · have hpos := (orderIffCoeff_2 (hR b hb)).2 ⟨(map_ne_zero j).2 hb0Impl, h⟩
      have ha' : (j a).coeff 0 = 0 := HahnSeries.coeff_eq_zero_of_lt_order <| by
        rw [← (eq_div_iff hb0Impl).1 hab, orderIdentity_4 j hy0 hb0Impl]
        omega
      have hlt : (j (u * b / s)).order = (j b).order - (j s).order := by
        rw [div_eq_mul_inv, orderIdentity_4 j (mul_ne_zero hu1 hb0Impl) (inv_ne_zero hs0), orderIdentity_4 j hu1 hb0Impl,
          orderIdentity_5, huo, zero_add, sub_eq_add_neg]
      exact ih _ (by omega) _ (hdivImpl a ha ha') _ (hdivImpl b hb h) (div_ne_zero (mul_ne_zero hu1 hb0Impl) hs0)
        (by rw [hab]; field_simp) rfl
    · exact ⟨a, ha, b, hb, h, hab⟩

theorem orderIdentity_10 {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h : CoeffCondition_4 μ Φ) (y : k⸨X⸩) : (Φ y).order = y.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨h1, h2⟩ := h y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  exact (HahnSeries.order_le_of_coeff_ne_zero (h2 ▸ mul_ne_zero (Units.ne_zero _)
    (HahnSeries.coeff_order_eq_zero.not.2 hy))).antisymm (not_lt.1 fun hlt =>
      (map_ne_zero Φ).2 hy (HahnSeries.coeff_order_eq_zero.1 (h1 _ hlt)))

theorem coeffIdentity_196 {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩} (h : CoeffCondition_4 μ Φ) {y : k⸨X⸩} (hy : 0 ≤ y.order) :
    (Φ y).coeff 0 = y.coeff 0 := by
  simpa using (h 0 y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (hm.trans_le hy)).2

end Arithmetic.MilnorWood.Field
