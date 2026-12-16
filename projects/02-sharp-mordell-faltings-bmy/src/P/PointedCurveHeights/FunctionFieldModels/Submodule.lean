import P.PointedCurveHeights.FunctionFieldModels.HahnSeriesCoeffSmulEq
import P.PointedCurveHeights.FunctionFieldModels.FiniteDimensionalEqOrder

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field
open GenusImpl GenusImpl.NormalForms
open DiscFormComparison (OrderEncardCondition)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}

def submoduleInProof_355 (j : K →ₐ[k] k⸨X⸩) (d : ℕ) : Submodule k K where
  carrier := {f | ValuationSubringAlgebraMapCondition j f ∧ ∀ n < -(d : ℤ), (j f).coeff n = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf => ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz), fun n hn => by
    rw [hahnSeriesCoeffSmulEq, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem finiteDimensionalEqSubmodule (c : TopIntSmulSubData) (j : K →ₐ[k] k⸨X⸩) (hP : ∀ y, y ∈ regularOff j ↔ ∃ f, ValuationSubringAlgebraMapCondition j f ∧ j f = y)
    (hg : OrderEncardCondition g (regularOff j)) {d : ℕ} (hd : 2 * g ≤ d) : FiniteDimensional k (submoduleInProof_355 j d) ∧
      finrank k (submoduleInProof_355 j d) + g = d + 1 ∧ ∃ f ∈ submoduleInProof_355 j d, CoeffCondition_2 d (j f) := by
  obtain ⟨C, hC, -, hr⟩ := (c.rootIff.extensionsInProof k g _).1 hg.1 hg.2
  have hm : ∀ i ≥ 2 * g, C.f i ∈ regularOff j ∧ CoeffCondition_2 i (C.f i) := fun i hi =>
    ⟨hr ▸ Algebra.subset_adjoin ⟨i, rfl⟩, (c.rootIff.genusInProof k g C hC).2.1 i hi⟩
  set G := {n : ℕ | ∀ f ∈ regularOff j, f.order ≠ -n}
  have hG : G ⊆ Set.Iic d := fun i hi => Set.mem_Iic.2 <| not_lt.1 fun hl => by
    obtain ⟨h1, h2, h3⟩ := hm i (hd.trans hl.le)
    have h0 : (C.f i).coeff (-i) ≠ 0 := h2 ▸ one_ne_zero
    exact hi _ h1 (le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h0)).2 h3))
  have ho : {n : ℤ | ∃ v ∈ submoduleInProof_355 j d, v ≠ 0 ∧ (j v).order = n} = (fun i : ℕ => -(i : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, hvImpl, h0, rfl⟩
      have h1 := hg.1 _ ((hP _).2 ⟨v, hvImpl.1, rfl⟩)
      have h2 := (HahnSeries.le_order_iff_forall ((map_ne_zero j).2 h0)).2 hvImpl.2
      exact ⟨(-(j v).order).toNat, ⟨Set.mem_Iic.2 (by omega), fun H => H _ ((hP _).2 ⟨v, hvImpl.1, rfl⟩) (by omega)⟩,
        by simp only; omega⟩
    · rintro ⟨i, ⟨hi, H⟩, rfl⟩
      obtain ⟨y, hy, h0, hn⟩ : ∃ y ∈ regularOff j, y ≠ 0 ∧ y.order = -i := by
        rcases i.eq_zero_or_pos with rfl | hi
        · exact ⟨1, one_mem _, one_ne_zero, by simp⟩
        by_contra! H'
        refine H fun y hy e => H' y hy ?_ e
        rintro rfl
        simp only [HahnSeries.order_zero] at e
        omega
      obtain ⟨f, hf, rfl⟩ := (hP y).1 hy
      have := Set.mem_Iic.1 hi
      exact ⟨f, ⟨hf, fun n h => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩, (map_ne_zero j).1 h0, hn⟩
  obtain ⟨h1, h2⟩ := finiteDimensionalEqOrder (j : K →+ k⸨X⸩) j.injective (hahnSeriesCoeffSmulEq j) (submoduleInProof_355 j d)
    (ho ▸ ((Set.finite_Iic d).subset Set.sdiff_subset).image _)
  refine ⟨h1, ?_, ?_⟩
  · have h3 : G.ncard = g := by rw [Set.ncard_def, hg.2]; rfl
    rw [h2.trans (congrArg _ ho), Set.ncard_image_of_injective _ fun a b h => by simpa using h, ← h3,
      Set.ncard_sdiff_add_ncard_of_subset hG (Set.finite_Iic d), Set.ncard_Iic_nat]
  · obtain ⟨f, hf, e⟩ := (hP _).1 (hm d hd).1
    exact ⟨f, ⟨hf, e ▸ (hm d hd).2.2⟩, e ▸ (hm d hd).2⟩

end Arithmetic.MilnorWood.Field
