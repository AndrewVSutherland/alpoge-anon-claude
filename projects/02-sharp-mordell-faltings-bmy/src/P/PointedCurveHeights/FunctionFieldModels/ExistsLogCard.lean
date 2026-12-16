import P.PointedCurveHeights.FunctionFieldModels.SlopeOrder
import P.PointedCurveHeights.FunctionFieldModels.FiniteDimensionalEqOrder

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field.LaurentSeriesOrderTheory
open GenusImpl GenusImpl.NormalForms
open DiscFormComparison (OrderEncardCondition)

variable {k : Type} [Field k] {g : ℕ} {A : Subalgebra k k⸨X⸩}

private theorem orderIffCoeff (d : ℕ) (x : k⸨X⸩) : -(d : ℤ) ≤ x.order ↔ ∀ i < -(d : ℤ), x.coeff i = 0 := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  · exact HahnSeries.le_order_iff_forall h

private theorem smulDefEq_2 (a : k) (f : A) : (a • f).1 = a • f.1 := by
  rw [Algebra.smul_def, algebraMapIdentity_7]; rfl

variable (A) in
def existsLogCard (d : ℕ) : Submodule k A where
  carrier := {f | -(d : ℤ) ≤ f.1.order}
  add_mem' ha hb := (orderIffCoeff _ _).2 fun i hi => by
    simp [(orderIffCoeff _ _).1 ha i hi, (orderIffCoeff _ _).1 hb i hi]
  zero_mem' := by simp
  smul_mem' a f hf := (orderIffCoeff _ _).2 fun i hi => by
    rw [smulDefEq_2, HahnSeries.coeff_smul, (orderIffCoeff _ _).1 hf i hi, smul_zero]

theorem orderIff_2 {d : ℕ} {f : A} : f ∈ existsLogCard A d ↔ -(d : ℤ) ≤ f.1.order := Iff.rfl

theorem valuationEqExp (c : TopIntSmulSubData) (h : OrderEncardCondition g A) {e : ℕ} (he : 2 * g ≤ e) :
    ∃ f : A, f ≠ 0 ∧ f.1.order = -e := by
  obtain ⟨C, hC, -, rfl⟩ := (c.rootIff.extensionsInProof k g A).1 h.1 h.2
  obtain ⟨h1, h2⟩ := (c.rootIff.genusInProof k g C hC).2.1 e he
  have h0 : (C.f e).coeff (-(e : ℤ)) ≠ 0 := h1 ▸ one_ne_zero
  exact ⟨⟨C.f e, Algebra.subset_adjoin ⟨e, rfl⟩⟩, fun z => h0 (by rw [show C.f e = 0 from Subtype.ext_iff.1 z]; rfl),
    (HahnSeries.order_le_of_coeff_ne_zero h0).antisymm ((orderIffCoeff _ _).2 h2)⟩

theorem finrankEqAdd_2 (c : TopIntSmulSubData) (h : OrderEncardCondition g A) (d : ℕ) : FiniteDimensional k (existsLogCard A d) ∧
    finrank k (existsLogCard A d) ≤ d + 1 ∧ d + 1 ≤ finrank k (existsLogCard A d) + g ∧
      (2 * g ≤ d → finrank k (existsLogCard A d) + g = d + 1) := by
  obtain ⟨h1, h2⟩ := id h
  set G := {k : ℕ | ∀ f ∈ A, f.order ≠ -k} with hG
  have hf := Set.finite_of_encard_eq_coe h2
  have hg : G.ncard = g := by simp [Set.ncard, h2]
  have e : {n : ℤ | ∃ v ∈ existsLogCard A d, v ≠ 0 ∧ (A.val.toAddMonoidHom v).order = n} =
      (fun e : ℕ => -(e : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, hvImpl, -, rfl⟩
      have := h1 _ v.2
      have hvImpl := orderIff_2.1 hvImpl
      have e : -((-v.1.order).toNat : ℤ) = v.1.order := by omega
      exact ⟨_, ⟨Set.mem_Iic.2 (by omega), fun H => H _ v.2 e.symm⟩, e⟩
    · rintro ⟨n, ⟨hn, H⟩, rfl⟩
      obtain ⟨f, hf, e⟩ : ∃ f ∈ A, f.order = -n := by simpa [hG] using H
      obtain rfl | h0 := eq_or_ne f 0
      · exact ⟨1, by simp [orderIff_2], one_ne_zero, by simpa using e⟩
      · exact ⟨⟨f, hf⟩, orderIff_2.2 (e ▸ by simpa using hn), fun z => h0 (Subtype.ext_iff.1 z), e⟩
  obtain ⟨fin, key⟩ := finiteDimensionalEqOrder A.val.toAddMonoidHom Subtype.val_injective smulDefEq_2 (existsLogCard A d)
    (e ▸ ((Set.finite_Iic d).sdiff).image _)
  rw [e, Set.ncard_image_of_injective _ fun a b => by simp] at key
  have s := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iic d) G (Set.finite_Iic d)
  have := Set.ncard_le_ncard (Set.inter_subset_right (s := Set.Iic d)) hf
  rw [Set.ncard_Iic_nat] at s
  refine ⟨fin, by omega, by omega, fun hd => ?_⟩
  rw [Set.inter_eq_right.2 fun i (hi : i ∈ G) => Set.mem_Iic.2 (le_of_not_ge fun hi' =>
    (valuationEqExp c h (hd.trans hi')).elim fun f H => hi _ f.2 H.2)] at s
  omega

end Arithmetic.MilnorWood.Field.LaurentSeriesOrderTheory
