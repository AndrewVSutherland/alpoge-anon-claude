module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private lemma linearIndependentEqSubmodule_2 {α : Type*} [Finite α] (u : α → V) {r : ℕ}
    (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧
      Submodule.span k (Set.range (u ∘ J)) = Submodule.span k (Set.range u) := by
  obtain ⟨κ, a, ha, hspImpl, hli⟩ := exists_linearIndependent' k u
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq (by rw [← hr, ← hspImpl, finrank_span_eq_card hli])
  refine ⟨a ∘ e.symm, hli.comp _ e.symm.injective, ?_⟩
  rw [← hspImpl]
  exact congrArg _ (e.symm.surjective.range_comp (u ∘ a))

theorem sumIdentity_310 (v : AbsoluteValue k ℝ) {α : Type*} [Finite α] (u : α → V) {r : ℕ}
    (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧
      ∀ j, ∃ c : Fin r → k, (∀ i, v (c i) ≤ 1) ∧ u j = ∑ i, c i • u (J i) := by
  classical
  obtain ⟨J₀, hHlevelHrows, -⟩ := linearIndependentEqSubmodule_2 u hr
  set U := Submodule.span k (Set.range u)
  have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range u)
  let w : α → U := fun a => ⟨u a, Submodule.subset_span ⟨a, rfl⟩⟩
  have hLinearIndependentIdentity_25 : LinearIndependent k (w ∘ J₀) := LinearIndependent.of_comp U.subtype hHlevelHrows
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin r) k U, ⇑b = w ∘ J₀ :=
    ⟨_, Basis.coe_mk hLinearIndependentIdentity_25 (hLinearIndependentIdentity_25.span_eq_top_of_card_eq_finrank' (by simp [U, hr])).ge⟩
  have hb₀ : b.det (w ∘ J₀) = 1 := by rw [← hb, b.det_self]
  have : Nonempty (Fin r → α) := ⟨J₀⟩
  obtain ⟨J, hJImpl⟩ := Finite.exists_max fun J : Fin r → α => v (b.det (w ∘ J))
  have hdetImpl : b.det (w ∘ J) ≠ 0 := by
    intro h
    have h₀ : v (b.det (w ∘ J₀)) ≤ v (b.det (w ∘ J)) := hJImpl J₀
    rw [h, hb₀, map_zero, map_one] at h₀
    exact absurd h₀ (by norm_num)
  obtain ⟨hIsBasisIffDetIsUnitIffNeZero, hIsBasisIffDetIsUnitIffNeZero_2⟩ := b.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 hdetImpl)
  refine ⟨J, hIsBasisIffDetIsUnitIffNeZero.map' U.subtype (Submodule.ker_subtype U), fun j => ?_⟩
  let rangeInProof_5 := Basis.mk hIsBasisIffDetIsUnitIffNeZero hIsBasisIffDetIsUnitIffNeZero_2.ge
  refine ⟨fun i => rangeInProof_5.coord i (w j), fun i => ?_, ?_⟩
  · have h := congrArg (fun f => f (w j)) (b.det_smul_mk_coord_eq_det_update hIsBasisIffDetIsUnitIffNeZero hIsBasisIffDetIsUnitIffNeZero_2.ge i)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply,
      ← Function.comp_update] at h
    have h' : b.det (w ∘ J) * rangeInProof_5.coord i (w j) = b.det (w ∘ Function.update J i j) := h
    have h₁ : v (b.det (w ∘ Function.update J i j)) ≤ v (b.det (w ∘ J)) := hJImpl _
    rw [← h', map_mul] at h₁
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (v.pos hdetImpl)
  · have h := congrArg Subtype.val (rangeInProof_5.sum_repr (w j))
    simpa [rangeInProof_5, w, Basis.coord_apply] using h.symm

theorem linearIndependentEqSubmodule_3 {α : Type*} [Finite α] (u : α → V) {r : ℕ}
    (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧
      Submodule.span k (Set.range (u ∘ J)) = Submodule.span k (Set.range u) := by
  exact linearIndependentEqSubmodule_2 u hr

theorem sumIdentity_447 (v : AbsoluteValue k ℝ) (hvImpl : IsNonarchimedean v)
    {α : Type*} [Fintype α] (u : α → V) {r : ℕ} (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧ ∀ b : α → k, (∀ j, v (b j) ≤ 1) →
      ∃ c : Fin r → k, (∀ i, v (c i) ≤ 1) ∧ ∑ j, b j • u j = ∑ i, c i • u (J i) := by
  obtain ⟨J, hli, hc⟩ := sumIdentity_310 v u hr
  choose c hc₁ hc₂ using hc
  refine ⟨J, hli, fun b hb => ⟨fun i => ∑ j, b j * c j i, fun i => ?_, ?_⟩⟩
  · refine Finset.sum_induction _ (fun x => v x ≤ 1) (fun x y hx hy => (hvImpl x y).trans (max_le hx hy))
      (by simp) fun j _ => ?_
    rw [map_mul]
    simpa using mul_le_mul (hb j) (hc₁ j i) (v.nonneg _) zero_le_one
  · calc ∑ j, b j • u j = ∑ j, b j • ∑ i, c j i • u (J i) :=
          Finset.sum_congr rfl fun j _ => congrArg _ (hc₂ j)
      _ = _ := by simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm

theorem injectiveNeZero {m r : Type*} [Finite m] [Fintype r] [DecidableEq r] (A : Matrix m r k)
    (hA : LinearIndependent k A.col) : ∃ I : r → m, (A.submatrix I id).det ≠ 0 := by
  classical
  let := Fintype.ofFinite m
  have mulLeAdd : LinearIndependent k A.transpose.row := by rwa [Matrix.row_transpose]
  have hr : finrank k (Submodule.span k (Set.range A.row)) = Fintype.card r := by
    rw [← A.rank_eq_finrank_span_row, ← A.rank_transpose, mulLeAdd.rank_matrix]
  obtain ⟨J, hJImpl, -⟩ := linearIndependentEqSubmodule_2 A.row hr
  refine ⟨J ∘ Fintype.equivFin r, ?_⟩
  have h : LinearIndependent k (A.submatrix (J ∘ Fintype.equivFin r) id).row :=
    hJImpl.comp _ (Fintype.equivFin r).injective
  exact ((A.submatrix _ id).isUnit_iff_isUnit_det.1 (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero

end Arithmetic.CurveReduction
