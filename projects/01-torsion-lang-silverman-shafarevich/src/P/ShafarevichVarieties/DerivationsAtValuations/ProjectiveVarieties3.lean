import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.ContinuousMultilinearMapPowerSeries
import P.ShafarevichVarieties.NonIsotrivialFamilies.Nonnegative

set_option autoImplicit false

open Metric SmoothHypersurfaces.SummableOfRatioNormEventuallyLeHasTheory

theorem ProjectiveVarieties.projectiveVarieties_22 : ProjectiveVarieties.CramerGeneratesSolutionsGlobalData → ProjectiveVarieties.FieldRangeSubfieldCondition := by
  intro _ k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ
  have top : Algebra.adjoin k (Set.range y) = ⊤ := Subalgebra.map_injective (f := A.val) Subtype.val_injective (by
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    exact hr.gen.symm)
  choose c₀ B₀ constantZeroImpl d using fun j => all (δ j) top
  have B2Impl : 0 ≤ ∑ j, B₀ j := Finset.sum_nonneg fun j _ => (constantZeroImpl j).le
  have d' := fun j i => (d j i).mono (Finset.single_le_sum (f := c₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    (Finset.single_le_sum (fun j _ => (constantZeroImpl j).le) (Finset.mem_univ j))
  obtain ⟨B, c, B1Impl, h⟩ := ProjectiveVarieties.ConstOfIsEmptyEdistLtCoeTheory.rangeEqIdeal (S := TotalDegreeCondition k y) (fun j _ _ _ h => h.aevalEqPolynomial B2Impl (d' j)) B2Impl (fun i => by simpa using (TotalDegreeCondition.coeffEqSupport (k := k) (y := y) 1).var i)
    (fun φ R r l _ _ _ h => h.val φ r l) top (τ := τ) fun i j => Subtype.ext ((hδ i _).trans ((hb.dual i j).trans (by split_ifs <;> rfl)))
  refine ⟨B, c, B1Impl, fun φ R r l => ?_⟩
  obtain ⟨Φ, a, z, b⟩ := h φ R r l
  have e : ∀ w ∈ ball (fun i => φ (τ i)) (B * R ^ c)⁻¹, (w - fun i => φ (τ i)) ∈ ball (0 : Fin p → ℂ) (B * R ^ c)⁻¹ := fun w q =>
    mem_ball_zero_iff.2 (mem_ball_iff_norm.1 q)
  refine ⟨fun w => Φ (w - fun i => φ (τ i)), ⟨isOpen_ball, fun x w q => ?_, fun w q i => ((b _ (e w q)).1 i).trans (add_sub_cancel _ _)⟩,
    (congrArg Φ (sub_self _)).trans z, fun w q => (b _ (e w q)).2⟩
  exact AnalyticAt.comp (f := fun w => w - fun i => φ (τ i)) (a x _ (e w q)) (analyticAt_id.sub analyticAt_const)
