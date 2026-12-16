import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

private theorem idealNeTop_3 {k F : Type} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) :
    Ideal.span {(⟨x, Algebra.subset_adjoin rfl⟩ : (Algebra.adjoin k {x}).toSubring)} ≠ ⊤ := by
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.mp h
  have hy' : y ∈ Algebra.adjoin k {x} := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  have hvalImpl : x * Polynomial.aeval x p = 1 := congrArg Subtype.val hxy
  have hzeroImpl : Polynomial.aeval x (Polynomial.X * p - 1) = 0 := by
    simp [hvalImpl]
  have hp := (transcendental_iff.mp hx) _ hzeroImpl
  have hc := congrArg (fun q => Polynomial.coeff q 0) hp
  simp at hc

theorem hstrictIdeal : PlaceConditionCondition_13 := by
  intro _ hyInProof_5 _ hyInProof_6 k F _ _ _ _ x hx
  have htrImpl := (hyInProof_5 k F x hx).1
  have hx0 : x ≠ 0 := by simpa using hx 0
  obtain ⟨V, hstrictImpl, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _
    (idealNeTop_3 htrImpl)
  have hxV : x ∈ V.nonunits := hV ⟨_, Ideal.subset_span rfl, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hxV
  have hxmemImpl : x ∈ V := (V.valuation_le_one_iff x).mp hxV.le
  have levelInProof_20 : x⁻¹ ∉ V := by
    intro h
    have h1 := (V.valuation_le_one_iff x⁻¹).mpr h
    rw [map_inv₀] at h1
    have hpos : 0 < V.valuation x := by
      rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
      exact hx0
    exact absurd hxV (not_lt.mpr ((inv_le_one₀ hpos).mp h1))
  let P : PlaceImpl k F :=
    { R := V
      hAlgebraMapMemR := fun c => hstrictImpl (Subalgebra.algebraMap_mem (Algebra.adjoin k {x}) c)
      ne_top := fun h => levelInProof_20 (h ▸ ValuationSubring.mem_top _) }
  refine ⟨P, ?_⟩
  have hordImpl : P.valuationIdentity x = (P.sSupIsLocalRing x : ℤ) := by
    simp only [PlaceImpl.valuationIdentity]
    exact ite_eq_left_iff.mpr fun h => absurd hxmemImpl h
  rw [hordImpl, Nat.cast_pos, Nat.pos_iff_ne_zero]
  intro hn
  apply levelInProof_20
  have hgeImpl : P.oneLeFinrank 0 x⁻¹ := by
    right
    have : P.valuationIdentity x⁻¹ = -(P.sSupIsLocalRing x⁻¹⁻¹ : ℤ) := by
      simp only [PlaceImpl.valuationIdentity]
      exact ite_eq_right_iff.mpr fun h => absurd h levelInProof_20
    rw [this, inv_inv, hn]
    simp
  exact (hyInProof_6 k F P x⁻¹).mpr hgeImpl

end Arithmetic.FunctionFieldCurves
