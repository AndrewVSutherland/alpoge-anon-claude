import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem closedSubmodule : ArithmeticCondition_58 := by
  intro overIndep_2 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hClosureMembership A A' hABound_3
  have := hx.closed
  let Q' : Submodule K (W ⧸ A) := A'.map A.mkQ
  let b := Module.finBasis K Q'
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.equivFun.toLinearMap)
  let π : W →ₗ[K] (Fin (finrank K Q') → K) := g ∘ₗ A.mkQ
  have hπ : ∀ v (hvImpl : v ∈ A'), π v = b.equivFun ⟨A.mkQ v, Submodule.mem_map_of_mem hvImpl⟩ := fun v hvImpl => by
    have := LinearMap.congr_fun hg ⟨A.mkQ v, Submodule.mem_map_of_mem hvImpl⟩
    simpa [π] using this
  have hkerImpl : A' ⊓ LinearMap.ker π = A := by
    apply le_antisymm
    · intro v hvImpl
      have h0 := LinearMap.mem_ker.mp hvImpl.2
      rw [hπ v hvImpl.1] at h0
      have h1 : (⟨A.mkQ v, Submodule.mem_map_of_mem hvImpl.1⟩ : Q') = 0 :=
        b.equivFun.injective (by rw [h0, map_zero])
      have h2 := congrArg Subtype.val h1
      simpa [Submodule.Quotient.mk_eq_zero] using h2
    · intro v hvImpl
      refine ⟨hABound_3 hvImpl, LinearMap.mem_ker.mpr ?_⟩
      simp [π, (Submodule.Quotient.mk_eq_zero A).mpr hvImpl]
  have hsurj : ∀ y, ∃ v ∈ A', π v = y := fun y => by
    obtain ⟨v, hvImpl, hv'⟩ := Submodule.mem_map.mp (b.equivFun.symm y).2
    refine ⟨v, hvImpl, ?_⟩
    rw [hπ v hvImpl]
    have : (⟨A.mkQ v, Submodule.mem_map_of_mem hvImpl⟩ : Q') = b.equivFun.symm y := Subtype.ext hv'
    rw [this, LinearEquiv.apply_symm_apply]
  have htop : A'.map π = ⊤ := eq_top_iff.mpr fun y _ => by
    obtain ⟨v, hvImpl, rfl⟩ := hsurj y
    exact Submodule.mem_map_of_mem hvImpl
  let j : Submodule K (Fin (finrank K Q') → K) → Submodule K W := fun C => A' ⊓ C.comap π
  have hMkQ_2 : ∀ C, (j C).map π = C := fun C => by
    apply le_antisymm
    · rintro _ ⟨v, hvImpl, rfl⟩
      exact hvImpl.2
    · intro y hy
      obtain ⟨v, hvImpl, rfl⟩ := hsurj y
      exact Submodule.mem_map_of_mem ⟨hvImpl, hy⟩
  have hLinearMapIdentity_10 : ∀ C, A' ⊓ LinearMap.ker π ≤ j C := fun C v hvImpl =>
    ⟨hvImpl.1, show π v ∈ C by rw [LinearMap.mem_ker.mp hvImpl.2]; exact C.zero_mem⟩
  have hJNotMemA : ∀ C, A ≤ j C := fun C v hvImpl => hLinearMapIdentity_10 C (hkerImpl.symm ▸ hvImpl)
  have hMkQ_3 : ∀ C, ∀ w ∈ A', j (C ⊔ K ∙ π w) = j C ⊔ K ∙ w := fun C w hw => by
    apply le_antisymm
    · intro v hvImpl
      have hv' : π v ∈ C ⊔ K ∙ π w := hvImpl.2
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hv'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine Submodule.mem_sup.mpr ⟨v - a • w, ⟨A'.sub_mem hvImpl.1 (A'.smul_mem a hw), ?_⟩, a • w,
        Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, by abel⟩
      show π (v - a • w) ∈ C
      rw [map_sub, map_smul, ← hyz]
      simpa using hy
    · refine sup_le (inf_le_inf_left _ (Submodule.comap_mono le_sup_left)) ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨hw, (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _) : π w ∈ C ⊔ K ∙ π w)⟩
  have hFinrankIdentity_62 : ∀ C, finrank K (j C) = finrank K A + finrank K C := fun C => by
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (j C))
    rw [LinearMap.range_domRestrict, hMkQ_2] at h1
    have h3 : j C ⊓ LinearMap.ker π = A := by
      apply le_antisymm
      · intro v hvImpl
        rw [← hkerImpl]
        exact ⟨hvImpl.1.1, hvImpl.2⟩
      · intro v hvImpl
        exact ⟨hJNotMemA C hvImpl, (hkerImpl.symm ▸ hvImpl : v ∈ A' ⊓ LinearMap.ker π).2⟩
    have h2 : finrank K (LinearMap.ker (π.domRestrict (j C))) = finrank K A := by
      rw [LinearMap.ker_domRestrict]
      have e := (Submodule.equivMapOfInjective (j C).subtype Subtype.val_injective
        ((LinearMap.ker π).comap (j C).subtype)).finrank_eq
      rw [Submodule.map_comap_subtype, h3] at e
      exact e
    omega
  have hj0 : j ⊥ = A := by
    simp only [j, Submodule.comap_bot]
    exact hkerImpl
  obtain ⟨G', E, hG', hstepImpl⟩ := overIndep_2 L Ω K t x ht hx W (Fin (finrank K Q') → K) G A' π
  refine ⟨finrank K Q', G', D + E, j, ⟨by rw [hG' hClosureMembership.span, htop], ⟨by rw [hj0, sub_self], by rw [hj0, sub_self]⟩,
    fun C w' M' hst => ?_⟩, by simp [j], fun C => ⟨hJNotMemA C, inf_le_left, hFinrankIdentity_62 C⟩⟩
  obtain ⟨w, hw, rfl⟩ := hsurj w'
  have h := (hstepImpl (j C) w hw (M' - E) (hLinearMapIdentity_10 C) inf_le_left).mpr (by rw [hMkQ_2, sub_add_cancel]; exact hst)
  have h' := hClosureMembership.step _ _ _ h
  rw [hMkQ_3 C w hw]
  have e1 : c (j C ⊔ K ∙ w) - c A - (c (j C) - c A) = c (j C ⊔ K ∙ w) - c (j C) := by abel
  have e2 : M' - (D + E) = M' - E - D := by abel
  rw [e1, e2]
  exact ⟨h'.1, by linarith [h'.2]⟩

end Arithmetic.Parshin.LatticeChernInequality
