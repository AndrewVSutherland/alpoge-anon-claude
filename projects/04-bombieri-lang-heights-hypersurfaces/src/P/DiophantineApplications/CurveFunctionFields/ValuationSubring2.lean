module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition3

public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
namespace ValuationSubringAlgebraMapCondition_16

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem algebraMapMemNonunits_2 {ι : Type} (g : ι → K)
    (h : ∀ P : MvPolynomial ι k, MvPolynomial.constantCoeff P = 0 → MvPolynomial.aeval g P ≠ 1) :
    ∃ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) ∧ ∀ i, g i ∈ V.nonunits := by
  set f : MvPolynomial ι k →+* K := (MvPolynomial.aeval g : MvPolynomial ι k →ₐ[k] K).toRingHom with hf
  set I : Ideal f.range := Ideal.map f.rangeRestrict (RingHom.ker MvPolynomial.constantCoeff) with hI
  have hmem : ∀ y, y ∈ I ↔
      ∃ P ∈ RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := ι)), f.rangeRestrict P = y :=
    fun y => Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective
  have hNeInProof : I ≠ ⊤ := by
    intro htop
    obtain ⟨P, hP, hP1⟩ := (hmem 1).1 (htop ▸ Submodule.mem_top)
    exact h P hP (by simpa [hf] using congrArg Subtype.val hP1)
  obtain ⟨V, hstrictImpl, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hNeInProof
  refine ⟨V, fun c => hstrictImpl (RingHom.mem_range.2 ⟨MvPolynomial.C c, by simp [hf]⟩), fun i => ?_⟩
  refine hIV ⟨f.rangeRestrict (MvPolynomial.X i), (hmem _).2 ⟨_, ?_, rfl⟩, ?_⟩
  · simp
  · simp [hf]

def valuationSubringInProof_97 {α : Type} (𝒰 : Ultrafilter α) (W : α → ValuationSubring K) : ValuationSubring K where
  carrier := {x | ∀ᶠ i in (𝒰 : Filter α), x ∈ W i}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (ha.and hb).mono fun i h => mul_mem h.1 h.2
  one_mem' := Filter.Eventually.of_forall fun i => (W i).one_mem
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (ha.and hb).mono fun i h => add_mem h.1 h.2
  zero_mem' := Filter.Eventually.of_forall fun i => (W i).zero_mem
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    exact ha.mono fun i h => neg_mem h
  mem_or_inv_mem' x :=
    Ultrafilter.eventually_or.1 (Filter.Eventually.of_forall fun i => (W i).mem_or_inv_mem x)

end ValuationSubringAlgebraMapCondition_16

open ValuationSubringAlgebraMapCondition_16 in
theorem pushNotInProof_18 : ValuationSubringAlgebraMapCondition_16 := by
  intro k K U _ _ _ Y hY hcov
  by_contra hcon
  push Not at hcon
  choose φ hAdjoinRootIdentity_2 hIdealEqMvPolynomial using hcon
  have hW : ∀ Ξ : Finset U, ∃ V : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ V) ∧ ∀ u : Ξ, φ Ξ u ∉ V := by
    intro Ξ
    obtain ⟨V, hk, hn⟩ := algebraMapMemNonunits_2 (fun u : Ξ => (φ Ξ u)⁻¹) (hIdealEqMvPolynomial Ξ)
    exact ⟨V, hk, fun u => (V.inv_mem_nonunits_iff.1 (hn u)).resolve_left (hY _ _ (hAdjoinRootIdentity_2 Ξ u))⟩
  choose W hSubmoduleEqValuationSubring hToExtEqBy using hW
  let 𝒰 : Ultrafilter (Finset U) := Ultrafilter.of Filter.atTop
  obtain ⟨u, hu⟩ := hcov (valuationSubringInProof_97 𝒰 W) fun c => Filter.Eventually.of_forall fun Ξ => hSubmoduleEqValuationSubring Ξ c
  have hY' : ∀ᶠ Ξ in (𝒰 : Filter (Finset U)), ∀ y ∈ Y u, y ∈ W Ξ :=
    (Filter.eventually_all_finset _).2 hu
  have hu' : ∀ᶠ Ξ in (𝒰 : Filter (Finset U)), u ∈ Ξ :=
    Ultrafilter.of_le Filter.atTop
      ((Filter.eventually_ge_atTop {u}).mono fun Ξ h => h (Finset.mem_singleton_self u))
  obtain ⟨Ξ, hHYAnd, hHYAnd_2⟩ := (hY'.and hu').exists
  exact hToExtEqBy Ξ ⟨u, hHYAnd_2⟩ (hHYAnd _ (hAdjoinRootIdentity_2 Ξ ⟨u, hHYAnd_2⟩))

end Arithmetic.CurveFunctionFields
