import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtRestrictNormal
import P.ClassFieldTheory.ArtinReciprocity.IsArithFrobAtValuationBound
import P.ClassFieldTheory.ArtinReciprocity.IsMaximalEqIdeal

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem subgroupEqTop (h₁ : NumberFieldIsGaloisCondition_5) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hc : IsCyclic Gal(L/K)) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) :
    Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ IdealIsMaximalCondition K L p ∧
      IsCoprime p m ∧ valuationBound_3 K L p = g} = ⊤ := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  set G' := Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ IdealIsMaximalCondition K L p ∧
      IsCoprime p m ∧ valuationBound_3 K L p = g} with hG'
  by_contra hNeInProof
  have hnorm : G'.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  set F := IntermediateField.fixedField G' with hF
  have hcF : IsCyclic Gal(F/K) :=
    isCyclic_of_surjective (AlgEquiv.restrictNormalHom F)
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) L)
  have hFinrankEqBy_13 : 1 < Module.finrank K F := by
    have hpos : 0 < Module.finrank K F := Module.finrank_pos
    have hne1 : Module.finrank K F ≠ 1 := by
      intro h1
      rw [IntermediateField.finrank_eq_one_iff] at h1
      apply hNeInProof
      rw [← IntermediateField.fixingSubgroup_fixedField G', ← hF, h1,
        IntermediateField.fixingSubgroup_bot]
    omega
  obtain ⟨hIsCyclic_3, hIsCyclic_6, hIsCyclic_5, -⟩ := h₁ K L hc
  obtain ⟨hIsCyclic_2, hIdealIdentity_49, galInProof_12, hIsCyclic_4⟩ := h₁ K F hcF
  set m' := hIsCyclic_2 * hIsCyclic_3 * m with hm'
  have hPderivIdentity : m' ≠ ⊥ := by
    simp only [hm', ne_eq, Ideal.mul_eq_bot, not_or]
    exact ⟨⟨hIdealIdentity_49, hIsCyclic_6⟩, hm⟩
  have hLeTransIdentity_162 : m' ≤ hIsCyclic_2 := le_trans Ideal.mul_le_left Ideal.mul_le_left
  have hfin := hIsCyclic_4 m' hPderivIdentity hLeTransIdentity_162
  have hMulIdentity_130 : ∀ a b : Gal(F/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(F/K))
    exact fun a b => mul_comm a b
  have hle1 : cardQuotInProof K F m' ≤ 1 := by
    apply oneBound_194
    intro p hp hpmImpl
    have hIsCyclic := hpmImpl
    rw [hm', IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at hIsCyclic
    obtain ⟨⟨hpF, hpL⟩, hCastRingHomIdentity_4⟩ := hIsCyclic
    have key : ∀ I : Ideal (𝓞 K), IsCoprime p I → ¬ I ≤ p := by
      intro I h hI
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hI] at h
      exact hp.ne_top h
    have hKeyIdentity_10 : ¬ IdealIsMaximalCondition K L p := fun h => key _ hpL ((hIsCyclic_5 p hp).mpr h)
    have hKeyIdentity_14 : ¬ IdealIsMaximalCondition K F p := fun h => key _ hpF ((galInProof_12 p hp).mpr h)
    have hmem : valuationBound_3 K L p ∈ G' := Subgroup.subset_closure ⟨p, hp, hKeyIdentity_10, hCastRingHomIdentity_4, rfl⟩
    obtain ⟨Q, hQmax, hHQmaxIdeal⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQp : Q.under (𝓞 K) = p := hHQmaxIdeal.over.symm
    have hσ := isArithFrobAtValuationBound hab hp hKeyIdentity_10 Q hQp
    have hres := isArithFrobAtRestrictNormal (F := F) Q _ hσ
    have h1 : (valuationBound_3 K L p).restrictNormal F = 1 := by
      ext x
      rw [AlgEquiv.one_apply]
      have hc1 := AlgEquiv.restrictNormal_commutes (valuationBound_3 K L p) F x
      change (((valuationBound_3 K L p).restrictNormal F x : F) : L) = (x : L)
      change algebraMap F L ((valuationBound_3 K L p).restrictNormal F x) = _
      rw [hc1]
      exact (IntermediateField.mem_fixedField_iff G' _).mp x.2 _ hmem
    rw [h1] at hres
    have : (Q.under (𝓞 F)).IsMaximal := by infer_instance
    have hQF : (Q.under (𝓞 F)).under (𝓞 K) = p := by rw [Ideal.under_under, hQp]
    have hFMemIntermediateField : valuationBound_3 K F p = 1 := by
      have h2 := valuationBoundIdentity_9 hMulIdentity_130 (Q.under (𝓞 F))
        (inertiaEqBot hKeyIdentity_14 _ hQF) 1 hres
      rwa [hQF] at h2
    obtain ⟨P, hPmax, hPp, hSumMemRange⟩ := isMaximalEqIdeal hMulIdentity_130 hp hKeyIdentity_14 hFMemIntermediateField
    refine ⟨P, Ring.ne_bot_of_isMaximal_of_not_isField hPmax (RingOfIntegers.not_isField F), ?_, hSumMemRange⟩
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hc'
    have hle : m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P :=
      calc m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P ⊔ m'.map (algebraMap (𝓞 K) (𝓞 F)) := le_sup_right
        _ = P := (hPmax.eq_of_le hc' le_sup_left).symm
    rw [Ideal.map_le_iff_le_comap] at hle
    apply key m' hpmImpl
    rw [← hPp]
    exact hle
  omega

end

end ArtinReciprocity

end DeductionImpl
