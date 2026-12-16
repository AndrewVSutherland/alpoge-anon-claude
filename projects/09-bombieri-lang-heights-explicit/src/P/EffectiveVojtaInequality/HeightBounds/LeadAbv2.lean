import P.EffectiveVojtaInequality.HeightBounds.ArithmeticCondition

noncomputable section
namespace Arithmetic.TangentFormHeights.ValuationConditionCondition
open Finset V V.valuationInProof SumWeightXMulPderivDetPermuteTheory SumComplApplyInrSumComplApplyInlTheory

namespace ArithmeticCondition_572

variable (S : System)

open Classical in
theorem abvIdentity_3 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (Λ : Set (S.σ ⊕ S.ν)) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (I J : S.σ → S.σ ⊕ S.ν) :
    abv (matrixInProof_80 Λ x v I J) =
      abv (adjugateEqPerm S v I) * ∏ t, if I t ∈ Λ then abv (x (J t)) / abv (x (I t)) else 1 := by
  rw [matrixInProof_80, adjugateEqPerm, map_mul, map_prod]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  split_ifs <;> simp [map_div₀]

end ArithmeticCondition_572

open ArithmeticCondition_572 in
theorem leadAbv_2 : ArithmeticCondition_572 := by
  intro hW S Λ lead hl F _ x v h hN hΛ abv κ hOneStrictBound_3 hκ
  classical
  have hbl : ∀ B, ∃ b : S.σ ⊕ S.ν, (∃ s, S.β (.inl s) = B) →
      S.β b = B ∧ ∀ l, S.β l = B → abv (x l) ≤ abv (x b) := by
    intro B
    by_cases hB : ∃ s, S.β (.inl s) = B
    · obtain ⟨s, hs⟩ := hB
      obtain ⟨b, hb, hmax⟩ := exists_max_image (univ.filter fun l => S.β l = B) (fun l => abv (x l))
        ⟨.inl s, by simp [hs]⟩
      exact ⟨b, fun _ => ⟨(mem_filter.mp hb).2, fun l hl' => hmax l (by simp [hl'])⟩⟩
    · exact ⟨.inl (lead B), fun h' => absurd h' hB⟩
  choose fromBlocksIdentity hbl using hbl
  have hb : ∀ s, S.β (fromBlocksIdentity (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (fromBlocksIdentity (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have hxb : ∀ s, x (fromBlocksIdentity (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rw [hN.2 s, map_one, h0, map_zero] at h1
    linarith
  obtain ⟨I, hI, hlead, hIsMaximalEqIdeal_2⟩ := hW S Λ F x v h hΛ lead abv κ hOneStrictBound_3 hκ fromBlocksIdentity hb hmax hxb
  have hPosIffNeZeroIdentity : ∀ t l, S.β l = S.β (.inl t) → 0 < expBound S Λ abv x fromBlocksIdentity l := by
    intro t l hlt
    unfold expBound
    split_ifs with hSubmoduleIdentity_14
    · exact abv.pos (hΛ l hSubmoduleIdentity_14)
    · rw [hlt]
      exact abv.pos (hxb t)
  have hWpos : ∀ K : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (K t) = S.β (.inl t)) →
      0 < ∏ t, expBound S Λ abv x fromBlocksIdentity (K t) := fun K hK => prod_pos fun t _ => hPosIffNeZeroIdentity t (K t) (hK t)
  have hidImpl : adjugateEqPerm S v Sum.inl = 1 := by
    rw [adjugateEqPerm]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  have hI0 : adjugateEqPerm S v I ≠ 0 := by
    intro h0
    have h1 := hIsMaximalEqIdeal_2 Sum.inl fun _ => rfl
    rw [hidImpl, h0, map_one, map_zero, one_mul, mul_zero, zero_mul] at h1
    exact absurd h1 (not_le.mpr (hWpos I hI))
  refine ⟨fromBlocksIdentity, I, hI, hb, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hc0 hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨fromBlocksIdentity (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac : adjugateEqPerm S v I = (∏ s, x (fromBlocksIdentity (S.β (.inl s)))) * (∏ t, S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t) *
      S.matrixLead lead x v (fromBlocksIdentity, I, c) := inlIdentity_39 S h hl hN (fromBlocksIdentity, I, c) hI hlead hxb hu
  refine ⟨fun hJ0Impl => hI0 (by rw [hfac, hJ0Impl, mul_zero]), fun I' J' hI' hJ' => ?_⟩
  have hInlIdentity_43 : ∀ t, S.β (I' t) = S.β (.inl t) := fun t => congrFun hI' t
  have hInlIdentity_77 : ∀ t, S.β (J' t) = S.β (.inl t) := fun t => congrFun hJ' t
  have hP0 : 0 ≤ ∏ s, abv (x (fromBlocksIdentity (S.β (.inl s)))) := prod_nonneg fun s _ => abv.nonneg _
  have hB : (∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1) ≤
      ∏ t, abv (x (fromBlocksIdentity (S.β (.inl t)))) / expBound S Λ abv x fromBlocksIdentity (I' t) := by
    refine prod_le_prod₀ (fun t _ => ?_) (fun t _ => ?_)
    · split_ifs <;> positivity
    · unfold expBound
      split_ifs with h1
      · gcongr
        exact hmax t (J' t) (hInlIdentity_77 t)
      · rw [hInlIdentity_43 t, div_self (abv.pos (hxb t)).ne']
  have hkeyImpl : (∏ t : S.LeadInlCarrier lead, abv (S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t)) *
      ∏ t, abv (x (fromBlocksIdentity (S.β (.inl t)))) / expBound S Λ abv x fromBlocksIdentity (I t) =
      ∏ t : S.LeadInlCarrier lead, if I t.1 ∈ Λ then 1 else abv (S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t => lead (S.β (.inl t)) ≠ t),
      prod_eq_one (s := univ) (f := fun t : {t // ¬lead (S.β (.inl t)) ≠ t} => _) fun t _ => ?_, mul_one,
      ← prod_mul_distrib]
    · refine prod_congr rfl fun t _ => ?_
      unfold expBound
      by_cases hCardBound_14 : I t.1 ∈ Λ
      · have hct : c t.1 = 0 := hc0 t hCardBound_14
        have hxI : x (I t.1) ≠ 0 := hΛ _ hCardBound_14
        simp only [hCardBound_14, ite_true, System.inlInProof_8, hct, Fin.val_zero, Nat.cast_zero, add_zero, map_div₀]
        field_simp [(abv.pos hxI).ne', (abv.pos (hxb t.1)).ne']
      · simp only [hCardBound_14, ite_false, hI t.1, div_self (abv.pos (hxb t.1)).ne', mul_one]
    · have ht : lead (S.β (.inl t.1)) = t.1 := not_not.mp t.2
      unfold expBound
      rw [hlead t.1 ht, hb t.1]
      split_ifs <;> exact div_self (abv.pos (hxb t.1)).ne'
  have hC := hIsMaximalEqIdeal_2 I' hInlIdentity_43
  calc abv (matrixInProof_80 Λ x v I' J')
      = abv (adjugateEqPerm S v I') * ∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1 :=
        abvIdentity_3 S abv Λ x v I' J'
    _ ≤ abv (adjugateEqPerm S v I') * ∏ t, abv (x (fromBlocksIdentity (S.β (.inl t)))) / expBound S Λ abv x fromBlocksIdentity (I' t) :=
        mul_le_mul_of_nonneg_left hB (abv.nonneg _)
    _ = abv (adjugateEqPerm S v I') * (∏ t, abv (x (fromBlocksIdentity (S.β (.inl t))))) / ∏ t, expBound S Λ abv x fromBlocksIdentity (I' t) := by
        rw [prod_div_distrib, mul_div_assoc]
    _ ≤ κ ^ Fintype.card S.σ * abv (adjugateEqPerm S v I) * (∏ t, abv (x (fromBlocksIdentity (S.β (.inl t))))) /
          ∏ t, expBound S Λ abv x fromBlocksIdentity (I t) := by
        rw [div_le_div_iff₀ (hWpos I' hInlIdentity_43) (hWpos I hI)]
        calc abv (adjugateEqPerm S v I') * (∏ t, abv (x (fromBlocksIdentity (S.β (.inl t))))) * ∏ t, expBound S Λ abv x fromBlocksIdentity (I t)
            = (abv (adjugateEqPerm S v I') * ∏ t, expBound S Λ abv x fromBlocksIdentity (I t)) * ∏ t, abv (x (fromBlocksIdentity (S.β (.inl t)))) := by
              ring
          _ ≤ (κ ^ Fintype.card S.σ * abv (adjugateEqPerm S v I) * ∏ t, expBound S Λ abv x fromBlocksIdentity (I' t)) *
                ∏ t, abv (x (fromBlocksIdentity (S.β (.inl t)))) := mul_le_mul_of_nonneg_right hC hP0
          _ = _ := by ring
    _ = κ ^ Fintype.card S.σ * ((∏ s, abv (x (fromBlocksIdentity (S.β (.inl s))))) *
          ((∏ t : S.LeadInlCarrier lead, abv (S.inlInProof_8 lead x (fromBlocksIdentity, I, c) t)) *
            ∏ t, abv (x (fromBlocksIdentity (S.β (.inl t)))) / expBound S Λ abv x fromBlocksIdentity (I t)) *
          abv (S.matrixLead lead x v (fromBlocksIdentity, I, c))) := by
        rw [hfac, map_mul, map_mul, map_prod, map_prod, prod_div_distrib]
        ring
    _ = _ := by rw [hkeyImpl]

end Arithmetic.TangentFormHeights.ValuationConditionCondition
