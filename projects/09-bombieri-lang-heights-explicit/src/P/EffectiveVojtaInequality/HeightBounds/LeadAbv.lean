import P.EffectiveVojtaInequality.HeightBounds.ArithmeticCondition

noncomputable section
namespace Arithmetic.TangentFormHeights.ValuationConditionCondition
open V.valuationInProof Finset

variable {S : System} {Λ : Set (S.σ ⊕ S.ν)} {F : Type} [Field F] {abv : AbsoluteValue F ℝ}
  {x : S.σ ⊕ S.ν → F} {b : S.B → S.σ ⊕ S.ν}

private theorem expBoundEqAbv (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) (s : S.σ) :
    expBound S Λ abv x b (b (S.β (.inl s))) = abv (x (b (S.β (.inl s)))) := by
  unfold expBound
  split_ifs
  · rfl
  · rw [hb s]

private theorem abvLeExpBound (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : abv (x l) ≤ expBound S Λ abv x b l := by
  unfold expBound
  split_ifs
  · exact le_rfl
  · rw [hl]
    exact hmax t l hl

private theorem logPos_5 (hΛ : ∀ l ∈ Λ, x l ≠ 0) (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0)
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : 0 < expBound S Λ abv x b l := by
  unfold expBound
  split_ifs with h
  · exact abv.pos (hΛ l h)
  · rw [hl]
    exact abv.pos (hxb t)

private theorem expBoundIdentity_10 (J : S.σ → S.σ ⊕ S.ν) (t : S.σ) (c : S.σ ⊕ S.ν) :
    (∏ r, expBound S Λ abv x b (J r)) * expBound S Λ abv x b c =
      (∏ r, expBound S Λ abv x b (Function.update J t c r)) * expBound S Λ abv x b (J t) := by
  rw [← Finset.mul_prod_erase univ (fun r => expBound S Λ abv x b (J r)) (mem_univ t),
    ← Finset.mul_prod_erase univ (fun r => expBound S Λ abv x b (Function.update J t c r)) (mem_univ t)]
  have hrestImpl : ∏ r ∈ univ.erase t, expBound S Λ abv x b (Function.update J t c r) =
      ∏ r ∈ univ.erase t, expBound S Λ abv x b (J r) :=
    Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  simp only [Function.update_self, hrestImpl]
  ring

theorem leadAbv : ArithmeticCondition_341 := by
  intro hex S Λ F _ x v h hΛ lead abv κ hOneStrictBound_3 hκ b hb hmax hxb
  classical
  set W : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => ∏ t, expBound S Λ abv x b (J t) with hW
  set Q : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v J) / W J with hQ
  have hWpos : ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) → 0 < W J :=
    fun J hJImpl => Finset.prod_pos fun t _ => logPos_5 hΛ hxb (hJImpl t)
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with hgood
  have hNeInProof : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, hCircleIntegrableEqCongrCodiscrete, hIsMaximalEqIdeal_2⟩ := Finset.exists_max_image good Q hNeInProof
  have hAbv := hCircleIntegrableEqCongrCodiscrete
  simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and] at hAbv
  refine ⟨I, hAbv.1, hAbv.2, ?_⟩
  set supportLeLog : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with hUnivGtGood
  have hAevalGtElim : 0 ≤ Q I := div_nonneg (abv.nonneg _) (hWpos I hAbv.1).le
  have valuationConditionAlgebraMap : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → supportLeLog J = ∅ → Q J ≤ Q I := by
    intro J hJImpl hJb
    apply hIsMaximalEqIdeal_2
    simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hJImpl, fun s hs => ?_⟩
    by_contra hNeInProof
    have hmem : s ∈ supportLeLog J := by simp [hUnivGtGood, hs, hNeInProof]
    rw [hJb] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (supportLeLog J).card ≤ n → Q J ≤ κ ^ n * Q I := by
    intro n
    induction n with
    | zero =>
      intro J hJImpl hc
      simpa using valuationConditionAlgebraMap J hJImpl (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J hJImpl hc
      by_cases hJb : supportLeLog J = ∅
      · calc Q J ≤ Q I := valuationConditionAlgebraMap J hJImpl hJb
          _ ≤ κ ^ (n + 1) * Q I := le_mul_of_one_le_left hAevalGtElim (one_le_pow₀ hOneStrictBound_3)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hJb
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [hUnivGtGood] using hs
      obtain ⟨t, ht, hle⟩ := hex S F x v h abv κ hκ J hJImpl s (b (S.β (.inl s))) (hb s)
      set U : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) with hU
      set J' : S.σ → S.σ ⊕ S.ν := U ∘ Equiv.swap s t with hJ'
      have extInProof : ∀ r, S.β (U r) = S.β (.inl r) := by
        intro r
        by_cases hrtImpl : r = t
        · rw [hrtImpl, hU, Function.update_self, hb s, ht]
        · rw [hU, Function.update_of_ne hrtImpl, hJImpl r]
      have hInlIdentity_19 : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, hU, Function.update_self, hb s]
        by_cases hrtImpl : r = t
        · have hst : s ≠ t := fun hh => hrs (hrtImpl.trans hh.symm)
          rw [hrtImpl, Equiv.swap_apply_right, hU, Function.update_of_ne hst, hJImpl s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs hrtImpl, hU, Function.update_of_ne hrtImpl, hJImpl r]
      have hsub : supportLeLog J' ⊆ (supportLeLog J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [hUnivGtGood] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, hU, Function.update_self]
        have hrtImpl : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have hInlIdentity_7 : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs hrtImpl, hU, Function.update_of_ne hrtImpl]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [hUnivGtGood, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, hInlIdentity_7 ▸ hr'.2⟩
      have hc' : (supportLeLog J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have mulEqZero_37 : Q J' = Q U := by
        simp only [hQ, hW, hJ', SumWeightXMulPderivDetPermuteTheory.abvIdentity_2 S]
        congr 1
        exact Equiv.prod_comp (Equiv.swap s t) fun r => expBound S Λ abv x b (U r)
      have hwb : 0 < expBound S Λ abv x b (b (S.β (.inl s))) := by
        rw [expBoundEqAbv hb s]
        exact abv.pos (hxb s)
      have hWU := hWpos U extInProof
      have realInProof_94 := hWpos J hJImpl
      have hSubmoduleDependsOn : Q J ≤ κ * Q U := by
        have hprodImpl := expBoundIdentity_10 (Λ := Λ) (abv := abv) (x := x) (b := b) J t (b (S.β (.inl s)))
        have hJt := abvLeExpBound (Λ := Λ) hmax (hJImpl t)
        rw [expBoundEqAbv hb s] at hprodImpl hwb
        rw [hQ]
        simp only
        rw [div_le_iff₀ realInProof_94]
        apply le_of_mul_le_mul_right _ hwb
        calc abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v J) * abv (x (b (S.β (.inl s))))
            = abv (x (b (S.β (.inl s)))) * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v J) := by ring
          _ ≤ κ * abv (x (J t)) * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v U) := hle
          _ ≤ κ * expBound S Λ abv x b (J t) * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v U) := by
            gcongr
          _ = κ * (abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v U) / W U) * (W U * expBound S Λ abv x b (J t)) := by
            field_simp
          _ = κ * (abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v U) / W U) * W J * abv (x (b (S.β (.inl s)))) := by
            have hEquivIdentity_3 : W J * abv (x (b (S.β (.inl s)))) = W U * expBound S Λ abv x b (J t) := hprodImpl
            rw [mul_assoc _ (W J), hEquivIdentity_3]
      calc Q J ≤ κ * Q U := hSubmoduleDependsOn
        _ = κ * Q J' := by rw [mulEqZero_37]
        _ ≤ κ * (κ ^ n * Q I) := mul_le_mul_of_nonneg_left (ih J' hInlIdentity_19 hc') (by linarith)
        _ = κ ^ (n + 1) * Q I := by ring
  intro J hJImpl
  have realInProof_73 := step _ J hJImpl (Finset.card_le_univ _)
  have realInProof_94 := hWpos J hJImpl
  have dependsOnInProof_14 := hWpos I hAbv.1
  change abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v J) * W I ≤
    κ ^ Fintype.card S.σ * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v I) * W J
  simp only [hQ] at realInProof_73
  rw [div_le_iff₀ realInProof_94] at realInProof_73
  calc abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v J) * W I
      ≤ κ ^ Fintype.card S.σ * (abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v I) / W I) * W J * W I :=
        mul_le_mul_of_nonneg_right realInProof_73 dependsOnInProof_14.le
    _ = κ ^ Fintype.card S.σ * abv (SumWeightXMulPderivDetPermuteTheory.adjugateEqPerm S v I) * W J := by
      field_simp

end Arithmetic.TangentFormHeights.ValuationConditionCondition
