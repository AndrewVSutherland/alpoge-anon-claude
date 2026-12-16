import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

open Filter
open scoped NNReal Classical

namespace SingleLeProdOneApplyOfNeZeroTheory

theorem isIntegralAdjoin_36 (hInt : Integral) {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {S T : Finset K} (hD : SubmoduleMvPolynomialCondition S T) {s t₀ : K} (hs : s ∈ S) (ht₀ : t₀ ≠ 0) :
    IsIntegral (Algebra.adjoin ℚ ((T.image (· / t₀) : Finset K) : Set K)) (s / t₀) := by
  apply hInt
  intro β hβ hT
  obtain ⟨t, htT, hst⟩ := hD β hβ s hs
  have h1 : β (t / t₀) ≤ 1 := hT _ (Finset.mem_image_of_mem _ htT)
  have filterInProof_54 : 0 < β t₀ := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff β).mpr ht₀)
  rw [map_div₀] at h1 ⊢
  exact (div_le_one₀ filterInProof_54).mpr (hst.trans ((div_le_one₀ filterInProof_54).mp h1))

theorem sEqZero_9 {K : Type} [Field K] [CharZero K] {S T : Finset K} (hD : SubmoduleMvPolynomialCondition S T)
    (hT : ∀ t ∈ T, t = 0) : ∀ s ∈ S, s = 0 := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hD 1 (fun n hn => Valuation.one_apply_of_ne_zero (Nat.cast_ne_zero.mpr hn)) s hs
  rw [hT t ht, map_zero] at hst
  by_contra h
  rw [Valuation.one_apply_of_ne_zero h] at hst
  exact one_ne_zero (le_antisymm hst bot_le)

end SingleLeProdOneApplyOfNeZeroTheory

open SingleLeProdOneApplyOfNeZeroTheory in
theorem hclHmult : FilterConditionCondition := by
  intro hSup hInt hBd K _ _ _ S T hD
  by_cases hT : ∃ t ∈ T, t ≠ 0
  · obtain ⟨t₁, hHzeroIdentity_2, ht₁⟩ := hT
    set T₀ := T.filter (· ≠ 0) with hT₀
    have key : ∀ p : S × T₀, ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : IsCompactContDiffCondition K in gen K,
        (∀ a ∈ T.image (· / p.2.1), τ.v (τ.φ a) ≤ 1) →
        τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ L ∧
          (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ (p.1.1 / p.2.1)) ≤ 1) :=
      fun p => hBd K _ _ (isIntegralAdjoin_36 hInt hD p.1.2 (Finset.mem_filter.mp p.2.2).2)
    choose M L hM logHeightLeFinrank using key
    have flipCondition_12 : ∏ p, M p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hM p
    refine ⟨∏ p, M p, (∏ p, M p) * ∏ p, (L p + 1), flipCondition_12,
      mul_ne_zero flipCondition_12 (Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero _), ?_⟩
    have hPolynomial : ∀ᶠ τ : IsCompactContDiffCondition K in gen K, ∀ q : T × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => genGt.evalLePow _ _
    have hGen : ∀ᶠ τ : IsCompactContDiffCondition K in gen K, ∀ q : S × T₀, τ.φ (q.1.1 / q.2.1) = τ.φ q.1.1 / τ.φ q.2.1 :=
      eventually_all.mpr fun q => genGt.evalLePow _ _
    filter_upwards [eventually_all.mpr logHeightLeFinrank, hPolynomial, hGen, genGt.aevalIff, (hSup K T T).2]
      with τ hτ hMulBound_29 hSMembership_3 h0 hpos
    have hSubmoduleLeH := (hSup K T T).1 τ
    obtain ⟨a, haTImpl, ha⟩ := hSubmoduleLeH.2.2.2.2 ⟨t₁, hHzeroIdentity_2⟩
    have hOneApplyOfNeZero : 0 < τ.submoduleEqTop T := hpos.2.mpr ⟨t₁, hHzeroIdentity_2, ht₁⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [h0, map_zero] at ha
      linarith
    have hMemFilterIdentity_22 : a ∈ T₀ := Finset.mem_filter.mpr ⟨haTImpl, ha0⟩
    have honeImpl : ∀ s : S, τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤
        (((∏ p, M p) * ∏ p, (L p + 1) : ℕ) : ℝ) * τ.submoduleEqTop T ∧
        (IsNonarchimedean τ.v → τ.v ((∏ p, M p : ℕ) : τ.k) * τ.v (τ.φ s) ≤ τ.submoduleEqTop T) := by
      intro s
      have hMatrix_3 : ∀ b ∈ T.image (· / a), τ.v (τ.φ b) ≤ 1 := by
        intro b hb
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
        have := hMulBound_29 (⟨t, ht⟩, ⟨a, hMemFilterIdentity_22⟩)
        simp only at this
        rw [this, map_div₀, ← ha]
        exact div_le_one_of_le₀ (hSubmoduleLeH.2.2.1 t ht) hOneApplyOfNeZero.le
      have hp := hτ (s, ⟨a, hMemFilterIdentity_22⟩) hMatrix_3
      have hq := hSMembership_3 (s, ⟨a, hMemFilterIdentity_22⟩)
      simp only at hp hq
      rw [hq, map_div₀, ← ha, ← mul_div_assoc, div_le_iff₀ hOneApplyOfNeZero, div_le_iff₀ hOneApplyOfNeZero, one_mul] at hp
      obtain ⟨hX1, hX2⟩ := hp
      set p : S × T₀ := (s, ⟨a, hMemFilterIdentity_22⟩)
      have hsplit := Finset.mul_prod_erase Finset.univ M (Finset.mem_univ p)
      set R := ∏ x ∈ Finset.univ.erase p, M x
      rw [← hsplit]
      push_cast
      rw [map_mul, mul_comm (τ.v (M p : τ.k)), mul_assoc]
      have hClosedBallMembership : 0 ≤ τ.v (M p : τ.k) * τ.v (τ.φ s) := by positivity
      have hR0Impl : 0 ≤ τ.v (R : τ.k) := by positivity
      refine ⟨?_, fun hna => ?_⟩
      · have factorialInProof_189 : τ.v (R : τ.k) ≤ R := τ.v.apply_nat_le_self R
        have hMp : (1 : ℝ) ≤ M p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hM p)
        have hLp : (L p : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by
          have h := Finset.single_le_prod (f := fun q => L q + 1) (s := Finset.univ)
            (fun q _ => Nat.le_add_left 1 (L q)) (Finset.mem_univ p)
          have h' : ((L p + 1 : ℕ) : ℝ) ≤ ((∏ q, (L q + 1) : ℕ) : ℝ) := by exact_mod_cast h
          push_cast at h'
          linarith
        have hR1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
        have hP0 : (0 : ℝ) ≤ ∏ q, ((L q : ℝ) + 1) := by positivity
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s))
            ≤ R * (L p * τ.submoduleEqTop T) := mul_le_mul factorialInProof_189 hX1 hClosedBallMembership hR1
          _ ≤ (M p * R) * ((∏ q, ((L q : ℝ) + 1)) * τ.submoduleEqTop T) := by
            apply mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right hLp hOneApplyOfNeZero.le)
              (mul_nonneg (Nat.cast_nonneg _) hOneApplyOfNeZero.le) (by positivity)
          _ = _ := by ring
      · have hR1 : τ.v (R : τ.k) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
        calc τ.v (R : τ.k) * (τ.v (M p : τ.k) * τ.v (τ.φ s)) ≤ 1 * τ.submoduleEqTop T :=
              mul_le_mul hR1 (hX2 hna) hClosedBallMembership zero_le_one
          _ = τ.submoduleEqTop T := one_mul _
    rcases S.eq_empty_or_nonempty with hSe | hNeInProof
    · have hS0 : τ.submoduleEqTop S = 0 := by subst hSe; simp [IsCompactContDiffCondition.submoduleEqTop]
      rw [hS0, mul_zero]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) hSubmoduleLeH.1, fun _ => hSubmoduleLeH.1⟩
    · obtain ⟨s, hs, he⟩ := ((hSup K S T).1 τ).2.2.2.2 hNeInProof
      rw [he]
      exact honeImpl ⟨s, hs⟩
  · push Not at hT
    have hS := sEqZero_9 hD hT
    refine ⟨1, 1, one_ne_zero, one_ne_zero, ?_⟩
    filter_upwards [genGt.aevalIff] with τ h0
    have hS0 : τ.submoduleEqTop S = 0 := by
      rcases S.eq_empty_or_nonempty with rfl | hNeInProof
      · simp [IsCompactContDiffCondition.submoduleEqTop]
      · obtain ⟨a, ha, he⟩ := ((hSup K S T).1 τ).2.2.2.2 hNeInProof
        rw [he, hS a ha, h0, map_zero]
    have hT0Impl := ((hSup K T T).1 τ).1
    rw [hS0]
    exact ⟨by simpa using hT0Impl, fun _ => by simpa using hT0Impl⟩

end Arithmetic.Parshin.SpecialisationHeights
