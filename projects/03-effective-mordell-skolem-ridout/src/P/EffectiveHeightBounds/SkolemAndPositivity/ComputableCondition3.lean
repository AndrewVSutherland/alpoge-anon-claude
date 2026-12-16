import P.EffectiveHeightBounds.SkolemAndPositivity.ClassDichotomyEffectivePositivity
import P.EffectiveHeightBounds.SkolemAndPositivity.MaxRange
import P.EffectiveHeightBounds.SkolemAndPositivity.OneBoundNormEmbeddingEq

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

private theorem expLePow_2 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

theorem existsUnivImage_2 (overIndep_2 : InjectiveExpPolySumCondition) {s t : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin t → ℂ} {Q' : Fin t → ℂ[X]} (hβ : Function.Injective β)
    (filterInProof_54 : ∀ i, β i ≠ 0) (hQ : ∀ i, Q i ≠ 0) (hβ' : Function.Injective β')
    (hValueNeZero_48 : ∀ j, β' j ≠ 0) (hsum : ∀ m, expPolySum β Q m = expPolySum β' Q' m) (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  set S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β' with hS
  have hDepIdentity_5 : ∀ i', β i' ∈ S := fun i' =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hHlead : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ[X], P = fun b =>
      (∑ i' ∈ Finset.univ.filter (fun i' => β i' = b), Q i') -
        ∑ j ∈ Finset.univ.filter (fun j => β' j = b), Q' j := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin S.card → ℂ, γ = fun a => ((S.equivFin.symm a : S) : ℂ) := ⟨_, rfl⟩
  have hInjectiveEqGermToFunctionField : Function.Injective γ := fun a b h =>
    S.equivFin.symm.injective (Subtype.ext (by rw [hγ] at h; exact h))
  have hValueNonneg_24 : ∀ a, γ a ≠ 0 := by
    intro a
    have hmem : γ a ∈ S := by rw [hγ]; exact (S.equivFin.symm a).2
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i', _, hi'⟩ | ⟨j, _, hj⟩
    · rw [← hi']; exact filterInProof_54 i'
    · rw [← hj]; exact hValueNeZero_48 j
  have hSLeUniv : ∀ {u : ℕ} (b' : Fin u → ℂ) (R' : Fin u → ℂ[X]), (∀ j, b' j ∈ S) → ∀ m : ℕ,
      ∑ b ∈ S, (∑ j ∈ Finset.univ.filter (fun j => b' j = b), R' j).eval (m : ℂ) * b ^ m =
        expPolySum b' R' m := by
    intro u b' R' hb' m
    rw [expPolySum, ← Finset.sum_fiberwise_of_maps_to (g := b') (t := S) (fun j _ => hb' j)
      (fun j => (R' j).eval (m : ℂ) * b' j ^ m)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hP0 : ∀ m : ℕ, expPolySum γ (fun a => P (γ a)) m = 0 := by
    intro m
    have h1 : expPolySum γ (fun a => P (γ a)) m = ∑ b ∈ S, (P b).eval (m : ℂ) * b ^ m := by
      rw [expPolySum, hγ]
      exact (Equiv.sum_comp S.equivFin.symm
        (fun x : S => (P x).eval (m : ℂ) * (x : ℂ) ^ m)).trans
        (Finset.sum_coe_sort S (fun b => (P b).eval (m : ℂ) * b ^ m))
    rw [h1, hP]
    simp only [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hSLeUniv β Q hDepIdentity_5 m, hSLeUniv β' Q' hHlead m, hsum m, sub_self]
  have hz := overIndep_2 S.card γ (fun a => P (γ a)) hInjectiveEqGermToFunctionField hValueNonneg_24 hP0
  have hPi : P (β i) = 0 := by
    have h1 := hz (S.equivFin ⟨β i, hDepIdentity_5 i⟩)
    rw [hγ] at h1
    simpa only [Equiv.symm_apply_apply] using h1
  have hQi : ∑ i' ∈ Finset.univ.filter (fun i' => β i' = β i), Q i' = Q i := by
    rw [Finset.sum_eq_single i]
    · intro i' hi' hNeInProof
      exact absurd (hβ (Finset.mem_filter.1 hi').2) hNeInProof
    · intro hi
      exact absurd (by simp : i ∈ Finset.univ.filter fun i' => β i' = β i) hi
  have heq : ∑ j ∈ Finset.univ.filter (fun j => β' j = β i), Q' j = Q i := by
    have h1 := hPi
    rw [hP] at h1
    simp only at h1
    rw [hQi, sub_eq_zero] at h1
    exact h1.symm
  by_cases hex : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, ?_⟩
    rw [← heq, Finset.sum_eq_single j]
    · intro j' hj' hNeInProof
      exact absurd (hβ' ((Finset.mem_filter.1 hj').2.trans hj.symm)) hNeInProof
    · intro hj'
      exact absurd (by simp [hj] : j ∈ Finset.univ.filter fun j' => β' j' = β i) hj'
  · exfalso
    push Not at hex
    rw [Finset.filter_false_of_mem (fun j _ => hex j), Finset.sum_empty] at heq
    exact hQ i heq.symm

theorem hformAlgebraicClosure (overIndep_2 : InjectiveExpPolySumCondition) (trivSqZeroExt_11 : IsRecurrenceSkolemPeriodCondition)
    {B N : ℕ → ℕ → ℕ} (hF : IsRecurrenceNumberFieldCondition B) (hS : SignThresholdWith N) :
    IsRecurrenceSkolemPeriodCondition_6 (maxRange_3 B N) (rangeSup_8 B) := by
  intro k H a u hu r hr s β Q hform isOscillatingClass M hM
  classical
  obtain ⟨K, _, _, σ, τ, hdegImpl, hτ, hclImpl⟩ := hF k H a u hu
  obtain ⟨t, algebraicClosureInProof_21, ContinuousFderivCondition, algebraicClosureInProof_4, hD0, hDb, hLogEqBy_3, hQb, hLIdentity⟩ := hclImpl r hr
  obtain ⟨hcountImpl, -, -⟩ := trivSqZeroExt_11 k H a u hu r hr s β Q hform
  have hmatchImpl : ∀ i, ∃ j, σ (algebraicClosureInProof_21 j) = β i ∧ C (σ algebraicClosureInProof_4)⁻¹ * (ContinuousFderivCondition j).map σ = Q i := fun i =>
    existsUnivImage_2 overIndep_2 hform.1 hform.2.1 hform.2.2.1 hLIdentity.1 hLIdentity.2.1
      (fun m => (hform.2.2.2 m).symm.trans (hLIdentity.2.2.2 m)) i
  choose f hValueEqZero_42 hfQImpl using hmatchImpl
  have hCoeffIdentity_74 : ∀ i j, (Q i).coeff j = σ ((ContinuousFderivCondition (f i)).coeff j * algebraicClosureInProof_4⁻¹) := by
    intro i j
    rw [← hfQImpl i, coeff_C_mul, coeff_map, map_mul, map_inv₀]
    ring
  have hFinrankIdentity : ∀ x : K, IsIntegralCondition (B k H) x → formHeightInProof x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : IsIntegralCondition ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := oneBoundNormEmbeddingEq K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : formHeightInProof x = formHeight ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, formHeightInProof (x * y) ≤ formHeightInProof x + formHeightInProof y :=
    fun x y => (addDivDivLeDivOfNonnegRight heightIdentity_3 K x y).1
  have hinv : ∀ x : K, formHeightInProof x⁻¹ = formHeightInProof x := fun x => by
    simpa using heightLogHeight_3 heightIdentity_3 K x (-1)
  have hCoeffEqBy_4 : ∀ i j, formHeightInProof ((ContinuousFderivCondition (f i)).coeff j * algebraicClosureInProof_4⁻¹) ≤ 2 * (B k H : ℝ) := by
    intro i j
    have h1 := hmul ((ContinuousFderivCondition (f i)).coeff j) algebraicClosureInProof_4⁻¹
    rw [hinv] at h1
    have h2 := hFinrankIdentity _ (hQb (f i) j)
    have h3 := hFinrankIdentity _ hDb
    linarith
  obtain ⟨hHlead_2, hDegreeEqLeTrans⟩ : ∃ hHlead_2 : Fin s → K, hHlead_2 = fun i => algebraicClosureInProof_21 (f i) := ⟨_, rfl⟩
  obtain ⟨eK, hELeK⟩ : ∃ eK : Fin s → K,
      eK = fun i => (ContinuousFderivCondition (f i)).coeff (dominantDegree β Q) * algebraicClosureInProof_4⁻¹ := ⟨_, rfl⟩
  have hAlgebraMapIdentity_30 : ∀ i, σ (hHlead_2 i) = β i := fun i => by rw [hDegreeEqLeTrans]; exact hValueEqZero_42 i
  have valuationCondition_93 : ∀ i, σ (eK i) = (Q i).coeff (dominantDegree β Q) := fun i => by
    rw [hELeK, hCoeffIdentity_74]
  have hlead : ∀ m, dominantLead β Q m =
      (univFilter_7 (fun i => σ (eK i)) (fun i => σ (hHlead_2 i)) (dominantModulus β) m).re := by
    intro m
    simp only [dominantLead, univFilter_7, dominantIndices, hAlgebraMapIdentity_30, valuationCondition_93]
  have hα0 : ∀ i, hHlead_2 i ≠ 0 := fun i h0 => hform.2.1 i (by rw [← hAlgebraMapIdentity_30 i, h0, map_zero])
  have logHeightInProof_15 : ∀ i, formHeightInProof (hHlead_2 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := hFinrankIdentity _ (hLogEqBy_3 (f i))
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    rw [hDegreeEqLeTrans]; push_cast; linarith
  have formHeightInProof_11 : ∀ i, formHeightInProof (eK i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    rw [hELeK]; push_cast; exact hCoeffEqBy_4 i _
  have hneg : ∃ m₁, (univFilter_7 (fun i => σ (eK i)) (fun i => σ (hHlead_2 i))
      (dominantModulus β) m₁).re < 0 := by
    obtain ⟨m₁, hm₁⟩ := isOscillatingClass
    exact ⟨m₁, by rw [← hlead]; exact hm₁⟩
  obtain ⟨m, hm1, hm2Impl, hSupportSubsetV⟩ := finrankBound_54 σ τ hτ s (2 * B k H) hHlead_2 eK
    (dominantModulus β) hα0 logHeightInProof_15 formHeightInProof_11 hneg M
  rw [← hlead] at hSupportSubsetV
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have mvPolynomialOptionEquivPolynomial : dominantDegree β Q ≤ k := by
    refine Finset.sup_le fun i _ => ?_
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hcard : (dominantIndices β).card ≤ k :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hs)
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      obtain ⟨m₁, hm₁⟩ := isOscillatingClass
      rw [dominantLead, dominantIndices, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, Complex.zero_re] at hm₁
      exact absurd hm₁ (lt_irrefl 0)
    · exact h0
  refine ⟨m, hm1, ?_, ?_⟩
  · refine lt_of_lt_of_le hm2Impl (Nat.add_le_add_left ?_ M)
    unfold rangeSup_8
    exact le_trans (Finset.le_sup (f := fun d => torsionBoundFactorial_3 s d (2 * B k H))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hdegImpl)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        torsionBoundFactorial_3 n d (2 * B k H)) (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  have monicInProof_38 : maxRange_3 B N k H ≤ m := hM.trans hm1
  have hMatrixBound_9 : N k H ≤ m := (le_max_left _ _).trans monicInProof_38
  have hTm : torsionBoundFactorial_2 s (Module.finrank ℚ K) (2 * B k H) * k * k *
      3 ^ (Module.finrank ℚ K * (2 * B k H)) + 1 ≤ m := by
    refine le_trans (Nat.add_le_add_right ?_ 1) ((le_max_right _ _).trans monicInProof_38)
    exact le_trans (Finset.le_sup (f := fun d => torsionBoundFactorial_2 s d (2 * B k H) * k * k *
        3 ^ (d * (2 * B k H))) (Finset.mem_range.2 (Nat.lt_succ_of_le hdegImpl)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        torsionBoundFactorial_2 n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H)))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  set e := dominantDegree β Q with he
  set ρ := dominantModulus β with hρ
  set AbsNatAbsMaxNoIndexClass := torsionBoundFactorial_2 s (Module.finrank ℚ K) (2 * B k H) with hMg
  set Cb : ℝ := (3 : ℝ) ^ (Module.finrank ℚ K * (2 * B k H)) with sizesInProof_6
  have hCastRingHomEqZeroLeOne_2 : (0 : ℝ) < AbsNatAbsMaxNoIndexClass := by
    rw [hMg]
    exact Nat.cast_pos.2 (by unfold torsionBoundFactorial_2 factorialInProof_36; positivity)
  have hbig : (AbsNatAbsMaxNoIndexClass : ℝ) * k * k * Cb + 1 ≤ m := by
    rw [sizesInProof_6]; exact_mod_cast hTm
  have hLeMaxRightIdentity_4 : 0 ≤ Cb := by rw [sizesInProof_6]; positivity
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) ≤ (AbsNatAbsMaxNoIndexClass : ℝ) * k * k * Cb := by positivity
    linarith
  have hAStrictBound : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ (AbsNatAbsMaxNoIndexClass : ℝ) * k * k * Cb := by positivity
    linarith
  have hMaximalIdealIdentity_3 : ∀ i ∈ dominantIndices β, ‖β i‖ = ρ := fun i hi => (Finset.mem_filter.1 hi).2
  have kInProof : 0 < ρ := by
    have h1 : ‖β ⟨0, hs0⟩‖₊ ≤ Finset.univ.sup fun i => ‖β i‖₊ :=
      Finset.le_sup (f := fun i => ‖β i‖₊) (Finset.mem_univ _)
    have h2 : ‖β ⟨0, hs0⟩‖ ≤ ρ := by
      rw [hρ, dominantModulus]; exact_mod_cast h1
    exact lt_of_lt_of_le (norm_pos_iff.2 (hform.2.1 _)) h2
  have hCoeffEqBy_20 : ∀ i j, ‖(Q i).coeff j‖ ≤ Cb := by
    intro i j
    rw [hCoeffIdentity_74, sizesInProof_6]
    refine ((valueNonnegLogBound K).2.2.2.2.2 σ _).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans
      (expLePow_2 (Module.finrank ℚ K * (2 * B k H)))
    push_cast
    exact mul_le_mul_of_nonneg_left (hCoeffEqBy_4 i j) (Nat.cast_nonneg _)
  obtain ⟨sumMemSubmodule_2, hDep_9⟩ : ∃ sumMemSubmodule_2 : ℂ, sumMemSubmodule_2 = ∑ i ∈ dominantIndices β,
      ∑ j ∈ Finset.range e, (Q i).coeff j * (m : ℂ) ^ j * β i ^ m := ⟨_, rfl⟩
  have hdpImpl : dominantPart β Q m m = (m : ℝ) ^ e * dominantLead β Q m + sumMemSubmodule_2.re := by
    have hsplit : ∑ i ∈ dominantIndices β, (Q i).eval ((m : ℝ) : ℂ) * β i ^ m =
        ((m : ℝ) ^ e : ℝ) * ∑ i ∈ dominantIndices β, (Q i).coeff e * β i ^ m + sumMemSubmodule_2 := by
      rw [hDep_9, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree < e + 1 := by
        rw [he]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (Q i).natDegree) hi)
      rw [Complex.ofReal_natCast, eval_eq_sum_range' hdi, Finset.sum_range_succ, add_mul,
        Finset.sum_mul]
      push_cast
      ring
    rw [dominantPart, hsplit, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have htermImpl : ∀ i ∈ dominantIndices β, ∀ j ∈ Finset.range e,
      (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    intro i hi j hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, hMaximalIdealIdentity_3 i hi]
    have hmjImpl : (m : ℝ) * (m : ℝ) ^ j ≤ (m : ℝ) ^ e := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hAStrictBound (Finset.mem_range.1 hj)
    have h1 : ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) ≤ Cb * (m : ℝ) ^ e :=
      mul_le_mul (hCoeffEqBy_20 i j) hmjImpl (by positivity) hLeMaxRightIdentity_4
    calc (m : ℝ) * (‖(Q i).coeff j‖ * (m : ℝ) ^ j * ρ ^ m)
        = ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) * ρ ^ m := by ring
      _ ≤ Cb * (m : ℝ) ^ e * ρ ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg kInProof.le _)
      _ = Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have hrestImpl : (m : ℝ) * ‖sumMemSubmodule_2‖ ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    have hX : 0 ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by positivity
    have hce : ((dominantIndices β).card : ℝ) * e ≤ k * k := by
      exact_mod_cast Nat.mul_le_mul hcard mvPolynomialOptionEquivPolynomial
    calc (m : ℝ) * ‖sumMemSubmodule_2‖
        ≤ (m : ℝ) * ∑ i ∈ dominantIndices β, ∑ j ∈ Finset.range e,
            ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hm0.le
          rw [hDep_9]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i ∈ dominantIndices β, ∑ j ∈ Finset.range e,
            (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ dominantIndices β, ∑ _j ∈ Finset.range e, Cb * ((m : ℝ) ^ e * ρ ^ m) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => htermImpl i hi j hj
      _ = ((dominantIndices β).card : ℝ) * e * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ k * k * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := mul_le_mul_of_nonneg_right hce hX
      _ = k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have hP0 : 0 < (m : ℝ) ^ e * ρ ^ m := by positivity
  have hmgImpl : (k : ℝ) * k * Cb < m / AbsNatAbsMaxNoIndexClass := by
    rw [lt_div_iff₀ hCastRingHomEqZeroLeOne_2]
    linarith
  have h1 : (m : ℝ) * dominantLead β Q m ≤ -(ρ ^ m) * (m / AbsNatAbsMaxNoIndexClass) := by
    have h2 : (m : ℝ) * (-(ρ ^ m) / AbsNatAbsMaxNoIndexClass) = -(ρ ^ m) * (m / AbsNatAbsMaxNoIndexClass) := by ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left hSupportSubsetV hm0.le
  have h3 : (m : ℝ) * sumMemSubmodule_2.re ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hm0.le).trans hrestImpl
  have h4 : (m : ℝ) ^ e * ((m : ℝ) * dominantLead β Q m) ≤
      (m : ℝ) ^ e * (-(ρ ^ m) * (m / AbsNatAbsMaxNoIndexClass)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg hm0.le _)
  have h5 : (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / AbsNatAbsMaxNoIndexClass) < 0 :=
    mul_neg_of_pos_of_neg hP0 (by linarith)
  have e1 : (m : ℝ) * dominantPart β Q m m =
      (m : ℝ) ^ e * ((m : ℝ) * dominantLead β Q m) + (m : ℝ) * sumMemSubmodule_2.re := by
    rw [hdpImpl]; ring
  have e2 : (m : ℝ) ^ e * (-(ρ ^ m) * (m / AbsNatAbsMaxNoIndexClass)) + k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) =
      (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / AbsNatAbsMaxNoIndexClass) := by ring
  have hV : dominantPart β Q m m < 0 := by
    have h6Impl : (m : ℝ) * dominantPart β Q m m < 0 := by linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg hm0.le hcon]
  have hLtInProof_10 := hS k H a u hu r hr s β Q hform hs0 m hMatrixBound_9
  by_contra hcon
  push Not at hcon
  have hu0 : (0 : ℝ) ≤ u (skolemPeriod k * m + r) := by exact_mod_cast hcon
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 hV.le]

theorem computableCondition_42 (overIndep_2 : InjectiveExpPolySumCondition) (trivSqZeroExt_11 : IsRecurrenceSkolemPeriodCondition)
    (hF : ComputableCondition_46) (hS : SignThresholdEffective) : ComputableCondition_17 := by
  obtain ⟨B, hBc, hB⟩ := hF
  obtain ⟨N, hNBound_5, hN⟩ := hS
  exact ⟨maxRange_3 B N, rangeSup_8 B, computableMaxRange hBc hNBound_5,
    computableRangeSup hBc, hformAlgebraicClosure overIndep_2 trivSqZeroExt_11 hB hN⟩

end Arithmetic.Roth.Positivity
