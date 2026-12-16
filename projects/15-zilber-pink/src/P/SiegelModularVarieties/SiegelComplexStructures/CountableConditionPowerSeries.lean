import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

namespace SiegelModularVarieties

open Complex Matrix

variable {g : ℕ}

private lemma oneIdentity_460 (n : ℤ) : ex (n : ℂ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by ring⟩

private lemma kEqPow_2 {M : ℕ} (hM : 0 < M) {k : ℤ}
    (h : ex (1 / (2 * M ^ 2)) = ex (k / (2 * M ^ 2))) : ∃ n : ℤ, k = 1 + 2 * M ^ 2 * n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨-n, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hk : (k : ℂ) = 1 + 2 * M ^ 2 * (-n : ℤ) := by
    field_simp at hn
    push_cast
    linear_combination -hn
  exact_mod_cast hk

private lemma mvPolynomialMemAlgebraicNumbers {M : ℕ} (hM : 0 < M) : mvPolynomialInProof_7 M ∈ F.AlgebraicNumbersImpl := by
  show mvPolynomialInProof_7 M ∈ algebraicClosure ℚ ℂ
  rw [mem_algebraicClosure_iff']
  have hn : 0 < 2 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : mvPolynomialInProof_7 M ^ (2 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    unfold mvPolynomialInProof_7 ex
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  rw [h1]
  exact isIntegral_one

private lemma countableAlgebraicNumbers_3 : Countable F.AlgebraicNumbersImpl := by
  have : (F.AlgebraicNumbersImpl : Set ℂ) = {x : ℂ | IsAlgebraic ℚ x} := by
    ext x
    exact mem_algebraicClosure_iff
  exact Set.Countable.to_subtype (this ▸ Algebraic.countable ℚ ℂ)

private lemma xMemAlgebraicNumbers {x : ℂ} (hx : IsAlgebraic F.AlgebraicNumbersImpl x) : x ∈ F.AlgebraicNumbersImpl := by
  have hx' : x ∈ algebraicClosure (algebraicClosure ℚ ℂ) ℂ := mem_algebraicClosure_iff.2 hx
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact y.2

end SiegelModularVarieties

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.countableConditionPowerSeries : SiegelModularVarieties.CountableCondition → SiegelModularVarieties.InlInrCondition_2 → SiegelModularVarieties.CardMvPolynomialCondition → SiegelModularVarieties.F.SubfieldCountableCondition_2 → SiegelModularVarieties.powerSeries := by
  intro hLogEqLogPos_5 hConj_4 hFrameIdentity_12 aevalEquivInProof g M hM algebraicClosureInProof_22
  have key : ∀ σ : ℂ ≃+* ℂ, σ (SiegelModularVarieties.mvPolynomialInProof_7 M) = SiegelModularVarieties.mvPolynomialInProof_7 M → ∀ p ∈ SiegelModularVarieties.pNeEval g, ∃ p' u, SiegelModularVarieties.SrcTgtCoreConditionToRData σ p p' u ∧
      ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c, σ (SiegelModularVarieties.spanBound M p c) = κ * SiegelModularVarieties.spanBound M p' c := by
    intro σ hσ p hp
    obtain ⟨p', u, hmkImpl, k, hu, hk⟩ := algebraicClosureInProof_22 σ p hp
    refine ⟨p', u, hmkImpl, ?_⟩
    obtain ⟨n, rfl⟩ := SiegelModularVarieties.kEqPow_2 hM (hσ.symm.trans hk)
    obtain ⟨κ, hκ, hvImpl⟩ := hmkImpl.val
    refine ⟨κ, hκ, fun c => ?_⟩
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    let y : SiegelModularVarieties.idealMvPowerSeries_2 g → ℤ := fun i => ((c i : ℕ) : ℤ)
    let m : SiegelModularVarieties.idealMvPowerSeries_2 g → ℤ := Sum.elim (fun j => 2 * (M : ℤ) * n * y (.inl j)) fun _ => 0
    have h1 := hvImpl M (2 * M ^ 2) (by positivity) dvd_rfl y
    have hy : (fun i => ((y i : ℤ) : ℚ) / M) = fun i => ((c i : ℕ) : ℚ) / M := by
      funext i; simp [y]
    have hw : (fun i => ((Matrix.mulVec (u (2 * M ^ 2)) y i : ℤ) : ℚ) / M) =
        fun i => ((c i : ℕ) : ℚ) / M + m i := by
      funext i
      rw [hu]
      rcases i with j | j
      · simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.zero_mulVec, add_zero, Pi.smul_apply, smul_eq_mul, m, y, Function.comp_apply]
        push_cast
        field_simp
      · simp [m, y, Matrix.fromBlocks_mulVec]
    have h2 := (hConj_4 g).1 p' (fun i => ((c i : ℕ) : ℚ) / M) m
    have h3 : ((∑ j : Fin g, (((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inr j) : ℂ) -
        ((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ) * (m (.inl j) : ℂ) +
        (m (.inl j) : ℂ) * (m (.inr j) : ℂ))) / 2) =
        ((-∑ j : Fin g, n * y (.inr j) * y (.inl j) : ℤ) : ℂ) := by
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [m, y, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      ring
    rw [h3, SiegelModularVarieties.oneIdentity_460, one_mul] at h2
    rw [hy, hw] at h1
    unfold SiegelModularVarieties.spanBound
    rw [h1, h2]
  refine ⟨fun σ hσ p hp => ?_, fun p hp c₀ c => ?_⟩
  · obtain ⟨p', u, hmkImpl, κ, hκ, hvImpl⟩ := key σ hσ p hp
    refine ⟨p', u, hmkImpl, hp, hmkImpl.tgt, κ⁻¹, inv_ne_zero hκ, ?_⟩
    funext c
    simp [hvImpl c, hκ]
  · have hE := SiegelModularVarieties.countableAlgebraicNumbers_3
    refine SiegelModularVarieties.xMemAlgebraicNumbers ((aevalEquivInProof SiegelModularVarieties.F.AlgebraicNumbersImpl hE).2.1 _ ?_)
    refine ((hLogEqLogPos_5 g).1.image fun q => SiegelModularVarieties.matrixIdentity_3 M c₀ q c).mono ?_
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨p', u, hmkImpl, κ, hκ, hvImpl⟩ := key σ (hσ _ (SiegelModularVarieties.mvPolynomialMemAlgebraicNumbers hM)) p hp.1
    refine ⟨p', hFrameIdentity_12 g σ p p' u hmkImpl hp, ?_⟩
    simp only [SiegelModularVarieties.matrixIdentity_3, map_div₀, hvImpl]
    rw [mul_div_mul_left _ _ hκ]
