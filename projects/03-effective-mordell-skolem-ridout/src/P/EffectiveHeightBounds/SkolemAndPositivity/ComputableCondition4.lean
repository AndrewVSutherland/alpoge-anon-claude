import P.EffectiveHeightBounds.SkolemAndPositivity.MaxRangeSup
import P.EffectiveHeightBounds.SkolemAndPositivity.CoeffLeTorsionBound
import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableCondition3
import P.EffectiveHeightBounds.SkolemAndPositivity.SignThresholdEffective
import P.EffectiveHeightBounds.SkolemAndPositivity.FactorialSkolemPeriod
import P.EffectiveHeightBounds.SkolemAndPositivity.AlgebraMapLam
import P.EffectiveHeightBounds.SkolemAndPositivity.HformFactorialPos
import P.EffectiveHeightBounds.SkolemAndPositivity.NatDegreeLeRfl

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem hformHstab (overIndep_2 : InjectiveExpPolySumCondition) (trivSqZeroExt_11 : IsRecurrenceSkolemPeriodCondition)
    {B N : ℕ → ℕ → ℕ} (hF : IsRecurrenceNumberFieldCondition B) (hS : SignThresholdWith N) :
    IsRecurrenceSkolemPeriodCondition_4 (maxRangeSup B N) := by
  intro k H a u hu r hr s β Q hform hstab m hm
  classical
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    have h1 := hform.2.2.2 m
    rw [expPolySum, Finset.univ_eq_empty, Finset.sum_empty] at h1
    have h2 : u (skolemPeriod k * m + r) = 0 := by exact_mod_cast h1
    omega
  obtain ⟨K, _, _, σ, τ, hdegImpl, hτ, hclImpl⟩ := hF k H a u hu
  obtain ⟨t, algebraicClosureInProof_21, ContinuousFderivCondition, algebraicClosureInProof_4, hD0, hDb, hLogEqBy_3, hQb, hLIdentity⟩ := hclImpl r hr
  obtain ⟨hcountImpl, -, -⟩ := trivSqZeroExt_11 k H a u hu r hr s β Q hform
  have hmatchImpl : ∀ i, ∃ j, σ (algebraicClosureInProof_21 j) = β i ∧ C (σ algebraicClosureInProof_4)⁻¹ * (ContinuousFderivCondition j).map σ = Q i := fun i =>
    existsUnivImage_2 overIndep_2 hform.1 hform.2.1 hform.2.2.1 hLIdentity.1 hLIdentity.2.1
      (fun m => (hform.2.2.2 m).symm.trans (hLIdentity.2.2.2 m)) i
  choose f hValueEqZero_42 hfQImpl using hmatchImpl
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
  have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
  obtain ⟨hHlead_2, hDegreeEqLeTrans⟩ : ∃ hHlead_2 : Fin s → K, hHlead_2 = fun i => algebraicClosureInProof_21 (f i) := ⟨_, rfl⟩
  obtain ⟨ConeCondition, hPK⟩ : ∃ ConeCondition : Fin s → K[X], ConeCondition = fun i => C algebraicClosureInProof_4⁻¹ * ContinuousFderivCondition (f i) := ⟨_, rfl⟩
  have hAlgebraMapIdentity_30 : (fun i => σ (hHlead_2 i)) = β := funext fun i => by rw [hDegreeEqLeTrans]; exact hValueEqZero_42 i
  have hCardIdentity_12 : (fun i => (ConeCondition i).map σ) = Q := funext fun i => by
    rw [hPK]
    simp only
    rw [Polynomial.map_mul, map_C, map_inv₀]
    exact hfQImpl i
  have hα0 : ∀ i, hHlead_2 i ≠ 0 := fun i h0 => hform.2.1 i (by
    have h1 : σ (hHlead_2 i) = β i := congrFun hAlgebraMapIdentity_30 i
    rw [← h1, h0, map_zero])
  have logHeightInProof_15 : ∀ i, formHeightInProof (hHlead_2 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := hFinrankIdentity _ (hLogEqBy_3 (f i))
    rw [hDegreeEqLeTrans]; push_cast; linarith
  have houseInProof_7 : ∀ i j, formHeightInProof ((ConeCondition i).coeff j) ≤ ((2 * B k H : ℕ) : ℝ) := fun i j => by
    rw [hPK]
    simp only
    rw [coeff_C_mul]
    have h1 := hmul algebraicClosureInProof_4⁻¹ ((ContinuousFderivCondition (f i)).coeff j)
    rw [hinv] at h1
    have h2 := hFinrankIdentity _ (hQb (f i) j)
    have h3 := hFinrankIdentity _ hDb
    push_cast
    linarith
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have realInProof_53 : ∀ i, (Q i).natDegree ≤ k := fun i => by
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have coneInProof_46 : (Finset.univ.sup fun i => (ConeCondition i).natDegree) ≤ k := Finset.sup_le fun i _ => by
    have h1 : (ConeCondition i).natDegree = (Q i).natDegree := by
      rw [← congrFun hCardIdentity_12 i, natDegree_map_eq_of_injective σ.injective]
    rw [h1]
    exact realInProof_53 i
  obtain ⟨L, c, E, y, hL0Impl, -, -, hStarRingEnd_2, hch, hFinrankIntermediateField, hRealEqTrue, -, hpos, logHeightLeFinrank⟩ :=
    coeffLeTorsionBound σ τ hτ s (2 * B k H) hHlead_2 ConeCondition hα0 logHeightInProof_15 houseInProof_7
  rw [hAlgebraMapIdentity_30, hCardIdentity_12] at hpos logHeightLeFinrank
  set d := Module.finrank ℚ K with hd
  set D₀ := factorialInProof_28 s (arithmeticRoth_19 s d (2 * (2 * B k H) * torsionBound d)) with hFactorialIdentity
  set hc := 2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound d + 2 with hContDiffOnIdentity
  set X₀ := factorialInProof_115 d s (2 * s) D₀ k hc with hValuationIdentity_3
  have hg : ∀ r' ε, r' < L → ε < 2 → ∀ x : ℝ, (X₀ : ℝ) < x → ∀ z, ArithmeticRothCondition_2 z →
      0 ≤ (arithmeticRoth_16 (fun i => (c r' ε i).eval₂ σ (x : ℂ)) E z).re := by
    intro r' ε hr' hε x hx z hz
    refine evalNonnegInProof_3 D₀ (c r' ε) E hStarRingEnd_2 σ (hRealEqTrue r' ε)
      (fun x' hx' => evalNeZero_36 σ D₀ k hc (c r' ε) E hStarRingEnd_2
        (fun i => (hFinrankIntermediateField r' ε i).trans coneInProof_46) (hch r' ε hr' hε) hx') (logHeightLeFinrank hstab r' ε) hx hz
  have hByIdentity_519 : (X₀ : ℝ) < m := by
    have h1 : X₀ ≤ rangeSup_11 k (B k H) :=
      le_trans (Finset.le_sup (f := fun d => factorialInProof_115 d s (2 * s)
          (factorialInProof_28 s (arithmeticRoth_19 s d (2 * (2 * B k H) * torsionBound d))) k
          (2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hdegImpl)))
        (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
          factorialInProof_115 d n (2 * n)
            (factorialInProof_28 n (arithmeticRoth_19 n d (2 * (2 * B k H) * torsionBound d))) k
            (2 * (2 * B k H) + 2 * (2 * B k H) * torsionBound d + 2))
          (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
    have h2 : rangeSup_11 k (B k H) + 1 ≤ m := (le_max_right _ _).trans hm
    exact_mod_cast (show X₀ < m by omega)
  have hV : 0 ≤ dominantPart β Q m m := by
    have hdec : 2 * (L * (m / 2 / L) + m / 2 % L) + m % 2 = m := by
      rw [Nat.div_add_mod (m / 2) L, Nat.div_add_mod m 2]
    have h1 := hpos (m / 2 % L) (m % 2) (m / 2 / L) (m : ℝ)
      (hg _ _ (Nat.mod_lt _ hL0Impl) (Nat.mod_lt _ (by norm_num)) (m : ℝ) hByIdentity_519)
    rwa [hdec] at h1
  have hMatrixBound_9 : N k H ≤ m := (le_max_left _ _).trans hm
  have injectivePos_2 := hS k H a u hu r hr s β Q hform hs0 m hMatrixBound_9
  by_contra hneg
  push_neg at hneg
  have hu0 : (u (skolemPeriod k * m + r) : ℝ) < 0 := by exact_mod_cast hneg
  have := mul_nonpos_of_nonpos_of_nonneg hu0.le hV
  linarith

theorem computableCondition_30 : ComputableCondition_30 := by
  have trivSqZeroExt_11 : IsRecurrenceSkolemPeriodCondition := hformHconj natDegreeLeRfl hformFactorialPos
  obtain ⟨B, hBc, hB⟩ := computableCondition_15
  obtain ⟨N, hNBound_5, hN⟩ := signThresholdEffective trivSqZeroExt_11 computableCondition_15
  exact ⟨maxRangeSup B N, computableInProof_43 hBc hNBound_5,
    hformHstab natDegreeLeRfl trivSqZeroExt_11 hB hN⟩

end Arithmetic.Roth.Positivity
