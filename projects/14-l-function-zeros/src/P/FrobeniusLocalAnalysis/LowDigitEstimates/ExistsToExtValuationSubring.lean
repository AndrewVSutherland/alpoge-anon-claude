module
public import P.GaloisResidueFamilies.AdmissibleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ArithmeticDegree.Quantitative2

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem hcardSubmodule {c : ℕ} {w : PairMemDomUpperData L} {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p)
    (hS : NeZeroAlgebraicNumbersCondition c w S) : CardSubmoduleCondition_5 c w S := by
  intro sc g hR hp σ₀ σ₁ _ _ _ _ j hcard τ submoduleInProof_7 hφ hf l Lw hinImpl hout hL hConstantZeroIdentity N _ carrierInProof_13 carrierInProof_14 _ _ _ _ X T₀ T₁ cardInProof_129 cardInProof_131
    hNormLeExp AlgebraicNumbersImpl _ U hU hU₀ hU₁ hQb hE hN hN' u u' hu hu' logHeightInProof_13 algebraicNumbersHN_2 V₀ V₀' locInl algebraicNumbersHN hq hq' x x' hx hx'
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT2Impl : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have hDepPos_3 : ∀ i, (submoduleInProof_7 (some (.inr j), τ)).f i ≤ (submoduleInProof_7 (none, τ)).f i ∧
      (submoduleInProof_7 (none, τ)).f i ≤ (submoduleInProof_7 (some (.inr j), τ)).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + Lw
    · rw [hinImpl i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have hLoLeHi_2 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) :=
    ZeroFreeHalfPlane.expBound_39 g (by omega)
  have hhi : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := ZeroFreeHalfPlane.expBound_39 g (show min (l + Lw) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have e3Impl : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have infinitePlaceInProof_41 : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      ((p.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + Lw) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + Lw := by
      exact_mod_cast (show min (l + Lw) g.K ≤ min l g.K + Lw by omega)
    linarith
  have hinterImpl : ∀ m μ, (submoduleInProof_7 (some (.inr j), τ)).of_applyInProof m μ ≤ (submoduleInProof_7 (none, τ)).of_applyInProof m μ ∧
      (submoduleInProof_7 (none, τ)).of_applyInProof (m + 1) μ ≤ (submoduleInProof_7 (some (.inr j), τ)).of_applyInProof m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := hμ
      have key : ∀ (s : DepTauCardDepData g) (m : ℕ), s.of_applyInProof m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => ZeroFreeHalfPlane.ofApplyIdentity_4 s hi hValuePos_29 m
      simp only [key, hφ]
      exact ⟨ZeroFreeHalfPlane.leRflAbsurdLe (hDepPos_3 i).1, ZeroFreeHalfPlane.addBound_117 (hDepPos_3 i).2⟩
    · push_neg at hμ
      simp only [ZeroFreeHalfPlane.ofApplyEqZero _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((submoduleInProof_7 (none, τ)).of_applyInProof m μ : ℝ) - (submoduleInProof_7 (some (.inr j), τ)).of_applyInProof m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((submoduleInProof_7 (none, τ)).of_applyInProof m μ : ℝ) - (submoduleInProof_7 (some (.inr j), τ)).of_applyInProof m μ) ∧
        g.β * (((submoduleInProof_7 (none, τ)).of_applyInProof m μ : ℝ) - (submoduleInProof_7 (some (.inr j), τ)).of_applyInProof m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hi, hValuePos_29⟩ := hμ
      have key : ∀ (s : DepTauCardDepData g) (m : ℕ), s.of_applyInProof m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => ZeroFreeHalfPlane.ofApplyIdentity_4 s hi hValuePos_29 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + Lw
      · have hfi := hinImpl i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (submoduleInProof_7 (some (.inr j), τ)).f i := by
          by_contra hNeInProof
          rcases Nat.lt_or_gt_of_ne hNeInProof with h1 | h1
          · simp [h1, show m < (submoduleInProof_7 (some (.inr j), τ)).f i + 1 by omega] at hd
          · simp [show ¬ m < (submoduleInProof_7 (some (.inr j), τ)).f i + 1 by omega,
              show ¬ m < (submoduleInProof_7 (some (.inr j), τ)).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((submoduleInProof_7 (some (.inr j), τ)).f i)), if_neg (lt_irrefl ((submoduleInProof_7 (some (.inr j), τ)).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := hValuePos_29.1
        have coeffFinsupp_4 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hValuePos_29.2
        have e1 := ZeroFreeHalfPlane.expBound_39 g (show min l g.K ≤ i by omega)
        have e2 := ZeroFreeHalfPlane.expBound_39 g (show i + 1 ≤ min (l + Lw) g.K by omega)
        rw [Nat.cast_succ] at e2
        have e3Impl : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le hT2Impl, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [ZeroFreeHalfPlane.ofApplyEqZero _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  have heq : ∀ τ', τ' ≠ τ → (submoduleInProof_7 (none, τ')).of_applyInProof = (submoduleInProof_7 (some (.inr j), τ')).of_applyInProof := by
    intro τ' hτ'
    funext m μ
    unfold DepTauCardDepData.of_applyInProof
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ (none, τ') i, hφ (some (.inr j), τ') i, hConstantZeroIdentity τ' hτ' i]
  let divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl :=
    { j := j, τ := τ, card := hcard, a := fun α => (submoduleInProof_7 α).of_applyInProof,
      of_applyInProof := fun α => ZeroFreeHalfPlane.measurableConditionOfApply_4 (submoduleInProof_7 α) (hf α), lamCondition := fun α => ZeroFreeHalfPlane.ofApply_3 (submoduleInProof_7 α),
      le_one := fun α => ZeroFreeHalfPlane.ofApplyLeOne_2 (submoduleInProof_7 α), matrixInProof_19 := g.β, hMatrixBound_3 := le_rfl,
      hMatrixLePow := le_mul_of_one_le_right hβ.le hT2Impl, int := hinterImpl, completionIdentity := fun m μ hd => (hdiff m μ hd).2,
      eq := heq, X := X, T₀ := T₀, T₁ := T₁, hCardLeExp := cardInProof_129, hCardLeExp_2 := cardInProof_131, valuationIdentity_2 := hNormLeExp, U := U, noneInProof := hU,
      inlInProof_10 := hU₀, inrInProof_3 := hU₁, hPowLeAlgebraicNumbers := hQb, submoduleZMod_29 := hE, hAlgebraicNumbersLeCard := ⟨hN, hN'⟩ }
  exact hS sc g hR hp σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl divisorsImage _ _ hlo hLoLeHi_2 hhi infinitePlaceInProof_41 (fun m μ hd => (hdiff m μ hd).1)
    u u' hu hu' logHeightInProof_13 algebraicNumbersHN_2 V₀ V₀' locInl algebraicNumbersHN hq hq' x x' hx hx'

theorem existsToExtValuationSubring_4 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (cp : ExtSpecSubgroupEquivToExtData w.toExt) (p : valuationSubringInProof L) (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p), CardSubmoduleCondition_5 c w S := by
  obtain ⟨c, hc⟩ := existsToExtValuationSubring hH
  exact ⟨c, fun w cp p S => hcardSubmodule S (hc w cp p S)⟩

end ArtinLSeries.ResidueInvariance
