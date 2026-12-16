module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubmoduleBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubmoduleExpIdentity2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.CardInsertEqIteHsomeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData.ReduceCtorEqCastEqValTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distLePow_56 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r e : ℕ) (s : MeasurableBddAboveCarrier L) (q : Option μ → ℕ) [∀ i, NeZero (q i)]
      (V : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), q none = E.P ^ e → (∀ k, q (some k) = E.P ^ e * E.Υ ^ 2) →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.MatrixPosCardBitsData m s (q i)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → E.LocalResolutionDataCondition V →
      dist (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q (submoduleExpIdentity_25 E V))) (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q V)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, κ + k + 3, ?_⟩
  intro E hE μ _ _ m r e s q _ V hnone hsome hcard _ elimSym_2 _ hCardBound_12 hV
  obtain ⟨hcR, hZc, _⟩ := hE
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hAlgebraMapEqBy_3 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hc1 : 1 ≤ E.matrixInProof_11 := by omega
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega)) hZc
  have hPowEqLeTrans_11 : E.Z ^ (κ + 1) ≤ E.sc.T := le_trans (pow_le_pow_right₀ hZ1 (by omega)) hZc
  have hcardTImpl : 2 * (Fintype.card (Option μ) : ℝ) ≤ E.sc.T := by
    have h2 : 2 * E.Z ^ κ ≤ E.Z ^ (κ + 1) := by
      rw [pow_succ]
      have := pow_pos hAlgebraMapEqBy_3 κ
      nlinarith [E.hZBound]
    linarith
  set δ := E.sc.e * E.sc.T ^ 2 with hδ
  have hValueNonneg : 0 ≤ δ := mul_nonneg E.sc.valuePos.le (by positivity)
  have hstepImpl : ∀ S : Finset μ, dist (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q (HsomeHnoneTheory.submoduleExpIdentity_26 E S V)))
      (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q V)) ≤ S.card * δ := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · have h0 : HsomeHnoneTheory.submoduleExpIdentity_26 E ∅ V = V := by
        funext i
        cases i with
        | none => rfl
        | some j => simp [HsomeHnoneTheory.submoduleExpIdentity_26]
      rw [h0, dist_self]
      simp
    · intro j S hj ih
      have h1 := HsomeHnoneTheory.distLePow_42 E V hc1 hnone hsome hcardTImpl elimSym_2 hCardBound_12 hV S j hj
        (HsomeHnoneTheory.submoduleBound_51 E e V hnone hsome hV hc1 hZT j)
      rw [Finset.card_insert_eq_ite, if_neg hj]
      push_cast
      linarith [dist_triangle (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q (HsomeHnoneTheory.submoduleExpIdentity_26 E (insert j S) V)))
        (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q (HsomeHnoneTheory.submoduleExpIdentity_26 E S V))) (E.S.polynomialIdentity (E.spanUniv (fun _ => s) q V))]
  have hss : HsomeHnoneTheory.submoduleExpIdentity_26 E Finset.univ V = submoduleExpIdentity_25 E V := by
    funext i
    cases i with
    | none => rfl
    | some j => simp [HsomeHnoneTheory.submoduleExpIdentity_26, submoduleExpIdentity_25]
  have hfin := hstepImpl Finset.univ
  rw [hss] at hfin
  refine hfin.trans ?_
  have hPowIdentity_49 : (Finset.univ : Finset μ).card ≤ Fintype.card (Option μ) := by
    rw [Finset.card_univ, Fintype.card_option]
    omega
  have hUnivEqLeTrans : ((Finset.univ : Finset μ).card : ℝ) ≤ E.Z ^ κ := le_trans (by exact_mod_cast hPowIdentity_49) hcard
  have he : E.sc.e ≤ (E.sc.T ^ (κ + k + 3))⁻¹ :=
    E.logBound.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hcR))
  have hLeTransIdentity_36 : E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k + 3) := by
    calc E.Z ^ (κ + k) * E.sc.T ^ 2 ≤ E.sc.T ^ (κ + k) * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hAlgebraMapEqBy_3.le hZT _) (by positivity)
      _ = E.sc.T ^ (κ + k + 2) := by ring
      _ ≤ E.sc.T ^ (κ + k + 3) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hZM : (0 : ℝ) < E.Z ^ (κ + k) := pow_pos hAlgebraMapEqBy_3 _
  have hx : (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) ≤ 1 := by
    calc (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k)
        = (E.sc.T ^ (κ + k + 3))⁻¹ * (E.Z ^ (κ + k) * E.sc.T ^ 2) := by ring
      _ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ (κ + k + 3) := mul_le_mul_of_nonneg_left hLeTransIdentity_36 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hδ1 : δ ≤ (E.Z ^ (κ + k))⁻¹ := by
    calc δ ≤ (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
      _ = (E.sc.T ^ (κ + k + 3))⁻¹ * E.sc.T ^ 2 * E.Z ^ (κ + k) * (E.Z ^ (κ + k))⁻¹ := by
          rw [mul_assoc _ (E.Z ^ (κ + k)), mul_inv_cancel₀ hZM.ne', mul_one]
      _ ≤ 1 * (E.Z ^ (κ + k))⁻¹ := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (E.Z ^ (κ + k))⁻¹ := one_mul _
  calc ((Finset.univ : Finset μ).card : ℝ) * δ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
        mul_le_mul hUnivEqLeTrans hδ1 hValueNonneg (by positivity)
    _ = (E.Z ^ k)⁻¹ := by
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hAlgebraMapEqBy_3.ne'), one_mul]

end ArtinLSeries.LocalResolutionData.CardInsertEqIteHsomeTheory

end
