module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.ResidueVariableParts.ValuationCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.IcoIndicatorLog
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.SubEqSubmoduleSystem
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.WitnessPrimePowers.LogIdealIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqExtendApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem unfoldMulLeMulOfNonnegLeftLe (g : TendstoFinsetSumCondition) {i j : ℕ} (h : i ≤ j) : expInProof_20 g i ≤ expInProof_20 g j := by
  unfold expInProof_20
  apply mul_le_mul_of_nonneg_left _ g.hValuePos.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.hValuePos_2.le

theorem addEqExp_12 (g : TendstoFinsetSumCondition) (i k : ℕ) : expInProof_20 g (i + k) = expInProof_20 g i * Real.exp (k * g.η) := by
  unfold expInProof_20
  push_cast
  rw [add_mul, Real.exp_add, mul_assoc]

def icoInProof_9 (i₀ i₁ : ℕ) : ℕ → ℕ := fun i => if i ∈ Finset.Ico i₀ i₁ then 1 else 0

theorem icoIdentity_8 (g : TendstoFinsetSumCondition) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (leRfl_9 g (icoInProof_9 i₀ i₁)).of_applyInProof = g.icoIndicator i₀ i₁ := by
  funext m μ
  simp only [DepTauCardDepData.of_applyInProof, leRfl_9, TendstoFinsetSumCondition.icoIndicator, one_mul]
  by_cases hm : m = 0
  · subst hm
    simp only [if_true]
    have hsub : Finset.Ico i₀ i₁ ⊆ Finset.range g.K := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [icoInProof_9, hi]
    · intro i _ hi
      simp [icoInProof_9, hi]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    have : ¬ m < icoInProof_9 i₀ i₁ i := by
      unfold icoInProof_9
      split_ifs <;> omega
    simp [this]

theorem ofApplyEqZero_2 (g : TendstoFinsetSumCondition) : (leRfl_9 g fun _ => 0).of_applyInProof = 0 := by
  funext m μ
  simp [DepTauCardDepData.of_applyInProof, leRfl_9]

theorem primeLeIcc (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (α₀ : κ) :
    ∃ lo hi : ℝ, g.β ≤ lo ∧ lo ≤ hi ∧ hi ≤ g.β * sc.T ^ 2 ∧
      hi / lo ≤ (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) * (1 - 1 / sc.T) ∧
      InvNonnegCondition (g := g) (PairMemDomUpperData.extendPos (Sum.inl : κ → κ ⊕ Unit) σ fun α => icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p))
        (.inl α₀) (.inr ()) σ lo hi := by
  classical
  have hβ := g.hValuePos
  have hη := g.hValuePos_2
  have hOneBound_22 : g.η ≤ 1 := le_trans g.hLe_3 (by norm_num)
  have hRealBound_5 := K.hRealBound
  have hT := sc.tEqLeSelfPowLe
  have hP2 : (2 : ℝ) ≤ (quantitativeInProof p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hf, hcard⟩ := logIdealIdentity (L := L) (P := p.1.P) (RingHom.ker p.1.ι) (ringHomMembership p.1.ι)
  have hfd : logIdealRingHom p ≤ Fintype.card w.D := by
    rw [w.cardEqFinrank]
    exact (idealEqLogIdeal p).2.2
  have hf' : 0 < logIdealRingHom p := hf
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = (quantitativeInProof p : ℝ) * quantitativeInProof_2 p := by
    rw [hcard]
    unfold quantitativeInProof_2
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hf']
    rfl
  have hQ1Impl : 1 ≤ quantitativeInProof_2 p := one_le_pow₀ (by linarith)
  have hLogLePow_11 : quantitativeInProof_2 p ≤ realInProof :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) K.primrecSuccNonneg
  have hExpEqBy_38 : Real.exp (K.iA α₀ * g.η) ≤ realInProof := by
    have := K.hExpLeMul_2 α₀
    exact le_of_mul_le_mul_left this hβ
  have hExpEqBy_10 : Real.exp g.η ≤ realInProof := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr hOneBound_22
    have h2 := Real.exp_one_lt_d9
    linarith
  have hbig : g.β * realInProof * realInProof ≤ g.β * sc.T ^ 2 := by
    rw [K.T_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [← pow_two, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set a := K.iA α₀ with ha
  set Q := quantitativeInProof_2 p with hQ
  set iU := logInProof_33 g a Q with hiU
  have hIfTrue : iU ≤ g.K := K.hLogBound_12 α₀
  have hAddEqExp_2 : expInProof_20 g (a + 1) = expInProof_20 g a * Real.exp g.η := by
    rw [addEqExp_12]; simp
  have hAddEqLeSucc : expInProof_20 g a ≤ expInProof_20 g (a + 1) := unfoldMulLeMulOfNonnegLeftLe g (Nat.le_succ a)
  have hA0Impl : 0 < expInProof_20 g a := by unfold expInProof_20; positivity
  have hLoNonneg_2 : 0 < expInProof_20 g (a + 1) := by unfold expInProof_20; positivity
  have htop : expInProof_20 g iU ≤ expInProof_20 g a * Q := by
    have h1 : iU ≤ a + ⌊Real.log Q / g.η⌋₊ := by rw [hiU]; unfold logInProof_33; omega
    refine le_trans (unfoldMulLeMulOfNonnegLeftLe g h1) ?_
    rw [addEqExp_12]
    apply mul_le_mul_of_nonneg_left _ hA0Impl.le
    have hl : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hQ1Impl) hη.le
    have h2 : (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q := by
      have := Nat.floor_le hl
      calc (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q / g.η * g.η :=
            mul_le_mul_of_nonneg_right this hη.le
        _ = Real.log Q := div_mul_cancel₀ _ hη.ne'
    calc Real.exp (⌊Real.log Q / g.η⌋₊ * g.η) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr h2
      _ = Q := Real.exp_log (by linarith)
  refine ⟨expInProof_20 g (a + 1), max (expInProof_20 g (a + 1)) (expInProof_20 g a * Q), ?_, le_max_left _ _, ?_, ?_, ?_⟩
  · unfold expInProof_20
    have : 1 ≤ Real.exp (((a + 1 : ℕ) : ℝ) * g.η) := Real.one_le_exp (by positivity)
    nlinarith
  · apply max_le
    · rw [hAddEqExp_2]
      calc expInProof_20 g a * Real.exp g.η ≤ g.β * realInProof * realInProof := by
            apply mul_le_mul (K.hExpLeMul_2 α₀) hExpEqBy_10 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := hbig
    · calc expInProof_20 g a * Q ≤ g.β * realInProof * realInProof := by
            apply mul_le_mul (K.hExpLeMul_2 α₀) hLogLePow_11 (by linarith) (by positivity)
        _ ≤ _ := hbig
  · rw [div_le_iff₀ hLoNonneg_2, hq]
    have coefficientNormInProof : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hPQ : Q ≤ (quantitativeInProof p : ℝ) * Q * (1 - 1 / sc.T) := by
      have : (1 : ℝ) ≤ (quantitativeInProof p : ℝ) * (1 - 1 / sc.T) := by nlinarith
      nlinarith
    apply max_le
    · nlinarith
    · calc expInProof_20 g a * Q ≤ expInProof_20 g (a + 1) * Q := mul_le_mul_of_nonneg_right hAddEqLeSucc (by linarith)
        _ ≤ expInProof_20 g (a + 1) * ((quantitativeInProof p : ℝ) * Q * (1 - 1 / sc.T)) :=
            mul_le_mul_of_nonneg_left hPQ hLoNonneg_2.le
        _ = _ := by ring
  · refine ⟨fun τ' => if τ' = σ then leRfl_9 g (icoInProof_9 (a + 1) iU) else leRfl_9 g fun _ => 0,
      fun _ => leRfl_9 g fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ
      · subst h
        simp only [PairMemDomUpperData.extendPos, if_true]
        rw [Sum.inl_injective.extend_apply, icoIdentity_8 g hIfTrue]
        rfl
      · simp only [PairMemDomUpperData.extendPos, h, if_false, ofApplyEqZero_2]
    · intro τ'
      simp only [PairMemDomUpperData.extendPos, ofApplyEqZero_2]
      split_ifs
      · rw [Function.extend_apply']
        · rfl
        · rintro ⟨b, hb⟩; cases hb
      · rfl
    · intro τ' h
      simp [h]
    · intro i
      simp [leRfl_9]
    · intro i
      simp only [if_true, leRfl_9]
      refine ⟨?_, ?_, ?_, ?_⟩
      · first | trivial | rfl
      · first | trivial | exact Nat.zero_le _
      · unfold icoInProof_9; split_ifs <;> omega
      · intro hNeInProof
        have hi : i ∈ Finset.Ico (a + 1) iU := by
          by_contra hc; exact hNeInProof (by simp [icoInProof_9, hc])
        rw [Finset.mem_Ico] at hi
        refine ⟨unfoldMulLeMulOfNonnegLeftLe g hi.1, ?_⟩
        exact le_trans (unfoldMulLeMulOfNonnegLeftLe g hi.2) (le_trans htop (le_max_right _ _))

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqExtendApplyTheory
