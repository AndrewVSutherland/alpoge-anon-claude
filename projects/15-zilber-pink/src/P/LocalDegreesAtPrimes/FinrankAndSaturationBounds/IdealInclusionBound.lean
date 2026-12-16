module

public import P.LocalDegreesAtPrimes.WordMatrices.SignIdentityWittVectorCondition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)
  {𝔏 : Type} [CompleteRankLattice 𝔏] (𝔘 : CompleteRankLattice.UltrafilterSubmoduleSystemProduct σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendstoGtLam_13 (hl : SignIdentityWittVectorCondition σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.IsFiniteStepGenerated (y J) ∧ A.IsFiniteStepGenerated (z J) ∧ BinaryForms.IsIntegerStepWithin (y J) (r' J) ∧ BinaryForms.IsIntegerStepWithin (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.logBound_16 (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) ((surjectiveIffValuation R 𝔘).isUnitIffEval (ξ • idealInclusion 𝔘 lam z)))) := by
  have hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z := lamInProof_36 fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  obtain ⟨l, hf, hU, hb⟩ := existsWittVectorTruncate R 𝔘 hl
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1, (h J).2.2.2.2.2.2⟩) hx
  have hvImpl : R.C.toLatticeSystem.logIndex (R.U l) = (ξ • idealInclusion 𝔘 lam z).firstMoment := by
    rw [hU]
    exact (surjectiveIffValuation R 𝔘).integralIdentityIdentity_8 _
  have hn : ((surjectiveIffValuation R 𝔘).isUnitIffEval (ξ • idealInclusion 𝔘 lam z)).pt.1 =
      R.C.scale (R.C.toLatticeSystem.logIndex (R.U l)) (R.U l) := by
    rw [hvImpl, hU]
    exact (surjectiveIffValuation R 𝔘).negNegPreStepEq _
  refine (tendstoGtIoc_2 R 𝔘 hl hf
    (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _ hn
    (hvImpl ▸ tendstoGtLog_13 𝔘 hl hz hx)).congr fun J => ?_
  rw [ArakelovDegree.logBound_16]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [hb J _ ((h J).1.2 i)]
theorem iocBound_10 {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.IsStepGenerated S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (xEqZero : A.IsFiniteStepGenerated y)
    (subringInProof_8 : A.IsFiniteStepGenerated z)
    (hy : BinaryForms.IsIntegerStepWithin y r) (hz : BinaryForms.IsIntegerStepWithin z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.supportGtLog S₀ t (y.step i) +
          ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.supportGtLog S₀ t (z.step i) -
        d.primesLog y z - 24 * lamBinEntropy r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.supportGtLog S₀ t ((y ⊞₂ z).step i) := by
  have key := d.toRingHomEqFinrank one_pos (by exact_mod_cast hr) xEqZero subringInProof_8 (supportMonomialIff.2 hy)
    (supportMonomialIff.2 hz)
    (fun U => d.supportGtLog S₀ t U + d.deg U) (by simp [d.botEqZero_2 h₀, d.degEqZero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι)
    (by positivity) fun S S' hS hS' => d.degBoundInProof_3 h₀ ht hS hS'
  have e : (2 * (r : ℤ)) = ((r + r : ℕ) : ℤ) := by push_cast; ring
  simp only [div_one, Nat.floor_natCast, mul_one, one_mul, e, Finset.sum_add_distrib] at key
  simp only [ArakelovDegree.primesLog, ArakelovDegree.D, lamBinEntropy, hy.stepEqIoc (fun U => d.deg U) d.degEqZero d.degEqZero_2,
    hz.stepEqIoc (fun U => d.deg U) d.degEqZero d.degEqZero_2,
    (hy.castAddBox hz).stepEqIoc (fun U => d.deg U) d.degEqZero d.degEqZero_2]
  linarith
theorem idealInclusionBound_7 (hl : SignIdentityWittVectorCondition σ lam) (hc : 1 ≤ c) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z)
    {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ pointsImpl R) (h0 : R.C.toLatticeSystem.logIndex n.pt.1 = 0) :
    (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) n + (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam z) n - κ ≤
      (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y ⊞₂ idealInclusion 𝔘 lam z) n := by
  obtain ⟨l, hf, hnl⟩ := hn
  have hvImpl : R.C.toLatticeSystem.logIndex (R.U l) = 0 := hnl ▸ h0
  have hptImpl : n.pt.1 = R.C.scale (R.C.toLatticeSystem.logIndex (R.U l)) (R.U l) := by
    rw [hvImpl, ClosedSubmoduleSystem.sIdentity (R.mem l)]
    exact hnl
  have L := fun {w : ℕ → A.M.F} {k : ℕ} (hw : A.SubmoduleSubmoduleConditionCondition_2 lam k w) => tendstoGtIoc R 𝔘 hl hf
    (r := fun J => k * lam J) (fun J => ⟨(hw J).1, (hw J).2, le_rfl⟩) n hptImpl
  have hBoxIdentity_18 := L (hy.box hz)
  rw [idealInclusionIdentity_7 𝔘 hl hy hz] at hBoxIdentity_18
  have hm : Tendsto (fun J => 24 * lamBinEntropy (c * lam J) * (4 * (l.m J : ℝ)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 0) := by
    refine (((UltrafilterFilterAtTopExpNonnegData.FilterCondition_3.algebraMapInProof_6 hl.le c).add l.rank).tendstoGt_6 (C := 96) ?_).congr'
      (.of_forall fun J => div_div _ _ _)
    filter_upwards [hl.lamNeZero] with J hJImpl
    have := mul_le_mul (monotoneInProof_4 (Nat.le_add_right (c * lam J) (l.m J)))
      (Nat.cast_le.2 (Nat.le_add_left (l.m J) (c * lam J))) (Nat.cast_nonneg _) (valueNonneg_22 _)
    have h1 : (1 : ℝ) ≤ lam J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hJImpl
    have g := valueNonneg_22 (c * lam J)
    have g0Impl := mul_nonneg g (Nat.cast_nonneg (α := ℝ) (l.m J))
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (g0Impl.trans this)]
  refine le_of_tendsto_of_tendsto
    (by simpa only [hvImpl, zero_mul, mul_zero, sub_zero] using
      (((L hy).add (L hz)).sub_const κ).sub hm)
    (by simpa only [hvImpl, zero_mul, mul_zero, sub_zero] using hBoxIdentity_18) ?_
  filter_upwards [h, hf.subEqTop_9, hl.lamNeZero, σ.atTopInProof] with J hJImpl top ne hu
  have box := iocBound_10 (d := d) (l.word J) top
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) ne))
    (hy J).1 (hz J).1 (hy J).2 (hz J).2
  rw [Fintype.card_fin, ← add_mul] at box
  have pos : 0 < (lam J : ℝ) * σ.u J := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero ne) hu
  rw [le_div_iff₀ pos, sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ pos.ne',
    div_mul_cancel₀ _ pos.ne', div_mul_cancel₀ _ pos.ne']
  linarith
theorem idealInclusionBound (hl : SignIdentityWittVectorCondition σ lam) (hy : A.SubmoduleSubmoduleConditionCondition_2 lam c y) (hz : A.SubmoduleSubmoduleConditionCondition_2 lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.primesLog (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (surjectiveIffValuation R 𝔘).B) (h0 : (surjectiveIffValuation R 𝔘).integralIdentity n = 0) :
    (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y) n + (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam z) n - κ ≤
      (surjectiveIffValuation R 𝔘).b (idealInclusion 𝔘 lam y ⊞₂ idealInclusion 𝔘 lam z) n := by
  have padicIntDistinct : ∀ w : L2Filtration 𝔏, ContinuousWithinAt (fun n => (surjectiveIffValuation R 𝔘).b w n)
      {x ∈ pointsImpl R | R.C.toLatticeSystem.logIndex x.pt.1 = 0} n := fun w =>
    ((LipschitzOnWith.of_dist_le' (s := {x | (surjectiveIffValuation R 𝔘).integralIdentity x = 0}) fun a ha a' ha' => by
      simpa only [(surjectiveIffValuation R 𝔘).natAbsEqMul, NNReal.coe_zero, zero_mul, sub_zero, Real.dist_eq] using
        ((surjectiveIffValuation R 𝔘).integralIdentityIdentity w (((0 : ℝ≥0) • w).shift 0)).2.2.2.2 a a' ha ha').continuousOn
      n h0).mono fun x hx => hx.2
  exact ContinuousWithinAt.closure_le (xMemClosure R hn h0)
    (((padicIntDistinct _).add (padicIntDistinct _)).sub continuousWithinAt_const) (padicIntDistinct _) fun p hp =>
      idealInclusionBound_7 R 𝔘 hl (Nat.le_add_left 1 c) (hy.lamInProof_2 c.le_succ) (hz.lamInProof_2 c.le_succ) h hp.1
        hp.2
end SubMatrixWordWordData
end ArithmeticProofFramework
