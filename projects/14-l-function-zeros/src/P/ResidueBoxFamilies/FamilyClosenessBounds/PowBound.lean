module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
import P.GaloisPrimeEstimates.WitnessContexts.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

namespace LogNegEqLogCeilZeroTheory

theorem oneLeLog_35 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem logPos_37 {T : ℝ} (hT : 100 ≤ T)
    (hAddLeFoldl : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have hT0Impl : 0 < T := by linarith
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have hLoNonneg_2 : 0 ≤ lo := Real.rpow_nonneg hT0Impl.le _
  have hL := oneLeLog_35 hT
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp hLoNonneg_2
  have hq1Impl : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have hq2Impl : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq0Impl : (0 : ℝ) < (⌈Real.exp lo⌉₊ : ℝ) := lt_of_lt_of_le (by norm_num) (he1.trans hq1Impl)
  refine ⟨⌈Real.exp lo⌉₊, by exact_mod_cast hq0Impl, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (⌈Real.exp lo⌉₊ : ℝ) := Real.log_le_log (Real.exp_pos lo) hq1Impl
  · have h2InProof_5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : (⌈Real.exp lo⌉₊ : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    have h3 : Real.log (⌈Real.exp lo⌉₊ : ℝ)    ≤ lo + 1 :=
      (Real.log_le_log hq0Impl hle).trans (Real.log_exp _).le
    linarith

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

theorem powBoundInProof_1547 (hT : TendstoNhdsCondition sc) {Q r : ℕ} [NeZero Q] [NeZero r]
    {top a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ)
    {ζ : NeZeroFamZModCellData w sc r a} (hζ : NeZeroSubmoduleZModData ζ) {X : MixedSampleSpace → ZMod r} (hX : IsUniformLocal X) :
    radius (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [sc.logLe]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.logLe_2⟩
  have hg : rangeIoi sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := (rangeIoiLeLog ha h1 hHahnSeriesIdentity hs).trans hT.2.1
  have hn := (abs_le.mp (hζ.powEqFinrank X hX)).2
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1t : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith

end LogNegEqLogCeilZeroTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem powBoundInProof_749 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {ζ : NeZeroFamZModCellData w sc q (p + (1 - lam) • g)} (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
    {Z : MixedSampleSpace → ZMod q} (hZImpl : IsUniformLocal Z) :
    radius (ζ.Y Z) ≤ 10 * sc.T ^ (1 / 2000 : ℝ) := by
  have hT := H.subfieldIdentity_2
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  obtain ⟨Q, hAevalGtElim, hPosOfNeZeroIdentity, hLogIdentity_16⟩ := LogNegEqLogCeilZeroTheory.logPos_37 hTBound_2 H.logBound
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  obtain ⟨J⟩ := (H.logInProof_10 top H.of_applyInProof.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q hPosOfNeZeroIdentity hLogIdentity_16
  have hle : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    have h := H.le_top j μ
    have hg := H.subalgebraBound_2 j μ
    show p j μ + (1 - lam) * g j μ ≤ top j μ
    exact le_trans (by gcongr) h
  have hm : ∀ m, Measurable ((p + (1 - lam) • g) m) := fun m => by
    have h := (H.of_applyInProof.1.1 m).add ((H.of_applyInProof.2.1.1 m).const_smul (1 - lam))
    exact h
  have hn := LogNegEqLogCeilZeroTheory.powBoundInProof_1547 hT J hm hle hζ hZImpl
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hT0Impl.le _
  have hss : s ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have h0 : 0 ≤ radius (ζ.Y Z) := dist_nonneg
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self (by positivity) hc
  nlinarith

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
