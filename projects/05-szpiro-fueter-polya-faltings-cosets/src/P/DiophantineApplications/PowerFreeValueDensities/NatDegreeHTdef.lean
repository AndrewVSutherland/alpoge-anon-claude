module
public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

private lemma oneBound_446 (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) :
    1 ≤ powerFreeDyadicThreshold K d H k := by
  unfold powerFreeDyadicThreshold powerFreeShortIntervalThreshold corollariesUpdateCondition_7
  omega

private lemma addLtMul_9 {T : ℝ} (hT : 0 < T) :
    1 / (4 * T + 1) < 1 / (2 * T) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

open scoped Classical in
theorem natDegreeHTdef : CorollariesUpdateConditionCondition_23 := by
  intro hEqInProof_42 helimInProof K hK f hf H hH k hk hloc N hN
  set T : ℝ := 4 ^ (k * corollariesUpdateCondition_9 f.natDegree H) with hTdef
  have hT : 0 < T := by positivity
  have hN1 : 1 ≤ N := (oneBound_446 K _ _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hbound := hEqInProof_42 K hK f hf H hH k hk 0 (4 * 4 ^ (k * corollariesUpdateCondition_9 f.natDegree H)) N N
    hN (by simp) le_rfl
  have hc : 1 / (2 * T) ≤ powerFreeDensity f k := by
    have := helimInProof f hf H hH k hk hloc
    simpa [corollariesUpdateCondition_13, hTdef] using this
  have hb : ((4 * 4 ^ (k * corollariesUpdateCondition_9 f.natDegree H) : ℕ) : ℝ) + 1 = 4 * T + 1 := by
    push_cast [hTdef]; ring
  rw [hb] at hbound
  have hlowImpl := (abs_le.mp hbound).1
  have hMatrixBound := addLtMul_9 hT
  have hpos : (0 : ℝ) < powerFreeCountIoc f k N N := by
    have h1 : (N : ℝ) / (4 * T + 1) = N * (1 / (4 * T + 1)) := by ring
    rw [h1] at hlowImpl
    nlinarith
  have hcard : 0 < powerFreeCountIoc f k N N := by exact_mod_cast hpos
  unfold powerFreeCountIoc at hcard
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  exact ⟨m, hm.1.1, by linarith [hm.1.2], hm.2⟩

end Corollaries.PowerFreeValues
