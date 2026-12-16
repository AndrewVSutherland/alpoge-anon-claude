module

public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.RampProfiles

open Classical in
def rangeFilter_19 (η : ℝ) (i₀ hMap : ℕ) : Finset ℕ :=
  (Finset.range (i₀ + hMap)).filter fun i => ExpCondition_6 η ((i : ℤ) - i₀)

theorem ofApplyEqFull {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (existsCongr : η ≤ 1 / 50) {m : ℕ} (hm : 1 ≤ m) (i₀ hMap : ℕ)
    (hLogIdentity_7 : hMap = ⌈Real.log 2 / η⌉₊) (i : ℕ) :
    (matrixInProof_128 η m i).of_applyInProof h η = FullImpl.filterIndicator (expMulPos h η hh hη existsCongr i₀ hMap) (rangeFilter_19 η i₀ hMap) m i := by
  rw [filterIndicatorEqMatrix hh hη existsCongr i₀ hMap]
  congr 1
  funext j k
  by_cases hb : ExpCondition_6 η k
  · have hk0Impl : 0 ≤ k := by
      by_contra hneg
      have hk : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hneg))
      have hMulEqMulNegOfNegOfPos : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.mpr hMulEqMulNegOfNegOfPos
      linarith [hb.1]
    have hk1Impl : k < hMap := by
      have hl := Real.log_le_log (Real.exp_pos _) hb.2
      rw [Real.log_exp] at hl
      have h2 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have h3 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]; linarith
      have h4 : Real.log 2 / η ≤ (hMap : ℝ) := by
        rw [hLogIdentity_7]; exact Nat.le_ceil _
      have h5 : ((k + 1 : ℤ) : ℝ) < ((hMap : ℤ) : ℝ) := by push_cast; linarith
      have h6Impl : k + 1 < (hMap : ℤ) := by exact_mod_cast h5
      omega
    have hU : (k + (i₀ : ℤ)).toNat ∈ rangeFilter_19 η i₀ hMap := by
      simp only [rangeFilter_19, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
      rw [e]; exact hb
    unfold matrixInProof_128 matrixInProof_528
    rw [if_pos hb, if_pos ⟨by omega, by omega, hU⟩]
    exact (addEqSubringIdentity_3 hm i j k).symm
  · unfold matrixInProof_128 matrixInProof_528
    rw [if_neg hb, if_neg]
    rintro ⟨h0, -, hU⟩
    simp only [rangeFilter_19, Finset.mem_filter, Finset.mem_range] at hU
    apply hb
    have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
    have h3 := hU.2
    rw [e] at h3
    exact h3

end ArtinLSeries.Base.BoxNeZeroTheory
