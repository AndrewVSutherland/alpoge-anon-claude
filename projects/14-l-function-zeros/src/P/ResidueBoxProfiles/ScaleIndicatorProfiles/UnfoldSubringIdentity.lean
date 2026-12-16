module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem unfoldSubringIdentity (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {ω : MatrixInProof} {i : ℕ}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ RampProfiles.logbPrimeSmul r η k₀ i j k)
    (hoff : ∀ j k, ¬ RampProfiles.ExpCondition_6 η k → ω j k = 0) : ω.SubringLamCondition r k₀ (logInProof_13 η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.hOneLeR
  have hη := hN.hValuePos_2
  have hle1 : ∀ j k, ω j k ≤ 1 := by
    intro j k
    refine (hle j k).trans ?_
    unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, hle1, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · have h := hst j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have h1 : (0 : ℝ) ≤ ω (j + 1) k := (ω (j + 1) k).2
    have : (ω (j + 1) k : ℝ) ≤ ω j k := by nlinarith
    exact_mod_cast this
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hJNeR : ¬ j < r := by omega
    unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
    split_ifs <;> simp_all
  · have hb : RampProfiles.ExpCondition_6 η k := by
      by_contra hh
      exact hNeInProof (hoff j k hh)
    obtain ⟨h1, h2⟩ := hb
    have hkInProof : (0 : ℝ) < k := by
      by_contra hh
      push_neg at hh
      have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hη.le
      have := Real.exp_le_one_iff.mpr this
      linarith
    have hk0Impl : (0 : ℤ) < k := by exact_mod_cast hkInProof
    refine ⟨le_trans hN.hValueNonpos hk0Impl.le, ?_⟩
    have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have : ((k : ℝ) + 1) * η = ((k + 1 : ℤ) : ℝ) * η := by push_cast; ring
      linarith
    have h4 : (k : ℝ) < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      nlinarith
    unfold logInProof_13
    exact Int.lt_ceil.mpr h4

end ArtinLSeries.CutOutInWeightImpl
