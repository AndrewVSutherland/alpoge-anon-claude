module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.HcLeDsimpTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

variable {Φ : Type}

def matrixInProof_441 (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (x : SubringOrderExponentTestData Φ β r) : MatrixInProof := fun j k =>
  (((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k +
      countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k) / (((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r)

theorem valueEqZero_1215 {η : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    (∀ j k, RampProfiles.logbPrimeSmul r η k₀ i j k ≤ 1) ∧ (∀ k, Antitone fun j => RampProfiles.logbPrimeSmul r η k₀ i j k) ∧
      ∀ j k, r ≤ j → RampProfiles.logbPrimeSmul r η k₀ i j k = 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun k j j' hjj => ?_, fun j k hj => ?_⟩
  · unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · dsimp only
    unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
    split_ifs <;> first
      | exact Real.toNNReal_le_toNNReal (by gcongr)
      | exact le_refl _
      | exact zero_le
      | omega
  · have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr']
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hJNeR : ¬ j < r := by omega
    unfold RampProfiles.logbPrimeSmul RampProfiles.subringIdentity
    split_ifs <;> simp_all

theorem hPosUnfold {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) {k : ℤ}
    (hk : ExpCondition_10 h η β k) : RangeSubmoduleCondition η k₀ k := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.hValuePos_2
  have hβ := hN.hLe_12
  have filterInProof_54 := hN.hValuePos
  unfold artinLSeriesCutOutInWeight_3 at h1 h2
  unfold measureUnitAddTorus at h2
  have he1 : 1 < Real.exp (k * η) := by
    have e : 7 / 5 * h * (1 - β) = h * (7 / 5 * (1 - β)) := by ring
    rw [e] at h1
    have := le_of_mul_le_mul_left h1 hh
    linarith
  have hkInProof : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hη.le
    have := Real.exp_le_one_iff.mpr this
    linarith
  have hk0Impl : (0 : ℤ) < k := by exact_mod_cast hkInProof
  refine ⟨le_trans hN.hValueNonpos hk0Impl.le, ?_⟩
  have he2Impl : Real.exp ((k + 1) * η) < 2 := by
    have e : 7 / 5 * h * (1 + β) = h * (7 / 5 * (1 + β)) := by ring
    rw [e] at h2
    have := le_of_mul_le_mul_left h2 hh
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact he2Impl
  have h4 : (k : ℝ) < Real.log 2 / η := by
    rw [lt_div_iff₀ hη]
    nlinarith
  exact Int.lt_ceil.mpr h4

theorem matrixInProof_618 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (x : SubringOrderExponentTestData Φ β r) :
    (matrixInProof_441 h η β r k₀ x).SubringLamCondition r k₀ (logInProof_13 η) := by
  obtain ⟨hle, hanti, hzeroImpl⟩ := valueEqZero_1215 (η := η) (k₀ := k₀) hN.hOneLeR (x.1.2 : ℕ)
  have hr := hN.hOneLeR
  have hvalImpl : ∀ j k, matrixInProof_441 h η β r k₀ x j k =
      (((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k +
        countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k) / (((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) :=
    fun j k => rfl
  have hAntitoneEqBy : ∀ k, Antitone fun j => matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k := by
    intro k j j' hjj
    dsimp only
    unfold matrixInProof_86
    split_ifs <;> first | exact hanti k hjj | exact le_refl _ | exact zero_le | omega
  have hAntitoneEqBy_2 : ∀ k, Antitone fun j => countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k := by
    intro k j j' hjj
    dsimp only
    unfold countablePolynomial
    split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (hanti k hjj) zero_le
      | exact Nat.cast_le.mpr (by omega)
      | exact zero_le
      | exact le_refl _
      | omega
  have powBoundInProof_214 : ∀ j k, matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k ≤ 1 := by
    intro j k
    unfold matrixInProof_86
    split_ifs
    · exact hle j k
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  have hc_le : ∀ j k, countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k ≤ 2 * r := by
    intro j k
    unfold countablePolynomial
    split_ifs
    · calc (r : ℝ≥0) * RampProfiles.logbPrimeSmul r η k₀ x.1.2 j k ≤ r * 1 := mul_le_mul_of_nonneg_left (hle j k) zero_le
        _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
    · have : ((2 * r - j : ℕ) : ℝ≥0) ≤ ((2 * r : ℕ) : ℝ≥0) := Nat.cast_le.mpr (by omega)
      exact this.trans_eq (by push_cast; ring)
    · exact zero_le
    · exact zero_le
  have hb0Impl : ∀ j k, r ≤ j → matrixInProof_86 h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have hJNeR : ¬ j < r := by omega
    unfold matrixInProof_86
    split_ifs <;> simp_all
  have hc0 : ∀ j k, r ≤ j → countablePolynomial h η β r k₀ (RampProfiles.logbPrimeSmul r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have hJNeR : ¬ j < r := by omega
    unfold countablePolynomial
    split_ifs <;> simp_all
  have hoff : ∀ k, ¬ (k₀ ≤ k ∧ k < logInProof_13 η) → ¬ ExpCondition_10 h η β k ∧ ¬ RangeSubmoduleCondition η k₀ k :=
    fun k hk => ⟨fun hI => hk (hPosUnfold hN hI), hk⟩
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · intro j j' hjj
    dsimp only
    rw [hvalImpl, hvalImpl]
    gcongr
    · exact hAntitoneEqBy k hjj
    · exact hAntitoneEqBy_2 k hjj
  · rw [hvalImpl]
    refine div_le_one_of_le₀ (add_le_add ?_ (hc_le j k)) (zero_le)
    exact mul_le_of_le_one_right (zero_le) (powBoundInProof_214 j k)
  · rw [hvalImpl, hb0Impl j k hj, hc0 j k hj]
    simp
  · by_contra hk
    obtain ⟨hI, hW⟩ := hoff k hk
    apply hNeInProof
    rw [hvalImpl]
    unfold matrixInProof_86 countablePolynomial
    simp [hI, hW]

theorem matrixIdentity_477 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (x : SubringOrderExponentTestData Φ β r) :
    ((((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) • matrixInProof_441 h η β r k₀ x) =
      (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) • matrixInProof_93 (β := β) h η k₀ x := by
  have hr := hN.hOneLeR
  have hAddNeZero : (0 : ℝ≥0) < 2 * r := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr
    positivity
  have hc : (((artinLSeriesCutOutInWeight β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (zero_le) hAddNeZero).ne'
  have hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold artinLSeriesCutOutInWeight_2; omega)
  funext j k
  simp only [Pi.smul_apply, smul_eq_mul, matrixInProof_441, matrixInProof_93, matrixInProof_102]
  rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hρ]

end ArtinLSeries.CutOutInWeightImpl.HcLeDsimpTheory
