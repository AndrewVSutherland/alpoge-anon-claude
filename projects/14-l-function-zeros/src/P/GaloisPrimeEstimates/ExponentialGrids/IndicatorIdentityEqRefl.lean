module
public import P.GaloisPrimeEstimates.ExponentialGrids.MaxMin
public import P.GaloisPrimeEstimates.DepthMeasures.MatrixEqCard

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace IccIndicatorApplyTheory

theorem loBound {F : ℤ → ℝ} {lo b c hi : ℤ} (hbc : b < c) (hCLeHi : c ≤ hi)
    (hValueEqZero_60 : ∀ t, t < lo → F t = 0) (hValueEqZero_64 : ∀ t, hi ≤ t → F t = 0) (h1 : ∀ t, b ≤ t → t < c → F t = 1)
    (hmono : MonotoneOn F (Set.Iic (c - 1))) (hanti : AntitoneOn F (Set.Ici b)) {y : ℝ} (hy : 0 < y)
    (hy1 : y ≤ 1) :
    ∃ p q : ℤ, lo ≤ p ∧ p ≤ b ∧ c ≤ q ∧ q ≤ hi ∧ ∀ t, (y ≤ F t ↔ p ≤ t ∧ t < q) := by
  classical
  have modelInProof_49 : y ≤ F b := by rw [h1 b le_rfl hbc]; exact hy1
  have hLeRflIdentity_43 : F hi < y := by rw [hValueEqZero_64 hi le_rfl]; exact hy
  obtain ⟨p, hp, hPowIdentity_31⟩ := Int.exists_least_of_bdd (P := fun z => y ≤ F z)
    ⟨lo, fun z hz => by
      by_contra hh
      push Not at hh
      have := hValueEqZero_60 z hh
      linarith⟩ ⟨b, modelInProof_49⟩
  obtain ⟨q, hq, hPolynomialIdentity_14⟩ := Int.exists_least_of_bdd (P := fun z => b ≤ z ∧ F z < y)
    ⟨b, fun z hz => hz.1⟩ ⟨hi, by omega, hLeRflIdentity_43⟩
  have hpb : p ≤ b := hPowIdentity_31 b modelInProof_49
  have hByIdentity_794 : lo ≤ p := by
    by_contra hh
    push Not at hh
    have := hValueEqZero_60 p hh
    linarith
  have hcqImpl : c ≤ q := by
    by_contra hh
    push Not at hh
    have := h1 q hq.1 hh
    linarith [hq.2]
  have hExistsLeastOfBdd : q ≤ hi := hPolynomialIdentity_14 hi ⟨by omega, hLeRflIdentity_43⟩
  refine ⟨p, q, hByIdentity_794, hpb, hcqImpl, hExistsLeastOfBdd, fun t => ⟨fun ht => ⟨hPowIdentity_31 t ht, ?_⟩, fun ht => ?_⟩⟩
  · by_contra hh
    push Not at hh
    have := hanti (Set.mem_Ici.2 hq.1) (Set.mem_Ici.2 (le_trans hq.1 hh)) hh
    linarith [hq.2]
  · by_cases htbImpl : t ≤ b
    · have := hmono (Set.mem_Iic.2 (by omega : p ≤ c - 1)) (Set.mem_Iic.2 (by omega : t ≤ c - 1)) ht.1
      linarith
    · push Not at htbImpl
      by_contra hh
      push Not at hh
      have := hPolynomialIdentity_14 t ⟨htbImpl.le, hh⟩
      omega

theorem uLeExp {β u η : ℝ} (hβ : 0 < β) (hu : β ≤ u) (hη : 0 < η) :
    u ≤ β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) ∧
      β * Real.exp (⌈Real.log (u / β) / η⌉₊ * η) < u * Real.exp η := by
  have hu0 : 0 < u := lt_of_lt_of_le hβ hu
  have hx : 0 ≤ Real.log (u / β) / η :=
    div_nonneg (Real.log_nonneg ((one_le_div hβ).2 hu)) hη.le
  have h1 := Nat.le_ceil (Real.log (u / β) / η)
  have h2 := Nat.ceil_lt_add_one hx
  set i := ⌈Real.log (u / β) / η⌉₊
  have e1 : Real.log (u / β) ≤ i * η := by rwa [div_le_iff₀ hη] at h1
  have e2 : (i : ℝ) * η < Real.log (u / β) + η := by
    have := mul_lt_mul_of_pos_right h2 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  constructor
  · have := Real.exp_le_exp.2 e1
    rw [Real.exp_log (div_pos hu0 hβ), div_le_iff₀ hβ] at this
    linarith
  · have := Real.exp_lt_exp.2 e2
    rw [Real.exp_add, Real.exp_log (div_pos hu0 hβ)] at this
    calc β * Real.exp (i * η) < β * (u / β * Real.exp η) := mul_lt_mul_of_pos_left this hβ
      _ = u * Real.exp η := by field_simp

theorem logLeK {β v η : ℝ} {K : ℕ} (hβ : 0 < β) (hvImpl : 0 < v) (hη : 0 < η)
    (hK : v ≤ β * Real.exp (K * η)) : ⌈Real.log (v / β) / η⌉₊ ≤ K := by
  apply Nat.ceil_le.2
  rw [div_le_iff₀ hη, Real.log_le_iff_le_exp (div_pos hvImpl hβ), div_le_iff₀ hβ]
  linarith

theorem logBound_247 {β u v η : ℝ} (hβ : 0 < β) (hu : 0 < u) (huv : u ≤ v) (hη : 0 < η) :
    ⌈Real.log (u / β) / η⌉₊ ≤ ⌈Real.log (v / β) / η⌉₊ :=
  Nat.ceil_mono (div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hu hβ) (div_le_div_of_nonneg_right huv hβ.le)) hη.le)

theorem measurableInProof_3 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (logInProof_12 e η h β j₁ j₂) := by
  unfold logInProof_12
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (icoExp e η h j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

theorem continuousInProof_9 (A α : ℕ) : Continuous (matrixEqCard A α) := by
  unfold matrixEqCard
  fun_prop

theorem oneBound_47 (A α : ℕ) (x : ℝ) : matrixEqCard A α x ≤ 1 := min_le_left _ _

theorem valueEqZero_98 (A k : ℕ) : matrixEqCard A k 0 = 0 := by
  unfold matrixEqCard
  rw [mul_zero, zero_sub, max_eq_right (by simp : -(k : ℝ) ≤ 0)]
  simp

theorem indicatorIdentityEqRefl (P Q μ : ℝ) : (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ =
    (if P ≤ μ ∧ μ ≤ Q then (1 : ℝ) else 0) / μ := by
  rw [Set.indicator_apply]
  simp only [Set.mem_Icc]
  split_ifs <;> simp

end IccIndicatorApplyTheory
end ZeroFreeHalfPlane
