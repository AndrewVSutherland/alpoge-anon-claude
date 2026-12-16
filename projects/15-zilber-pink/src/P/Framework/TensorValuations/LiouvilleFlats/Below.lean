module

public import P.Framework.TensorValuations.LiouvilleFlats.ExistsEvalIdentity

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

namespace IntegralPushTheory

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ} {Y₁ Y₂ : TendstoFinsetSumCondition m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
  {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def hkjInProof (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem valueNonneg_106 (hε : 0 ≤ ε) (hLamBound_3 : 1 ≤ ϱ) : 0 ≤ hkjInProof ε m q ϱ := by
  have h1 : (0 : ℝ) ≤ ϱ - 1 := by rw [sub_nonneg]; exact_mod_cast hLamBound_3
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1) (by positivity)) (by positivity)

def BelowInProof (ε : ℝ) (q : ℕ) (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : generatorsCondition (2 * m * h) k) (F : TensorValuation (TendstoFinsetSumCondition m)),
    F.val (labelledTensor (pushExistsTop q (elimEqMatrix L p.1.1)) id) ≤
      rangeIffComap p / (2 * m * h : ℕ) * F.val (labelledTensor T₁ id) + hgaugeInProof ε q p * F.val (labelledTensor T₂ id)

theorem sumEqMul_2 (hm : 0 < m) (hh : 0 < h) {ω : Fin j → generatorsCondition (2 * m * h) (k * ϱ)}
    (hω : ∑ i, rangeIffComap (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (rangeIffComap (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← Finset.sum_div, ← Nat.cast_sum, hω]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem sumEqMul_7 (hh : 0 < h) {ω : Fin j → generatorsCondition (2 * m * h) (k * ϱ)}
    (hω : ∑ i, rangeIffComap (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, hgaugeInProof ε q (ω i) = hkjInProof ε m q ϱ * (h * k * j : ℕ) := by
  simp only [hgaugeInProof, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, hω, hkjInProof]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
    ring
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem numberFieldNonneg (hL : ArithmeticCondition L e b) (hErrBound : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ}
    (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  subst hN
  have h2 : (ρ + 2) * M - ρ * M = 2 * M := by rw [add_mul, Nat.add_sub_cancel_left]
  have he : 0 ≤ e := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have hp : (3 ^ (ρ + 2) * e ^ ρ * b ^ 2) ^ M ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_left₀ (by positivity) hErrBound M
  rw [h2, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [one_div_pow] at hp
  linarith [show (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M by ring]

theorem existsAtTopExp (hL : ArithmeticCondition L e b) (hErrBound : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : BelowInProof ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      hkjInProof ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        CardAccCondition θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (tensorPower j (pushExistsTop q (evalIdentity_9 (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (tensorKroneckerProduct (tensorPower α T₁) (tensorPower β T₂)) := by
  obtain ⟨r, hr⟩ := sumLeExp
    (fun p : generatorsCondition (2 * m * h) (k * (ρ + 2)) => pushExistsTop q (elimEqMatrix L p.1.1)) T₁ T₂ h₁ h₂ _ _
    (fun _ => by positivity) (valueNonneg_125 hε) (hB h _ hh)
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hα hβ θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  obtain ⟨θ₁, Z, hZImpl⟩ :=
    existsEvalIdentityIntegral (m := m) (h := h) (k := k * (ρ + 2)) (j := j) (q := q) hL M (ρ * M) θ
  refine (accInProof_3 (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z
    fun z => (hZImpl z).trans (numberFieldNonneg hL hErrBound hN)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (expBound_56 ..) (Real.exp_pos _).le).trans_eq ?_) le_rfl
  · obtain ⟨ω, hOneDistinct_2, hPowEqMul_2⟩ := sumEqM hτ (by linarith)
    simpa only [hOneDistinct_2] using hj ω α β (by simpa only [sumEqMul_2 hm hh hPowEqMul_2])
      (by simpa only [sumEqMul_7 hh hPowEqMul_2])
  · rw [← Real.exp_add]
    congr 1
    push_cast
    ring

theorem powLeExp_27 {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) :
    (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [div_le_iff₀ (by positivity), ← Real.exp_log (two_pos (α := ℝ)), ← Real.exp_nat_mul,
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_gt_d9])

theorem nLeAdd_4 {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : w > 0)
  have h3 : 2 * (n / w) ≤ w * (n / w) := Nat.mul_le_mul_right _ hw
  rw [Nat.mul_add, mul_one]
  generalize n / w = d at *
  generalize n % w = r at *
  generalize w * d = p at *
  omega

theorem memUniv_2 [Nonempty Q] (hL : ArithmeticCondition L e b) (hErrBound : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : BelowInProof ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hβ : hkjInProof ε m q (ρ + 2) + 1 ≤ β) :
    MemExpCondition MemConstMaxMaxData.memUniv (srcStrictBound m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (tensorKroneckerProduct (tensorPower (2 * m + 1) T₁) (tensorPower β T₂)) := by
  refine memUniv_3 (V := TendstoFinsetSumCondition m) ((h₁.1.finrankEqSubmodule _).kroneckerMapEqTrace (h₂.1.finrankEqSubmodule _)) fun η hη C hC => ?_
  set h := ⌈2 * C⌉₊
  have pderivInProof_11 : 2 * C ≤ h := Nat.le_ceil _
  have hh : 0 < h := Nat.ceil_pos.2 (by linarith)
  obtain ⟨k, hk2Impl, hk⟩ := logStrictBound (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := existsAtTopExp hL hErrBound hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := le_mul_of_one_le_of_le hh hk2Impl
  have hR := valueNonneg_106 (m := m) (q := q) hε (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + hkjInProof ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hη 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 hLeTransIdentity θ
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := nLeAdd_4 hw n
  set j := n / (h * k) + 1
  obtain ⟨s, hs⟩ := existsEvalIdentity_2 (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) b1Impl
  have hn0Impl := le_of_add_le_right hn2
  have hknImpl := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have ofNatCond_2 : 1 ≤ h := hh
  rify at b1Impl b2Impl b3Impl hn0Impl hknImpl hm1 ofNatCond_2
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    linarith [mul_le_mul_of_nonneg_right ofNatCond_2 (mul_nonneg k.cast_nonneg j.cast_nonneg)]
  refine ((accInProof_4 (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left b2Impl m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left b2Impl hR, mul_le_mul_of_nonneg_left hβ n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ => s) hs).right
    ((((ofIsomorphicEquiv T₁ n _).1.kroneckerMapEqTrace (ofIsomorphicEquiv T₂ n β).1).trans (ofIsomorphicEquiv_2 _ _ n).2).onePos le_rfl)).mono ?_
    (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hη.le])) ?_
  · rw [neg_mul]
    refine powLeExp_27 (by nlinarith) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left b1Impl h.cast_nonneg,
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
        (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
      mul_le_mul_of_nonneg_right pderivInProof_11 n.cast_nonneg]
  · rw [mul_one, Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right hLeTransIdentity n.cast_nonneg, mul_nonneg hη.le n.cast_nonneg,
      Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg)]

end IntegralPushTheory

end ArithmeticProofFramework
