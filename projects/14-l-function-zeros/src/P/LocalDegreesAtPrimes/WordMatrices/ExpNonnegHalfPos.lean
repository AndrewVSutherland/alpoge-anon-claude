module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

structure UltrafilterFilterAtTopExpNonnegData where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendstoGtHyperfilter : Tendsto u 𝒰 atTop

def expInProof_19 (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace WordFromColsTheory

theorem expStrictBound_14 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by
  exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem expPos_2 (u ϑ : ℝ) : 0 < expInProof_19 u ϑ := by
  unfold expInProof_19
  split_ifs
  exacts [expStrictBound_14 _, inv_pos.2 (expStrictBound_14 _)]

theorem logBound_392 {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have hle : Real.exp x ≤ (⌈Real.exp x⌉ : ℝ) := Int.le_ceil _
  have lo := Real.log_le_log (Real.exp_pos x) hle
  have hi := Real.log_le_log ((Real.exp_pos x).trans_le hle) (y := 2 * Real.exp x)
    (by linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx])
  rw [Real.log_exp] at lo
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero x), Real.log_exp] at hi
  rw [abs_le]
  constructor <;> linarith [Real.log_pos one_lt_two]

theorem logBound_138 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) :
    |Real.log (expInProof_19 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold expInProof_19
  split_ifs with h
  · rw [Rat.cast_intCast]
    exact logBound_392 (mul_nonneg h hu)
  · rw [Rat.cast_inv, Rat.cast_intCast, Real.log_inv, ← abs_neg]
    convert logBound_392 (x := -ϑ * u) (by nlinarith) using 2
    ring

variable {σ : UltrafilterFilterAtTopExpNonnegData}

theorem lamBound_2 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendstoGtHyperfilter.eventually_gt_atTop 0

theorem cLeMul (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendstoGtHyperfilter.eventually_ge_atTop (C / ε)).mono fun J hJImpl => by
    rw [div_le_iff₀ hε] at hJImpl
    linarith

def FilterCondition_4 (σ : UltrafilterFilterAtTopExpNonnegData) (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section FilterCondition_4
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem FilterCondition_4.aInProof {K : ℝ} (hK : 0 < K)
    (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    FilterCondition_4 σ f g := by
  intro ε hε
  filter_upwards [H (ε / K) (div_pos hε hK)] with J hJImpl
  have e : K * (ε / K * σ.u J) = ε * σ.u J := by field_simp
  linarith

theorem FilterCondition_4.trans (h₁ : FilterCondition_4 σ f g) (h₂ : FilterCondition_4 σ g h) : FilterCondition_4 σ f h := by
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with J a b
  linarith

theorem FilterCondition_4.addBound_22 (H : FilterCondition_4 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, lamBound_2 σ] with J h hu
  rw [div_add' _ _ _ hu.ne']
  exact div_le_div_of_nonneg_right h hu.le

theorem FilterCondition_4.limBound (H : FilterCondition_4 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.addBound_22 hε)

theorem tendstoGt_20 (h₁ : FilterCondition_4 σ f g) (h₂ : FilterCondition_4 σ g h)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendstoTendstoGt σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.addBound_22 one_pos, h₂.addBound_22 one_pos,
    hf.eventually (eventually_gt_nhds (sub_one_lt a)),
    hh.eventually (eventually_lt_nhds (lt_add_one b))] with J x y z w
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendstoGt_13 (h₁ : FilterCondition_4 σ f g) (h₂ : FilterCondition_4 σ g f)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendstoGt_20 h₁ h₂ hf hf
  rwa [le_antisymm (h₂.limBound hg hf) (h₁.limBound hf hg)] at hg

theorem tendstoGtMul_2 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((lamBound_2 σ).mono fun J hJImpl => by
    show a = a * σ.u J / σ.u J
    rw [mul_div_assoc, div_self hJImpl.ne', mul_one])

theorem tendstoGtLog_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expInProof_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  have hb : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |Real.log (expInProof_19 (σ.u J) ϑ) - ϑ * σ.u J| ≤ Real.log 2 :=
    (lamBound_2 σ).mono fun J hJImpl => logBound_138 hJImpl.le ϑ
  refine tendstoGt_13 (f := fun J => ϑ * σ.u J) ?_ ?_ (tendstoGtMul_2 σ ϑ)
  all_goals
    intro ε hε
    filter_upwards [hb, cLeMul σ (Real.log 2) hε] with J h₁ h₂
    linarith [(abs_le.1 h₁).1, (abs_le.1 h₁).2]

end FilterCondition_4

def SubmoduleSubmoduleConditionCondition_2 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section SubmoduleSubmoduleConditionCondition_2
variable {m m' : ℕ → ℕ}

theorem kGt (σ : UltrafilterFilterAtTopExpNonnegData) (k : ℕ) : SubmoduleSubmoduleConditionCondition_2 σ fun _ => k :=
  ⟨(k : ℝ) ^ 3, (σ.tendstoGtHyperfilter.eventually_ge_atTop 1).mono fun _ hJImpl =>
    le_mul_of_one_le_right (by positivity) hJImpl⟩

theorem SubmoduleSubmoduleConditionCondition_2.add (h : SubmoduleSubmoduleConditionCondition_2 σ m) (h' : SubmoduleSubmoduleConditionCondition_2 σ m') : SubmoduleSubmoduleConditionCondition_2 σ fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h₁ h₂
  have ha : (0 : ℝ) ≤ m J := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ m' J := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((m J : ℝ) - m' J))]

theorem SubmoduleSubmoduleConditionCondition_2.mprInProof {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, SubmoduleSubmoduleConditionCondition_2 σ (m i)) :
    SubmoduleSubmoduleConditionCondition_2 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kGt σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem mulLePow_70 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ m : ℕ, m * lamBinEntropy m ≤ δ * (m : ℝ) ^ 3 + C := by
  set L := |Real.log (4 / δ)|
  set a := 4 * L / (3 * δ) with ha
  have hL : 0 ≤ L := abs_nonneg _
  have ha0 : 0 ≤ a := by positivity
  have lamInProof_78 : L = 3 * δ * a / 4 := by rw [ha]; field_simp
  refine ⟨δ * a ^ 3 / 4, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, lamBinEntropy, zero_mul]
    positivity
  have hx : (0 : ℝ) < m := by exact_mod_cast hm
  have differentiableOnEqExp : Real.log (2 * m) ≤ δ * m / 2 + 3 * δ * a / 4 := by
    have h2 : (2 * m : ℝ) = (δ * m / 2) * (4 / δ) := by field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), ← lamInProof_78]
    linarith [Real.log_le_sub_one_of_pos (show 0 < δ * m / 2 by positivity),
      le_abs_self (Real.log (4 / δ))]
  have key : 0 ≤ δ / 2 * ((m : ℝ) - a) ^ 2 * (m + a / 2) := by positivity
  unfold lamBinEntropy
  nlinarith [mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity : (0 : ℝ) ≤ m * m)]

theorem SubmoduleSubmoduleConditionCondition_2.filterConditionGtZero (h : SubmoduleSubmoduleConditionCondition_2 σ m) : FilterCondition_4 σ (fun J => m J * lamBinEntropy (m J)) fun _ => 0 := by
  obtain ⟨c, hc⟩ := h
  have hc' : (0 : ℝ) < max c 1 := one_pos.trans_le (le_max_right _ _)
  refine FilterCondition_4.aInProof (mul_pos two_pos hc') fun ε hε => ?_
  obtain ⟨C, hC⟩ := mulLePow_70 hε
  filter_upwards [hc, lamBound_2 σ, cLeMul σ C (mul_pos hc' hε)] with J h₁ h₂ h₃
  linarith [hC (m J), mul_le_mul_of_nonneg_left h₁ hε.le,
    mul_le_mul_of_nonneg_right (le_max_left c 1) (mul_pos hε h₂).le]

private theorem logLeMul_31 (m : ℕ) : m * Real.log 2 ≤ lamBinEntropy m ∧ lamBinEntropy m ≤ m * lamBinEntropy m := by
  unfold lamBinEntropy
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * m)
  exact ⟨mul_le_mul_of_nonneg_left this (by positivity),
    le_mul_of_one_le_left (mul_nonneg (by positivity) ((Real.log_pos one_lt_two).le.trans this)) hm⟩

theorem SubmoduleSubmoduleConditionCondition_2.logBound_25 (h : SubmoduleSubmoduleConditionCondition_2 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), lamBinEntropy (m J) ≤ ε * σ.u J := by
  filter_upwards [h.filterConditionGtZero ε hε] with J h₁
  linarith [(logLeMul_31 (m J)).2]

theorem SubmoduleSubmoduleConditionCondition_2.expBound_9 (h : SubmoduleSubmoduleConditionCondition_2 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  have h2 := Real.log_pos one_lt_two
  filter_upwards [h.logBound_25 (mul_pos hε h2)] with J hJImpl
  have : (m J : ℝ) ≤ ε * σ.u J := by nlinarith [(logLeMul_31 (m J)).1]
  linarith [Real.add_one_le_exp (ε * σ.u J)]

end SubmoduleSubmoduleConditionCondition_2

def FilterExpCondition_4 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def FilterExpCondition (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (g J) (Real.exp ((a + ε) * σ.u J))

section FilterExpCondition
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem cLeExp (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (cLeMul σ C hε).mono fun J hJImpl => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem expIdentity_92 (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem xGt (σ : UltrafilterFilterAtTopExpNonnegData) (x : ℚ) : FilterExpCondition_4 σ 0 fun _ => x := fun ε hε =>
  (cLeExp σ |(x : ℝ)| hε).mono fun J hJImpl => by rwa [zero_add]

theorem FilterExpCondition_4.mul (h : FilterExpCondition_4 σ a c) (h' : FilterExpCondition_4 σ b c') :
    FilterExpCondition_4 σ (a + b) fun J => c J * c' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with J h₁ h₂
  rw [Rat.cast_mul, abs_mul, ← expIdentity_92 a b ε]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le

theorem filterUpwardsLog_2 (pos : ∀ J, 0 < c J)
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    FilterExpCondition_4 σ a c := by
  intro ε hε
  filter_upwards [h, cLeMul σ (Real.log 2) hε] with J h₁ h₂
  have hc : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos hc, ← Real.exp_log hc]
  exact Real.exp_le_exp.2 (by linarith)

theorem expGt_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCondition_4 σ ϑ fun J => expInProof_19 (σ.u J) ϑ :=
  filterUpwardsLog_2 (fun _ => expPos_2 _ _) ((lamBound_2 σ).mono fun J hJImpl => by
    linarith [(abs_le.1 (logBound_138 hJImpl.le ϑ)).2])

theorem expGt_7 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCondition_4 σ (-ϑ) fun J => (expInProof_19 (σ.u J) ϑ)⁻¹ :=
  filterUpwardsLog_2 (fun _ => inv_pos.2 (expPos_2 _ _)) ((lamBound_2 σ).mono fun J hJImpl => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (logBound_138 hJImpl.le ϑ)).1])

theorem FilterExpCondition.mono (h : FilterExpCondition σ a g) (le : a ≤ b) : FilterExpCondition σ b g := fun ε hε =>
  ((h ε hε).and (lamBound_2 σ)).mono fun _ hJImpl k i =>
    (hJImpl.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [hJImpl.2]))

theorem filterUpwardsLamBound (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLogCondition_2 (g J) (Real.exp (a * σ.u J))) :
    FilterExpCondition σ a g := fun ε hε => (h.and (lamBound_2 σ)).mono fun _ hJImpl k i =>
  (hJImpl.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [hJImpl.2]))

theorem filterUpwardsZeroAdd {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : FilterExpCondition σ 0 g := by
  intro ε hε
  filter_upwards [cLeExp σ C hε] with J hJImpl
  exact fun k i => (h J k i).trans (by rwa [zero_add])

theorem matrixGt_19 : FilterExpCondition σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => Eventually.of_forall fun _ _ _ => by simp [(Real.exp_pos _).le]

theorem selGt_2 (f : ∀ J, κ J → ι J) : FilterExpCondition σ 0 fun J => selImpl ℚ (f J) := by
  refine filterUpwardsZeroAdd (C := 1) fun J k i => ?_
  simp only [selImpl]
  split_ifs <;> simp

theorem pGt {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) :
    FilterExpCondition σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|).bddAbove
  exact filterUpwardsZeroAdd fun _ k i => hC ⟨(k, i), rfl⟩

theorem FilterExpCondition.transposeGt (h : FilterExpCondition σ a g) : FilterExpCondition σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ hJImpl k i => hJImpl i k

theorem FilterExpCondition.smul (hc : FilterExpCondition_4 σ a c) (h : FilterExpCondition σ b g) : FilterExpCondition σ (a + b) fun J => c J • g J := by
  intro ε hε
  filter_upwards [hc (ε / 2) (half_pos hε), h (ε / 2) (half_pos hε)] with J h₁ h₂
  intro k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← expIdentity_92 a b ε]
  exact mul_le_mul h₁ (h₂ k i) (abs_nonneg _) (Real.exp_pos _).le

theorem FilterExpCondition.add (h : FilterExpCondition σ a g) (h' : FilterExpCondition σ a g') : FilterExpCondition σ a fun J => g J + g' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε),
    cLeMul σ (Real.log 2) (half_pos hε)] with J h₁ h₂ h₃ k i
  have := Real.exp_le_exp.2 (show Real.log 2 + (a + ε / 2) * σ.u J ≤ (a + ε) * σ.u J by linarith)
  rw [Real.exp_add, Real.exp_log two_pos] at this
  rw [Matrix.add_apply, Rat.cast_add]
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h₁ k i, h₂ k i]

theorem FilterExpCondition.mul [∀ J, Fintype (κ J)] (cardGt_2 : SubmoduleSubmoduleConditionCondition_2 σ fun J => Fintype.card (κ J))
    {s : ∀ J, Matrix (μ J) (κ J) ℚ} (hs : FilterExpCondition σ a s) (h : FilterExpCondition σ b g) :
    FilterExpCondition σ (a + b) fun J => s J * g J := by
  intro ε hε
  have hPowEqMinLeRight : 0 < ε / 3 := by positivity
  filter_upwards [hs (ε / 3) hPowEqMinLeRight, h (ε / 3) hPowEqMinLeRight, cardGt_2.expBound_9 hPowEqMinLeRight] with J h₁ h₂ h₃
  intro k i
  set A := Real.exp ((a + ε / 3) * σ.u J) * Real.exp ((b + ε / 3) * σ.u J)
  rw [Matrix.mul_apply, Rat.cast_sum]
  calc _ ≤ ∑ j, |((s J k j * g J j i : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ J, A := Finset.sum_le_sum fun j _ => by
        rw [Rat.cast_mul, abs_mul]
        exact mul_le_mul (h₁ k j) (h₂ j i) (abs_nonneg _) (by positivity)
    _ ≤ Real.exp (ε / 3 * σ.u J) * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; gcongr
    _ = _ := by simp only [A, ← Real.exp_add]; congr 1; ring

theorem FilterExpCondition.matrixGt_21 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : FilterExpCondition σ a g) (h' : FilterExpCondition σ a g') :
    FilterExpCondition σ a fun J => Matrix.fromCols (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h₁ h₂
  rintro k (i | i)
  exacts [h₁ k i, h₂ k i]

theorem FilterExpCondition.matrixGt_2 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, FilterExpCondition σ a (g i)) :
    FilterExpCondition σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 := by
  intro ε hε
  filter_upwards [Filter.eventually_all.2 fun i => h i ε hε] with J hJImpl
  intro k p
  exact hJImpl p.1 k p.2

end FilterExpCondition

end WordFromColsTheory
end ArithmeticProofFramework
