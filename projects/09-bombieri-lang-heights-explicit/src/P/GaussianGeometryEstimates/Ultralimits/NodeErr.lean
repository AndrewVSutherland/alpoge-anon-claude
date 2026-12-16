module

public import P.GaussianGeometryEstimates.Ultralimits.FiniteTypeEqSpec
public import P.GaussianGeometryEstimates.Ultralimits.Isomorphic

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

namespace UltrafilterFilterAtTopUniformOnData
variable (R : UltrafilterFilterAtTopUniformOnData)
def sumIffAeval (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def matrixZMod (i : ℕ) : ℕ := ⌈R.sumIffAeval i ^ 3⌉₊
theorem cBound_7 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.sumIffAeval i :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendstoFilter).eventually_ge_atTop c
theorem powIdentity_142 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.sumIffAeval i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.sumIffAeval i ^ 2 := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 0] with i h
  constructor
  · rw [sumIffAeval, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [sumIffAeval, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem oneLeMatrixZMod : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.matrixZMod i ∧ R.sumIffAeval i ^ 3 ≤ R.matrixZMod i ∧ (R.matrixZMod i : ℝ) ≤ 2 * R.sumIffAeval i ^ 3 := by
  filter_upwards [R.cBound_7 1] with i h
  have h₁ : 1 ≤ R.sumIffAeval i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end UltrafilterFilterAtTopUniformOnData

theorem powBoundInProof_25 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem powBoundInProof_603 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hCt : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : logInProof_66 d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := powBoundInProof_25 ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have logLeNatAbs : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have wIdentity_5 : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc logInProof_66 d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := powBoundInProof_25 hCt t1 (by norm_num)

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
theorem logLeLam_2 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.sumIffAeval i :=
  (S.powBoundInProof_15.and S.lamLeExp).filter_mono R.hU
theorem tendstoGtLam_11 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendstoGtLam_2).mono_left R.hU

def SubmoduleCondition_8 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (k * R.matrixZMod i) ∧ S.d.D (y i) ≤ R.sumIffAeval i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem submoduleCondition_7 (h : S.IntegralIdentityLogCondition y) : S.SubmoduleCondition_8 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.cBound_7 c, R.cBound_7 (max c' 0), R.cBound_7 1, R.powIdentity_142, R.oneLeMatrixZMod, S.logLeLam_2] with
    i hc hc' algebraMapIdentity_3 hcInProof_4 t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((powBoundInProof_25 algebraMapIdentity_3 t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.sumIffAeval i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.sumIffAeval i ^ 2 * R.sumIffAeval i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.sumIffAeval i ^ 22 := by ring
      _ ≤ _ := powBoundInProof_25 hcInProof_4 t1 (by norm_num)

theorem SubmoduleCondition_8.box (h : S.SubmoduleCondition_8 1 y) (h' : S.SubmoduleCondition_8 1 z) : S.SubmoduleCondition_8 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.cBound_7 (2 + 8 * S.c₀), R.cBound_7 1, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ algebraMapIdentity_3 t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.matrixZMod i) ▸ r.box r', ?_⟩
  have box := S.d.logBound_30 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (supportMonomialIff.2 r) (supportMonomialIff.2 r')
  simp only [ArakelovDegree.trivIdentity, div_one] at box
  have c0 := S.hA.nonneg
  have logLeNatAbs : Real.log (2 * R.matrixZMod i) ≤ 4 * R.sumIffAeval i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (y i ⊞₂ z i) ≤ R.sumIffAeval i ^ 23 + R.sumIffAeval i ^ 23 + S.c₀ * (2 * R.sumIffAeval i ^ 3) * (4 * R.sumIffAeval i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left logLeNatAbs (by positivity)).trans ?_
        gcongr
    _ = 2 * R.sumIffAeval i ^ 23 + 8 * S.c₀ * R.sumIffAeval i ^ 6 := by ring
    _ ≤ 2 * R.sumIffAeval i ^ 23 + 8 * S.c₀ * R.sumIffAeval i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.sumIffAeval i ^ 23 := by ring
    _ ≤ _ := powBoundInProof_25 algebraMapIdentity_3 t1 (by norm_num)

theorem distLeOne_3 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (3 * R.matrixZMod i) ∧
      S.d.D (y i) ≤ R.sumIffAeval i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (z i) ∧ BinaryForms.IsIntegerStepWithin (z i) (3 * R.matrixZMod i) ∧ S.d.D (z i) ≤ R.sumIffAeval i ^ 60) :
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFiltration p.2 (y p.1 ⊞₂ z p.1)) (S.A.reduceFiltration p.2 (y p.1) ⊞₂ S.A.reduceFiltration p.2 (z p.1)) ≤ 1 := by
  refine (scalarColumnImageLeDist (ρ := fun i => 3 * R.matrixZMod i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.cBound_7 6, R.powIdentity_142, R.oneLeMatrixZMod] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ powBoundInProof_10 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.sumIffAeval i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := powBoundInProof_25 powBoundInProof_10 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith

theorem SubmoduleCondition_8.tendstoGtCompletion_2 (h : S.SubmoduleCondition_8 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (3 * R.matrixZMod i) ∧
    S.d.D (y i) ≤ R.sumIffAeval i ^ 60 := by
  filter_upwards [h, R.cBound_7 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem filterLeOne {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.SubmoduleCondition_8 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (massOnePoint S.A (y · i)) ∧ BinaryForms.IsIntegerStepWithin (massOnePoint S.A (y · i)) (3 * (k * R.matrixZMod i)) ∧
      S.d.D (massOnePoint S.A (y · i)) ≤ R.sumIffAeval i ^ 60) ∧
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFiltration p.2 (massOnePoint S.A (y · p.1))) (resInProof_9 S.A p.2 fun v => S.A.reduceFiltration p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.matrixZMod i : ℕ) : ℝ) ≤ 4 * R.sumIffAeval i ^ 3 := by
    filter_upwards [R.oneLeMatrixZMod] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.matrixZMod i ≤ 2 * R.matrixZMod i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), logInProof_66 S.d S.c₀ (y · i) (k * R.matrixZMod i) ≤ R.sumIffAeval i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.cBound_7 13, R.cBound_7 (5 * S.c₀)] with i h r t₁ t₂
    exact powBoundInProof_603 S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => errBound_3 S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, hErrBound⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.powBoundInProof_58 err (hErrBound.mono fun i h => h.1) (by
    filter_upwards [hErrBound, β, R.cBound_7 1, R.powIdentity_142] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendstoFilterPrimes.eventually (hErrBound.and (range.and ((R.cBound_7 48).and R.powIdentity_142)))] with
    p hp ⟨h, r, t, e, _⟩
  have evalEqSuccAbove : 0 < R.sumIffAeval p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.matrixZMod p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.sumIffAeval p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.sumIffAeval p.1 ^ 3 / R.sumIffAeval p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (powBoundInProof_25 t (by linarith) (by norm_num))

variable (S) in
theorem filterPrimesIdentity (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendstoGtLam_11.comp R.tendstoFilterPrimes)))
theorem isBigOOfBound {w w' : S.TorCondition} (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ 1) : S.CondSuccCondition w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.filterPrimesIdentity 1)

theorem triIdentity (y : Fin 3 → S.A.M.F) : S.triImpl (y 0) (y 1) (y 2) = massOnePoint S.A y := by
  rw [triImpl]
  congr
  funext v
  fin_cases v <;> rfl
end IndepCondition

end ArithmeticProofFramework.Ultralimits
