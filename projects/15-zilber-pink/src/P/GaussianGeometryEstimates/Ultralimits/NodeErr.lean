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
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (R.hJImpl.mono_left R.hU)).eventually_ge_atTop c
theorem powIdentity_142 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.sumIffAeval i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.sumIffAeval i ^ 2 := by
  filter_upwards [(R.hJImpl.mono_left R.hU).eventually_ge_atTop 1] with i h
  have h0 : 0 ≤ R.J i := by linarith
  constructor <;> rw [sumIffAeval, ← Real.rpow_natCast, ← Real.rpow_mul h0] <;> norm_num
theorem oneLeMatrixZMod : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.matrixZMod i ∧ R.sumIffAeval i ^ 3 ≤ R.matrixZMod i ∧ (R.matrixZMod i : ℝ) ≤ 2 * R.sumIffAeval i ^ 3 := by
  filter_upwards [R.cBound_7 1] with i h
  have h3 : 1 ≤ R.sumIffAeval i ^ 3 := one_le_pow₀ h
  simp only [matrixZMod]
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne', Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R.sumIffAeval i ^ 3)]
end UltrafilterFilterAtTopUniformOnData

theorem powBoundInProof_25 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem powBoundInProof_603 {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hCt : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : logInProof_66 d C y ρ ≤ t ^ 60 := by
  have t1 : (1 : ℝ) ≤ t := by linarith
  have logLeNatAbs : Real.log (2 * (3 * ρ + 1)) ≤ 2 * (3 * ρ + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have sD : ∑ v, d.D (y v) ≤ 3 * t ^ 24 := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hD v
  have univPiFinset : (13 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have e : (3 * (ρ : ℝ) + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ t ^ 24 :=
    calc _ ≤ 2 * (3 * (ρ : ℝ) + 1) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_left logLeNatAbs (sq_nonneg (3 * (ρ : ℝ) + 1))]
      _ ≤ 2 * (13 * t ^ 3) ^ 3 := by gcongr; linarith [one_le_pow₀ (n := 3) t1]
      _ ≤ t ^ 4 * t ^ 9 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 9]
      _ ≤ t ^ 24 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)
  have t2 : (169 : ℝ) ≤ t ^ 2 := by nlinarith
  unfold logInProof_66
  calc _ ≤ C * (3 * (ρ : ℝ) + 1) ^ 2 * (4 * t ^ 24) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (t / 5) * (13 * t ^ 3) ^ 2 * (4 * t ^ 24) := by
      gcongr <;> linarith [one_le_pow₀ (n := 3) t1]
    _ = 676 / 5 * t ^ 31 := by ring
    _ ≤ t ^ 2 * t ^ 31 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 31]
    _ ≤ t ^ 60 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
theorem logLeLam_2 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.sumIffAeval i := by
  filter_upwards [R.hU S.powBoundInProof_15, R.hU S.lamLeExp] with i h h'
  exact ⟨h, h'⟩
theorem tendstoGtLam_11 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendstoGtLam_2.mono_left R.hU)

def SubmoduleCondition_8 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (k * R.matrixZMod i) ∧ S.d.D (y i) ≤ R.sumIffAeval i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem submoduleCondition_7 (h : S.IntegralIdentityLogCondition y) : S.SubmoduleCondition_8 1 y := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨c, -, hc⟩ := hρ.exists_pos
  obtain ⟨c', c0, hc'⟩ := h.height.exists_pos
  filter_upwards [hc.bound, hc'.bound, R.powIdentity_142, R.oneLeMatrixZMod, S.logLeLam_2, R.cBound_7 1, R.cBound_7 c,
    R.cBound_7 c'] with i hi hi' ⟨hJImpl, hJ'⟩ ⟨_, addBound, _⟩ ⟨_, hl⟩ t1 algebraMapIdentity_3 hcInProof_4
  refine ⟨h.fin i, (lab i).mono ?_, ?_⟩
  · rw [Real.norm_natCast, hJ', Real.norm_of_nonneg (by positivity)] at hi
    have : (ρ i : ℝ) ≤ R.matrixZMod i := hi.trans ((powBoundInProof_25 algebraMapIdentity_3 t1 (by norm_num : 2 < 3)).trans addBound)
    have : ρ i ≤ R.matrixZMod i := by exact_mod_cast this
    omega
  · rw [hJImpl, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.sumIffAeval i ^ 20)] at hi'
    calc S.d.D (y i) ≤ c' * ((S.lam i : ℝ) ^ 2 * R.sumIffAeval i ^ 20) := (le_abs_self _).trans hi'
      _ ≤ c' * (R.sumIffAeval i ^ 2 * R.sumIffAeval i ^ 20) := mul_le_mul_of_nonneg_left (by gcongr) c0.le
      _ = c' * R.sumIffAeval i ^ 22 := by ring
      _ ≤ R.sumIffAeval i ^ (22 + 1) := powBoundInProof_25 hcInProof_4 t1 (by norm_num)

theorem SubmoduleCondition_8.box (h : S.SubmoduleCondition_8 1 y) (h' : S.SubmoduleCondition_8 1 z) : S.SubmoduleCondition_8 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.oneLeMatrixZMod, R.cBound_7 3, R.cBound_7 (8 * S.c₀)]
    with i ⟨xEqZero, ly, valueEqZero_14⟩ ⟨subringInProof_8, mvPolynomialInProof_15, totalDegreeEqElim⟩ ⟨r1, _, r2⟩ t3Impl algebraMapIdentity_3
  rw [one_mul] at ly mvPolynomialInProof_15
  have t1 : (1 : ℝ) ≤ R.sumIffAeval i := by linarith
  have hOfRealEqDet : (1 : ℝ) ≤ R.matrixZMod i := by exact_mod_cast r1
  have c0 := S.hA.nonneg
  refine ⟨xEqZero.box subringInProof_8, by rw [two_mul]; exact ly.box mvPolynomialInProof_15, ?_⟩
  have main := S.d.logBound_30 (ArithmeticGaussianGeometry.CharZeroInjectiveCondition.triv _) S.hA.box one_pos hOfRealEqDet xEqZero subringInProof_8 (supportMonomialIff.2 ly)
    (supportMonomialIff.2 mvPolynomialInProof_15)
  simp only [ArakelovDegree.trivIdentity, div_one] at main
  have logLeNatAbs := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * R.matrixZMod i)).trans
      (sub_le_self _ one_pos.le))
    (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ R.matrixZMod i))
  have sq : (R.matrixZMod i : ℝ) ^ 2 ≤ 4 * R.sumIffAeval i ^ 6 := by nlinarith
  calc _ ≤ R.sumIffAeval i ^ (22 + 1) + R.sumIffAeval i ^ (22 + 1) + S.c₀ * R.matrixZMod i * (2 * R.matrixZMod i) := by linarith
    _ = 2 * R.sumIffAeval i ^ 23 + 2 * S.c₀ * (R.matrixZMod i : ℝ) ^ 2 := by ring
    _ ≤ 2 * R.sumIffAeval i ^ 23 + 8 * S.c₀ * R.sumIffAeval i ^ 6 := by nlinarith
    _ ≤ 2 * R.sumIffAeval i ^ 23 + R.sumIffAeval i ^ 23 := by gcongr; exact powBoundInProof_25 algebraMapIdentity_3 t1 (by norm_num)
    _ ≤ R.sumIffAeval i * R.sumIffAeval i ^ 23 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ R.sumIffAeval i)   23]
    _ = R.sumIffAeval i ^ (22 + 2) := by ring

theorem distLeOne_3 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (3 * R.matrixZMod i) ∧
      S.d.D (y i) ≤ R.sumIffAeval i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (z i) ∧ BinaryForms.IsIntegerStepWithin (z i) (3 * R.matrixZMod i) ∧ S.d.D (z i) ≤ R.sumIffAeval i ^ 60) :
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFiltration p.2 (y p.1 ⊞₂ z p.1)) (S.A.reduceFiltration p.2 (y p.1) ⊞₂ S.A.reduceFiltration p.2 (z p.1)) ≤ 1 := by
  refine (scalarColumnImageLeDist (ρ := fun i => 3 * R.matrixZMod i) ?_).mono fun _ hp => hp.2
  filter_upwards [h, h', R.powIdentity_142, R.oneLeMatrixZMod, R.cBound_7 6]
    with i ⟨xEqZero, ly, valueEqZero_14⟩ ⟨subringInProof_8, mvPolynomialInProof_15, totalDegreeEqElim⟩ ⟨hJImpl, _⟩ ⟨r1, _, r2⟩ powBoundInProof_10
  have t1 : (1 : ℝ) ≤ R.sumIffAeval i := by linarith
  have IdealCondition : R.J i ^ 3 = R.sumIffAeval i ^ 60 := by rw [hJImpl, ← pow_mul]
  refine ⟨xEqZero, subringInProof_8, ly, mvPolynomialInProof_15, by omega, ?_, IdealCondition ▸ valueEqZero_14, IdealCondition ▸ totalDegreeEqElim⟩
  push_cast
  calc 3 * (R.matrixZMod i : ℝ) ≤ 6 * R.sumIffAeval i ^ 3 := by linarith
    _ ≤ R.sumIffAeval i ^ 4 := powBoundInProof_25 powBoundInProof_10 t1 (by norm_num)
    _ ≤ R.sumIffAeval i ^ 20 := pow_le_pow_right₀ t1 (by norm_num)
    _ = R.J i := hJImpl.symm

theorem SubmoduleCondition_8.tendstoGtCompletion_2 (h : S.SubmoduleCondition_8 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (3 * R.matrixZMod i) ∧
    S.d.D (y i) ≤ R.sumIffAeval i ^ 60 := by
  filter_upwards [h, R.cBound_7 1] with i ⟨f, l, hD⟩ t1
  exact ⟨f, l.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem filterLeOne {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.SubmoduleCondition_8 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (massOnePoint S.A (y · i)) ∧ BinaryForms.IsIntegerStepWithin (massOnePoint S.A (y · i)) (3 * (k * R.matrixZMod i)) ∧
      S.d.D (massOnePoint S.A (y · i)) ≤ R.sumIffAeval i ^ 60) ∧
    ∀ᶠ p in R.filterPrimes, dist (S.A.reduceFiltration p.2 (massOnePoint S.A (y · p.1))) (resInProof_9 S.A p.2 fun v => S.A.reduceFiltration p.2 (y v p.1)) ≤ 1 := by
  have key : ∀ i, ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      ((∀ v, S.A.IsFiniteStepGenerated (y v i) ∧ BinaryForms.IsIntegerStepWithin (y v i) (k * R.matrixZMod i)) →
      (∀ s : Finset Nat.Primes,
        ∑ P ∈ s, err P * Real.log P ≤ logInProof_66 S.d S.c₀ (y · i) (k * R.matrixZMod i)) ∧
      ∀ P, dist (S.A.reduceFiltration P (massOnePoint S.A (y · i))) (resInProof_9 S.A P fun v => S.A.reduceFiltration P (y v i)) ^ 2 ≤
        12 * ((k * R.matrixZMod i : ℕ) : ℝ) * err P) := fun i => by
    by_cases hg : ∀ v, S.A.IsFiniteStepGenerated (y v i) ∧ BinaryForms.IsIntegerStepWithin (y v i) (k * R.matrixZMod i)
    · obtain ⟨-, -, -, err, e0, mvPolynomialSubring, mvPolynomialInProof_20⟩ := errBound_3 S.hA (fun v => (hg v).1) fun v => (hg v).2
      exact ⟨err, e0, fun _ => ⟨mvPolynomialSubring, mvPolynomialInProof_20⟩⟩
    · exact ⟨0, fun _ => le_rfl, fun h => absurd h hg⟩
  choose err e0 he using key
  have good : ∀ᶠ i in (R.U : Filter ℕ), (∀ v, S.A.IsFiniteStepGenerated (y v i) ∧ BinaryForms.IsIntegerStepWithin (y v i) (k * R.matrixZMod i)) ∧
      logInProof_66 S.d S.c₀ (y · i) (k * R.matrixZMod i) ≤ R.sumIffAeval i ^ 60 ∧
      12 * ((k * R.matrixZMod i : ℕ) : ℝ) ≤ R.sumIffAeval i ^ 40 ∧
      R.J i = R.sumIffAeval i ^ 20 ∧ 1 ≤ R.sumIffAeval i := by
    filter_upwards [Filter.eventually_all.2 h, R.oneLeMatrixZMod, R.powIdentity_142, R.cBound_7 13,
      R.cBound_7 (5 * S.c₀), R.cBound_7 48] with i hvImpl ⟨_, _, r2⟩ ⟨hJImpl, _⟩ hMaxEqBy_5 algebraMapIdentity_3 cBound_45
    have t1 : (1 : ℝ) ≤ R.sumIffAeval i := by linarith
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have hLeTransIdentity_14 : ((k * R.matrixZMod i : ℕ) : ℝ) ≤ 4 * R.sumIffAeval i ^ 3 := by
      push_cast
      nlinarith [(Nat.cast_nonneg (R.matrixZMod i) : (0 : ℝ) ≤ _), (Nat.cast_nonneg k : (0 : ℝ) ≤ _)]
    refine ⟨fun v => ⟨(hvImpl v).1, (hvImpl v).2.1⟩, powBoundInProof_603 S.hA.nonneg hMaxEqBy_5 algebraMapIdentity_3 hLeTransIdentity_14 fun v =>
      (hvImpl v).2.2.trans (pow_le_pow_right₀ t1 (by omega)), ?_, hJImpl, t1⟩
    calc 12 * ((k * R.matrixZMod i : ℕ) : ℝ) ≤ 48 * R.sumIffAeval i ^ 3 := by linarith
      _ ≤ R.sumIffAeval i ^ 4 := powBoundInProof_25 cBound_45 t1 (by norm_num)
      _ ≤ R.sumIffAeval i ^ 40 := pow_le_pow_right₀ t1 (by norm_num)
  refine ⟨good.mono fun i ⟨hg, hb, _⟩ => ?_, ?_⟩
  · obtain ⟨f, l, hD, -⟩ := errBound_3 S.hA (fun v => (hg v).1) fun v => (hg v).2
    exact ⟨f, l, hD.trans hb⟩
  have small := R.powBoundInProof_58 err (.of_forall fun i P => e0 i P) (by
    filter_upwards [good] with i ⟨hg, hb, _, hJImpl, t1⟩ s
    calc _ ≤ _ := (he i hg).1 s
      _ ≤ R.sumIffAeval i ^ 60 := hb
      _ ≤ R.sumIffAeval i ^ 80 := pow_le_pow_right₀ t1 (by norm_num)
      _ = R.J i ^ 4 := by rw [hJImpl, ← pow_mul])
  filter_upwards [small, R.tendstoFilterPrimes.eventually good] with p hp ⟨hg, _, h12, hJImpl, t1⟩
  have toPNeZero : R.sumIffAeval p.1 ≠ 0 := by positivity
  refine (sq_le_one_iff₀ dist_nonneg).1 (((he p.1 hg).2 p.2).trans ?_)
  calc 12 * ((k * R.matrixZMod p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ R.sumIffAeval p.1 ^ 40 * (1 / R.J p.1 ^ 2) :=
        mul_le_mul h12 hp (e0 _ _) (by positivity)
    _ = 1 := by rw [hJImpl, ← pow_mul]; field_simp

variable (S) in
theorem filterPrimesIdentity (c : ℝ) : (fun _ => c) =o[R.filterPrimes] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendstoGtLam_11.comp R.tendstoFilterPrimes)))
theorem isBigOOfBound {w w' : S.TorCondition} (h : ∀ᶠ p in R.filterPrimes, dist (w p) (w' p) ≤ 1) : S.CondSuccCondition w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by
    rw [one_mul, norm_one, Real.norm_of_nonneg dist_nonneg]
    exact hp)).trans_isLittleO (filterPrimesIdentity S 1)

theorem triIdentity (y : Fin 3 → S.A.M.F) : S.triImpl (y 0) (y 1) (y 2) = massOnePoint S.A y := by
  have e : ![y 0, y 1, y 2] = y := by ext v; fin_cases v <;> rfl
  unfold IndepCondition.triImpl
  rw [e]
end IndepCondition

end ArithmeticProofFramework.Ultralimits
