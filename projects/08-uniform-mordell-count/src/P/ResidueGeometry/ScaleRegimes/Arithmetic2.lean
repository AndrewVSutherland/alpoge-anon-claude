module
public import P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
public import P.ResidueGeometry.TowerStepDistances.SubmoduleBound3
import P.ResidueGeometry.ScaleRegimes.AntiLam
public import P.ResidueGeometry.ScaleRegimes.SitesLam2
public import P.ResidueGeometry.ScaleRegimes.AntiLam2
public import P.ResidueGeometry.ScaleRegimes.HbaseHr

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.Arithmetic.ScaleRegime.subringMembershipBound (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] [Arithmetic.ScaleRegime.Bd (C₁ : ℝ)] [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic_2 : κ + 6 ≤ Arithmetic.ScaleRegime.subringInProof.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) (z / 2 + s.logSubIff n C₀) ε₁ D₁ →
    Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expSubIff z)) ε₂ D₂ →
    (Arithmetic.ScaleRegime.kkImpl s) κ * (ε₁ + ε₂) ≤ √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / (16 * √n * √(Arithmetic.ScaleRegime.sumIffAeval s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j (α - 1 / (Arithmetic.ScaleRegime.kkImpl s) κ)) z
      (ε₁ + ε₂ + 2 * (Arithmetic.ScaleRegime.subringMembership s) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / (Arithmetic.ScaleRegime.kkImpl s) κ + (Arithmetic.ScaleRegime.erImpl s) (κ + 5))
      (D₁ + D₂ + (Arithmetic.ScaleRegime.valuationIdentity_5 s) * Real.log (expSubIff z) + s.lam ^ C')) := by
  obtain ⟨C', hArithmetic_2, h⟩ := Arithmetic.ScaleRegime.adjoinIdentity_2 (n := n) hA h₀ C₁ κ (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h,
    Arithmetic.ScaleRegime.powBoundInProof_99 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j ((Arithmetic.ScaleRegime.kkImpl s) κ) hj h₁ h₂
omit hA in
theorem _root_.Arithmetic.ScaleRegime.zLeLam {j a c : ℕ} (hj : j ≤ n) (h : Arithmetic.ScaleRegime.SubIffFamCondition_3 d n C₀ j (a + 1) c) (hA : NumberFieldAlgebraMapCondition d C)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] (hAddLeArithmetic_2 : a + 2 ≤ Arithmetic.ScaleRegime.subringInProof.al) : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2,
    ∀ (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (z : ℝ), s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ →
    Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G j) z ((Arithmetic.ScaleRegime.erImpl s) a) (s.lam ^ c) := by
  filter_upwards [h,
    Arithmetic.ScaleRegime.injectiveIdentity_2 (n := n) hA h₀,
    Arithmetic.ScaleRegime.arithmeticSubIff_7 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.powBoundInProof_19 2 0 a (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.mulBoundInProof_7 1 (a + 1) (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.antitoneStrictBound,
    Arithmetic.ScaleRegime.evalEqDep 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))]
    with s h htrImpl mulEqCard ⟨hΔ, _, hbase⟩ torsionPoints_2 hti ⟨pos, _⟩ ht hJImpl 𝒮 z hz hz'
  clear hAddLeArithmetic_2
  have hL := submoduleInProof_83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJImpl])) (one_le_pow₀ hJImpl)) hbase
  have size : Real.exp z ≤ s.logHeightLeFinrank_2 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algebraMapIdentity n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (mulEqCard z _ hz hL) fun ω => (submoduleLeExp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at torsionPoints_2
  exact htrImpl 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflSubmoduleMatrix j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem _root_.Arithmetic.ScaleRegime.fgDefMapSpanGt (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] [Arithmetic.ScaleRegime.Bd (C₀ : ℝ)] [Arithmetic.ScaleRegime.Bd (C₁ : ℝ)] [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic_2 : a' + 10 ≤ Arithmetic.ScaleRegime.subringInProof.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ Arithmetic.ScaleRegime.subringInProof.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    Arithmetic.ScaleRegime.SubIffFamCondition_3 d n C₀ (j + 1) a c → Arithmetic.ScaleRegime.SubIffFamCondition_4 d n C₀ C₁ j a c → Arithmetic.ScaleRegime.SubIffFamCondition_4 d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c hAddLeArithmetic => ?_⟩
  obtain ⟨c', hArithmetic_2, xRepInProof_3⟩ := Arithmetic.ScaleRegime.subringMembershipBound (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  obtain ⟨M, hArithmeticLogBound, hM⟩ := Arithmetic.ScaleRegime.rLeLam n h₀ C₁ c c' (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun hT0Impl hT => ?_⟩
  filter_upwards [xRepInProof_3,
    hM,
    hT,
    Arithmetic.ScaleRegime.zLeLam (n := n) h₀ hj hT0Impl hA (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.mulLePow_17 C₁,
    Arithmetic.ScaleRegime.powBoundInProof_99 (κ := a' + 3) (by omega),
    Arithmetic.ScaleRegime.addLeMul (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    Arithmetic.ScaleRegime.rLeAdd a',
    Arithmetic.ScaleRegime.lamNonneg,
    Arithmetic.ScaleRegime.arithmeticSubIff_2,
    Arithmetic.ScaleRegime.antitoneStrictBound,
    Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.lamBound_2]
    with s xRepInProof_3 ⟨hB, hM⟩ hT hbase primeCondition_24 ⟨_, hk, hk'⟩ hstepImpl hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htlImpl, _⟩ 𝒮 z hz hzJ
  clear hAddLeArithmetic_2 hAddLeArithmetic hArithmetic_2 hArithmeticLogBound
  change 0 ≤ (Arithmetic.ScaleRegime.valuationIdentity_5 s) at σ
  change (Arithmetic.ScaleRegime.sumIffAeval s) ^ (a' + 3) ≤ (Arithmetic.ScaleRegime.kkImpl s) (a' + 3) at hk
  change ((Arithmetic.ScaleRegime.kkImpl s) (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := ((Arithmetic.ScaleRegime.kkImpl s) (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * (Arithmetic.ScaleRegime.sumIffAeval s)⌋₊, (r : ℝ) ≤ 5 * (Arithmetic.ScaleRegime.sumIffAeval s) := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpowImpl : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ (Arithmetic.ScaleRegime.valuationIdentity_5 s) * (n * (s.logSubIff n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ (Arithmetic.ScaleRegime.erImpl s) (a' + 3 + 6) + 2 * (Arithmetic.ScaleRegime.subringMembership s) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) / k + (Arithmetic.ScaleRegime.erImpl s) (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => Arithmetic.ScaleRegime.IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) z (Arithmetic.ScaleRegime.oneInProof s (a' + 3) k r)
    ((Arithmetic.ScaleRegime.valuationIdentity_5 s) * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSubIff n C₀ ≤ z → z ≤ 30 * s.logSubIff n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, TranscendentalAevalCondition.addIdentity_35]
    refine Arithmetic.ScaleRegime.arithmeticInProof_23 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ (Arithmetic.ScaleRegime.valuationIdentity_5 s) * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpowImpl c', mul_nonneg r.cast_nonneg (hpowImpl M)]
  have step : ∀ r < ⌊5 * (Arithmetic.ScaleRegime.sumIffAeval s)⌋₊, ∀ α z, 30 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSubIff n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := TranscendentalAevalCondition.oneLeLog (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expSubIff z) := Real.log_natCast_nonneg _
    have mulMemOfReal := (hend k r hk r.cast_nonneg hr').1
    have hPowBound_75 := (hM j (z - Real.log (expSubIff z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine Arithmetic.ScaleRegime.arithmeticInProof_23 (xRepInProof_3 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstepImpl k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpowImpl c'])) (le_of_eq ?_) ?_
    · simp only [Arithmetic.ScaleRegime.oneInProof, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (TranscendentalAevalCondition.addBound_51 (Δ := s.logSubIff n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := TranscendentalAevalCondition.mulBoundInProof_20 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (primeCondition_24.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨mulMemOfReal, fin⟩ := hend k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * (Arithmetic.ScaleRegime.sumIffAeval s)⌋₊ * (1 / k) * √(windowMass (Arithmetic.ScaleRegime.subringMembership s)) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, EvalGtNcardCondition.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := TranscendentalAevalCondition.distEqMul (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).distIdentity_8] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem _root_.Arithmetic.ScaleRegime.arithmeticInProof_30 (C₁ : ℝ) (a : ℕ) : Arithmetic.ScaleRegime.SubIffFamCondition_4 d n C₀ C₁ 0 a 0 := by
  filter_upwards [Arithmetic.ScaleRegime.antitoneStrictBound,
    Arithmetic.ScaleRegime.evalEqDep 0 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aevalIff hA).mono (by linarith) (by simp), EvalGtNcardCondition.filterCondition (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.valueEqZero_21 E hE.1, LamDenseIsDenseLamData.valueEqZero_31]
  exact ((resIdentity_2 p.1 0).2.trans valueEqZero_8).trans_le (pos a).le
end ArithmeticProofFramework.ResidueGeometry
