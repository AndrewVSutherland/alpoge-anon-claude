module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NodeModLt
public import P.GaloisGeometryBaseChange.BaseChangeData.Matrix2
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace NodeInjInjectiveNodeData

namespace AbsZpowCastZpowTheory

theorem oneLeAbsRoot (intermediateFieldFrame j o : ℕ) (hj : j < 2 * intermediateFieldFrame) (ho : o < 2 * intermediateFieldFrame) (u : ℤ) (hu : u ≠ 0) :
    |(((-1 : ℚ) ^ o * (((2 * intermediateFieldFrame - j + o - 1).choose o : ℕ) : ℚ) *
        (u : ℚ) ^ (-((2 * intermediateFieldFrame - j + o : ℕ) : ℤ)) : ℚ) : ℝ)| ≤ 4 ^ (2 * intermediateFieldFrame) := by
  have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hz : |(u : ℝ)| ^ (-((2 * intermediateFieldFrame - j + o : ℕ) : ℤ)) ≤ 1 := by
    rw [_root_.zpow_neg, _root_.zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
  have hc : (((2 * intermediateFieldFrame - j + o - 1).choose o : ℕ) : ℝ) ≤ 4 ^ (2 * intermediateFieldFrame) := by
    have h : (2 * intermediateFieldFrame - j + o - 1).choose o ≤ 4 ^ (2 * intermediateFieldFrame) :=
      calc (2 * intermediateFieldFrame - j + o - 1).choose o ≤ 2 ^ (2 * intermediateFieldFrame - j + o - 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * (2 * intermediateFieldFrame)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (2 * intermediateFieldFrame) := by rw [pow_mul]; norm_num
    exact_mod_cast h
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_zpow,
    Rat.cast_intCast]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_zpow]
  calc (((2 * intermediateFieldFrame - j + o - 1).choose o : ℕ) : ℝ) * |(u : ℝ)| ^ (-((2 * intermediateFieldFrame - j + o : ℕ) : ℤ))
      ≤ (((2 * intermediateFieldFrame - j + o - 1).choose o : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
    _ ≤ 4 ^ (2 * intermediateFieldFrame) := by rw [mul_one]; exact hc

theorem clogLeLog_2 (N : ℕ) (hN : 1 ≤ N) : ((Nat.clog 2 N : ℕ) : ℝ) + 1 ≤ 4 * Real.log (2 * N) := by
  have hl2Impl := Real.log_two_gt_d9
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hGLeLamIdentity : 0 ≤ Real.log N := Real.log_nonneg hN'
  rw [Real.log_mul (by norm_num) (by positivity)]
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1
    simp
    linarith
  · have hc := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := N) (by omega)
    rw [Nat.pred_eq_sub_one] at hc
    have differentiableOnEqExp : (((Nat.clog 2 N - 1 : ℕ) : ℝ)) * Real.log 2 < Real.log N := by
      have h2 : ((2 : ℝ) ^ (Nat.clog 2 N - 1)) < N := by exact_mod_cast hc
      have h3 := Real.log_lt_log (by positivity) h2
      rwa [Real.log_pow] at h3
    have hcle : ((Nat.clog 2 N : ℕ) : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) + 1 := by
      have : Nat.clog 2 N ≤ (Nat.clog 2 N - 1) + 1 := by omega
      exact_mod_cast this
    have hp : (0 : ℝ) ≤ ((Nat.clog 2 N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hl2Impl) hp]

theorem logBound_25 (N : ℕ) (hN : 1 ≤ N) : lamBinEntropy (N + N) ≤ 4 * N * Real.log (2 * N) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold lamBinEntropy
  push_cast
  have h2 : Real.log (2 * ((N : ℝ) + N)) = Real.log 2 + Real.log (2 * N) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have h3 : Real.log 2 ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ N)]

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def matrixInProof_702 (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.intermediateFieldFrame)) × Unit) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℚ :=
  Matrix.of fun p fIff => F.evalDistinctElim a c p.1 fIff

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

theorem arithmeticActionIdentity_143 (a : ℕ) (c : Fin k) (n : ℕ) (x : Fin (2 * F.intermediateFieldFrame) × Fin k → W)
    (m : Fin (k * (2 * F.intermediateFieldFrame))) :
    arithmeticAction W (F.matrixInProof_456 a c n) x m = if (m : ℕ) < n then arithmeticAction W (F.evalDistinctElim a c) x m else 0 := by
  rw [arithmeticActionEqSum]
  split_ifs with h
  · rw [arithmeticActionEqSum]; simp [matrixInProof_456, h]
  · simp [matrixInProof_456, h]

theorem arithmeticActionIdentity_147 (a : ℕ) (c : Fin k) (x : Fin (2 * F.intermediateFieldFrame) × Fin k → W)
    (p : Fin (k * (2 * F.intermediateFieldFrame)) × Unit) : arithmeticAction W (matrixInProof_702 F a c) x p = arithmeticAction W (F.evalDistinctElim a c) x p.1 := by
  simp [arithmeticActionEqSum, matrixInProof_702]

theorem arithmeticActionIdentity_165 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.intermediateFieldFrame))) (x : Fin (2 * F.intermediateFieldFrame) × Fin k → W)
    (u : Unit) : arithmeticAction W (F.matrixInProof_372 a c n) x u = arithmeticAction W (F.evalDistinctElim a c) x n := by
  simp [arithmeticActionEqSum, matrixInProof_372]

theorem arithmeticActionIdentity_139 {m : ℕ} (n : ℕ) (y : Fin m × Unit → W) (p : Fin m × Unit) :
    arithmeticAction W (Matrix.of fun p q : Fin m × Unit => if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) y p =
      if (p.1 : ℕ) < n then y p else 0 := by
  rw [arithmeticActionEqSum]
  split_ifs with h <;> simp [h]

theorem submoduleSystemIdentity_61 (a : ℕ) (c : Fin k) (n : ℕ) :
    SubmoduleSystem.Sub.comap (F.matrixInProof_456 a c n) (⊥ : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame)))) =
      SubmoduleSystem.Sub.comap (matrixInProof_702 F a c) (SubmoduleSystem.Sub.comap (Matrix.of fun p q : Fin (k * (2 * F.intermediateFieldFrame)) × Unit =>
        if p = q ∧ (p.1 : ℕ) < n then (1 : ℚ) else 0) ⊥) := by
  ext x
  simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, funext_iff, Pi.zero_apply,
    arithmeticActionIdentity_143, arithmeticActionIdentity_139, arithmeticActionIdentity_147]
  constructor
  · intro h p
    exact h p.1
  · intro h m
    exact h (m, ())

theorem submoduleSystemIdentity_52 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.intermediateFieldFrame))) :
    SubmoduleSystem.Sub.comap (F.matrixInProof_456 a c ((n : ℕ) + 1)) (⊥ : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame)))) =
      SubmoduleSystem.Sub.comap (F.matrixInProof_456 a c n) ⊥ ⊓ SubmoduleSystem.Sub.comap (F.matrixInProof_372 a c n) (⊥ : A.M.Sub Unit) := by
  ext x
  simp only [SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot,
    funext_iff, Pi.zero_apply, arithmeticActionIdentity_143, arithmeticActionIdentity_165, forall_const]
  constructor
  · intro h
    refine ⟨fun m => ?_, ?_⟩
    · have hm := h m
      by_cases h1 : (m : ℕ) < n
      · rw [if_pos (by omega)] at hm
        rw [if_pos h1]
        exact hm
      · rw [if_neg h1]
    · have hm := h n
      rwa [if_pos (by omega)] at hm
  · rintro ⟨h, hn⟩ m
    by_cases h1 : (m : ℕ) < n + 1
    · rw [if_pos h1]
      by_cases h2 : (m : ℕ) < n
      · have hm := h m
        rwa [if_pos h2] at hm
      · have hmn : m = n := Fin.ext (by omega)
        rw [hmn]
        exact hn
    · rw [if_neg h1]

theorem matrixEqZero_135 (a : ℕ) (c : Fin k) : F.matrixInProof_456 a c 0 = 0 := by
  ext m fIff
  simp [matrixInProof_456]

theorem submoduleIdentity_259 (a : ℕ) (c : Fin k) : F.submoduleInProof_106 a c 0 = F.S := by
  simp [submoduleInProof_106, matrixEqZero_135, SubmoduleSystem.Sub.comapSubmoduleEqTop]

theorem submoduleIdentity_263 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.intermediateFieldFrame))) :
    F.submoduleInProof_106 a c ((n : ℕ) + 1) = F.submoduleInProof_106 a c n ⊓ SubmoduleSystem.Sub.comap (F.matrixInProof_372 a c n) (⊥ : A.M.Sub Unit) := by
  simp only [submoduleInProof_106]
  rw [submoduleSystemIdentity_52, inf_assoc]

theorem submoduleEqMatrix_7 (a : ℕ) (c : Fin k) (n : ℕ) :
    (F.submoduleInProof_106 a c n).map (matrixInProof_702 F a c) = subInProof_134 (F.S.map (matrixInProof_702 F a c)) n := by
  unfold subInProof_134
  simp only [submoduleInProof_106]
  rw [submoduleSystemIdentity_61, SubmoduleSystem.Sub.comapSubmoduleIdentity_2]

theorem submoduleEqBot_3 (a : ℕ) (c : Fin k) :
    ((F.submoduleInProof_106 a c (k * (2 * F.intermediateFieldFrame))).map (matrixInProof_702 F a c) : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame)) × Unit)) = ⊥ := by
  rw [submoduleEqMatrix_7]
  unfold subInProof_134
  have h : SubmoduleSystem.Sub.comap (Matrix.of fun p q : Fin (k * (2 * F.intermediateFieldFrame)) × Unit =>
      if p = q ∧ (p.1 : ℕ) < k * (2 * F.intermediateFieldFrame) then (1 : ℚ) else 0)
        (⊥ : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame)) × Unit)) = ⊥ := by
    ext y
    simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, funext_iff, Pi.zero_apply, arithmeticActionIdentity_139]
    simp
  rw [h, inf_bot_eq]

theorem matrixInProof_839 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.intermediateFieldFrame))) :
    matrixInProof_488 (κ := Unit) n * matrixInProof_702 F a c = F.matrixInProof_372 a c n := by
  ext u fIff
  simp [matrixInProof_488, matrixInProof_702, matrixInProof_372, Matrix.mul_apply]

theorem matrixInProof_778 (a : ℕ) (c : Fin k) (h : StepLogCondition_2 (F.evalDistinctElim a c) (4 ^ (2 * F.intermediateFieldFrame))) :
    StepLogCondition_2 (matrixInProof_702 F a c) (4 ^ (2 * F.intermediateFieldFrame)) := fun p fIff => by
  simpa [matrixInProof_702] using h p.1 fIff

theorem unfoldSubmoduleSystem_3 : A.IsStepGenerated F.S := by
  unfold S mulEqPrime
  exact submoduleSystemSub_3 fun v => submoduleSystem fun i => (F.E.fin v).2 _

end AbsZpowCastZpowTheory

theorem fIffDivLtIffLtMul {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k) {a : ℕ} (ha : 1 ≤ a)
    (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) : StepLogCondition_2 (F.evalDistinctElim a c) (4 ^ (2 * F.intermediateFieldFrame)) := by
  intro n fIff
  have hn : (n : ℕ) / k < 2 * F.intermediateFieldFrame :=
    (Nat.div_lt_iff_lt_mul (by have := F.two_le; omega)).2 (lt_of_lt_of_eq n.2 (Nat.mul_comm _ _))
  have h := AbsZpowCastZpowTheory.oneLeAbsRoot F.intermediateFieldFrame fIff.1 ((n : ℕ) / k) fIff.1.2 hn _ (hu (F.mvPolynomialNeZero_3 c n) fIff.2)
  exact h

theorem degLeLog : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (F : NodeInjInjectiveNodeData A k) (a : ℕ),
    1 ≤ a → (∀ w v, F.u a w v ≠ 0) → ∀ c : Fin k,
      d.deg F.S - ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), d.deg ((F.submoduleInProof_106 a c n).map (F.matrixInProof_372 a c n) : A.M.Sub Unit) +
          ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), tor d (F.submoduleInProof_106 a c n) (F.matrixInProof_372 a c n) ≤
        k * (2 * F.intermediateFieldFrame : ℕ) ^ 2 * Real.log 4 +
          C * (k * (2 * F.intermediateFieldFrame) : ℕ) * Real.log (2 * (k * (2 * F.intermediateFieldFrame) : ℕ)) := by
  obtain ⟨C0, hC0Impl⟩ := subLeCard_8
  refine ⟨8 + 4 * max C0 0, ?_⟩
  intro A d k F a ha hu c
  have hS := AbsZpowCastZpowTheory.unfoldSubmoduleSystem_3 F
  have hSn : ∀ n : ℕ, A.IsStepGenerated (F.submoduleInProof_106 a c n) := fun n => submoduleSystemInf hS (comapSubmoduleSub _ subInProof_21)
  have hper : ∀ n : Fin (k * (2 * F.intermediateFieldFrame)), tor d (F.submoduleInProof_106 a c n) (F.matrixInProof_372 a c n) =
      (d.rationalMapDegreeDefect (F.submoduleInProof_106 a c n) (AbsZpowCastZpowTheory.matrixInProof_702 F a c) -
          d.rationalMapDegreeDefect (F.submoduleInProof_106 a c ((n : ℕ) + 1)) (AbsZpowCastZpowTheory.matrixInProof_702 F a c)) +
        d.rationalMapDegreeDefect (subInProof_134 (F.S.map (AbsZpowCastZpowTheory.matrixInProof_702 F a c)) n) (matrixInProof_488 (κ := Unit) n) +
        (d.deg (F.submoduleInProof_106 a c ((n : ℕ) + 1)) - d.deg (F.submoduleInProof_106 a c n)) +
        d.deg ((F.submoduleInProof_106 a c n).map (F.matrixInProof_372 a c n) : A.M.Sub Unit) := by
    intro n
    have hmul := d.submoduleSystemEqSub_2 (hSn n) (matrixInProof_488 (κ := Unit) n) (AbsZpowCastZpowTheory.matrixInProof_702 F a c)
    rw [AbsZpowCastZpowTheory.matrixInProof_839, ← AbsZpowCastZpowTheory.submoduleIdentity_263, AbsZpowCastZpowTheory.submoduleEqMatrix_7] at hmul
    simp only [tor]
    rw [← AbsZpowCastZpowTheory.submoduleIdentity_263]
    linarith
  rw [Finset.sum_congr rfl fun n _ => hper n]
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (d.rationalMapDegreeDefect (F.submoduleInProof_106 a c n) (AbsZpowCastZpowTheory.matrixInProof_702 F a c) -
      d.rationalMapDegreeDefect (F.submoduleInProof_106 a c ((n : ℕ) + 1)) (AbsZpowCastZpowTheory.matrixInProof_702 F a c)) =
      d.rationalMapDegreeDefect (F.submoduleInProof_106 a c 0) (AbsZpowCastZpowTheory.matrixInProof_702 F a c) -
        d.rationalMapDegreeDefect (F.submoduleInProof_106 a c (k * (2 * F.intermediateFieldFrame))) (AbsZpowCastZpowTheory.matrixInProof_702 F a c) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.rationalMapDegreeDefect (F.submoduleInProof_106 a c m) (AbsZpowCastZpowTheory.matrixInProof_702 F a c) -
      d.rationalMapDegreeDefect (F.submoduleInProof_106 a c (m + 1)) (AbsZpowCastZpowTheory.matrixInProof_702 F a c)) _).trans
      (Finset.sum_range_sub' (fun m => d.rationalMapDegreeDefect (F.submoduleInProof_106 a c m) (AbsZpowCastZpowTheory.matrixInProof_702 F a c)) _)
  have e2 : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), (d.deg (F.submoduleInProof_106 a c ((n : ℕ) + 1)) - d.deg (F.submoduleInProof_106 a c n)) =
      d.deg (F.submoduleInProof_106 a c (k * (2 * F.intermediateFieldFrame))) - d.deg (F.submoduleInProof_106 a c 0) :=
    (Fin.sum_univ_eq_sum_range (fun m => d.deg (F.submoduleInProof_106 a c (m + 1)) - d.deg (F.submoduleInProof_106 a c m)) _).trans
      (Finset.sum_range_sub (fun m => d.deg (F.submoduleInProof_106 a c m)) _)
  have e3Impl : ∑ n : Fin (k * (2 * F.intermediateFieldFrame)), d.rationalMapDegreeDefect (subInProof_134 (F.S.map (AbsZpowCastZpowTheory.matrixInProof_702 F a c)) n)
      (matrixInProof_488 (κ := Unit) n) = matrixInProof_477 d (F.S.map (AbsZpowCastZpowTheory.matrixInProof_702 F a c)) := rfl
  rw [e1, e2, e3Impl, AbsZpowCastZpowTheory.submoduleIdentity_259]
  have h0 : d.rationalMapDegreeDefect (F.submoduleInProof_106 a c (k * (2 * F.intermediateFieldFrame))) (AbsZpowCastZpowTheory.matrixInProof_702 F a c) = 0 :=
    d.valueEqZero_62 (hSn _) (AbsZpowCastZpowTheory.submoduleEqBot_3 F a c)
  have hlast : d.deg (F.submoduleInProof_106 a c (k * (2 * F.intermediateFieldFrame))) ≤ 0 := d.nonpos _ (hSn _)
  have hnorm := AbsZpowCastZpowTheory.matrixInProof_778 F a c (fIffDivLtIffLtMul F ha hu c)
  have hV := d.logCardLe hS (by positivity : (0 : ℝ) < 4 ^ (2 * F.intermediateFieldFrame)) hnorm
  have hcard : Fintype.card (Fin (2 * F.intermediateFieldFrame) × Fin k) + Fintype.card (Fin (k * (2 * F.intermediateFieldFrame)) × Unit) =
      k * (2 * F.intermediateFieldFrame) + k * (2 * F.intermediateFieldFrame) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    ring
  rw [hcard] at hV
  have hlg : FiniteMassSubmoduleSystem.rank (M := A.M) (F.S.map (AbsZpowCastZpowTheory.matrixInProof_702 F a c) :
      A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame)) × Unit)) ≤ ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) := by
    calc FiniteMassSubmoduleSystem.rank (M := A.M) (F.S.map (AbsZpowCastZpowTheory.matrixInProof_702 F a c) : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame)) × Unit))
        ≤ FiniteMassSubmoduleSystem.rank (M := A.M) (⊤ : A.M.Sub (Fin (k * (2 * F.intermediateFieldFrame)) × Unit)) :=
          FiniteMassSubmoduleSystem.strictMono_rank.monotone le_top
      _ = ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) := by
          rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass]
          simp
  have hLogEqBy_4 : 0 ≤ Real.log ((4 : ℝ) ^ (2 * F.intermediateFieldFrame)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hV' : d.rationalMapDegreeDefect F.S (AbsZpowCastZpowTheory.matrixInProof_702 F a c) ≤
      k * (2 * F.intermediateFieldFrame : ℕ) ^ 2 * Real.log 4 + 2 * lamBinEntropy (k * (2 * F.intermediateFieldFrame) + k * (2 * F.intermediateFieldFrame)) := by
    have h1 := mul_le_mul_of_nonneg_right hlg hLogEqBy_4
    have h2 : ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) * Real.log ((4 : ℝ) ^ (2 * F.intermediateFieldFrame)) =
        k * (2 * F.intermediateFieldFrame : ℕ) ^ 2 * Real.log 4 := by
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hΦ := hC0Impl A d Unit (k * (2 * F.intermediateFieldFrame)) (F.S.map (AbsZpowCastZpowTheory.matrixInProof_702 F a c)) (subInProof_16 _ hS)
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hΦ
  have hN1 : 1 ≤ k * (2 * F.intermediateFieldFrame) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.hOneBound_6; omega)
  have hLogBound : (0 : ℝ) ≤ ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hclImpl := AbsZpowCastZpowTheory.clogLeLog_2 (k * (2 * F.intermediateFieldFrame)) hN1
  have hmgImpl := AbsZpowCastZpowTheory.logBound_25 (k * (2 * F.intermediateFieldFrame)) hN1
  have hcl0 : (0 : ℝ) ≤ ((Nat.clog 2 (k * (2 * F.intermediateFieldFrame)) : ℕ) : ℝ) + 1 := by positivity
  have latticeInProof_18 : matrixInProof_477 d (F.S.map (AbsZpowCastZpowTheory.matrixInProof_702 F a c)) ≤
      max C0 0 * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ))) := by
    calc matrixInProof_477 d (F.S.map (AbsZpowCastZpowTheory.matrixInProof_702 F a c))
        ≤ C0 * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.intermediateFieldFrame)) : ℕ) : ℝ) + 1) := hΦ
      _ ≤ max C0 0 * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) * (((Nat.clog 2 (k * (2 * F.intermediateFieldFrame)) : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hLogBound) hcl0
      _ ≤ _ := mul_le_mul_of_nonneg_left hclImpl (mul_nonneg (le_max_right _ _) hLogBound)
  have hfin : (8 + 4 * max C0 0) * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) *
      Real.log (2 * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ)) =
      2 * (4 * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) * Real.log (2 * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ))) +
        max C0 0 * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ) * (4 * Real.log (2 * ((k * (2 * F.intermediateFieldFrame) : ℕ) : ℝ))) := by
    ring
  rw [hfin]
  linarith

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
