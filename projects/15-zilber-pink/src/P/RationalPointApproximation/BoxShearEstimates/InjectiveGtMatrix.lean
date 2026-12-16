module

public import P.RationalPointApproximation.StepIntegrals.PolynomialIffLeLam
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (NumberFieldAlgebraMapCondition StepCondition IsRat EvalGtNcardCondition subEqOne pairwiseNeOnePoint)
export _root_.ArithmeticProofFramework.ResidueGeometry (onePointIdentity_5 onePointNeZero sumLeData lowDigits distBound_3 resIdentity_2)
export _root_.ArithmeticProofFramework.ResidueGeometry (stepConditionRes)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsRat
export _root_.ArithmeticProofFramework.ResidueGeometry.IsRat (isMaximalIffAlgebraMap)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsRat
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
export _root_.ArithmeticProofFramework.ResidueGeometry.Sc (tiImpl)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Lift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
section Data
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
def supportMonomialData_5 (hc : Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ) : BinaryForms.Data M 3 where
  g v := BinaryForms.toZeroMatrix (((toNNRealSubmodule v : ℤ) : K) : OnePoint K)
  det _ := onePointNeZero _
  pairwise_point_ne := pairwiseNeOnePoint hc
  z := z
  R _ := ρ
  int := h
variable {hc : Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ}
  {h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ}
theorem mulIdentity_505 : (supportMonomialData_5 hc z ρ h).sumR = 3 * ρ := by
  simp [BinaryForms.Data.sumR, supportMonomialData_5]
def matrixInProof_228 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(toNNRealSubmodule v : ℤ); 0, 1]
theorem matrixIdentity_403 (v : Fin 3) : (supportMonomialData_5 hc z ρ h).g v = intMatrixCast K (matrixInProof_228 v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [supportMonomialData_5, matrixInProof_228, onePointIdentity_5, intMatrixCast]
theorem matrixLeOne (v : Fin 3) : maxEntryNatAbs (matrixInProof_228 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixInProof_228, toNNRealSubmodule]
theorem valueNeZero_174 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]
theorem supportMonomialData_6 (h6Impl : ∀ v, ((6 - toNNRealSubmodule v : ℤ) : K) ≠ 0) :
    (supportMonomialData_5 hc z ρ h).subalgebraMvPolynomial (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨valueNeZero_174, fun v => by simpa [BinaryForms.Data.natDegreeNeEval, supportMonomialData_5, onePointIdentity_5, sub_eq_add_neg] using h6Impl v⟩
theorem leBotIffLtCeil {y : M.F} (h : BinaryForms.IsIntegerStepWithin y ρ) : StepCondition y ρ := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have lt : (ρ : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h.1 a, ← h.2.2]
  exact y.anti (by exact_mod_cast lt)
theorem sumBound_83 [Infinite K] (hM : M.mass = 1) {p : K × K} (hp : p ≠ 0) :
    radius ((supportMonomialData_5 hc z ρ h).saturatedFiltration.fiber p) ≤ ∑ v, radius (z v) := by
  have revInProof_3 : BinaryForms.IsIntegerStepWithin (0 : M.F) 0 :=
    ⟨fun a => by simp [L2Filtration.stepEqBot, Int.ceil_le], by simp [L2Filtration.stepEqBot],
      by simp [L2Filtration.stepEqBot]⟩
  let D₀ : BinaryForms.Data M 3 := { supportMonomialData_5 hc z ρ h with
    z := fun _ => 0, R := fun _ => 0, int := fun _ => revInProof_3 }
  obtain ⟨e, top, bot⟩ : BinaryForms.IsIntegerStepWithin (D₀.saturatedFiltration.fiber p) 0 := by
    simpa [BinaryForms.Data.sumR, D₀] using D₀.onePointInfty hp
  simp only [Nat.cast_zero, neg_zero, zero_add] at top bot
  have zero : D₀.saturatedFiltration.fiber p = 0 := L2Filtration.ext <| funext fun a => by
    rw [L2Filtration.stepEqBot]
    split_ifs with ha
    · exact top_le_iff.1 (top ▸ (D₀.saturatedFiltration.fiber p).anti ha)
    · have : (0 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast not_le.1 ha)
      rw [e a]
      have one : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ ⌈a⌉ by omega)
      exact le_bot_iff.1 (bot ▸ (D₀.saturatedFiltration.fiber p).anti one)
  have evalBoundInProof := BinaryForms.distBound_11 (supportMonomialData_5 hc z ρ h) D₀ rfl p hp
  rw [zero] at evalBoundInProof
  simpa [radius, D₀, supportMonomialData_5] using evalBoundInProof
end Data
theorem distIdentity_7 {L : Type*} [CompleteRankLattice L] (hL : totalRank L = 1) (x : L2Filtration L) :
    dist x.shiftByNegFirstMoment x = |x.firstMoment| := by
  have sq := L2Filtration.distIdentity_12 hL x.shiftByNegFirstMoment x
  rw [L2Filtration.midEq hL, dist_self, L2Filtration.valueEqZero_13 hL] at sq
  rw [← Real.sqrt_sq dist_nonneg, sq]
  simp [Real.sqrt_sq_eq_abs]
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}
theorem resIdentity_6 (P) (y : A.M.F) : A.reduceFiltration P y.shiftByNegFirstMoment = (A.reduceFiltration P y).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, (resIdentity_2 P y).1]; rfl
theorem injectiveGt_12 : Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : ℚ) := by
  intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [toNNRealSubmodule] at e
theorem subNeZero_4 (v : Fin 3) : ((6 - toNNRealSubmodule v : ℤ) : ℚ) ≠ 0 := by
  fin_cases v <;> norm_num [toNNRealSubmodule]
theorem subNeZero_5 (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) :
    ((6 - toNNRealSubmodule v : ℤ) : AlgebraicClosureZMod P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) P.1]
  have pos : (0 : ℤ) < 6 - toNNRealSubmodule v := by fin_cases v <;> simp [toNNRealSubmodule]
  exact fun d => by have := Int.le_of_dvd pos d; omega
def injectiveGtMatrix (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ) (fin : ∀ v, A.IsFiniteStepGenerated (z v)) :
    ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A 3 :=
  ⟨supportMonomialData_5 injectiveGt_12 z ρ h, matrixInProof_228, matrixIdentity_403, fun v => by simp [matrixInProof_228], fin, 3, matrixLeOne⟩
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ) (fin : ∀ v, A.IsFiniteStepGenerated (z v))
theorem finEqMul : (injectiveGtMatrix z ρ h fin).sumR = 3 * ρ := mulIdentity_505 (hc := injectiveGt_12)
theorem finInProof_12 : (injectiveGtMatrix z ρ h fin).subalgebraMvPolynomial (atTopElim (6, 1)) := supportMonomialData_6 (hc := injectiveGt_12) subNeZero_4
theorem stepConditionEqFin : StepCondition ((injectiveGtMatrix z ρ h fin).ringHomBound (atTopElim (6, 1))) (3 * ρ : ℕ) ∧
    ((injectiveGtMatrix z ρ h fin).ringHomBound (atTopElim (6, 1))).firstMoment = ∑ v, (z v).firstMoment ∧
    radius ((injectiveGtMatrix z ρ h fin).ringHomBound (atTopElim (6, 1))) ≤ ∑ v, radius (z v) := by
  have off := finInProof_12 h fin
  rw [← (injectiveGtMatrix z ρ h fin).stepIdentityUnusedVariablesEq off]
  have range := leBotIffLtCeil ((injectiveGtMatrix z ρ h fin).onePointInfty off.1)
  rw [finEqMul] at range
  exact ⟨range, (injectiveGtMatrix z ρ h fin).sumIdentity_3 off.1, sumBound_83 (hc := injectiveGt_12) A.mass off.1⟩
end Exact
theorem finLeSum_2 (hA : NumberFieldAlgebraMapCondition d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ)
    (fin : ∀ v, A.IsFiniteStepGenerated (z v)) {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((injectiveGtMatrix z ρ h fin).ringHomBound (atTopElim (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have law := hA.clsInProof (injectiveGtMatrix z ρ h fin) (6, 1) isCoprime_one_right (finInProof_12 h fin)
  have H : ((injectiveGtMatrix z ρ h fin).H : ℝ) = 3 := by simp [injectiveGtMatrix]
  rw [H, finEqMul, show ht (6, 1) = Real.log 6 by simp [ht]] at law
  push_cast at law hr
  have addLePow_2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
  have lx := Real.log_le_self (show (0 : ℝ) ≤ 2 * 3 * (3 * ρ) by positivity)
  have sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * ρ) hr 2
  have addBound : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have t1 : (3 * ρ : ℝ) ^ 2 * Real.log 6 ≤ 6 * r ^ 3 := by
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)]
  have t2 : (3 * ρ : ℝ) ^ 2 * Real.log (2 * 3 * (3 * ρ)) ≤ 6 * r ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left lx (sq_nonneg (3 * ρ : ℝ))]
  have t3Impl := mul_le_mul_of_nonneg_left t2 hA.nonneg
  have logDetEqMax : ∑ v, d.D ((injectiveGtMatrix z ρ h fin).z v) = ∑ v, d.D (z v) := rfl
  linarith
private theorem injectiveGt_13 (P : Nat.Primes) (hP : 7 ≤ P.1) :
    Function.Injective fun i => ((toNNRealSubmodule i : ℤ) : AlgebraicClosureZMod P) := fun i j e => by
  have d : ((toNNRealSubmodule i - toNNRealSubmodule j : ℤ) : AlgebraicClosureZMod P) = 0 := by rw [Int.cast_sub, sub_eq_zero]; exact e
  rw [CharP.intCast_eq_zero_iff (AlgebraicClosureZMod P) P.1] at d
  have b : ∀ i, toNNRealSubmodule i ≤ 3 := by decide
  have := Int.eq_zero_of_abs_lt_dvd d (by have := b i; have := b j; rw [abs_lt]; omega)
  exact (by decide : Function.Injective toNNRealSubmodule) (by omega)
theorem finIdentity (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ}
    (h : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ) (fin : ∀ v, A.IsFiniteStepGenerated (z v)) :
    ∃ E' : BinaryForms.Data (A.res P).M 3, (injectiveGtMatrix z ρ h fin).ResCondition P E' ∧
      E'.subalgebraMvPolynomial ((6 : ℤ), (1 : ℤ)) ∧ E'.ringHomBound ((6 : ℤ), (1 : ℤ)) =
        hZImpl (K := AlgebraicClosure (ZMod P)) P (fun v => (toNNRealSubmodule v : ℤ))
          (fun v => A.reduceFiltration P (z v)) 6 := by
  have : Fact P.1.Prime := ⟨P.2⟩
  have hc := injectiveGt_13 P hP
  have int : ∀ v, BinaryForms.IsIntegerStepWithin (A.reduceFiltration P (z v)) ρ := fun v =>
    have r := (stepConditionRes P (δ := 0)).1 (leBotIffLtCeil (h v))
    ⟨fun a => congrArg (A.red P) ((h v).1 a), r.1, r.2 _ (by linarith)⟩
  have off := supportMonomialData_6 (hc := hc) (z := fun v => A.reduceFiltration P (z v)) (h := int) (subNeZero_5 P hP)
  refine ⟨supportMonomialData_5 hc _ ρ int, ⟨matrixIdentity_403, fun v => rfl, rfl⟩, off, ?_⟩
  rw [← BinaryForms.Data.stepIdentityUnusedVariablesEq _ off, Int.cast_one]
  exact (rangeBoundOnePointEq P hc (A.res P).mass (supportMonomialData_5 hc _ ρ int) (fun v => rfl) 6).symm
theorem submoduleBound_4 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ p : submoduleInProof_12 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [cBound 7] with s hJImpl p
  exact_mod_cast (hJImpl.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1) : (7 : ℝ) ≤ p.1.1)
theorem existsArithmeticSubIff (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ radius w ≤ ∑ v, radius (y v) + 6 ∧
      EvalGtNcardCondition (s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFiltration p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubmodule v : ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFiltration p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * c + 1, ?_⟩
  filter_upwards [sumLeData hA h₀ (c + 1), submoduleBound_4 h₀, cLeLam ((6 + 6 * C) * 12 ^ 3 + 100),
    cBound 2, antitoneStrictBound] with s fib idealLeOne hl hJImpl ⟨_, _, _, anti⟩ y R D hy hR hD
  have C0 := hA.nonneg
  have L1 : 100 ≤ s.lam := by nlinarith
  have IsOpenIsConnectedCondition : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have intermediateFieldFrame : 0 ≤ R := (hy 0).range.sizeLePow (subEqOne A)
  have algebraicNumbers_3 : R + 2 * 1 ≤ ((⌈R⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil R]
  have hAddEqCeilLtAddOne_3 : ((⌈R⌉₊ + 2 : ℕ) : ℝ) ≤ R + 3 := by push_cast; linarith [Nat.ceil_lt_add_one intermediateFieldFrame]
  generalize ⌈R⌉₊ + 2 = ρ at algebraicNumbers_3 hAddEqCeilLtAddOne_3
  choose z subringInProof_8 idealMvPolynomial SizedSubringUnivDescPochhammerClass nz hSubringMemConsSelf using fun v => (hy v).inlBound hA one_pos algebraicNumbers_3
  have int : ∀ v, BinaryForms.IsIntegerStepWithin (z v) ρ := fun v =>
    ⟨fun a => by simpa using (idealMvPolynomial v).1 a, (idealMvPolynomial v).2.1, (idealMvPolynomial v).2.2 _ (by linarith)⟩
  obtain ⟨mulMemLinearMap, mean, submoduleInProof_46⟩ := stepConditionEqFin int subringInProof_8
  set F := (injectiveGtMatrix z ρ int subringInProof_8).ringHomBound (atTopElim (6, 1)) with hF
  have hByIdentity_188 : |F.firstMoment| ≤ 6 := by
    rw [mean, Fin.sum_univ_three]
    linarith [abs_add_three (z 0).firstMoment (z 1).firstMoment (z 2).firstMoment, hSubringMemConsSelf 0, hSubringMemConsSelf 1, hSubringMemConsSelf 2]
  have hCover : ∀ v, radius (z v) ≤ radius (y v) + 2 := fun v => by
    unfold radius; linarith [nz v, dist_triangle (z v) (y v) 0]
  have hIntIdentity_3 := finLeSum_2 hA int subringInProof_8 (r := 12 * s.lam ^ c) (by linarith) (by push_cast; linarith)
  have factorialBound : (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 ≤ s.lam ^ (3 * c + 1) :=
    calc (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 = (6 + 6 * C) * 12 ^ 3 * s.lam ^ (3 * c) := by ring
      _ ≤ s.lam * s.lam ^ (3 * c) := by gcongr; linarith
      _ = s.lam ^ (3 * c + 1) := by ring
  have up : 100 * s.lam ^ c ≤ s.lam ^ (c + 1) := by rw [pow_succ]; nlinarith
  have H : ((injectiveGtMatrix z ρ int subringInProof_8).H : ℝ) = 3 := by simp [injectiveGtMatrix]
  have algebraMapGt := fib (injectiveGtMatrix z ρ int subringInProof_8) (by rw [finEqMul]; push_cast; linarith)
    (by rw [H, finEqMul]; push_cast
        linarith [Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * 3 * (3 * ρ))])
    (show ∑ v, d.D (z v) ≤ s.J ^ 4 by
      rw [Fin.sum_univ_three]; nlinarith [SizedSubringUnivDescPochhammerClass 0, SizedSubringUnivDescPochhammerClass 1, SizedSubringUnivDescPochhammerClass 2, pow_le_pow_left₀ (by norm_num) hJImpl 3])
  refine ⟨F.shiftByNegFirstMoment, (IsRat.isMaximalIffAlgebraMap hA (ArithmeticGaussianGeometry.imageSubset _ subringInProof_8 _) mulMemLinearMap).mono (by rw [← hF]; push_cast; linarith)
    (by rw [Fin.sum_univ_three] at hIntIdentity_3; linarith [SizedSubringUnivDescPochhammerClass 0, SizedSubringUnivDescPochhammerClass 1, SizedSubringUnivDescPochhammerClass 2]), ?_,
    algebraMapGt.mono (anti (Nat.le_succ c)) fun p hp yb => ?_⟩
  · rw [Fin.sum_univ_three] at submoduleInProof_46 ⊢
    linarith [hCover 0, hCover 1, hCover 2, L2Filtration.rBound_2 (subEqOne A) F]
  have : Fact p.1.1.Prime := ⟨p.1.2⟩
  obtain ⟨E', red, off, eq⟩ := finIdentity p.1 (idealLeOne p) int subringInProof_8
  have isOpenMemTarget : dist (A.reduceFiltration p.1 F) (E'.ringHomBound ((6 : ℤ), (1 : ℤ))) ≤ s.tiImpl (c + 1) := hp E' red (6, 1) off
  have evalBoundInProof := distBound_19 p.1 (injectiveGt_13 p.1 (idealLeOne p)) (fun v => A.reduceFiltration p.1 (z v)) yb 6
  have zeroLocusGt := distIdentity_7 (show totalRank ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
    (A.reduceFiltration p.1 F)
  rw [(resIdentity_2 p.1 F).1] at zeroLocusGt
  rw [eq] at isOpenMemTarget
  have triImpl : ∀ v, dist (A.reduceFiltration p.1 (z v)) (yb v) ≤ dist (A.reduceFiltration p.1 (y v)) (yb v) + 2 := fun v => by
    linarith [dist_triangle (A.reduceFiltration p.1 (z v)) (A.reduceFiltration p.1 (y v)) (yb v), distBound_3 p.1 (z v) (y v),
      nz v]
  have ti1 : s.tiImpl (c + 1) ≤ 1 := (anti (Nat.zero_le _)).trans (by simp [Sc.tiImpl])
  rw [resIdentity_6, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at evalBoundInProof
  linarith [dist_triangle4 (A.reduceFiltration p.1 F).shiftByNegFirstMoment (A.reduceFiltration p.1 F) (hZImpl (K := AlgebraicClosure (ZMod p.1))
    p.1 (fun v => (toNNRealSubmodule v : ℤ)) (fun v => A.reduceFiltration p.1 (z v)) 6)
    (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubmodule v : ℤ)) yb 6), triImpl 0, triImpl 1, triImpl 2]
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Lift
