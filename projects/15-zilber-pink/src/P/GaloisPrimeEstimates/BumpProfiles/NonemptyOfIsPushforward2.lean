module
public import P.GaloisPrimeEstimates.BumpProfiles.Iterate

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace MvPolynomialReflMoveIntegerCases
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def errInProof_2 (l : ℝ) (e : ℝ → ℝ≥0) : ℝ := l * ∫ x, (e x : ℝ)

theorem valueNonneg_46 {l : ℝ} (hl : 0 ≤ l) (e : ℝ → ℝ≥0) : 0 ≤ errInProof_2 l e :=
  mul_nonneg hl (integral_nonneg fun x => (e x).2)

theorem mulBoundInProof_28 {l : ℝ} (hl : 0 < l) {e : ℝ → ℝ≥0} (he : MeasurableIccCondition l e) : errInProof_2 l e ≤ 2 * l := by
  obtain ⟨hm, h1, -, hs⟩ := he
  have hle : ∫ x, (e x : ℝ) ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (e x).2)
      ((continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := 2)).integrable_indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : e x = 0
    · simp only [hx, NNReal.coe_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · obtain ⟨h1x, hMulMemLattice⟩ := hs x hx
      have hx0 : 0 ≤ x := le_trans (by positivity) h1x
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨hx0, hMulMemLattice⟩)]
      exact_mod_cast h1 x
  have hint : ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x = 2 := by
    rw [integral_indicator measurableSet_Icc]
    simp
  unfold errInProof_2
  nlinarith [hle, hint]

def ErrNeZeroCondition (c : ℕ) : Prop :=
  ∀ (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q] [NeZero q₀] (e : ℝ → ℝ≥0),
    UltrafilterFilterAtTopUniformOnData ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → MeasurableIccCondition l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    CuspFormCondition w ω S l e q₀ B err →
    CuspFormCondition w ω S l (measurableNNReal k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (measurableNNReal k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S)

def NeZeroErrCondition (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G l : ℝ) : Prop :=
  ∀ (e : ℝ → ℝ≥0) (q q' : ℕ) [NeZero q] [NeZero q'] (B err : ℝ), MeasurableIccCondition l e →
    MatrixPosCardBitsData ω S 1 (fun _ : Unit => q) → MatrixPosCardBitsData ω S 1 (fun _ : Unit => q') → (q' : ℝ) * S ^ 20 ≤ q → B ≤ G → err ≤ 1 →
    CuspFormCondition w ω S l e q B err → CuspFormCondition w ω S l e q' (B + 2 * S ^ 45) (err + 2 / S)

structure UltrafilterTendstoTendstoCharZero (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S G L l : ℝ) (b continuousGtFderiv K : ℕ) : Prop where
  reg : UltrafilterFilterAtTopUniformOnData ω S G
  subgroupInProof_7 : 3 ≤ K
  hPowBound_18 : (K : ℝ) ≤ L ^ 2
  hLe_26 : 100 ≤ L
  sublatticeSub_2 : Real.log S ≤ L
  hLogBound_15 : ∀ P ∈ ω.S, Real.log P ≤ L
  hPowLeS_3 : L ^ continuousGtFderiv ≤ S
  hPowLeL : S ^ 60 ≤ l
  hPowLeG : l ^ 2 ≤ G
  memOfValuationLeOne : ∀ P ∈ ω.S, l ^ 2 ≤ P
  hPowLeB : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b
  bL : Real.log b ≤ 30 * L
  step : ErrNeZeroCondition continuousGtFderiv
  shrink : NeZeroErrCondition w ω S G l

namespace UltrafilterTendstoTendstoCharZero
variable {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G L l : ℝ} {b continuousGtFderiv K : ℕ} (hs : UltrafilterTendstoTendstoCharZero w ω S G L l b continuousGtFderiv K)
include hs

theorem sBound_9 : 100 ≤ S := hs.reg.1

theorem lPos : 0 < l := lt_of_lt_of_le (by have := hs.sBound_9; positivity) hs.hPowLeL

theorem logSqrt {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {B err : ℝ} (he : MeasurableIccCondition l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : B ≤ l * S) (hErrBound : err ≤ S ^ (-(1 / 2) : ℝ))
    (hq₀ : q₀ = Nat.sqrt q * b) (h : CuspFormCondition w ω S l e q₀ B err) :
    CuspFormCondition w ω S l (measurableNNReal K e) q
      (B + Real.log (Nat.sqrt q) * (2 * errInProof_2 l (measurableNNReal K e) - errInProof_2 l e) + l * L ^ continuousGtFderiv)
      (err + 10 / S) :=
  hs.step w ω S G L l B err K b q q₀ e hs.reg (by linarith [hs.hLe_26]) hs.hPowLeS_3 hs.sublatticeSub_2 hs.hLogBound_15 hs.hPowLeL
    hs.hPowLeG he hs.memOfValuationLeOne hs.subgroupInProof_7 hs.hPowBound_18 hs.hPowLeB hs.bL hbq hq hB hErrBound hq₀ h

end UltrafilterTendstoTendstoCharZero

def IsAlgebraicInlIdentityCondition (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (X E : ℝ) : Prop :=
  ∃ B err, CuspFormCondition w ω S l e q B err ∧ B ≤ errInProof_2 l e * Real.log q + X ∧ err ≤ E

namespace UltrafilterTendstoTendstoCharZero
variable {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G L l : ℝ} {b continuousGtFderiv K : ℕ} (hs : UltrafilterTendstoTendstoCharZero w ω S G L l b continuousGtFderiv K)
include hs

theorem measurableNNRealLog {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {X E : ℝ} (he : MeasurableIccCondition l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : errInProof_2 l e * Real.log q₀ + X ≤ l * S)
    (hE : E ≤ S ^ (-(1 / 2) : ℝ)) (hq₀ : q₀ = Nat.sqrt q * b) (h : IsAlgebraicInlIdentityCondition w ω S l e q₀ X E) :
    IsAlgebraicInlIdentityCondition w ω S l (measurableNNReal K e) q (X + errInProof_2 l e * Real.log b + l * L ^ continuousGtFderiv) (E + 10 / S) := by
  obtain ⟨B, err, hH, hBle, hErrBound⟩ := h
  refine ⟨_, _, hs.logSqrt he hbq hq (hBle.trans hB) (hErrBound.trans hE) hq₀ hH, ?_, by linarith⟩
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    exact NeZero.ne q₀ (by simpa using hq₀)
  have hAevalGtElim : Nat.sqrt q ≠ 0 := by
    intro h0
    exact NeZero.ne q₀ (by simp [hq₀, h0])
  have differentiableOnEqExp : Real.log q₀ = Real.log (Nat.sqrt q) + Real.log b := by
    rw [hq₀]; push_cast
    exact Real.log_mul (by exact_mod_cast hAevalGtElim) (by exact_mod_cast hb0Impl)
  have key := addBound_110 (B := B) (d := errInProof_2 l e) (d' := errInProof_2 l (measurableNNReal K e))
    (logSqrt_2 := Real.log (Nat.sqrt q)) (hFinrankEqBBound := Real.log b) (logSqrt_3 := Real.log q) (ex := X)
    (by rw [← differentiableOnEqExp]; exact hBle) (logBound_113 q) (valueNonneg_46 hs.lPos.le _)
  linarith

theorem logInProof_35 {e : ℝ → ℝ≥0} {q q' : ℕ} [NeZero q] [NeZero q'] {X E : ℝ} (he : MeasurableIccCondition l e)
    (hq : MatrixPosCardBitsData ω S 1 (fun _ : Unit => q)) (hq' : MatrixPosCardBitsData ω S 1 (fun _ : Unit => q')) (hqqImpl : (q' : ℝ) * S ^ 20 ≤ q)
    (hG : errInProof_2 l e * Real.log q + X ≤ G) (hE : E ≤ 1) (h : IsAlgebraicInlIdentityCondition w ω S l e q X E) :
    IsAlgebraicInlIdentityCondition w ω S l e q' (X + errInProof_2 l e * (Real.log q - Real.log q') + 2 * S ^ 45) (E + 2 / S) := by
  obtain ⟨B, err, hH, hBle, hErrBound⟩ := h
  refine ⟨_, _, hs.shrink e q q' B err he hq hq' hqqImpl (hBle.trans hG) (hErrBound.trans hE) hH, ?_, by linarith⟩
  have : errInProof_2 l e * Real.log q' + (X + errInProof_2 l e * (Real.log q - Real.log q') + 2 * S ^ 45) =
      errInProof_2 l e * Real.log q + X + 2 * S ^ 45 := by ring
  linarith

end UltrafilterTendstoTendstoCharZero

namespace UltrafilterTendstoTendstoCharZero
variable {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G L l : ℝ} {b continuousGtFderiv K : ℕ} (hs : UltrafilterTendstoTendstoCharZero w ω S G L l b continuousGtFderiv K)
include hs

theorem oneLeS : 1 ≤ S := by linarith [hs.sBound_9]

theorem sLeL : S ≤ l :=
  le_trans (le_self_pow₀ hs.oneLeS (by norm_num)) hs.hPowLeL

theorem powLeL : S ^ 45 ≤ l :=
  le_trans (pow_le_pow_right₀ hs.oneLeS (by norm_num)) hs.hPowLeL

theorem mulLeG : l * S ≤ G := by
  have := hs.sLeL
  have := hs.lPos
  nlinarith [hs.hPowLeG]

theorem nonempty_of_isPushforward : ω.S.Nonempty := by
  rcases Finset.eq_empty_or_nonempty ω.S with h | h
  · have := ω.expLeAdd; rw [h] at this; simp at this
  · exact h

theorem powLeB : S ^ 21 ≤ b := by
  obtain ⟨P, hP⟩ := hs.nonempty_of_isPushforward
  have h1 := hs.hPowLeB P hP
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast P.2.two_le
  have : (0 : ℝ) ≤ S ^ 21 := by have := hs.oneLeS; positivity
  nlinarith

theorem oneLeB : 1 ≤ b := by
  have h := hs.powLeB
  have : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ hs.oneLeS
  exact_mod_cast this.trans h

theorem oneLeLog_5 : 1 ≤ Real.log b := by
  have h := hs.powLeB
  have h3 : (3 : ℝ) ≤ S ^ 21 := le_trans (by linarith [hs.sBound_9]) (le_self_pow₀ hs.oneLeS (by norm_num))
  have coeffInProof_53 : (3 : ℝ) ≤ b := h3.trans h
  have : Real.exp 1 ≤ b := le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) coeffInProof_53
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 1) this

theorem powLePowRightGt {n : ℕ} (hn : b ≤ n) (hln : Real.log n ≤ S) : MatrixPosCardBitsData ω S 1 (fun _ : Unit => n) := by
  intro _
  refine ⟨hln, fun P hP => ?_⟩
  have h1 := hs.hPowLeB P hP
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hS : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hs.oneLeS (by norm_num)
  have hbnImpl : (b : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ S ^ 20 := by have := hs.oneLeS; positivity
  nlinarith

def U (_hs : UltrafilterTendstoTendstoCharZero w ω S G L l b continuousGtFderiv K) : ℝ := l * (360 * L + 2 + L ^ continuousGtFderiv)

theorem logBound_68 {e : ℝ → ℝ≥0} (he : MeasurableIccCondition l e) :
    errInProof_2 l e * Real.log b + l * L ^ continuousGtFderiv ≤ hs.U := by
  have hm := mulBoundInProof_28 hs.lPos he
  have hm0 := valueNonneg_46 hs.lPos.le e
  have hlb := hs.bL
  have hLogEqLeTrans_6 : 0 ≤ Real.log b := le_trans zero_le_one hs.oneLeLog_5
  have hl := hs.lPos
  have hL := hs.hLe_26
  unfold U
  nlinarith [mul_le_mul hm hlb hLogEqLeTrans_6 (by linarith)]

theorem powBoundInProof_112 {e : ℝ → ℝ≥0} (he : MeasurableIccCondition l e) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 6 * Real.log b) :
    errInProof_2 l e * x + 2 * S ^ 45 ≤ hs.U := by
  have hm := mulBoundInProof_28 hs.lPos he
  have hm0 := valueNonneg_46 hs.lPos.le e
  have hlb := hs.bL
  have hl := hs.lPos
  have hL := hs.hLe_26
  have hPowEqPowLePowRight_2 := hs.powLeL
  have hLc : 0 ≤ L ^ continuousGtFderiv := by positivity
  unfold U
  nlinarith [mul_le_mul hm hx hx0 (by linarith)]

end UltrafilterTendstoTendstoCharZero

end MvPolynomialReflMoveIntegerCases
end ZeroFreeHalfPlane
