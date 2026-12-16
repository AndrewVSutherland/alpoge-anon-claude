module

public import P.GaussianGeometryEstimates.Ultralimits.Isomorphic
public import P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial
import P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.PrimesMassTheory
open TransIsBigOCeilLtAddOneTheory
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) {k : ℕ}

structure OnePointZModCondition (E : ℕ → ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  existsIsUnitFactorial : ∀ i v, (E i).existsIsUnitFactorial v = existsIdealMvPolynomial (N v)
  adm : ∀ v, S.IntegralIdentityLogCondition fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).sumR : ℝ) ≤ c * S.lam i
  diteEqLeftConstEq : ∀ i, (E i).H = H

theorem lamBound_12 (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lamBound_3 S] with i one
  have := Nat.ceil_lt_add_one (mul_nonneg a.2 (Nat.cast_nonneg (S.lam i)))
  calc ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ a * S.lam i + 1 := this.le
    _ ≤ a * S.lam i + S.lam i := by linarith
    _ = _ := by ring

theorem lamEqFilter_3 : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound 1 ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i le one
  rw [one_mul, Real.norm_natCast, Real.norm_of_nonneg (by linarith)]
  exact le.trans (Real.rpow_le_self_of_one_le one (by norm_num))

theorem lamEqFilter_2 :
    (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have hPowEqFilter : (fun i => R.J i ^ 2) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 :=
    (isLittleO_pow_pow_atTop_of_lt (by norm_num : 2 < 4)).comp_tendsto R.tendstoFilter
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) hPowEqFilter
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i le one
  have expIdentity : (S.lam i : ℝ) ^ 3 ≤ R.J i := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) le 3).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

theorem filterIdentity_36 {s₁ s₂ : uniformOnInProof} (h₁ : R.FilterExpCondition_2 s₁) (h₂ : R.FilterExpCondition_2 s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, b₁⟩ := h₁
  obtain ⟨C₂, b₂⟩ := h₂
  refine .of_bound (|C₁| + |C₂|) ?_
  filter_upwards [b₁, b₂, oneBound_6 R] with i e₁ e₂ one
  have matrixEqFinitePlace : ∀ C, |C| ≤ |C₁| + |C₂| → Real.exp (C * R.J i) ≤ Real.exp ((|C₁| + |C₂|) * R.J i) :=
    fun C hC => Real.exp_le_exp.2 (by nlinarith [le_abs_self C])
  simp only [ht]
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (by linarith)]
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with m0 | m0
  · rw [m0, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 m0), Nat.cast_max]
    simp only [Nat.cast_natAbs, Int.cast_abs]
    exact max_le (e₁.trans (matrixEqFinitePlace _ (by simp))) (e₂.trans (matrixEqFinitePlace _ (by simp)))

variable {S} {E : ℕ → ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : uniformOnInProof}

namespace OnePointZModCondition

theorem filterIdentity_22 (h : OnePointZModCondition S E N H c) :
    (fun i => ((E i).sumR : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine .of_bound c ?_
  filter_upwards [h.range] with i le
  simpa only [Real.norm_natCast] using le

theorem logEqFilter (h : OnePointZModCondition S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).sumR ^ 2 * Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).sumR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound 1 (.of_forall fun i => ?_))
      ((h.filterIdentity_22.trans (lamEqFilter_3 S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * (H : ℝ) * (E i).sumR) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).sumR)
    rw [one_mul, h.diteEqLeftConstEq, Real.norm_of_nonneg nonneg, Real.norm_of_nonneg (by positivity)]
    exact Real.log_le_self (by positivity)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add
    (((h.filterIdentity_22.pow 2).const_mul_left C).mul log)

theorem existsMvPolynomialAeval (h : OnePointZModCondition S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).subalgebraMvPolynomial (atTopElim (s₁ i, s₂ i)) := by
  refine ⟨fun e => h₂ ?_, fun v => ?_⟩
  · simpa [atTopElim] using congrArg Prod.snd e
  · have hg : (E i).g v = intMatrixCast ℚ (existsIdealMvPolynomial (N v)) := by rw [(E i).cast v, h.existsIsUnitFactorial i v]
    show (E i).natDegreeNeEval v ((s₁ i : ℚ), (s₂ i : ℚ)) ≠ 0
    rw [mulIdentity_160 (E i).toData hg]
    exact_mod_cast sub_ne_zero.2 (h₁ v)

theorem filterIdentity_2 (h : OnePointZModCondition S E N H c) (h₁ : R.FilterExpCondition_2 s₁) (h₂ : R.FilterExpCondition_2 s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.InlCondition y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).ringHomBound (atTopElim (s₁ i, s₂ i)) ∧ BinaryForms.IsIntegerStepWithin (y i) (E i).sumR := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).subalgebraMvPolynomial (atTopElim (s₁ i, s₂ i)) := by
    filter_upwards [hs] with i hi
    exact h.existsMvPolynomialAeval hi.1 hi.2.2
  have fin : ∀ i, S.A.IsFiniteStepGenerated ((E i).ringHomBound (atTopElim (s₁ i, s₂ i))) := fun i =>
    ArithmeticGaussianGeometry.imageSubset (E i).toData (E i).fin _
  have mean : (fun i => ((E i).ringHomBound (atTopElim (s₁ i, s₂ i))).firstMoment) =o[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) := by
    refine (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr' ?_
      .rfl
    filter_upwards [off] with i hi
    rw [← (E i).stepIdentityUnusedVariablesEq hi, (E i).sumIdentity_3 hi.1]
  have height : (fun i => S.d.D ((E i).ringHomBound (atTopElim (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound 1 ?_)
      ((h.logEqFilter S.c₀).add ((h.filterIdentity_22.pow 2).mul (filterIdentity_36 h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    have le := S.hA.clsInProof (E i) (s₁ i, s₂ i) hi.2.1 hoff
    rw [one_mul, Real.norm_of_nonneg (S.d.valueNonneg_4 (fin i))]
    refine le_trans ?_ (Real.le_norm_self _)
    linarith
  obtain ⟨y, adm, lab, statement_eq_proof_type⟩ := IndepCondition.supportMonomialIdentity _ (fun i => (E i).sumR)
    (off.mono fun i hi => ⟨fin i, (E i).stepIdentityUnusedVariablesEq hi ▸ (E i).toData.onePointInfty hi.1⟩)
    (h.filterIdentity_22.trans (lamEqFilter S)) mean height
  obtain ⟨x, rep⟩ := adm.idealBound_2 ⟨c, by
    filter_upwards [h.range] with i hi
    exact ((lab i).existsComputableEffectiveCase.filterLeB (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.lamInProof_5 c := ⟨y, rep, by
    filter_upwards [h.range] with i hi
    exact (lab i).lamInProof_2 (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  refine ⟨⟨x, IndepCondition.lamInProof_5.powDvdIdeal bdd⟩, y, rep, ?_⟩
  filter_upwards [statement_eq_proof_type] with i hi
  exact ⟨hi, lab i⟩

end OnePointZModCondition

abbrev valuationIdentity_5 (s₁ s₂ : uniformOnInProof) (p : ℕ × Nat.Primes) : ZMod p.2 :=
  (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev powLeDist (N : Fin k → ℤ) (u : Fin k → S.TorCondition) (s₁ s₂ : uniformOnInProof) : S.TorCondition := fun p =>
  evalIdentity_7 (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => onePointAlgebraicClosure (N v : ZMod p.2)) (fun v => u v p)
    (onePointAlgebraicClosure (valuationIdentity_5 s₁ s₂ p))

theorem zModNeZero_3 {u : uniformOnInProof} (hu : R.FilterExpCondition_2 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.filterPrimes, (u p.1 : ZMod p.2) ≠ 0 := by
  filter_upwards [R.filterPrimes_2 u hu h0] with p hp e
  exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem injectiveGtZMod_2 (R : UltrafilterFilterAtTopUniformOnData) (hN : Function.Injective N) :
    ∀ᶠ p in R.filterPrimes, Function.Injective fun v => (N v : ZMod p.2) := by
  have all : ∀ v w, ∀ᶠ p in R.filterPrimes, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    rcases eq_or_ne v w with rfl | valuationLePow_2
    · exact .of_forall fun _ h => (h rfl).elim
    · filter_upwards [zModNeZero_3 (UltrafilterFilterAtTopUniformOnData.cGt _)
        (.of_forall fun _ => sub_ne_zero.2 (hN.ne valuationLePow_2))] with p hp _ using hp
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (all v)] with p hp v w e
  by_contra valuationLePow_2
  exact hp v w valuationLePow_2 (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem OnePointZModCondition.polynomialIdentity (h : OnePointZModCondition S E N H c) (hN : Function.Injective N) (h₁ : R.FilterExpCondition_2 s₁)
    (h₂ : R.FilterExpCondition_2 s₂) (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y}
    (rep : S.InlCondition y x.1) (statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).ringHomBound (atTopElim (s₁ i, s₂ i))) :
    S.KillingFormToSubmoduleCondition x (powLeDist N (fun v p => S.A.reduceFiltration p.2 ((E p.1).z v)) s₁ s₂) := by
  choose evalInProof_2 evalNonnegInProof hEvalEvalNonneg evalEvalNonneg_2 using fun i => S.hA.goodReduction (E i)
  have total := ((h.filterIdentity_22.const_mul_left 2).mul (h.logEqFilter S.c₀)).trans_isLittleO
    (lamEqFilter_2 S)
  have small := R.powBoundInProof_58 evalInProof_2 (.of_forall evalNonnegInProof) (by
    filter_upwards [total.bound one_pos] with i hi t
    refine (hEvalEvalNonneg i t).trans ((Real.le_norm_self _).trans (hi.trans ?_))
    rw [one_mul, Real.norm_of_nonneg (by positivity)])
  have unit : ∀ v, ∀ᶠ p in R.filterPrimes, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    zModNeZero_3 (by convert h₁.add ((UltrafilterFilterAtTopUniformOnData.cGt (N v)).mul h₂).existsCharZeroIsAlgClosed using 1; ext; simp
      [sub_eq_add_neg]) (hs.mono fun i hi => sub_ne_zero.2 (hi.2 v))
  have four : (fun i => 4 * ((E i).sumR : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 := by
    refine (h.filterIdentity_22.const_mul_left 4).trans_isLittleO ?_
    simpa only [Function.comp_def, pow_one] using
      (isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendstoGtLam_2 S)
  refine (IndepCondition.resGt rep).congr (IsLittleO.of_pow (n := 2) ?_ two_ne_zero)
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) (four.comp_tendsto R.tendstoFilterPrimes)
  filter_upwards [small, eventually_all.2 unit, injectiveGtZMod_2 R hN,
    zModNeZero_3 h₂ (hs.mono fun _ hi => hi.1), R.tendstoFilterPrimes.eventually statement_eq_proof_type,
    R.tendstoFilterPrimes.eventually (oneBound_6 R)] with p finsuppSingle_53 hunit hinj hs₂ hValuationIff one
  have isOpenMemTarget := distRes (E p.1) (h.existsIsUnitFactorial p.1) p.2
    (fun E' hEImpl => (evalEvalNonneg_2 p.1 p.2 E' hEImpl).2 (s₁ p.1, s₂ p.1)) hinj hs₂ hunit
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), one_mul, hValuationIff]
  exact isOpenMemTarget.trans ((mul_le_of_le_one_right (by positivity) (finsuppSingle_53.trans
    ((div_le_one (by positivity)).2 (one_le_pow₀ one)))).trans (Real.le_norm_self _))

end ArithmeticProofFramework.Ultralimits.PrimesMassTheory
