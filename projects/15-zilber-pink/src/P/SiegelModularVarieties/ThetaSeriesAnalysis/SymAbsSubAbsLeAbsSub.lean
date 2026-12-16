import P.SiegelModularVarieties.ThetaSeriesAnalysis.NormMulLeOfLeNormAddLeOfLe
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Step
import P.SiegelModularVarieties.ThetaSeriesAnalysis.IsNonarchimedeanFactorial
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialEqT

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedSiegelBounds.C.EqvSymCondition
open SiegelModularVarieties SiegelOptimalBounds SiegelOptimalBounds.DeprecatedContDiffTheory Matrix Complex Finset
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg)
open OptimalSubvarieties (detEqUniv rankLeMinpoly zzImpl morGt ssImpl)
open CardAlgOfSizeCondition (symIdentity_2)
variable {g r : ℕ}

def bkImpl (τ : Pt g) (z : Matrix (Fin g) (Fin r) ℂ) (w : Pt r) : Pt (g + r) :=
  (fromBlocks τ z zᵀ w).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem symEq_6 (τ : Pt g) (z : Matrix (Fin g) (Fin r) ℂ) (w : Pt r) :
    rankLeMinpoly (bkImpl τ z w) = τ ∧ zzImpl (bkImpl τ z w) = z ∧ wbImpl (bkImpl τ z w) = w :=
  ⟨by ext i j; simp [rankLeMinpoly, bkImpl], by ext i j; simp [zzImpl, bkImpl], by ext i j; simp [wbImpl, bkImpl]⟩

theorem reindexIdentity {T : Pt (g + r)} (h : T.IsSymm) : bkImpl (rankLeMinpoly T) (zzImpl T) (wbImpl T) = T := by
  ext i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [bkImpl, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  exacts [rfl, rfl, h.apply _ _, rfl]

theorem submatrixApplyFinSumFinEquivGt {X : Type} {P : (X → ℂ) → Prop} {τ : X → Pt g} {z : X → Matrix (Fin g) (Fin r) ℂ} {w : X → Pt r}
    (h1 : ∀ i j, P fun x => τ x i j) (h2 : ∀ i j, P fun x => z x i j) (h3 : ∀ i j, P fun x => w x i j) (i j : Fin (g + r)) :
    P fun x => bkImpl (τ x) (z x) (w x) i j := by
  simp only [bkImpl, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  exacts [h1 _ _, h2 _ _, h2 _ _, h3 _ _]

theorem vEqW {u v : submoduleInProof_9 g} (e : sym u = sym v) : u = v :=
  funext fun p => (symLeMin _ p.2).symm.trans ((congrFun₂ e _ _).trans (symLeMin _ p.2))
theorem symIdentity_12 (v : submoduleInProof_9 g) : (sym v).IsSymm := IsSymm.ext fun _ _ => symIdentity_16 _ _ _
theorem matrixBoundMetricMem (t : DeprecatedContDiffTheory.EncArrTopEncData g → ℝ) : mvPolynomialPolynomial_3 t ∈ mvPowerSeries g := (matrixBound_61 (Metric.mem_closedBall_self (by positivity))).1

theorem spanLeCard_2 {A : Matrix (Fin g) (Fin g) ℝ} {B : Matrix (Fin g) (Fin r) ℝ} {a : ℝ} (hA : ∀ i j, |A i j| ≤ a)
    (hB : ∀ i j, |B i j| ≤ 1) (i : Fin g) (j : Fin r) : |(A * B) i j| ≤ g * a :=
  absSumLeSumAbsSumLeCardNsmul univ ((abs_nonneg _).trans (hA i i)) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) (hB k j)).trans (hA i k))

theorem bindEqAdd {v : submoduleInProof_9 g} (hvImpl : v ∈ mvPowerSeries g) {A : Matrix (Fin g) (Fin r) ℝ} {ε : ℝ} (h : ∀ i j, |((sym v).map im * A) i j| ≤ ε)
    (i : Fin g) (j : Fin r) : |A i j| ≤ (nonnegativeInProof g : ℝ) ^ 2 * (g * ε) :=
  powBoundInProof_606 (Y := (sym v).map im) (m := fun i => A i j) (by linarith [(powLeNonnegative g).2.2.2]) hvImpl.1 hvImpl.2.2.1 (fun i => h i j) i

abbrev submoduleInl_3 (g r : ℕ) := DeprecatedContDiffTheory.EncArrTopEncData g ⊕ ((Fin g × Fin r) ⊕ Fin g × Fin r) ⊕ DeprecatedContDiffTheory.EncArrTopEncData r
def fderivEqAdd (x : submoduleInl_3 g r → ℝ) : submoduleInProof_9 g := mvPolynomialPolynomial_3 (isNonarchimedeanFactorial (x ∘ .inl))
def coeffGt (x : submoduleInl_3 g r → ℝ) : Matrix (Fin g) (Fin r) ℝ := of fun i j => 3 / 2 * intermediateFieldBound (x (.inr (.inl (.inr (i, j)))))
def adjoinEqA (x : submoduleInl_3 g r → ℝ) : Matrix (Fin g) (Fin r) ℂ :=
  of fun i j => ⟨(g + 2) ^ 2 * intermediateFieldBound (x (.inr (.inl (.inl (i, j))))), ((sym (fderivEqAdd x)).map im * coeffGt x) i j⟩
def sigmaInProof (x : submoduleInl_3 g r → ℝ) : submoduleInProof_9 r := fun p => ⟨(g + 2) ^ 2 * intermediateFieldBound (x (.inr (.inr (.inl p)))), x (.inr (.inr (.inr p)))⟩
def symSigma (x : submoduleInl_3 g r → ℝ) : Pt (g + r) := bkImpl (sym (fderivEqAdd x)) (adjoinEqA x) (sym (sigmaInProof x))

theorem symBound_9 (i j : Fin g) (x : submoduleInl_3 g r → ℝ) : |(sym (fderivEqAdd x) i j).re| ≤ 3 / 4 :=
  symGt_4 (P := fun f => ∀ x, |(f x).re| ≤ 3 / 4) (w := fderivEqAdd) (fun p x => by
    simp only [fderivEqAdd, matrixLogIdentity, matrixLogEqInl]; exact mulLeC (by norm_num) _) i j x

theorem powBoundCastInjective (x : submoduleInl_3 g r → ℝ) : submoduleInProof_39 (symSigma x) := by
  obtain ⟨e1, e2, -⟩ := symEq_6 (sym (fderivEqAdd x)) (adjoinEqA x) (sym (sigmaInProof x))
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  have a1 : ∀ i j (x : submoduleInl_3 g r → ℝ), |(adjoinEqA x i j).re| ≤ (g + 2 : ℝ) ^ 2 := fun i j x =>
    mulLeC (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inl (.inl (i, j)))))
  have a2 := symGt_4 (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (w := sigmaInProof (g := g) (r := r)) fun p x =>
    mulLeC (sq_nonneg (g + 2 : ℝ)) (x (.inr (.inr (.inl p))))
  have a3 := submatrixApplyFinSumFinEquivGt (P := fun f => ∀ x, |(f x).re| ≤ (g + 2 : ℝ) ^ 2) (τ := fun x => sym (fderivEqAdd x)) (z := adjoinEqA)
    (w := fun x => sym (sigmaInProof x)) (fun i j x => (symBound_9 i j x).trans (by nlinarith)) a1 a2
  have a4Impl : (adjoinEqA x).map im = (sym (fderivEqAdd x)).map im * coeffGt x := Matrix.ext fun _ _ => rfl
  have ackBound_2 : (fromBlocks (sym (fderivEqAdd x)) (adjoinEqA x) (adjoinEqA x)ᵀ (sym (sigmaInProof x))).IsSymm := .fromBlocks (symIdentity_12 _) rfl (symIdentity_12 _)
  refine ⟨ackBound_2.submatrix _, ?_, fun i j => a3 i j x, coeffGt x,
    fun i j => mulLeC (by norm_num) (x (.inr (.inl (.inr (i, j))))), by rw [symSigma, e1, e2, a4Impl]⟩
  rw [symSigma, e1]
  refine ⟨symIdentity_12 _, fun i j => symBound_9 i j x, of fun a b => isUnitIffEval a b (isNonarchimedeanFactorial (x ∘ .inl)), fun k => ddImpl k (isNonarchimedeanFactorial (x ∘ .inl)),
    (aevalIdentity _).one, (aevalIdentity _).zero, fun i j l => ?_, (ptsLeDetIdentity _).pos, (mulLeMulOfNonnegRightPosLe _).1, (mulLeMulOfNonnegRightPosLe _).2, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, inrIdentity_31 l]; exact mulLeC (by norm_num) _
  · rw [diagonalIdentity_4]
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (matrixBound_109 (Metric.mem_closedBall_self le_rfl) i j))

theorem inj {x y : submoduleInl_3 g r → ℝ} (e : symSigma x = symSigma y) : x = y := by
  obtain ⟨a1, a2, a3⟩ := symEq_6 (sym (fderivEqAdd x)) (adjoinEqA x) (sym (sigmaInProof x))
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := symEq_6 (sym (fderivEqAdd y)) (adjoinEqA y) (sym (sigmaInProof y))
  have e1 : fderivEqAdd x = fderivEqAdd y := vEqW (a1.symm.trans ((congrArg rankLeMinpoly e).trans b1Impl))
  have e2 : adjoinEqA x = adjoinEqA y := a2.symm.trans ((congrArg zzImpl e).trans b2Impl)
  have e3Impl : sigmaInProof x = sigmaInProof y := vEqW (a3.symm.trans ((congrArg wbImpl e).trans b3Impl))
  have c : (g + 2 : ℝ) ^ 2 ≠ 0 := by positivity
  funext l
  rcases l with l | (p | p) | p | p
  · exact congrFun (xEqY_55 (tIdentity_14 (fun p => (matrixLogIdentity _ p).symm.trans ((congrArg re (congrFun e1 p)).trans (matrixLogIdentity _ p)))
      fun i j h => (pointSubmoduleIdentity_3 _ ⟨(i, j), h⟩).symm.trans ((congrArg im (congrFun e1 _)).trans (pointSubmoduleIdentity_3 _ ⟨(i, j), h⟩)))) l
  · exact aEqB_41 (mul_left_cancel₀ c (congrArg re (congrFun₂ e2 p.1 p.2)))
  · have k := bindEqAdd (matrixBoundMetricMem (isNonarchimedeanFactorial (y ∘ .inl))) (A := coeffGt x - coeffGt y) (ε := 0) (fun i j => by
      have : ((sym (fderivEqAdd x)).map im * coeffGt x) i j = ((sym (fderivEqAdd y)).map im * coeffGt y) i j := congrArg im (congrFun₂ e2 i j)
      rw [e1, fderivEqAdd] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, abs_zero]) p.1 p.2
    rw [mul_zero, mul_zero, abs_nonpos_iff, Matrix.sub_apply, sub_eq_zero] at k
    exact aEqB_41 (mul_left_cancel₀ (show (3 / 2 : ℝ) ≠ 0 by norm_num) k)
  · exact aEqB_41 (mul_left_cancel₀ c (congrArg re (congrFun e3Impl p)))
  · exact congrArg im (congrFun e3Impl p)

theorem analyticAtEqDet {L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 (submoduleInl_3 g r))} (hL : ∀ l, (fun x : submoduleInl_3 g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ L) (i j : Fin (g + r)) :
    StdElimCondition L (3 * g + 9) fun x => symSigma x i j := by
  have a := symGt_4 (P := StdElimCondition L (3 * g + 2 + 2)) (w := fderivEqAdd) fun p =>
    ⟨by simp only [fderivEqAdd, matrixLogIdentity, matrixLogEqInl]; exact MaxSynthPendingDepthDifferentiableTheory.A.up (by omega) (mulMemPow hL _ (.inl (.inl p))),
      by simp only [fderivEqAdd, pointSubmoduleIdentity_3]; exact pointSubmoduleMemPow_2 hL _ _ _⟩
  refine submatrixApplyFinSumFinEquivGt (fun i j => addMem (a i j) (by omega)) (fun i j => ⟨MaxSynthPendingDepthDifferentiableTheory.A.up (by omega) (mulMemPow hL _ _), ?_⟩)
    (symGt_4 (w := sigmaInProof) fun p => ⟨MaxSynthPendingDepthDifferentiableTheory.A.up (by omega) (mulMemPow hL _ _),
      MaxSynthPendingDepthDifferentiableTheory.A.up (by omega) ((pow_one (MaxSynthPendingDepthDifferentiableTheory.W L)).ge (MaxSynthPendingDepthDifferentiableTheory.A.coneLam _))⟩) i j
  have e : (fun x => (adjoinEqA x i j).im) =
      ∑ k, (fun x => (sym (fderivEqAdd x) i k).im) * fun x : submoduleInl_3 g r → ℝ => 3 / 2 * intermediateFieldBound (x (.inr (.inl (.inr (k, j))))) :=
    funext fun x => by rw [Finset.sum_apply]; exact Matrix.mul_apply
  rw [e]
  exact sum_mem fun k _ => MaxSynthPendingDepthDifferentiableTheory.A.up (by omega) (MaxSynthPendingDepthDifferentiableTheory.A.mulMemIteratedPreimage (a i k).2 (mulMemPow hL _ _))

theorem addBound_583 {T : Pt (g + r)} (h : MorGtSubringCondition T) : (∀ i j, |(zzImpl T i j).re| ≤ g + 1) ∧ ∀ i j, |(wbImpl T i j).re| ≤ 1 + g * (g + 1) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have a : ∀ i j, |(zzImpl T i j).re| ≤ g + 1 := fun i j => by
    have k1Impl : |(zzImpl T i j).re - ((rankLeMinpoly T).map re * (((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im)) i j| ≤ 1 := h2 (.inl i) j
    have k2Impl := spanLeCard_2 (A := (rankLeMinpoly T).map re) (B := ((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im) (a := 1)
      (fun i j => (h1.2.1 i j).trans (by norm_num)) (fun i j => (abs_neg _).ge.trans (h2 (.inr i) j)) i j
    linarith [abs_sub_abs_le_abs_sub (zzImpl T i j).re (((rankLeMinpoly T).map re * (((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im)) i j)]
  refine ⟨a, fun i j => ?_⟩
  have b : ∀ i j, |∑ k, morGt T (.inr k) i * (zzImpl T k j).re| ≤ g * (g + 1) := fun i j => absSumLeSumAbsSumLeCardNsmul univ (by positivity) fun k _ =>
    (abs_mul _ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) (h2 _ _)).trans (a _ _))
  have e : ssImpl T i j = wbImpl T i j + ((2⁻¹ : ℝ) : ℂ) *
      (∑ k, (morGt T (.inr k) i : ℂ) * zzImpl T k j + ∑ k, (morGt T (.inr k) j : ℂ) * zzImpl T k i) := by
    rw [ofReal_inv, ofReal_ofNat]
    simp only [ssImpl, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, mul_comm (zzImpl T _ i)]
    rfl
  have k := h3 i j
  simp only [e, add_re, re_ofReal_mul, re_sum, abs_le] at k
  rw [abs_le]
  constructor <;> linarith [k.1, k.2, (abs_le.1 (b i j)).1, (abs_le.1 (b i j)).2, (abs_le.1 (b j i)).1, (abs_le.1 (b j i)).2]

theorem surjectiveMvPolynomial {b : ℕ} (hb : iteratedTower 3 (g + 8) ≤ b) {T : Pt (g + r)} (h : CondSuccCondition b T) : ∃ x, symSigma x = T := by
  obtain ⟨⟨t1, t2⟩, S, hS, h⟩ := h
  obtain ⟨r1, r2⟩ := addBound_583 hS
  obtain ⟨-, ⟨s1', s2, ν, d, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩, s3Impl, -⟩ := hS
  obtain ⟨-, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := powLeNonnegative g
  have inlInr_2 : (0 : ℝ) < nonnegativeInProof g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ nonnegativeInProof g := by nlinarith
  have constInProof : 4 * (g + 1 : ℝ) ≤ nonnegativeInProof g := by nlinarith
  have e0 : 0 < 1 / (nonnegativeInProof g : ℝ) ^ 4 := by positivity
  have e2 : (nonnegativeInProof g : ℝ) ^ 2 * ((nonnegativeInProof g : ℝ) ^ 2 * (1 / (nonnegativeInProof g : ℝ) ^ 4)) = 1 := by field_simp
  have e3Impl : 1 / (nonnegativeInProof g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
    (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
  have e4 : nonnegativeInProof g ^ 4 ≤ b := (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans
    ((E.nonnegativeBound_6 g).2.2.2.trans ((monotoneNatOfLeSuccAddBoundLe (by norm_num) _).trans hb))
  replace h := fun i j => (h i j).trans (one_div_le_one_div_of_le (pow_pos inlInr_2 4) (by exact_mod_cast e4))
  generalize 1 / (nonnegativeInProof g : ℝ) ^ 4 = ε at h e0 e2 e3Impl
  have mvPolynomialInProof : 0 < (nonnegativeInProof g : ℝ) ^ 2 * ε := by positivity
  have hr : ∀ i j, |(T i j).re| ≤ |(S i j).re| + ε := fun i j => by
    linarith [abs_sub_abs_le_abs_sub (T i j).re (S i j).re, show |(T i j).re - (S i j).re| ≤ ε from (abs_re_le_norm _).trans (h i j)]
  have hi : ∀ i j, |(T i j).im - (S i j).im| ≤ ε := fun i j => (abs_im_le_norm (T i j - S i j)).trans (h i j)
  have u : submonoidInProof_5 ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have analyticAtInProof := mulIdentity_201 u a4Impl fun i j _ => rfl
  obtain ⟨t0, -, b2Impl, -⟩ := pointSubmoduleIdentity_2 (Y := iioInProof ν d) (η := 0) 0 (fun _ => by simp) a1 a3 a4Impl ackBound_2 ackBound_3 (fun i => by linarith [a4Impl i])
    fun i j h => by simp [analyticAtInProof i j h]
  have dl : ∀ i, 8 * (nonnegativeInProof g * ε) ≤ d i := fun i => by
    have := (ptsLeDetIdentity t0).one i
    simp only [b2Impl, analyticAtInProof i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ inlInr_2
    nlinarith [mul_le_mul_of_nonneg_right cN (a4Impl i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (nonnegativeInProof g : ℝ) ^ 2 by nlinarith) mvPolynomialInProof.le]
  have η := mul_le_mul_of_nonneg_right n2Impl e0.le
  have sp : sym (isTranscendenceBasisEqTrdeg (rankLeMinpoly T)) = rankLeMinpoly T := symIdentity_2 t2.1
  obtain ⟨x1, c1, c3Impl⟩ := pointSubmoduleIdentity_7 (Y := matrixInProof_43 (isTranscendenceBasisEqTrdeg (rankLeMinpoly T))) (fun q => (isTranscendenceBasisEqTrdeg (rankLeMinpoly T) q).re)
    (fun q => (hr _ _).trans_lt (by linarith [show |(S (Fin.castAdd r q.1.1) (Fin.castAdd r q.1.2)).re| ≤ 1 / 2 from s2 _ _]))
    a1 a3 a4Impl ackBound_2 ackBound_3 dl fun i j h => (castNonnegMulLeMulOfNonnegRight u dl (by positivity) e0.le (fun i j _ => by
      rw [matrixInProof_43, sp, ← diagonalIdentity_4, ← a7]; exact hi _ _) (η.trans (by linarith [mul_pos inlInr_2 e0])) i j h).trans η
  have e := maxIdentity_10 c1 c3Impl
  have m1 := mul_nonsing_inv_cancel_left ((rankLeMinpoly T).map im) ((zzImpl T).map im) t2.2.det_pos.ne'.isUnit
  have m0 := mul_nonsing_inv_cancel_left ((rankLeMinpoly S).map im) ((zzImpl S).map im) s1'.2.det_pos.ne'.isUnit
  have prodEqMul : ∀ i j, |(((rankLeMinpoly S).map im)⁻¹ * (zzImpl S).map im) i j| ≤ 1 := fun i j => (abs_neg _).ge.trans (s3Impl (.inr i) j)
  generalize ((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im = α at m1
  generalize ((rankLeMinpoly S).map im)⁻¹ * (zzImpl S).map im = β at m0 prodEqMul
  have maxLeMaxRightMap := bindEqAdd (e ▸ matrixBoundMetricMem (isNonarchimedeanFactorial x1)) (A := α - β) (ε := ε + g * ε) fun i j => by
    rw [sp, show (rankLeMinpoly T).map im * (α - β) = (zzImpl T).map im - (zzImpl S).map im - ((rankLeMinpoly T).map im - (rankLeMinpoly S).map im) * β by
      rw [Matrix.mul_sub, Matrix.sub_mul, m1, m0]; abel]
    exact (abs_sub _ _).trans (add_le_add (hi _ _) (spanLeCard_2 (fun _ _ => hi _ _) prodEqMul i j))
  choose x2Impl h2 using fun p : Fin g × Fin r => mulEqU (c := (g + 2) ^ 2) (u := (zzImpl T p.1 p.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r1 p.1 p.2) e3Impl.le) (by nlinarith)))
  choose powBoundInProof_2 h3 using fun p : Fin g × Fin r => mulEqU (c := 3 / 2) (u := α p.1 p.2) (by
    have q := mul_le_mul_of_nonneg_right (show 16 * (g * (g + 1)) ≤ (nonnegativeInProof g : ℝ) ^ 2 by nlinarith) mvPolynomialInProof.le
    linarith [abs_sub_abs_le_abs_sub (α p.1 p.2) (β p.1 p.2), prodEqMul p.1 p.2, show |α p.1 p.2 - β p.1 p.2| ≤ _ from maxLeMaxRightMap p.1 p.2])
  choose powBoundInProof_8 h4 using fun p : ConstVarSaturationData r => mulEqU (c := (g + 2) ^ 2) (u := (wbImpl T p.1.1 p.1.2).re)
    ((hr _ _).trans_lt (lt_of_le_of_lt (add_le_add (r2 p.1.1 p.1.2) e3Impl.le) (by nlinarith)))
  let x : submoduleInl_3 g r → ℝ := Sum.elim x1 (Sum.elim (Sum.elim x2Impl powBoundInProof_2) (Sum.elim powBoundInProof_8 fun p => (wbImpl T p.1.1 p.1.2).im))
  have f1 : sym (fderivEqAdd x) = rankLeMinpoly T := (congrArg sym e).trans sp
  have f2 : coeffGt x = α := Matrix.ext fun i j => h3 (i, j)
  have f3Impl : adjoinEqA x = zzImpl T := Matrix.ext fun i j => Complex.ext (h2 (i, j)) (by
    change ((sym (fderivEqAdd x)).map im * coeffGt x) i j = _
    rw [f1, f2, m1]; rfl)
  have f4 : sigmaInProof x = isTranscendenceBasisEqTrdeg (wbImpl T) := funext fun p => Complex.ext (h4 p) rfl
  exact ⟨x, by rw [symSigma, f1, f3Impl, f4, symIdentity_2 (p := wbImpl T) (t1.submatrix _), reindexIdentity t1]⟩

theorem subMemSubmodule : EqvSymCondition := fun g r => by
  have hL : ∀ l, (fun x : submoduleInl_3 g r → ℝ => (√(1 + x l * x l))⁻¹) ∈ submoduleInProof_190 (submoduleInl_3 g r) := fun l =>
    List.mem_map_of_mem (f := fun l (x : submoduleInl_3 g r → ℝ) => (√(1 + x l * x l))⁻¹) (mem_toList.2 (mem_univ l))
  letI := Classical.decEq (submoduleInl_3 g r)
  refine ⟨submoduleInl_3 g r, inferInstance, this, symSigma, ?_, sqrtPosAddPos hL fun f hf => (List.mem_map.1 hf).imp fun _ h => h.2,
    fun _ _ => inj, analyticAtEqDet hL, powBoundCastInjective, fun b hb T => surjectiveMvPolynomial hb⟩
  have := cardLeMul_5 g
  have := cardLeMul_5 r
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end MixedSiegelBounds.C.EqvSymCondition
