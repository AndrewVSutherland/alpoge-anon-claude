import P.InvariantKernelsAndNorms.RootOfUnityAverages.ReprMulVecMulVec
import P.SiegelModularVarieties.PureShimuraAssembly.UniformPoints
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.PureShimuraVarieties.HermitianSymmetricDomains.CenterInvariant
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SubLeftMulVecNeg
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SumIteMulVecSum

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.H
open Matrix Complex Filter Topology
open W (idealEqLog matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA BasisAevalIdentityCondition StarCastGtCondition Bd LinearIndependentEvalCondition)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt)
open AutomorphicForms.Y (epsilonEpsilonSpec epsilonSpecOfReal matrixEqExp trdegIdentity mulIdentity_6 subringExt_2 castGtIdentity_2 oneIdentity_12 castGtMembership_2 yIdentity_3 analyticAtGt gam)
open AutomorphicForms.P (valuationSubringValuation mulEqArithmeticAction mvPolynomialEqSum)
open U
open scoped N.endInProof

theorem auImpl : N.SubfieldCountableCondition := L.comapIdentityConnectedComponentIn
theorem subMemSubmodule : N.EqvSymCondition := L.continuousContinuous
theorem rangeLeStar : N.NumberFieldSubmoduleCondition := PureShimura.N.MatchScalarsInterMemTheory.fixedFieldMemIcc subMemSubmodule auImpl
theorem distBound_5 : BasisAevalIdentityCondition := AutomorphicForms.P.coneEqZero_2 subMemSubmodule auImpl L.lieInProof_3 L.lieInProof_6 L.lieInProof_9 L.lieInProof_13

theorem evalBoundInProof_21 (p : Polynomial ℂ) {a b : ℂ} {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : p.natDegree ≤ m)
    (h : ∀ r, p.eval r = 0 → t * ‖a - r‖ ≤ ‖b - r‖) : t ^ m * ‖p.eval a‖ ≤ ‖p.eval b‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, t * ‖a - r‖ ≤ ‖b - r‖) →
      t ^ s.card * ‖(s.map (a - ·)).prod‖ ≤ ‖(s.map (b - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul, Multiset.card_cons,
        pow_succ', mul_mul_mul_comm]
      exact mul_le_mul (h r (Multiset.mem_cons_self _ _)) (ih fun a m => h a (Multiset.mem_cons_of_mem m)) (by positivity)
        (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 t1 (p.card_roots'.trans d))
    (norm_nonneg _)).trans (k _ fun r m => h r (Polynomial.isRoot_of_mem_roots m))) (norm_nonneg _)
open Polynomial in
theorem natDegreeEqDet {n : ℕ} (A B E : FlipCondition n ℂ) : ∃ p : ℂ[X], p.natDegree ≤ n * 2 ∧ ∀ ζ, p.eval ζ = (A + ζ • B + ζ ^ 2 • E).det := by
  refine ⟨(of fun i j => C (E i j) * X ^ 2 + C (B i j) * X + C (A i j)).det, ?_, fun ζ => ?_⟩
  · rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => natDegree_quadratic_le).trans (by simp))
  · refine (RingHom.map_det (evalRingHom ζ) _).trans (congrArg det (Matrix.ext fun i j => ?_))
    simp
    ring

variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {k : ℕ} {ζ : ℂ} {γ : memPts D.n}
theorem valuePos_19 (h : x ∈ D.X) : 0 < cardEqT D x := AutomorphicForms.P.valuePos_30 subMemSubmodule auImpl h
theorem oneBound_33 (h : x ∈ D.X) : cardEqT D x ≤ 1 := let ⟨_, _, c, _⟩ := (distBound_5 D).2.2.2.2; (c x h).2.1
theorem valueNeZero_244 (hx : x ∈ D.X) (hy : y ∈ D.X) : D.castGt (kroneckerMapEqTrace D x) y ≠ 0 := fun c => (mul_pos (valuePos_19 hx) (valuePos_19 hy)).ne' (by
  rw [← AutomorphicForms.P.cardEqLinearMap subMemSubmodule auImpl hx hy, c, norm_zero, zero_pow two_ne_zero, mul_zero])
theorem canonicalHeightsMulNonneg {M : ℕ} (h : γ ∈ D.subMembership M) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((L.canonicalHeights D M).1 γ).1 h).1
theorem valueNonneg_88 : 0 ≤ idealEqLog D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
theorem powEqFinrank : idealEqLog D k f y ^ 2 = ‖f y‖ ^ 2 * cardEqT D y ^ k := by
  rw [idealEqLog, mul_pow, Real.sq_sqrt (x := cardEqT D y ^ k) (pow_nonneg (norm_nonneg _) _)]
theorem filterLeB (h : y ∈ D.X) : idealEqLog D k f y ≤ ‖f y‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (valuePos_19 h).le (oneBound_33 h)))
theorem arithmeticActionIdentity_17 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (hy : y ∈ D.X) (e : ‖f (arithmeticAction γ y)‖ = ‖D.castGt (adjoinEqA D γ) y‖ ^ k * ‖f y‖) :
    idealEqLog D k f (arithmeticAction γ y) = idealEqLog D k f y := (sq_eq_sq₀ valueNonneg_88 valueNonneg_88).1 (by
  rw [powEqFinrank, powEqFinrank, e, ← (valuationSubringValuation distBound_5 h hy).2.2]; ring)
theorem ofRealIdentity_4 {n : ℕ} (A B : FlipCondition n ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem ofRealInProof {g : FlipCondition D.n ℝ} (h : IsUnitCondition D g) : IsUnitCondition D (g.map ofReal) := ⟨(ofRealHom.map_det g).subst (h.1.map ofRealHom), fun x => by
  obtain ⟨u, v, rfl⟩ : ∃ u v, x = comapIdentity u + I • comapIdentity v := ⟨re ∘ x, im ∘ x, funext fun i => by simp [comapIdentity, mul_comm I]⟩
  simp only [L.addIdentity_2, L.matrixMapSmulEq, mulVec_add, mulVec_smul, ← L.comapIdentityEqOfReal, L.comapIdentityEqOfRealHom, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    ← ofRealIdentity_4, h.2]⟩
theorem toREqCardIdentity {n : ℕ} (v : MatrixMvPolynomialCondition n ℤ) : cardIdentity_2 v = fun i => (v i : ℝ) := funext fun _ => Rat.cast_intCast _
def matrixZModEqEval (Z : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℝ := 1 + ad D.L ℝ Z + (2⁻¹ : ℝ) • ad D.L ℝ Z ^ 2
theorem comapIdentityEqOfReal_5 (Z : MatrixMvPolynomialCondition D.n ℝ) : D.e2 (comapIdentity Z) = (matrixZModEqEval Z).map ofReal := by
  change _ = ofRealHom.mapMatrix _
  rw [matrixZModEqEval, map_add, map_add, map_one, Dt.e2, show ad D.L ℂ (comapIdentity Z) = ofRealHom.mapMatrix (ad D.L ℝ Z) from L.comapIdentityEqOfRealHom Z, ← map_pow]
  congr 1
  ext
  simp
theorem addIdentity_202 (Z v : MatrixMvPolynomialCondition D.n ℝ) : matrixZModEqEval Z *ᵥ v = v + ⁅Z, v⁆ + (2⁻¹ : ℝ) • ⁅Z, ⁅Z, v⁆⁆ := by
  rw [matrixZModEqEval, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]; rfl

variable (a : D.IsCompactIndLinearIndependentYData) (c : MatrixMvPolynomialCondition a.m ℝ)
def Yv : MatrixMvPolynomialCondition D.n ℝ := ∑ j, c j • cardIdentity_2 (a.N j)
def G (ζ : ℂ) : FlipCondition D.n ℂ := D.e2 (a.subringExt (ζ • comapIdentity c))
def MatrixRootCondition (x : MatrixMvPolynomialCondition D.n ℝ) (ζ : ℂ) : ℂ := D.castGt (kroneckerMapEqTrace D x * G a c ζ) x
def TopIsAlgebraicCondition (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) (ζ : ℂ) : ℂ := f (epsilonEpsilonSpec x (G a c ζ)) / D.castGt (G a c ζ) x ^ k
theorem subringExtEqMatrix (ζ : ℂ) : a.subringExt (ζ • comapIdentity c) = ζ • comapIdentity (Yv a c) := by
  ext i; simp [Dt.IsCompactIndLinearIndependentYData.subringExt, Yv, comapIdentity, toREqCardIdentity, Finset.mul_sum, mul_assoc]
theorem singleEqCardIdentity (j : Fin a.m) : Yv a (Pi.single j 1) = cardIdentity_2 (a.N j) := by simp [Yv, Pi.single_apply]
theorem singleEqSubringExt (j : Fin a.m) (ζ : ℂ) : G a (Pi.single j 1) ζ = D.e2 (a.subringExt (Pi.single j ζ)) :=
  congrArg (fun z => D.e2 (a.subringExt z)) (funext fun i => by by_cases e : i = j <;> simp [comapIdentity, e])
theorem lieInProof_4 (ζ : ℂ) : IsUnitCondition D (G a c ζ) := subringExt_2 auImpl a _
theorem addIdentity_39 (ζ ζ' : ℂ) : G a c (ζ + ζ') = G a c ζ * G a c ζ' := by rw [G, add_smul, (auImpl D).2.1]; rfl
theorem oneIdentity_200 : G a c 0 = 1 := by rw [G, subringExtEqMatrix, zero_smul, oneIdentity_12]
theorem singleIdentity_14 (ζ : ℂ) : G a c ζ = 1 + ζ • D.ofRealIdentity_2 (Yv a c) + ζ ^ 2 • (2 : ℂ)⁻¹ • D.ofRealIdentity_2 (Yv a c) ^ 2 := by
  rw [G, subringExtEqMatrix, Dt.e2, L.matrixMapSmulEq, smul_pow, smul_comm]; rfl
theorem analyticAtInProof_4 (p : ℂ) : submonoidInProof_3 (subalgebraInProof_14 p) (G a c) :=
  ElimSubmonoidCondition.e2 (D := D) (ElimSubmonoidCondition.prodIdentity_3 (c := fun ζ : ℂ => ζ • comapIdentity c) (subalgebraIffAnalyticAt.2 (analyticAt_id.smul analyticAt_const)) _)
theorem starEqX (s : ℝ) : G a c s = (matrixZModEqEval (s • Yv a c)).map ofReal := by
  rw [G, subringExtEqMatrix, ← comapIdentityEqOfReal_5]; congr 1; ext; simp [comapIdentity]
theorem powLeLam_2 (j : Fin a.m) : ∃ γ ∈ D.subMembership 3, ∀ i : ℕ, adjoinEqA D (γ ^ i) = G a (Pi.single j 1) ((6 * i : ℝ) : ℂ) := by
  obtain ⟨γ, g1, -, continuousLinearMapInProof⟩ := gam auImpl a 3 (Pi.single j 1)
  refine ⟨γ, g1, fun i => ?_⟩
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, ofReal_zero, oneIdentity_200]; exact L.idealIdentityEqOne
  | succ i ih =>
    rw [pow_succ, AutomorphicForms.P.mulIdentity_14, ih, Nat.cast_succ, mul_add, ofReal_add, addIdentity_39, singleEqSubringExt a j (6 * 1 : ℝ), continuousLinearMapInProof]
    refine congrArg (fun z => _ * D.e2 (a.subringExt z)) (funext fun i => ?_)
    by_cases e : i = j
    · simp [e]; norm_num
    · simp [e]
theorem analyticAtGtCastGt (g : FlipCondition D.n ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) (p : ℂ) : AnalyticAt ℂ (fun q => D.castGt (g * G a c q) x) p :=
  castGtMembership_2 ((submonoidInProof_3.const g).mul (analyticAtInProof_4 a c p)) x
theorem natDegreeIdentity_27 (x : MatrixMvPolynomialCondition D.n ℝ) : ∃ p : Polynomial ℂ, p.natDegree ≤ D.n * 2 ∧ ∀ ζ, p.eval ζ = MatrixRootCondition a c x ζ := by
  refine (natDegreeEqDet (D.natDegreeNeEval_2 D.y₀ * kroneckerMapEqTrace D x * D.e2 (D.co D.y₀ x) * D.natDegreeNeEval_2 D.y₀ + (1 - D.natDegreeNeEval_2 D.y₀))
    (D.natDegreeNeEval_2 D.y₀ * kroneckerMapEqTrace D x * D.ofRealIdentity_2 (Yv a c) * D.e2 (D.co D.y₀ x) * D.natDegreeNeEval_2 D.y₀)
    (D.natDegreeNeEval_2 D.y₀ * kroneckerMapEqTrace D x * ((2 : ℂ)⁻¹ • D.ofRealIdentity_2 (Yv a c) ^ 2) * D.e2 (D.co D.y₀ x) * D.natDegreeNeEval_2 D.y₀)).imp fun p h => ⟨h.1, fun ζ => ?_⟩
  rw [h.2, MatrixRootCondition, Dt.castGt, singleIdentity_14]
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  abel
theorem normIdentity_24 : ‖MatrixRootCondition a c x 0‖ = cardEqT D x := by rw [MatrixRootCondition, oneIdentity_200, mul_one, AutomorphicForms.cardEqT]
variable (hx : x ∈ D.X)
include hx
theorem traceEqSum_2 (s : ℝ) : ComapIdentitySubmoduleCondition D (G a c s) x (matrixZModEqEval (s • Yv a c) *ᵥ x) := by
  obtain ⟨y, t⟩ := a.pos ((s : ℂ) • comapIdentity c) (fun j => by simp [comapIdentity]) x hx
  have t' : ComapIdentitySubmoduleCondition D (G a c s) x y := t
  have e := yIdentity_3 (starEqX a c s ▸ t')
  rwa [← e]
theorem cardIdentityNeZero (j : Fin a.m) : ⁅cardIdentity_2 (a.N j), x⁆ ≠ 0 := fun h => by
  have h3 : ad D.L ℝ x *ᵥ cardIdentity_2 (a.N j) = 0 := by rw [L.mulVecDotProductEq, neg_eq_zero]; exact h
  have h4 := (AutomorphicForms.P.mvPolynomialEqAeval hx).2.dotProduct_mulVec_pos (x := cardIdentity_2 (a.N j)) fun e => a.ind.ne_zero j (funext fun i =>
    Int.cast_eq_zero.1 (congrFun ((toREqCardIdentity _).symm.trans e) i))
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
    mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.traceIdentity, (isNilpotent_trace_of_isNilpotent ⟨2, by
      rw [sq, ← mul_assoc, toREqCardIdentity, AutomorphicForms.Y.castRingHomIdentity_2, ← map_mul, ← map_mul, (a.mvPolynomialNeAeval j j j).2, map_zero, zero_mul]⟩).eq_zero,
    neg_zero] at h4
  exact lt_irrefl _ h4
theorem oneIdentityTrdegIdentityEq : TopIsAlgebraicCondition a c k f x 0 = f x := by
  rw [TopIsAlgebraicCondition, oneIdentity_200, trdegIdentity auImpl hx N.AddEqOfEqSubTransposePowTheory.mulOneOneMulVec (N.AddEqOfEqSubTransposePowTheory.grindInProof hx), AutomorphicForms.P.castGtEqOne distBound_5 hx, one_pow, div_one]
variable {a c}
theorem existsElimMulComm (h : ∃ y, ComapIdentitySubmoduleCondition D (G a c (I * ζ.im)) x y) : ∃ y, ComapIdentitySubmoduleCondition D (G a c ζ) x y := h.elim fun y t => ⟨_, by
  have := (mulIdentity_6 auImpl hx (lieInProof_4 a c _) t (lieInProof_4 a c ζ.re)).1 (traceEqSum_2 a c t.1 _)
  rwa [← addIdentity_39, mul_comm I, re_add_im] at this⟩
section
variable (t : ComapIdentitySubmoduleCondition D (G a c ζ) x y)
include t
theorem c3Impl : cardEqT D y * ‖D.castGt (G a c ζ) x‖ ^ 2 = ‖MatrixRootCondition a c x (I * (2 * ζ.im : ℝ))‖ := (castGtIdentity_2 auImpl a distBound_5 (z := ζ • comapIdentity c) hx t).trans (by
  rw [MatrixRootCondition, G, show -star (ζ • comapIdentity c) + ζ • comapIdentity c = (I * (2 * ζ.im : ℝ)) • comapIdentity c by
    ext j; apply Complex.ext <;> simp [comapIdentity, two_mul, add_mul]])
theorem cardConditionCardNe : D.castGt (G a c ζ) x ≠ 0 := ((distBound_5 D).1 _ (lieInProof_4 a c ζ) x hx y t).1
theorem idealInProof_19 (g : FlipCondition D.n ℂ) : D.castGt (g * G a c ζ) x = D.castGt g y * D.castGt (G a c ζ) x := ((distBound_5 D).1 _ (lieInProof_4 a c ζ) x hx y t).2.1 g
theorem valueNeZero_69 : MatrixRootCondition a c x ζ ≠ 0 := (idealInProof_19 hx t _).trans_ne (mul_ne_zero (valueNeZero_244 hx t.1) (cardConditionCardNe hx t))
theorem analyticAtGt_16 (h : D.OpensDifferentiableAtToMulData f) : AnalyticAt ℂ (fun q => f (epsilonEpsilonSpec x (G a c q))) ζ :=
  let ⟨e, _, b⟩ := matrixEqExp auImpl rangeLeStar hx (analyticAtInProof_4 a c ζ) (lieInProof_4 a c) t; analyticAtGt h (e.mono fun _ h => h.1) b
theorem analyticAtInProof_16 (h : D.OpensDifferentiableAtToMulData f) : AnalyticAt ℂ (TopIsAlgebraicCondition a c k f x) ζ := (analyticAtGt_16 hx t h).div
  (AnalyticAt.pow (f := fun q => D.castGt (G a c q) x) (castGtMembership_2 (analyticAtInProof_4 a c ζ) x) k) (pow_ne_zero _ (cardConditionCardNe hx t))
theorem normEqPow_4 : ‖TopIsAlgebraicCondition a c k f x ζ‖ ^ 2 * ‖MatrixRootCondition a c x (I * (2 * ζ.im : ℝ))‖ ^ k = idealEqLog D k f y ^ 2 := by
  have := norm_ne_zero_iff.2 (cardConditionCardNe hx t)
  rw [← c3Impl hx t, TopIsAlgebraicCondition, trdegIdentity auImpl hx (lieInProof_4 a c ζ) t, powEqFinrank, norm_div, norm_pow, mul_pow, div_pow, pow_right_comm _ 2 k]
  field_simp
theorem addIdentity_280 (h : ArithmeticActionCondition_2 D.L D.y₀ γ) {p : ℂ} (e : adjoinEqA D γ = G a c p) (l : f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * f y) :
    TopIsAlgebraicCondition a c k f x (ζ + p) = TopIsAlgebraicCondition a c k f x ζ := by
  have := (mulIdentity_6 auImpl hx (lieInProof_4 a c ζ) t (mulEqArithmeticAction h).1).1 ((mulEqArithmeticAction h).2.2 y t.1)
  rw [TopIsAlgebraicCondition, TopIsAlgebraicCondition, add_comm, addIdentity_39, ← e, trdegIdentity auImpl hx (N.AddEqOfEqSubTransposePowTheory.mulAssocMulNonsingInvCancelLeft (mulEqArithmeticAction h).1 (lieInProof_4 a c ζ)) this, trdegIdentity auImpl hx (lieInProof_4 a c ζ) t,
    idealInProof_19 hx t, l, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (valuationSubringValuation distBound_5 h t.1).1)]
theorem matrixZModEqCastRingHom : matrixZMod D y x * ‖MatrixRootCondition a c x ζ‖ ^ 2 = cardEqT D x * ‖MatrixRootCondition a c x (I * (2 * ζ.im : ℝ))‖ := by
  have := norm_ne_zero_iff.2 (valueNeZero_244 hx t.1)
  rw [← c3Impl hx t, MatrixRootCondition, idealInProof_19 hx t, matrixZMod, norm_mul]
  field_simp
end
theorem normBoundInProof_29 {S : Set ℂ} (T : ∀ ζ ∈ S, ∃ y, ComapIdentitySubmoduleCondition D (G a c ζ) x y) {u v : ℂ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : ∀ r ∉ S, t * ‖u - r‖ ≤ ‖v - r‖) : t ^ (D.n * 2) * ‖MatrixRootCondition a c x u‖ ≤ ‖MatrixRootCondition a c x v‖ := by
  obtain ⟨p, d, e⟩ := natDegreeIdentity_27 a c x
  rw [← e, ← e]
  exact evalBoundInProof_21 p t0 t1 d fun r z => h r fun m => (T r m).elim fun _ t => valueNeZero_69 hx t ((e r).symm.trans z)
theorem toSubmoduleBound_2 (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, ComapIdentitySubmoduleCondition D (G a c ζ) x y) {s t : ℝ} (s0 : 0 ≤ s) (l : s ≤ t) :
    ‖MatrixRootCondition a c x (I * s)‖ ≤ ‖MatrixRootCondition a c x (I * t)‖ := by
  have := normBoundInProof_29 hx (S := {ζ | 0 ≤ ζ.im}) T (u := I * s) (v := I * t) zero_le_one le_rfl fun r m => by
    have m : r.im < 0 := not_le.1 m
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im]
    nlinarith
  rwa [one_pow, one_mul] at this
theorem tendstoGtSingle (j : Fin a.m) : Tendsto (fun t : ℝ => ‖MatrixRootCondition a (Pi.single j 1) x (I * (2 * t : ℝ))‖) atTop atTop := by
  obtain ⟨p, -, hp⟩ := natDegreeIdentity_27 a (Pi.single j 1) x
  have d : 0 < p.degree := not_le.1 fun h => cardIdentityNeZero a hx j (by
    have fix : ∀ s : ℝ, x = matrixZModEqEval (s • cardIdentity_2 (a.N j)) *ᵥ x := fun s => by_contra fun c => by
      have t := traceEqSum_2 a (Pi.single j 1) hx s
      have e := matrixZModEqCastRingHom hx t
      have e2 : ∀ ζ, ‖MatrixRootCondition a (Pi.single j 1) x ζ‖ = cardEqT D x := fun ζ => by
        rw [← normIdentity_24 a (Pi.single j 1), ← hp, ← hp, Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [singleEqCardIdentity] at t e
      rw [e2, e2, ← sq, mul_eq_right₀ (pow_pos (valuePos_19 hx) 2).ne', matrixZMod, div_eq_one_iff_eq
        (pow_ne_zero _ (norm_ne_zero_iff.2 (valueNeZero_244 hx t.1))), mul_comm] at e
      exact ((distBound_5 D).2.2.2.1 x hx _ t.1 c).ne e
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [addIdentity_202, smul_lie, lie_smul] at h1 h2
    linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1)
  simp only [← hp]
  exact p.tendsto_norm_atTop d (by
    simp only [norm_mul, norm_I, norm_real, one_mul]
    exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp))

end PureShimura.InvariantKernel.H
