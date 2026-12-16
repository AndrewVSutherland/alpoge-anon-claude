import P.InvariantKernelsAndNorms.RootOfUnityAverages.OfRealHomEvalEqProdRoots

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
open AutomorphicForms.P (renameEqCoeff ringHomEqSupport E chartMulIdentity continuousInProof_5 continuousComapIdentity continuousInProof_10)
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem singleNonneg {m : ℕ} (j i : Fin m) : 0 ≤ (Pi.single j 1 : MatrixMvPolynomialCondition m ℝ) i := by by_cases e : i = j <;> simp [e]
def TrdegGeneralTypeCondition (y : MatrixMvPolynomialCondition D.n ℝ) (v : MatrixMvPolynomialCondition D.n ℂ) : ℝ := 𝐐[D, y] (re ∘ v) (re ∘ v) + 𝐐[D, y] (im ∘ v) (im ∘ v)
variable (hy : y ∈ D.X)
include hy
theorem ofRealLeMul {A B : FlipCondition D.n ℝ} {r : ℝ} (a : ∀ u, 𝐐[D, y] (A *ᵥ u) (A *ᵥ u) ≤ r * 𝐐[D, y] u u)
    (b : ∀ u, 𝐐[D, y] (B *ᵥ u) (B *ᵥ u) ≤ r * 𝐐[D, y] u u) (v : MatrixMvPolynomialCondition D.n ℂ) :
    TrdegGeneralTypeCondition y ((A.map ofReal + I • B.map ofReal) *ᵥ v) ≤ 4 * r * TrdegGeneralTypeCondition y v := by
  have e1 : re ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (re ∘ v) - B *ᵥ (im ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_sub_distrib]
  have e2 : im ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (im ∘ v) + B *ᵥ (re ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_add_distrib]
  rw [TrdegGeneralTypeCondition, e1, e2, TrdegGeneralTypeCondition]
  linarith [(addBound_2 hy).matrixGt_4 (A *ᵥ (re ∘ v)) (B *ᵥ (im ∘ v)), (addBound_2 hy).addIdentity_46 (A *ᵥ (im ∘ v)) (B *ᵥ (re ∘ v)), a (re ∘ v), a (im ∘ v),
    b (re ∘ v), b (im ∘ v)]
theorem powLeMul_65 (Z : MatrixMvPolynomialCondition D.n ℝ) {r σ : ℝ} (s : σ ^ 2 = 1) (a : 𝐐[D, y] Z Z ≤ r) (b : 𝐐[D, y] Z Z ^ 2 ≤ r) (v : MatrixMvPolynomialCondition D.n ℂ) :
    TrdegGeneralTypeCondition y (((σ : ℂ) • D.ofRealIdentity_2 Z ^ 2 + I • D.ofRealIdentity_2 Z) *ᵥ v) ≤ 4 * r * TrdegGeneralTypeCondition y v := by
  have := ofRealLeMul hy (A := σ • (ad D.L ℝ Z * ad D.L ℝ Z)) (B := ad D.L ℝ Z) (r := r) (fun u => by
    rw [smul_mulVec, N.A.matrixIdentity_39, s, one_mul, ← mulVec_mulVec]
    exact ((addBound_2 hy).mvPowerSeriesDvdDiagonal Z _).trans ((mul_le_mul_of_nonneg_left ((addBound_2 hy).mvPowerSeriesDvdDiagonal Z u) ((addBound_2 hy).valueNonneg_12 Z)).trans (by
      rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right b ((addBound_2 hy).valueNonneg_12 u))))
    (fun u => ((addBound_2 hy).mvPowerSeriesDvdDiagonal Z u).trans (mul_le_mul_of_nonneg_right a ((addBound_2 hy).valueNonneg_12 u))) v
  rwa [show (σ • (ad D.L ℝ Z * ad D.L ℝ Z)).map ofReal = (σ : ℂ) • D.ofRealIdentity_2 Z ^ 2 by
    rw [sq, N.AddEqOfEqSubTransposePowTheory.comapIdentityEqOfRealHom_2, ← ofRealIdentity_4]; ext; simp, ← N.AddEqOfEqSubTransposePowTheory.comapIdentityEqOfRealHom_2] at this
theorem comapIdentityNeZero {Z : MatrixMvPolynomialCondition D.n ℝ} {ν : ℝ} (n : D.n + 1 ≤ ν) (h : 16 * ν ^ 2 * 𝐐[D, y] Z Z < 1) :
    (renameEqCoeff (D.natDegreeNeEval_2 y) (D.e2 ((2 * I) • comapIdentity Z))).det ≠ 0 := fun d => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ u, D.natDegreeNeEval_2 y *ᵥ D.natDegreeNeEval_2 y *ᵥ u = D.natDegreeNeEval_2 y *ᵥ u := fun u => by rw [mulVec_mulVec, AutomorphicForms.P.interIdentity hy]
  rw [renameEqCoeff, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at e
  have e1 := congrArg (D.natDegreeNeEval_2 y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, pp, sub_self, add_zero, mulVec_zero] at e1
  rw [e1, zero_add, sub_eq_zero] at e
  rw [← e, show D.e2 ((2 * I) • comapIdentity Z) = 1 + (2 : ℂ) • (((-1 : ℝ) : ℂ) • D.ofRealIdentity_2 Z ^ 2 + I • D.ofRealIdentity_2 Z) by
    rw [Dt.e2, L.matrixMapSmulEq, smul_pow, mul_pow, I_sq, ← Dt.ofRealIdentity_2]; push_cast; module, add_mulVec, one_mulVec, mulVec_add, ← e,
    smul_mulVec, mulVec_smul] at e1
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have z := (addBound_2 hy).valueNonneg_12 Z
  have q := negMulNegMulAssocLe (L.yMemPts hy)
  have z1Impl : 𝐐[D, y] Z Z ≤ 1 := by nlinarith [mul_nonneg z (show 0 ≤ ν ^ 2 - 1 by nlinarith)]
  have k1Impl := powLeMul_65 hy Z (σ := -1) (by norm_num) le_rfl (by nlinarith) v
  generalize (((-1 : ℝ) : ℂ) • D.ofRealIdentity_2 Z ^ 2 + I • D.ofRealIdentity_2 Z) *ᵥ v = u at e1 k1Impl
  have k2Impl := powLeMul_65 hy y (σ := 1) (r := ν ^ 2) (by norm_num) (by nlinarith)
    (pow_le_pow_left₀ ((addBound_2 hy).valueNonneg_12 y) (by linarith) 2) u
  rw [show (((1 : ℝ) : ℂ) • D.ofRealIdentity_2 y ^ 2 + I • D.ofRealIdentity_2 y) *ᵥ u = v by
    rw [show ((1 : ℝ) : ℂ) • D.ofRealIdentity_2 y ^ 2 + I • D.ofRealIdentity_2 y = (-2 : ℂ) • D.natDegreeNeEval_2 y by rw [Dt.natDegreeNeEval_2]; push_cast; module, smul_mulVec]
    linear_combination (norm := module) (-1 : ℂ) • e1] at k2Impl
  have a := (addBound_2 hy).valueNonneg_12 (re ∘ v)
  have b := (addBound_2 hy).valueNonneg_12 (im ∘ v)
  have k3 : TrdegGeneralTypeCondition y v ≤ 0 := by
    have := k2Impl.trans (mul_le_mul_of_nonneg_left k1Impl (by positivity))
    nlinarith [add_nonneg a b, show TrdegGeneralTypeCondition y v = _ from rfl]
  rw [TrdegGeneralTypeCondition] at k3
  exact v0 (funext fun i => Complex.ext (congrFun ((addBound_2 hy).valueEqZero_59 (by linarith : 𝐐[D, y] (re ∘ v) (re ∘ v) = 0)) i)
    (congrFun ((addBound_2 hy).valueEqZero_59 (by linarith : 𝐐[D, y] (im ∘ v) (im ∘ v) = 0)) i))
variable {a : D.IsCompactIndLinearIndependentYData} {c : MatrixMvPolynomialCondition a.m ℝ}
theorem normEqDet (ζ : ℂ) : ‖MatrixRootCondition a c y ζ‖ = cardEqT D y * ‖(renameEqCoeff (D.natDegreeNeEval_2 y) (G a c ζ)).det‖ := by
  rw [MatrixRootCondition, AutomorphicForms.P.castGtEqDet, AutomorphicForms.P.ofApplyEqRange, ← norm_mul, ← (chartMulIdentity subMemSubmodule auImpl hy).det (chartMulIdentity subMemSubmodule auImpl hy).ringHomEqSupport, AutomorphicForms.P.starIdentity_13, kroneckerMapEqTrace]
theorem distBoundContinuousMem {S : Set ℂ} (p : IsPreconnected S) (z : 0 ∈ S) (h : ∀ ζ ∈ S, MatrixRootCondition a c y (I * (2 * ζ.im : ℝ)) ≠ 0) :
    ∀ ζ ∈ S, ∃ x, ComapIdentitySubmoduleCondition D (G a c ζ) y x := by
  obtain ⟨C, _, b, -⟩ := (distBound_5 D).2.2.2.2
  have cG : Continuous (G a c) := continuousInProof_5.comp (f := fun ζ : ℂ => a.subringExt (ζ • comapIdentity c)) (by simp only [subringExtEqMatrix]; fun_prop)
  have cjImpl : ∀ g, Continuous fun q => D.castGt (g * G a c q) y := fun g => continuous_iff_continuousAt.2 fun q => (analyticAtGtCastGt a c g y q).continuousAt
  have w : Continuous fun q : ℂ × MatrixMvPolynomialCondition D.n ℝ => comapIdentity q.2 - G a c q.1 *ᵥ comapIdentity y :=
    (continuousComapIdentity.comp continuous_snd).sub ((cG.comp continuous_fst).matrix_mulVec continuous_const)
  have cl : IsClosed {q : ℂ × MatrixMvPolynomialCondition D.n ℝ | ComapIdentitySubmoduleCondition D (G a c q.1) y q.2} := ((L.lieInProof_3 _ D.L _ D.mem).2.2.2.1.preimage
    continuous_snd).inter (isClosed_eq ((continuousInProof_10.comp continuous_snd).matrix_mulVec w) w)
  refine p.subset_of_closure_inter_subset (u := {ζ | ∃ x, ComapIdentitySubmoduleCondition D (G a c ζ) y x}) (isOpen_iff_mem_nhds.2 fun ζ ⟨x, t⟩ =>
    (matrixEqExp auImpl rangeLeStar hy (analyticAtInProof_4 a c ζ) (lieInProof_4 a c) t).1.mono fun q h => ⟨_, h⟩) ⟨0, z, y, (oneIdentity_200 a c).symm ▸ N.AddEqOfEqSubTransposePowTheory.grindInProof hy⟩
    fun ζ ⟨m, s⟩ => ?_
  obtain ⟨u, u1, primrecGtUnpair⟩ := mem_closure_iff_seq_limit.1 m
  choose x t using u1
  have l1 : Tendsto (fun i => ‖MatrixRootCondition a c y (I * (2 * (u i).im : ℝ))‖) atTop (𝓝 ‖MatrixRootCondition a c y (I * (2 * ζ.im : ℝ))‖) :=
    ((((cjImpl (kroneckerMapEqTrace D y)).comp (f := fun q : ℂ => I * (2 * q.im : ℝ)) (by fun_prop)).tendsto ζ).comp primrecGtUnpair).norm
  have p0 := norm_pos_iff.2 (h ζ s)
  have l2Impl := ((((((cjImpl 1).tendsto ζ).comp primrecGtUnpair).norm.pow 2).const_mul C).div l1 p0.ne').eventually_le_const (lt_add_one _)
  obtain ⟨x', -, φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := tendsto_subseq_of_frequently_bounded (x := x) (Metric.isBounded_closedBall (x := 0))
    ((l2Impl.and (l1.eventually_const_lt p0)).mono fun i k => mem_closedBall_zero_iff.2 (le_trans ((le_div_iff₀ k.2).2 (by
      rw [← c3Impl hy (t i), ← mul_assoc]
      simp only [Function.comp, one_mul]
      exact mul_le_mul_of_nonneg_right (b _ (t i).1).2.2.1 (sq_nonneg _))) k.1)).frequently
  exact ⟨x', cl.mem_of_tendsto ((primrecGtUnpair.comp mvPolynomialAeval_74.tendsto_atTop).prodMk_nhds mvPolynomialInProof_1022) (.of_forall fun i => t (φ i))⟩
theorem elimPos_4 (c0 : ∀ j, 0 ≤ c j) (ζ : ℂ) (h : 0 ≤ ζ.im) : ∃ x, ComapIdentitySubmoduleCondition D (G a c ζ) y x :=
  a.pos (ζ • comapIdentity c) (fun j => by simpa [comapIdentity] using mul_nonneg h (c0 j)) y hy
omit hy

theorem mvPolynomialEqLam : ContainsSpecialLinearElimCard_2 := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [matrixIdentity_37] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have hValuePos_28 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := distBoundContinuousMem hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (elimPos_4 hy (singleNonneg j) _ (by simpa using k)).elim fun _ t => valueNeZero_69 hy t) fun k => by
        rw [← norm_ne_zero_iff, normEqDet hy, G, subringExtEqMatrix, singleEqCardIdentity, show (I * (2 * ζ.im : ℝ)) • comapIdentity (cardIdentity_2 (a.N j)) =
          (2 * I) • comapIdentity (ζ.im • cardIdentity_2 (a.N j)) from funext fun i => by simp only [comapIdentity, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (valuePos_19 hy).ne' (norm_ne_zero_iff.2 (comapIdentityNeZero hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((addBound_2 hy).valueNonneg_12 (cardIdentity_2 (a.N j))))
        rw [N.A.matrixIdentity_39]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => epsilonSpecOfReal (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => epsilonEpsilonSpec y (G a (Pi.single j 1) z), fun t => ‖MatrixRootCondition a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / cardEqT D y,
    (tendstoGtSingle hy j).atTop_div_const (valuePos_19 hy), ?_, fun f hf z m => (analyticAtGt_16 hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(singleEqSubringExt a j z).subst (motive := fun g => ComapIdentitySubmoduleCondition D g y _) (T' z m), by
      rw [← singleEqSubringExt, c3Impl hy (T' z m), div_mul_cancel₀ _ (valuePos_19 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have naturalInProof_38 : δ ≤ 1 := by nlinarith
  have k := normBoundInProof_29 hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have k1Impl := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have k2Impl := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at k1Impl
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [normIdentity_24] at k
  refine (le_div_iff₀ (valuePos_19 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (valuePos_19 hy).le) k)
  push_cast
  nlinarith⟩
theorem ofRealInProof_8 : InfDistCondition_6 := fun _ _ _ => mvPolynomialEqLam

end PureShimura.InvariantKernel.H
