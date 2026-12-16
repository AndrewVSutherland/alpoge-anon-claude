import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
import P.PureShimuraVarieties.GaloisActionOnPoints.TraceOneTrace

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.TendstoImplicitFunctionOfProdTheory
open Matrix Filter Topology PureShimura.L PosSemidefTraceSmulTheory
open NormedSpace (exp)

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]
  [DecidableEq κ] {f : E → Matrix κ κ ℝ} {u : E → κ → ℝ} {x : E}
theorem ift [CompleteSpace E] [FiniteDimensional ℝ F] {f : E × F → F} (analyticAtGtPolynomial : AnalyticAt ℝ f (x, 0)) (l : F →ₗ[ℝ] F)
    (i : Function.Injective l) (e : ∀ᶠ v in 𝓝 0, f (x, v) = l v) :
    ∃ ψ : E → F, Tendsto ψ (𝓝 x) (𝓝 0) ∧ ∀ᶠ p in 𝓝 (x, 0), f p = 0 ↔ ψ p.1 = p.2 := by
  have := FiniteDimensional.complete ℝ F
  have d := analyticAtGtPolynomial.hasStrictFDerivAt
  have lieLeNorm : (fderiv ℝ f (x, 0) ∘L .inr ℝ E F).IsInvertible := ⟨(LinearEquiv.ofInjectiveEndo l i).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v => (DFunLike.congr_fun ((d.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right x 0)).unique
      (l.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq e)) v).symm⟩
  exact ⟨_, d.tendsto_implicitFunctionOfProdDomain lieLeNorm, (d.eventually_apply_eq_iff_implicitFunctionOfProdDomain lieLeNorm).mono
    fun p k => by rwa [e.self_of_nhds, map_zero] at k⟩
def matrixInProof_19 (f : E → Matrix κ κ ℝ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem matrixInProof_19.det (h : matrixInProof_19 f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem matrixInProof_19.fderivIdentity (h : matrixInProof_19 f x) (d : (f x).det ≠ 0) : matrixInProof_19 (fun y => (f y)⁻¹) x := fun i j => by
  have e : ∀ A : Matrix κ κ ℝ, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
  refine ((h.det.inv d).mul (matrixInProof_19.det (f := fun u => (f u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
    (.of_forall fun u => e _)
  by_cases u : a = j
  · exact (analyticAt_const (v := (Pi.single i 1 : κ → ℝ) b)).congr (.of_forall fun _ => (updateRow_apply.trans (if_pos u)).symm)
  · exact (h a b).congr (.of_forall fun _ => (updateRow_apply.trans (if_neg u)).symm)
omit [DecidableEq κ] in
theorem matrixInProof_19.valuationStrictBound (h : matrixInProof_19 f x) (k : AnalyticAt ℝ u x) : AnalyticAt ℝ (fun y => f y *ᵥ u y) x :=
  analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ fun j _ => (h i j).mul (analyticAt_pi_iff.1 k j)
omit [DecidableEq κ] [Fintype κ] in
theorem matrixInProof_19.natDegreeNeEval [FiniteDimensional ℝ E] (A : Matrix κ κ ℝ) (l : E →ₗ[ℝ] Matrix κ κ ℝ) : matrixInProof_19 (fun y => A + l y) x := fun i j =>
  analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ l)).analyticAt x)
end

variable {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ}
theorem isOpenMemTarget (h : c ∈ D.X) : ∀ᶠ y in 𝓝 c, y ∈ pts D.L → y ∈ D.X := by
  have h0 := yMemPts h
  have cp : Continuous (addSubmonoidOneBound D.L c) := by unfold addSubmonoidOneBound matrixInProof_21; fun_prop
  have ce := (N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity.2 D).1
  have K : IsCompact {Y | Y ⬝ᵥ matrixInProof_17 D.L c *ᵥ Y ≤ 1} := existsValuationSubringAlgebraMap (matrixPosDef h0) 1 (isClosed_le (by fun_prop) continuous_const) fun _ => id
  have oneMemPow : IsOpen {p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ | addSubmonoidOneBound D.L c p.1 < D.n + p.2 ⬝ᵥ matrixInProof_17 D.L c *ᵥ p.2} :=
    isOpen_lt (cp.comp continuous_fst) (by fun_prop)
  have c2 : Continuous fun p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ => exp (ad D.L ℝ (-p.2)) *ᵥ p.1 :=
    (ce.comp' continuous_snd.neg).matrix_mulVec continuous_fst
  have powBoundInProof := IsOpen.preimage c2 (isOpen_ne_fun (f := fun z => (4 + (ad D.L ℝ c - ad D.L ℝ z) ^ 2).det) (by fun_prop)
    (continuous_const (y := 0)))
  have o := oneMemPow.union powBoundInProof
  generalize hO : (_ ∪ _ : Set (MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ)) = O at o
  filter_upwards [(cp.tendsto c).eventually_le_const ((nIdentity_16 h0).trans_lt (lt_add_one _)),
    K.eventually_forall_of_forall_eventually (x₀ := c) (P := fun y Y => (y, Y) ∈ O) fun Y _ => o.mem_nhds (hO.le <| by
      by_cases z : Y = 0
      · exact .inr (by simpa [z, valueEqZero] using (PosDef.ofNat 4).det_pos.ne')
      · exact .inl ((nIdentity_16 h0).trans_lt (lt_add_of_pos_right _ ((matrixPosDef h0).dotProduct_mulVec_pos z))))] with y a b m
  obtain ⟨Y, p, z, k, t, rfl⟩ := aevalIff_3 h0 m
  have := low h0 p
  rw [addSubmonoidOneBound, oneLeFinrank, p.sNeMass h0 rfl, ← p.sNeMass h0 t] at this
  have d := (hO.ge (b Y (le_of_add_le_add_left (this.trans a)))).resolve_left this.not_gt
  rw [Set.mem_preimage, mulVec_mulVec, matrixMapNegEq, mul_eq_one_comm.1 (expEqOne_2 _), one_mulVec] at d
  rw [statement_eq_proof_type h0 k t d]
  exact expMembership Y h

theorem aevalIdentity_12 {n : ℕ} {A : FlipCondition n ℝ} {v : MatrixMvPolynomialCondition n ℝ} {t : ℝ} (p : A *ᵥ A *ᵥ v = -v) (e : exp (t • A) *ᵥ v = v)
    (e' : exp (t • A) *ᵥ A *ᵥ v = A *ᵥ v) (z : Complex.exp (t * Complex.I) ≠ 1) : v = 0 := by
  have k : Real.cos t • v - Real.sin t • A *ᵥ v = v := dotProduct_eq _ _ fun u => by
    have d := fun t => (((Real.hasDerivAt_cos t).fun_mul (AutomorphicForms.G.hasDerivAtGtNormedSpace A u v t)).fun_sub ((Real.hasDerivAt_sin t).fun_mul
      (AutomorphicForms.G.hasDerivAtGtNormedSpace A u (A *ᵥ v) t))).congr_deriv (g' := 0) (by rw [p, mulVec_neg, dotProduct_neg]; ring)
    simpa [e, e', dotProduct_comm _ u, -mulVec_mulVec] using
      is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  have k' := congrArg (A *ᵥ ·) k
  simp only [mulVec_sub, mulVec_smul, p] at k'
  have s := Real.sin_sq_add_cos_sq t
  refine (smul_eq_zero.1 (show ((Real.cos t - 1) ^ 2 + Real.sin t ^ 2) • v = 0 by
    linear_combination (norm := module) (Real.cos t - 1) • k + Real.sin t • k')).resolve_left fun q => z ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show Real.cos t = 1 by nlinarith,
    show Real.sin t = 0 by nlinarith]
  simp

variable (c) in
def subalgebraInProof_6 (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℝ := (1 + ad D.L ℝ c ^ 2 - ad D.L ℝ c) + ad D.L ℝ y * ad D.L ℝ c ^ 2
variable (c) in
def equivPerm_2 (y : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D.n ℝ := (subalgebraInProof_6 c y)⁻¹ *ᵥ (y - c)
theorem equivPermEqSingle {b y : MatrixMvPolynomialCondition D.n ℝ} (p : PpImpl D.L c b) (e : (1 - ad D.L ℝ b) *ᵥ y = (1 + ad D.L ℝ b) *ᵥ c) (d : (subalgebraInProof_6 c y).det ≠ 0) :
    equivPerm_2 c y = b := by
  rw [equivPerm_2, show y - c = subalgebraInProof_6 c y *ᵥ b from ?_, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
  simp only [subalgebraInProof_6, add_mulVec, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, iffMatrixAddMulVec.1 p, mulVec_neg, mulVecDotProductEq b] at e ⊢
  linear_combination (norm := module) e

theorem aevalEqU : CharZeroIsAlgClosedCondition := fun D c h t z => by
  have h0 := yMemPts h
  have am : matrixInProof_19 (subalgebraInProof_6 c) c := matrixInProof_19.natDegreeNeEval _ (LinearMap.mulRight ℝ _ ∘ₗ matrixInProof_14 D.L ℝ)
  have d0 : (subalgebraInProof_6 c c).det ≠ 0 := by
    rw [show subalgebraInProof_6 c c = (1 - ad D.L ℝ c) * (1 - ad D.L ℝ c) by
      rw [subalgebraInProof_6]; linear_combination (norm := noncomm_ring) h0.1, det_mul]
    exact mul_self_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2)).symm.trans_ne (by
      rw [show (1 - ad D.L ℝ c) * (1 + 1 + ad D.L ℝ c + ad D.L ℝ c ^ 2) = 1 + 1 by
        linear_combination (norm := noncomm_ring) -h0.1]
      exact (PosDef.one.add PosDef.one).det_pos.ne')))
  have d1 := am.det.continuousAt.eventually_ne d0
  have differentiableOnIdentity : AnalyticAt ℝ (equivPerm_2 c) c := (am.fderivIdentity d0).valuationStrictBound (analyticAt_id.sub analyticAt_const)
  have ap : AnalyticAt ℝ (primrecGtUnpair_2 D.L c) 0 := (((matrixInProof_19.natDegreeNeEval 1 (-matrixInProof_14 D.L ℝ)).fderivIdentity (by simp)).valuationStrictBound ((matrixInProof_19.natDegreeNeEval 1 (matrixInProof_14 D.L ℝ)).valuationStrictBound
    (analyticAt_const (v := c)))).congr (.of_forall fun b => by simp only [primrecGtUnpair_2, mulVec_mulVec, sub_eq_add_neg]; rfl)
  have hm := rangeEqExp (L := D.L) (t • c)
  have g1 : exp (ad D.L ℝ (t • c)) *ᵥ c = c := ((N.AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity.1 _ _).1 0 c (by
    rw [matrixMapSmulEq, smul_mulVec, valueEqZero_5, smul_zero, zero_smul])).trans (by simp)
  have g2 := hm.colIdentity c
  have rtImpl := fun v p e e' => aevalIdentity_12 (A := ad D.L ℝ c) (v := v) p e e' z
  rw [g1] at g2
  rw [← matrixMapSmulEq] at rtImpl
  generalize exp (ad D.L ℝ (t • c)) = g₀ at hm g1 g2 rtImpl
  obtain ⟨π, p1, p2⟩ : ∃ π : MatrixMvPolynomialCondition D.n ℝ →L[ℝ] MatrixMvPolynomialCondition D.n ℝ, (∀ v, PpImpl D.L c (π v)) ∧ ∀ v, PpImpl D.L c v → π v = v :=
    ⟨LinearMap.toContinuousLinearMap ((ad D.L ℝ c).mulVecLin ∘ₗ (-(ad D.L ℝ c).mulVecLin)), fun v => mulVecMulVecNegMulVec h0 _,
      fun v p => (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (iffMatrixAddMulVec.1 p))⟩
  have p3Impl : ∀ v, PpImpl D.L c (g₀ *ᵥ π v) := fun v => iffMatrixAddMulVec.2 (by rw [← g2, ← g2, iffMatrixAddMulVec.1 (p1 v), mulVec_neg])
  have a1 : AnalyticAt ℝ (fun v => primrecGtUnpair_2 D.L c (π v)) 0 := ap.comp_of_eq (π.analyticAt 0) (map_zero π)
  have e1 : primrecGtUnpair_2 D.L c (π 0) = c := by rw [map_zero]; exact (matrixEqZero_24 h0).2.symm
  have a2 : AnalyticAt ℝ (fun p : (Fin D.n → Fin D.n → ℝ) × MatrixMvPolynomialCondition D.n ℝ => of p.1 *ᵥ primrecGtUnpair_2 D.L c (π p.2)) (g₀, 0) :=
    matrixInProof_19.valuationStrictBound (fun i j => show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × MatrixMvPolynomialCondition D.n ℝ => y.1 i j) _ from
      analyticAt_pi_iff.1 (show AnalyticAt ℝ (fun y : (Fin D.n → Fin D.n → ℝ) × MatrixMvPolynomialCondition D.n ℝ => y.1 i) _ from
        analyticAt_pi_iff.1 analyticAt_fst i) j) (a1.comp_of_eq analyticAt_snd rfl)
  have e2 : g₀ *ᵥ primrecGtUnpair_2 D.L c (π 0) = c := by rw [e1, g1]
  have d2 := (a2.continuousAt.tendsto.mono_right (congrArg 𝓝 e2).le).eventually (d1.and (isOpenMemTarget h))
  have b1Impl : ∀ᶠ v in 𝓝 0, π v ∈ L.fromBlocksIdentity D.L c := ((π.continuous.tendsto' 0 0 (map_zero π)).eventually
    (xMembership_20 h0 (matrixEqZero_24 h0).1)).mono fun v k => k (p1 v)
  obtain ⟨ψ, s1, s2⟩ := ift (E := Fin D.n → Fin D.n → ℝ) (f := fun p : (Fin D.n → Fin D.n → ℝ) × MatrixMvPolynomialCondition D.n ℝ => equivPerm_2 c (of p.1 *ᵥ primrecGtUnpair_2 D.L c (π p.2)) - p.2) (x := g₀)
    ((differentiableOnIdentity.comp_of_eq a2 e2).sub analyticAt_snd) (g₀.mulVecLin ∘ₗ π.toLinearMap - LinearMap.id)
    ((injective_iff_map_eq_zero _).2 fun v k => by
      have k : g₀ *ᵥ π v = v := sub_eq_zero.1 k
      have p := k ▸ p3Impl v
      rw [p2 v p] at k
      exact rtImpl v (iffMatrixAddMulVec.1 p) k (by rw [g2, k]))
    ((b1Impl.and ((Continuous.prodMk_right g₀).continuousAt.eventually d2)).mono fun v k => congrArg (· - v) (equivPermEqSingle (p3Impl v) (by
      have := congrArg (g₀ *ᵥ ·) ((evalIff_5 (z := c) k.1).1 rfl)
      simp only [add_mulVec, sub_mulVec, one_mulVec, mulVec_add, mulVec_sub, hm.colIdentity, g1] at this ⊢
      exact this) k.2.1))
  obtain ⟨A, u1, B, primrecGtUnpair, wittVector⟩ := eventually_prod_iff.1 ((nhds_prod_eq (x := g₀) (y := (0 : MatrixMvPolynomialCondition D.n ℝ))).ge (s2.and d2))
  have mvPolynomialBound_3 : ∀ y ∈ D.X, (subalgebraInProof_6 c y).det ≠ 0 → primrecGtUnpair_2 D.L c (π (equivPerm_2 c y)) = y := fun y m d => by
    obtain ⟨b, q, rfl⟩ := (isClosedIdentity h0).1.le ((connectedComponentInEqPtsEq h).ge m)
    rw [equivPermEqSingle q.1 ((evalIff_5 q).1 rfl) d, p2 b q.1]
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (d1.and ((differentiableOnIdentity.continuousAt.tendsto.mono_right (congrArg 𝓝
    (show equivPerm_2 c c = 0 by rw [equivPerm_2, sub_self, mulVec_zero])).le).eventually primrecGtUnpair))), fun O o => ?_⟩
  have gMemIdeal : ∀ v, π v ∈ L.fromBlocksIdentity D.L c → primrecGtUnpair_2 D.L c (π v) ∈ D.X := fun v k => (connectedComponentInEqPtsEq h).le ((isClosedIdentity h0).1.ge ⟨_, k, rfl⟩)
  filter_upwards [u1, s1.eventually (primrecGtUnpair.and (b1Impl.and ((tendsto_nhdsWithin_iff.2
    ⟨a1.continuousAt.tendsto.mono_right (congrArg 𝓝 e1).le, b1Impl.mono gMemIdeal⟩).eventually o)))] with g k1Impl k2Impl a
  obtain ⟨v1, v2, v3⟩ := wittVector k1Impl k2Impl.1
  refine ⟨_, k2Impl.2.2, (mvPolynomialBound_3 _ (v3 (MvPolynomialIsHomogeneousCondition.pts a.2 (mul_nonsing_inv g a.1) (yMemPts (gMemIdeal _ k2Impl.2.1)))) v2).symm.trans
    (congrArg (fun v => primrecGtUnpair_2 D.L c (π v)) (sub_eq_zero.1 (v1.2 rfl))), fun q m e => (mvPolynomialBound_3 q m.1 m.2.1).symm.trans
    (congrArg (fun v => primrecGtUnpair_2 D.L c (π v)) ((wittVector k1Impl m.2.2).1.1 (sub_eq_zero.2 ?_)).symm)⟩
  exact congrArg (equivPerm_2 c) ((congrArg (g *ᵥ ·) (mvPolynomialBound_3 q m.1 m.2.1)).trans e)

end PureShimura.GaloisActionOnPoints.TendstoImplicitFunctionOfProdTheory
