import P.PureShimuraVarieties.ShimuraDatumOperations.UX
import P.PureShimuraVarieties.ShimuraDatumOperations.UniformBounds
import P.PureShimuraVarieties.ShimuraDatumOperations.HconnMulKroneckerMul
import P.PureShimuraVarieties.GaloisActionOnPoints.GrindMatchScalars
import P.PureShimuraVarieties.GaloisActionOnPoints.ContractibleSpaceContractibleSpace
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows
set_option autoImplicit false
noncomputable section
namespace PureShimura.H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory
open Matrix Complex Filter Topology Metric SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps Kronecker PureShimura.MonodromyFramework PureShimura.MonodromyFramework.intermediateFieldInProof_13 PureShimura.L NormedSpace
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition)
theorem expIdentity_11 {p : Type} [Fintype p] {W : Submodule ℝ (p → ℝ)} {M : Matrix p p ℝ} (h : ∀ w ∈ W, M *ᵥ w ∈ W) {u : ℝ → p → ℝ}
    (d : ∀ t, HasDerivAt u (M *ᵥ u t) t) (m : u 0 ∈ W) : u 1 ∈ W := by
  obtain ⟨π, p1, p2⟩ : ∃ π : (p → ℝ) →ₗ[ℝ] p → ℝ, (∀ w ∈ W, π w = 0) ∧ ∀ w, w - π w ∈ W := by
    obtain ⟨g, e⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    exact ⟨LinearMap.id - W.subtype ∘ₗ g, fun w m => sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun e ⟨w, m⟩)).symm,
      fun w => by simp⟩
  have d' := fun t => (LinearMap.toContinuousLinearMap π).hasFDerivAt.comp_hasDerivAt t (d t)
  have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := 1)
    (K := ‖LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)‖) (fun t _ => (d' t).continuousAt.continuousWithinAt)
    (fun t _ => (d' t).hasDerivWithinAt) (p1 _ m) (fun t _ => by
      have := p1 _ (h _ (p2 (u t)))
      rw [mulVec_sub, map_sub, sub_eq_zero] at this
      exact (congrArg norm this).trans_le ((LinearMap.toContinuousLinearMap (π ∘ₗ M.mulVecLin)).le_opNorm _)) 1
      (Set.right_mem_Icc.2 zero_le_one)
  simpa only [show π (u 1) = 0 from this, sub_zero] using p2 (u 1)
theorem submatrixEqMul {p q : Type} [Fintype p] [Fintype q] (A : Matrix p p ℝ) (B : Matrix q q ℝ) (v : p → ℝ) (w : q → ℝ) (z : p × q) :
    ((A ⊗ₖ B) *ᵥ fun y => v y.1 * w y.2) z = (A *ᵥ v) z.1 * (B *ᵥ w) z.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, kroneckerMap_apply, mul_mul_mul_comm]
section
variable {g : MatrixMvPolynomialMatrixZeroLocus} {n : ℕ} (R₀ : MatrixSubmodulePosIsConnectedData g (Fin n))
def subsemiringMvPolynomial (S : Submodule ℂ (MatrixMvPolynomialCondition n ℝ → ℂ)) : Prop := ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : MatrixSubmodulePosIsConnectedData g p)
  (v : MatrixMvPolynomialCondition n ℝ → p → ℝ), S ≤ Submodule.span ℂ (Set.range fun i x => (v x i : ℂ)) ∧ ∀ x i,
    (∀ γ, v (cardIdentity_2 (R₀.ρ γ) *ᵥ x) i = (cardIdentity_2 (R.ρ γ) *ᵥ v x) i) ∧ DifferentiableAt ℝ (v · i) x ∧
      ∀ w, fderiv ℝ (v · i) x (R₀.K w *ᵥ x) = (R.K w *ᵥ v x) i
variable {R₀}
theorem subsemiringMvPolynomial.mul {S S'} (h : subsemiringMvPolynomial R₀ S) (h' : subsemiringMvPolynomial R₀ S') : subsemiringMvPolynomial R₀ (S * S') := by
  obtain ⟨p, _, _, R, v, a, b⟩ := h
  obtain ⟨q, _, _, R', v', a', b'⟩ := h'
  refine ⟨p × q, inferInstance, inferInstance, supportLeCard R R', fun x y => v x y.1 * v' x y.2, (mul_le_mul' a a').trans ?_,
    fun x i => ⟨fun γ => ?_, (b x _).2.1.mul (b' x _).2.1, fun w => ?_⟩⟩
  · rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨(i, j), funext fun x => ofReal_mul _ _⟩
  · rw [show cardIdentity_2 ((supportLeCard R R').ρ γ) = _ from cardIdentityIdentity_7 _ _, submatrixEqMul, ← (b x _).1, ← (b' x _).1]
  · rw [show (supportLeCard R R').K w = _ + _ from rfl, add_mulVec, Pi.add_apply, submatrixEqMul, submatrixEqMul, one_mulVec, one_mulVec,
      fderiv_fun_mul (b x _).2.1 (b' x _).2.1, ← (b x _).2.2, ← (b' x _).2.2]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
variable (R₀) in
def vanishingIdealIff : Subalgebra ℂ (MatrixMvPolynomialCondition n ℝ → ℂ) where
  carrier := {F | ∃ S, subsemiringMvPolynomial R₀ S ∧ 1 ∈ S ∧ F ∈ S}
  mul_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : MatrixMvPolynomialCondition n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b',
    Submodule.mul_mem_mul c c'⟩
  add_mem' := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.mul a', mul_one (1 : MatrixMvPolynomialCondition n ℝ → ℂ) ▸ Submodule.mul_mem_mul b b', by
    simpa only [mul_one, one_mul] using add_mem (Submodule.mul_mem_mul c b') (Submodule.mul_mem_mul b c')⟩
  algebraMap_mem' t := ⟨1, ⟨Unit, inferInstance, inferInstance, triv g Unit, fun _ _ => 1,
    Submodule.one_le.2 (Submodule.subset_span ⟨(), rfl⟩), fun x i => ⟨fun γ => by
      rw [show cardIdentity_2 ((triv g Unit).ρ γ) = 1 from cardIdentityEqOne, one_mulVec], differentiableAt_const _, fun w => by
        rw [show (triv g Unit).K w = 0 from rfl]; simp⟩⟩, Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem t⟩
theorem algebraMapIdentity (u1 : U1Impl) (primrecGtUnpair : U2Impl) {L : LieLattice n} {y : MatrixMvPolynomialCondition n ℝ} (hy : y ∈ pts L) (a : ∀ γ, MvPolynomialIsHomogeneousCondition L (cardIdentity_2 (R₀.ρ γ)))
    (b : ∀ w, ∃ z, R₀.K w = ad L ℝ z) : ElimSubmonoidCondition (vanishingIdealIff R₀) comapIdentity := fun i => by
  obtain ⟨R, r1, r2⟩ : ∃ R : MatrixSubmodulePosIsConnectedData g (Fin n × Fin n), (∀ γ, cardIdentity_2 (R.ρ γ) = cardIdentity_2 (R₀.ρ γ) ⊗ₖ (cardIdentity_2 (R₀.ρ γ⁻¹))ᵀ) ∧
      ∀ v, R.K v = R₀.K v ⊗ₖ (1 : FlipCondition n ℝ)ᵀ + (1 : FlipCondition n ℝ) ⊗ₖ (-R₀.K v)ᵀ :=
    ⟨supportLeCard R₀ (evalIdentity_3 u1 primrecGtUnpair R₀), fun γ => cardIdentityIdentity_7 (R₀.ρ γ) (R₀.ρ γ⁻¹)ᵀ, fun v => by rw [transpose_one]; rfl⟩
  have t0 : ∀ z, (ad L ℝ z).trace = 0 := fun z => mulMemOfReal (by
    have u := (detNeZero (R := ℝ) hy).isUnit
    have := congrArg (fun M => (M * (isKillingDistinct L ℝ)⁻¹).trace) (mulIdentity_13 (L := L) z)
    simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
    rwa [trace_mul_cycle, nonsing_inv_mul _ u, one_mul] at this)
  have k : ∀ A : FlipCondition n ℝ, (fun x => ((A * (ad L ℝ x + 1)).trace : ℂ)) ∈ Submodule.span ℂ
      (Set.range fun (j : Fin n × Fin n) x => ((ad L ℝ x + 1) j.1 j.2 : ℂ)) := fun A => by
    convert sum_mem (t := Finset.univ) fun j _ => sum_mem (t := Finset.univ) fun l _ =>
      Submodule.smul_mem _ (A j l : ℂ) (Submodule.subset_span (Set.mem_range_self (l, j))) using 1
    funext x
    simp only [trace, diag, mul_apply, ofReal_sum, ofReal_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨_, ⟨_, inferInstance, inferInstance, R, fun x j => (ad L ℝ x + 1) j.1 j.2, le_rfl, fun x j => ?_⟩, ?_, ?_⟩
  · have d := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ j.1 j.2 ∘ₗ matrixInProof_14 L ℝ)).hasFDerivAt (x := x) |>.add_const
      ((1 : FlipCondition n ℝ) j.1 j.2)
    refine ⟨fun γ => ?_, d.differentiableAt, fun w => (DFunLike.congr_fun d.fderiv _).trans ?_⟩
    · have e : cardIdentity_2 (R₀.ρ γ) * cardIdentity_2 (R₀.ρ γ⁻¹) = 1 := by rw [← cardIdentityCast, ← map_mul, mul_inv_cancel, map_one, cardIdentityEqOne]
      rw [r1, mulIdentity_417, mul_add, add_mul, mul_one, e,            ← (a γ).singleIdentity_3 e]
    · obtain ⟨z, e⟩ := b w
      rw [r2, add_mulVec, Pi.add_apply, mulIdentity_417, mulIdentity_417, ← Matrix.add_apply, e]
      exact congrFun (congrFun ((mulIdentity_3 z x).trans (by noncomm_ring)) _) _
  · convert k ((n : ℝ)⁻¹ • 1) using 1
    funext x
    rw [smul_mul_assoc, one_mul, trace_smul, trace_add, t0, trace_one, Fintype.card_fin, zero_add, smul_eq_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.pos.ne')]
    rfl
  · convert k (ad L ℝ (Pi.single i 1 ᵥ* (isKillingDistinct L ℝ)⁻¹)) using 1
    funext x
    rw [mul_add, mul_one, trace_add, t0, add_zero, ← traceIdentity, dotProduct_mulVec, vecMul_vecMul,
      nonsing_inv_mul _ (detNeZero hy).isUnit, vecMul_one, single_one_dotProduct]
    rfl
theorem cardIdentityEqZero (key : hImageDisjoint) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule g d e)} {Γ : Subgroup (submoduleAddSubmonoid g)}
    (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (hS : IsConnected S) {F} (hF : F ∈ vanishingIdealIff R₀) {x} (z : ∀ γ ∈ Γ, F (cardIdentity_2 (R₀.ρ γ) *ᵥ x) = 0) {A : FlipCondition n ℝ}
    (m : A ∈ Submodule.span ℝ {A | ∃ q ∈ S, ∃ q' ∈ S, A = R₀.K q.2.1 - R₀.K q'.2.1}) :
    ∀ γ ∈ Γ, F (cardIdentity_2 (R₀.ρ γ) *ᵥ exp A *ᵥ x) = 0 := fun γ hγ => by
  obtain ⟨_, ⟨p, _, _, R, v, a, b⟩, -, hF⟩ := hF
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (a hF)
  obtain ⟨M, m1, prodEqMul⟩ : ∃ M ∈ Submodule.span ℝ ((fun γ => cardIdentity_2 (R.ρ γ)) '' Γ), ∀ x i,
      fderiv ℝ (v · i) x (A *ᵥ x) = (M *ᵥ v x) i := by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨q, hq, q', hq', rfl⟩ := m
      exact ⟨_, k5 key hc hS R hq hq', fun x i => by simp only [sub_mulVec, map_sub, (b x i).2.2, Pi.sub_apply]⟩
    | zero => exact ⟨0, zero_mem _, fun x i => by simp⟩
    | add _ _ _ _ p q =>
      obtain ⟨⟨M, a, b⟩, M', a', b'⟩ := And.intro p q
      exact ⟨_, add_mem a a', fun x i => by simp only [add_mulVec, map_add, b, b', Pi.add_apply]⟩
    | smul t _ _ p =>
      obtain ⟨M, a, b⟩ := p
      exact ⟨_, Submodule.smul_mem _ t a, fun x i => by simp only [smul_mulVec, map_smul, b, Pi.smul_apply]⟩
  let l : (p → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ c
  have e : ∀ γ x, (∑ i, c i • fun x => (v x i : ℂ)) (cardIdentity_2 (R₀.ρ γ) *ᵥ x) = l (cardIdentity_2 (R.ρ γ) *ᵥ v x) := fun γ x => by
    simp only [l, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, real_smul, mul_comm,
      fun i => (b x i).1]
  have maxInProof_2 : ∀ w, w ∈ ⨅ γ ∈ Γ, LinearMap.ker (l ∘ₗ (cardIdentity_2 (R.ρ γ)).mulVecLin) ↔ ∀ γ ∈ Γ, l (cardIdentity_2 (R.ρ γ) *ᵥ w) = 0 := fun w => by
    simp only [Submodule.mem_iInf]
    rfl
  have ddImpl : ∀ t, HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ x) (A *ᵥ exp (t • A) *ᵥ x) t := fun t => by
    rw [mulVec_mulVec, (((Commute.refl A).smul_right t).exp_right).eq, ← mulVec_mulVec]
    exact hasDerivAt_pi.2 fun j => by simpa only [single_one_dotProduct] using AutomorphicForms.G.hasDerivAtGtNormedSpace A (Pi.single j 1) x t
  have := (maxInProof_2 _).1 (expIdentity_11 (M := M) (u := fun t => v (exp (t • A) *ᵥ x)) (fun w hw => Submodule.span_le
    (p := Submodule.comap ((mulVecBilin ℝ ℝ).flip w) _) |>.2 (by
      rintro _ ⟨δ, hδ, rfl⟩
      refine (maxInProof_2 _).2 fun γ hγ => Eq.trans (congrArg l ?_) ((maxInProof_2 _).1 hw _ (mul_mem hγ hδ))
      rw [map_mul, cardIdentityCast]
      exact mulVec_mulVec _ _ _) m1) (fun t => hasDerivAt_pi.2 fun i =>
        ((b _ i).2.1.hasFDerivAt.comp_hasDerivAt t (ddImpl t)).congr_deriv (prodEqMul _ i))
    ((maxInProof_2 _).2 fun γ hγ => by rw [← e, zero_smul, NormedSpace.exp_zero, one_mulVec, z γ hγ])) γ hγ
  rwa [one_smul, ← e] at this
end
variable {D : Dt}
theorem ackBound (ch : N.EqvSymCondition) {𝓡 : Subalgebra ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ)} (h : ElimSubmonoidCondition 𝓡 comapIdentity) (P : MvPolynomial (Fin D.n) ℂ) :
    ∃ F ∈ 𝓡, ∀ x ∈ D.X, MvPolynomial.eval (D.co D.y₀ x) P = 0 ↔ F x = 0 := by
  have a : submonoidInProof_3 𝓡 D.pm := by
    have := submonoidInProof_3.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) fun i j => sub_mem (submonoidInProof_3.smul (𝓡.algebraMap_mem I) h.ad i j) (h.ad.mul h.ad i j)
    simp only [← sq] at this
    exact this
  have b : SumMemSumFnCondition 𝓡 fun x => D.pm x * D.pm D.y₀ + (1 - D.pm x) * (1 - D.pm D.y₀) := (a.mul (.const _)).add
    (submonoidInProof_3.mul (fun i j => sub_mem (submonoidInProof_3.const 1 i j) (a i j)) (.const _))
  suffices k : ∃ F ∈ 𝓡, ∃ G ∈ 𝓡, ∀ x ∈ D.X, G x ≠ 0 ∧ MvPolynomial.eval (D.co D.y₀ x) P * G x = F x from
    k.imp fun F ⟨m, _, _, k⟩ => ⟨m, fun x hx => by rw [← (k x hx).2, mul_eq_zero, or_iff_left (k x hx).1]⟩
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨_, 𝓡.algebraMap_mem c, 1, one_mem _, fun x _ => by simp⟩
  | add p q i j =>
    obtain ⟨⟨F, f, G, g, i⟩, F', f', G', g', j⟩ := And.intro i j
    exact ⟨_, add_mem (mul_mem f g') (mul_mem f' g), _, mul_mem g g', fun x m => ⟨mul_ne_zero (i x m).1 (j x m).1, by
      simp only [map_add, Pi.add_apply, Pi.mul_apply, ← (i x m).2, ← (j x m).2]
      ring⟩⟩
  | mul_X p k i =>
    obtain ⟨F, f, G, g, i⟩ := i
    refine ⟨_, mul_mem f (𝓡.smul_mem (submonoidInProof_3.valuationStrictBound b.countableLeIntermediateField (a.valuationStrictBound fun i => 𝓡.algebraMap_mem (comapIdentity D.y₀ i)) k) I), _, mul_mem g b.det,
      fun x m => ?_⟩
    have n := (((ch D).1 _ AlgImpl.memConnectedComponentInMemMem).2 x m).2.2.1
    refine ⟨mul_ne_zero (i x m).1 n, ?_⟩
    rw [map_mul, MvPolynomial.eval_X, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, (i x m).2, Dt.co, Matrix.inv_def,
      Ring.inverse_eq_inv', smul_mulVec, smul_comm, Pi.smul_apply, smul_eq_mul, mul_comm _⁻¹]
    exact congrArg _ (inv_mul_cancel_right₀ n _)
theorem xEqExp (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) {U y x} (h : D.SubSubmoduleCondition U y) (m : x ∈ D.submoduleSubmodule U y) :
    ∃ z ∈ submoduleInProof_2 U, x = exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ y := by
  have h0 := yMemPts h.1
  have k : ∀ y, D.SubSubmoduleCondition U y → ∀ v ∈ submoduleInProof_2 U, matrixInProof_21 D.L y *ᵥ v ∈ submoduleInProof_2 U := fun y h v m => by
    rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem m (Submodule.smul_mem _ _ (wMembership h.2.2 _ (wMembership h.2.2 _ m)))
  have h' := ((dimInProof_3 D U y h).1 x m).1
  obtain ⟨Y, p, rfl⟩ := GaloisActionOnPoints.PosSemidefTraceSmulTheory.mNePolynomial h.1 m.1
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h0) (p.sym h0)
  obtain ⟨d⟩ := mulEqOneCommMatrix (matrixPosDef h0) (c.sym (GaloisActionOnPoints.PosSemidefTraceSmulTheory.eeImpl 1))
  have e := GaloisActionOnPoints.PosSemidefTraceSmulTheory.aMemIntermediateField h0 p c 1
  rw [one_smul] at e
  have := d.adjoinLeSubmodule (U := submoduleInProof_2 U) (fun v m => by
    have := k _ h _ (k _ h' v m)
    rwa [mulVec_mulVec, e, ← mul_assoc, matrixEqOne_6 h0.1, one_mul] at this)
    ((fun a => a / (Real.exp a - 1)) ∘ fun t => Real.log t / -2) _ m.2
  rw [show GaloisActionOnPoints.PosSemidefTraceSmulTheory.oneLeFinrank D.L y Y - y = (c.F Real.exp - 1) *ᵥ y by rw [sub_mulVec, one_mulVec, ← (expIdentity_7 c).1]; rfl,
    mulVec_mulVec, c.ext' (M := _ * _) (N := ad D.L ℝ Y) fun a _ v hvImpl => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, c.eNNRealIdentity hvImpl, mulVec_sub, mulVec_smul, d.eNNRealIdentity (c.eNNRealIdentity hvImpl _), hvImpl, smul_smul,
        ← sub_smul, Function.comp_apply, GaloisActionOnPoints.PosSemidefTraceSmulTheory.eeImpl, Real.log_exp, mul_one, mul_div_cancel_left₀ _ (by norm_num),
        ← sub_one_mul]
      obtain rfl | n := eq_or_ne a 0
      · simp
      · rw [mul_div_cancel₀ _ (sub_ne_zero.2 (mt (Real.exp_eq_one_iff a).1 n))]] at this
  exact ⟨_, this, by rw [mulVecDotProductEq Y, mulVec_neg, mulVecLinApplyMulVecMulVecEq h.1 ((iffMulVecLinApplyMulVecNeg h0).2 p), neg_neg]; rfl⟩
end PureShimura.H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory
