import P.SiegelModularVarieties.UniformizingMaps.ConnAnalyticAtBilinear
import P.PureShimuraVarieties.LieLattices.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura PureShimura.naturalInProof_48 PureShimura.SubmoduleCondition_4 MixedShimura.A SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt idealMvPowerSeries_2 matrixInProof_37 existsNeZeroInjective MvPolynomialMetricCondition)
open SiegelModularVarieties.SequenceOfBlowupsCondition (sym)
open SymplecticEmbeddingZilberPink.ToCConjOfRealTheory (subringInProof_2)

theorem evalNeBall (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) {D : Dt} {y : ℂ → MatrixMvPolynomialCondition D.n ℝ} {Q : ℂ → FlipCondition D.n ℂ} (ar : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ D.X)
    (cl : ∀ t ∈ ball (0 : ℂ) 1, PureShimura.G.CorollariesLogCotangentCarrier D (y t) (Q t)) (j) : ∃ p q : MvPolynomial _ ℂ, eval (existsNeZeroInjective Q 0) p ≠ 0 ∧
      ∀ t ∈ ball (0 : ℂ) 1, eval (existsNeZeroInjective Q t) p * D.co D.y₀ (y t) j = eval (existsNeZeroInjective Q t) q := by
  have h0 := memConnectedComponentInMemMem_3 D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar t ht)
  let T : FlipCondition D.n ℂ → MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.natDegreeNeEval_2 D.y₀ * A) ∘ₗ matrixInProof_14 D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.natDegreeNeEval_2 D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v hvImpl => ?_
    rw [← (subIdentity_108 (submoduleInProof_294 h0 (k 0 z0).1) hvImpl).1, ← vIdentity_6 ((centerInvariant auImpl h0 (k 0 z0).1 (k 0 z0).2.1).1 v hvImpl), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.natDegreeNeEval_2 D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => evalEqAdd_3 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.natDegreeNeEval_2 D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => evalEqAdd_3 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.natDegreeNeEval_2 D.y₀ - D.pm D.y₀)) 0
  have mulBoundInProof_3 : ∀ t, (eval (existsNeZeroInjective Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine ⟨(Matrix.of M).det, ((Matrix.of M).adjugate *ᵥ r) j, ?_, fun t ht => ?_⟩
  · rw [RingHom.map_det, mulBoundInProof_3, hS, LinearMap.toMatrix'_id, det_one]
    exact one_ne_zero
  · have w := submoduleInProof_294 h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.natDegreeNeEval_2 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := subIdentity_108 w ((centerInvariant auImpl h0 (k t ht).1 (k t ht).2.1).2 _ (submoduleInProof_450 (ar t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (mulEqOne_11 h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (existsNeZeroInjective Q t) ∘ r = (eval (existsNeZeroInjective Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [mulBoundInProof_3, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have e3Impl := (eval (existsNeZeroInjective Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at e3Impl
    exact e3Impl.symm

def differentiableAtGtIntegral (G : ℕ) : Matrix (Fin G) (idealMvPowerSeries_2 G) ℂ := fromCols 1 0
theorem fromRowsEqS {G : ℕ} (S T : Pt G) : differentiableAtGtIntegral G * fromRows S T = S := by simp [differentiableAtGtIntegral, fromCols_mul_fromRows]
theorem fromRowsEqT_2 {G : ℕ} (S T : Pt G) : lo G * fromRows S T = T := by simp [lo, fromCols_mul_fromRows]
section
variable {N N' : Type} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
theorem toBlocksIdentity_21 {p : Matrix N N ℂ} {p' : Matrix N' N' ℂ} {Q} (h : CorollariesLogCotangentCarrier (fromBlocks p 0 0 p') (fromBlocks 1 0 0 0) Q) :
    ((1 - p) * Q.toBlocks₁₁ = 0 ∧ ∃ u, Q.toBlocks₁₁ * u = p) ∧ (1 - p') * Q.toBlocks₂₂ = 0 ∧ ∃ u, Q.toBlocks₂₂ * u = p' := by
  obtain ⟨⟨h1, u, h2⟩, h3⟩ := h
  rw [← fromBlocks_toBlocks Q] at h1 h2 h3
  rw [← fromBlocks_toBlocks u] at h2
  rw [fromBlocksIdentity_5, ← fromBlocks_zero] at h1
  simp only [fromBlocks_multiply, fromBlocks_inj, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
    zero_add] at h1 h2 h3
  simp only [h3.2.1, ← h3.2.2.1, Matrix.zero_mul, add_zero, zero_add] at h2
  exact ⟨⟨h1.1, _, h2.1⟩, h1.2.2.2, _, h2.2.2.2⟩
omit [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
theorem fderivGtEqFromBlocks {m : ℕ} (q : _ → Matrix N N ℂ) (q' : _ → Matrix N' N' ℂ) (z : Fin m → ℂ) :
    fderivGt (fun a => fromBlocks (q a) 0 0 (q' a)) z = fromBlocks (fderivGt q z) 0 0 (fderivGt q' z) := by
  ext (i | i) (k | k) <;> simp [fderivGt, Matrix.sum_apply]
end
variable {g r L M : ℕ} {B : SubmoduleFinAttributeCandData g}
def pXImpl (x : B.P r) : Matrix (idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) (idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) ℂ := fromBlocks (matrixInProof_37 x.1 * lo (g + r)) 0 0 (B.D.natDegreeNeEval_2 x.2)

theorem ballMemBallSelfGt (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) {z : ℂ → B.P r} {Q} {n : ℕ} (m : ∀ t ∈ ball (0 : ℂ) 1, (z t).2 ∈ B.D.X) (differentiableAtGtTop : SiegelModularVarieties.OpensDifferentiableAtToMulData fun t => contDiffAtEqFderiv (z t))
    (ho : SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective Q)) (cl : ∀ t ∈ ball (0 : ℂ) 1, CorollariesLogCotangentCarrier (pXImpl (z t)) (fromBlocks 1 0 0 0) (Q t)) (rk : MvPolynomialMetricCondition n (existsNeZeroInjective Q)) :
    MvPolynomialMetricCondition n fun t => contDiffAtEqFderiv (z t) := by
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices ∀ j, ∃ p q : MvPolynomial _ ℂ, eval (existsNeZeroInjective Q 0) p ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, eval (existsNeZeroInjective Q t) p * contDiffAtEqFderiv (z t) j = eval (existsNeZeroInjective Q t) q from
    (a.G.f.conjInProof_17 _ _ n _ _ ho differentiableAtGtTop rk).2 fun j => (this j).elim fun p ⟨q, h1, h2⟩ => ⟨.C p * .X - .C q, ⟨0, z0, fun e => h1 (by
      simpa [Polynomial.coeff_C] using congrArg (·.coeff 1) e)⟩, fun t u => by simp [h2 t u]⟩
  rintro (j | j)
  · obtain ⟨u, hu⟩ := (toBlocksIdentity_21 (cl 0 z0)).1.2
    let K := MvPolynomial ((idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) × (idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n)) ℂ
    let P := fun A : Matrix (Fin (g + r)) (idealMvPowerSeries_2 (g + r)) ℂ => A.map (C : ℂ → K) *
      (of fun i k => MvPolynomial.X (.inl i, .inl k) : SiegelModularVarieties.matrixSymplecticGroup (g + r) K) * (u * matrixInProof_37 (0 : Pt (g + r))).map (C : ℂ → K)
    have e : ∀ t A, (eval (existsNeZeroInjective Q t)).mapMatrix (P A) = A * (Q t).toBlocks₁₁ * (u * matrixInProof_37 (0 : Pt (g + r))) := fun t A => by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
      congr 1
      exacts [congrArg₂ _ (Matrix.ext fun _ _ => eval_C _) (Matrix.ext fun _ _ => eval_X _), Matrix.ext fun _ _ => eval_C _]
    refine ⟨(P (lo (g + r))).det, (P (differentiableAtGtIntegral (g + r)) * (P (lo (g + r))).adjugate) j.1 j.2, ?_, fun t ht => ?_⟩
    · rw [RingHom.map_det, e, Matrix.mul_assoc, ← Matrix.mul_assoc _ u, hu, Matrix.mul_assoc, matrixEqOne_74, matrixEqA_3, det_one]
      exact one_ne_zero
    · have c := (toBlocksIdentity_21 (cl t ht)).1.1
      rw [sub_mul, one_mul, sub_eq_zero] at c
      have c' : (eval (existsNeZeroInjective Q t)).mapMatrix (P (differentiableAtGtIntegral (g + r))) = (z t).1 * (eval (existsNeZeroInjective Q t)).mapMatrix (P (lo (g + r))) := by
        rw [e, e, ← Matrix.mul_assoc (z t).1, ← Matrix.mul_assoc (z t).1]
        conv_lhs => rw [c, ← Matrix.mul_assoc, ← Matrix.mul_assoc (differentiableAtGtIntegral (g + r)), ← Matrix.mul_assoc (differentiableAtGtIntegral (g + r)), matrixInProof_37, fromRowsEqS, Matrix.mul_assoc]
      refine Eq.symm (congrFun (congrFun (show (eval (existsNeZeroInjective Q t)).mapMatrix _ = eval (existsNeZeroInjective Q t) (P (lo (g + r))).det • (z t).1 from ?_) j.1) j.2)
      rw [map_mul, c', RingHom.map_adjugate, mul_assoc, mul_adjugate, RingHom.map_det, mul_smul_comm, mul_one]
  · obtain ⟨p, q, h⟩ := evalNeBall x.ch x.aut (Q := fun t => (Q t).toBlocks₂₂) m (fun t u => (toBlocksIdentity_21 (cl t u)).2) j
    exact ⟨rename (Prod.map .inr .inr) p, rename (Prod.map .inr .inr) q, by simp only [eval_rename]; exact h⟩

theorem analyticAtEqFderivGt (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (l2Impl : MinpolyIdentityIsOpenCondition) (G : AddSubmonoidAevalCondition B r L M) {l : B.L r} {y} (inlEqMvPolynomial : SubSubmoduleCondition l y) :
    ∃ (q : _ → MonodromyFramework.matrixSymplecticGroup G.aMemIntermediateField ℂ) (η : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField → Fin (minpolyIdentity l y) → ℂ) (R : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField → MonodromyFramework.matrixSymplecticGroup G.aMemIntermediateField ℂ),
      (∀ w, fromBlocks 1 0 0 0 * fderivGt q w = fderivGt q w * fromBlocks 1 0 0 0) ∧ (∀ z ∈ B.X r, ∀ w, (1 - pXImpl z) * fderivGt q w = 0 → z ∈ submoduleSubmodule l y) ∧
      ∀ v ∈ G.aMemIntermediateField.X, G.mvPolynomialEqAeval v ∈ submoduleSubmodule l y → (AnalyticAt ℂ η v ∧ subringInProof_2 R v) ∧ (1 - pXImpl (G.mvPolynomialEqAeval v)) * fderivGt q (η v) = 0 ∧
        fderivGt q (η v) * R v * pXImpl (G.mvPolynomialEqAeval v) = pXImpl (G.mvPolynomialEqAeval v) := by
  obtain ⟨⟨Ω, Φ, op, -, m0, e0, im, analyticAtGtPolynomial, imm, Ξ, b, h⟩, -⟩ := l2Impl g r B l y inlEqMvPolynomial
  generalize minpolyIdentity l y = m at *
  have nonnegativeStarIdentity : submoduleSubmodule l y ⊆ B.X r := fun z u => ⟨u.1.1, ((B.prodIdentity_2.2.1 _ _).1 u.2.1).2⟩
  have mLeN := nonnegativeStarIdentity (im.le ⟨0, m0, e0⟩)
  have o := mLeN.2
  have natStarIdentityGt := (a.l.extInProof_9 g r _ mLeN.1).1.isUnit
  generalize OptimalSubvarieties.vEqZero y.1 = F at h natStarIdentityGt
  let Λ₀ := (Fintype.linearCombination ℂ (M := Fin (g + r) → Fin (g + r) → ℂ) Ξ).prod (Fintype.linearCombination ℂ b)
  replace h : ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔ (∃ k : Pt (g + r), k.det ≠ 0 ∧ matrixInProof_37 z.1 * k = F * fromRows (1 : Pt (g + r)) (of (Λ₀ w).1)) ∧
    B.D.co y.2 z.2 = (Λ₀ w).2 := h
  obtain ⟨Λ, hΛ⟩ := Λ₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun w e => imm 0 m0
    ((HasDerivAt.unique ((analyticAtGtPolynomial 0 m0).differentiableAt.hasFDerivAt.hasLineDerivAt w) ((hasDerivAt_const _ (contDiffAtEqFderiv y)).congr_of_eventuallyEq
      (.of_forall fun t => congrArg contDiffAtEqFderiv ((h _ y mLeN).2 (by
        simpa only [map_add, map_smul, e, smul_zero, add_zero] using (h 0 y mLeN).1 ⟨m0, e0⟩)).2))).trans (map_zero _).symm))
  have pm : ∀ w, B.D.pm y.2 *ᵥ (Λ₀ w).2 = (Λ₀ w).2 := fun w => by
    obtain ⟨t, t1, t0⟩ := (((((continuous_id.smul continuous_const).tendsto' (0 : ℂ) _ (zero_smul _ w)).eventually (op.mem_nhds m0)).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
    replace t1 : t • w ∈ Ω := t1
    have u := nonnegativeStarIdentity (im.le ⟨_, t1, rfl⟩)
    have := (((x.ch B.D).1 _ o).2 _ u.2).1
    rw [((h _ _ u).1 ⟨t1, rfl⟩).2, map_smul, Prod.smul_snd, mulVec_smul] at this
    exact smul_right_injective _ t0 this
  obtain ⟨q, eq⟩ : ∃ q, ∀ w, fderivGt q w = fromBlocks (F * fromRows (1 : Pt (g + r)) (of (Λ₀ w).1) * lo (g + r)) 0 0 (B.D.e2 (Λ₀ w).2 * B.D.natDegreeNeEval_2 y.2) :=
    ⟨_, fun w => (fderivGtEqFromBlocks (fun a => a.2.elim (a.1.elim (F * fromRows (1 : Pt (g + r)) (0 : Pt (g + r)) * lo (g + r)) fun i => F * fromRows (0 : Pt (g + r)) (Ξ i) * lo (g + r)) fun _ => 0)
      (fun a => a.1.elim (a.2.elim (B.D.natDegreeNeEval_2 y.2) fun _ => 0) fun i => a.2.elim (ad B.D.L ℂ (b i) * B.D.natDegreeNeEval_2 y.2) fun j =>
        (2 : ℂ)⁻¹ • (ad B.D.L ℂ (b i) * ad B.D.L ℂ (b j) * B.D.natDegreeNeEval_2 y.2)) w).trans (by
      rw [show of (Λ₀ w).1 = ∑ i, w i • Ξ i from rfl, show fromRows (1 : Pt (g + r)) (∑ i, w i • Ξ i) =
        fromRows 1 0 + ∑ i, w i • fromRows 0 (Ξ i) by ext (i | i) k <;> simp [Matrix.sum_apply],
        show (Λ₀ w).2 = ∑ i, w i • b i from rfl, Dt.e2, PureShimura.L.sumIdentity_2, sq, Finset.sum_mul_sum]
      simp only [fderivGt, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
        Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, matrixMapSmulEq, smul_mul_smul_comm, add_mul, Finset.sum_mul, Finset.smul_sum,
        add_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add, mul_comm (w _) (w _)])⟩
  let A := fun v : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField => F⁻¹ * matrixInProof_37 (G.mvPolynomialEqAeval v).1
  refine ⟨q, fun v => Λ (of.symm (lo (g + r) * A v * (differentiableAtGtIntegral (g + r) * A v)⁻¹), B.D.co y.2 (G.mvPolynomialEqAeval v).2), fun v => fromBlocks (matrixInProof_37 (0 : Pt (g + r)) * (differentiableAtGtIntegral (g + r) * A v) * lo (g + r)) 0 0
    (B.D.e2 (-B.D.co y.2 (G.mvPolynomialEqAeval v).2)), fun w => by rw [eq, fromBlocksIdentity_2, fromBlocksIdentity_2, one_mul, mul_one, zero_mul, mul_zero],
    fun z hz w e => im.le ⟨w, (h w z hz).2 ?_⟩, fun v hvImpl u => ?_⟩
  · rw [eq, pXImpl, fromBlocksIdentity_5, fromBlocksIdentity_2, ← fromBlocks_zero, fromBlocks_inj, sub_mul, one_mul, sub_eq_zero] at e
    obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hz.2
    have e1 := congrArg (· * matrixInProof_37 (0 : Pt (g + r))) e.1.symm
    simp only [Matrix.mul_assoc, matrixEqOne_74, Matrix.mul_one] at e1
    refine ⟨⟨_, (isUnit_det_of_left_inverse (B := differentiableAtGtIntegral (g + r) * (F⁻¹ * matrixInProof_37 z.1)) ?_).ne_zero, e1⟩, neg_add_eq_zero.1 ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ natStarIdentityGt, fromRowsEqS]
    have p2 : B.D.pm y.2 *ᵥ (-B.D.co y.2 z.2 + (Λ₀ w).2) = -B.D.co y.2 z.2 + (Λ₀ w).2 := by rw [mulVec_add, mulVec_neg, p, pm]
    refine inj o p2 fun v hvImpl => ?_
    have k := (centerInvariant x.aut o p t).2 _ (submoduleInProof_450 hz.2 e.2.2.2 v)
    rw [← mulVec_mulVec, vIdentity_6 hvImpl, mulVec_mulVec, ← addEqMul_10 o (submoduleInProof_294 o p).existsCharZeroIsAlgClosed (submoduleInProof_294 o (pm w))] at k
    rw [← (subIdentity_108 (submoduleInProof_294 o p2) hvImpl).2, sub_mulVec, sub_mulVec, one_mulVec, vIdentity_6 k, k.pm rfl, sub_self, sub_zero]
  obtain ⟨w, hw⟩ := im.ge u
  obtain ⟨⟨k, -, e1⟩, e2⟩ := (h w _ (nonnegativeStarIdentity u)).1 hw
  have e3Impl : A v * k = fromRows (1 : Pt (g + r)) (of (Λ₀ w).1) := by rw [Matrix.mul_assoc, e1, nonsing_inv_mul_cancel_left _ _ natStarIdentityGt]
  have e4 : differentiableAtGtIntegral (g + r) * A v * k = 1 := by rw [Matrix.mul_assoc, e3Impl, fromRowsEqS]
  have monotoneIterateOfIdLeAckLe : subringInProof_2 A v := (subringInProof_2.const _).mul fun i k => i.rec (fun i => SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtGtSym (analyticAtInProof_9 _ v) i k) fun _ => analyticAt_const
  have ac : AnalyticAt ℂ (fun v => B.D.co y.2 (G.mvPolynomialEqAeval v).2) v := analyticAtGt_4 _ (analyticAtGtMatrix x.ch x.aut x.fixedFieldMemIcc G.c o hvImpl.2)
  have hy := (nonnegativeStarIdentity u).2
  obtain ⟨p, t, -⟩ := ((x.ch B.D).1 _ o).2 _ hy
  refine ⟨⟨((LinearMap.toContinuousLinearMap Λ).analyticAt _).comp ((((subringInProof_2.const (lo (g + r))).mul monotoneIterateOfIdLeAckLe).mul (((subringInProof_2.const _).mul monotoneIterateOfIdLeAckLe).fderivIdentity
    (isUnit_det_of_right_inverse e4).ne_zero)).productSubmodules.prod ac), ?_⟩, ?_⟩
  · rintro (i | i) (k | k)
    exacts [((subringInProof_2.const _).mul ((subringInProof_2.const _).mul monotoneIterateOfIdLeAckLe)).mul (subringInProof_2.const _) i k, analyticAt_const, analyticAt_const, analyticAtGt_2 ac.neg i k]
  beta_reduce
  rw [inv_eq_right_inv e4, Matrix.mul_assoc (lo (g + r)), e3Impl, fromRowsEqT_2, show Λ (of.symm (of (Λ₀ w).1), _) = w from (congrArg (fun s => Λ (_, s)) e2).trans
    (LinearMap.congr_fun hΛ w), eq, ← e1, ← e2, pXImpl, fromBlocksIdentity_5, fromBlocksIdentity_2, fromBlocksIdentity_2, fromBlocksIdentity_2, ← fromBlocks_zero, fromBlocks_inj, fromBlocks_inj]
  refine ⟨⟨by simp only [sub_mul, one_mul, Matrix.mul_assoc, matrixEqA_3, sub_self], rfl, rfl, ext_iff_mulVec.2 fun u => ?_⟩, ?_, rfl, rfl,
    ext_iff_mulVec.2 fun u => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, vIdentity_6 ((centerInvariant x.aut o p t).1 _ (submoduleInProof_178 o u)), sub_self, zero_mulVec]
  · generalize differentiableAtGtIntegral (g + r) * A v = k' at e4
    simp only [Matrix.mul_assoc, matrixEqA_3]
    rw [← Matrix.mul_assoc k, mul_eq_one_comm.1 e4, Matrix.one_mul]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, vIdentity_6 ((centerInvariant x.aut o p t).2 _ (submoduleInProof_178 hy u)), mulVec_mulVec,
      (mulEqOne_11 o (submoduleInProof_294 o p)).2, one_mulVec]
end MixedShimura.G
