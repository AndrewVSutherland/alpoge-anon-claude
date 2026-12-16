import P.PureShimuraVarieties.LieLattices.UniformBounds
import P.PureShimuraVarieties.LieLattices.LieIMulI

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory
open Matrix Complex Filter Topology SymplecticEmbeddingZilberPink.B PureShimura.MonodromyFramework.AlgImpl OptimalSubvarieties.UniformizingMaps

section
variable {𝕜 E A : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedField A]
  [NormedAlgebra 𝕜 A] {x : E}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F G : E → Matrix κ κ A}
variable (𝕜) in
def AnalyticAtAnalyticAtFunSumCondition (F : E → Matrix κ κ A) (x : E) : Prop := ∀ i j, AnalyticAt 𝕜 (fun w => F w i j) x
section
omit [DecidableEq κ]
lemma AnalyticAtAnalyticAtFunSumCondition.mul (a : AnalyticAtAnalyticAtFunSumCondition 𝕜 F x) (b : AnalyticAtAnalyticAtFunSumCondition 𝕜 G x) : AnalyticAtAnalyticAtFunSumCondition 𝕜 (fun w => F w * G w) x := fun i j =>
  Finset.analyticAt_fun_sum _ fun k _ => (a i k).mul (b k j)
lemma AnalyticAtAnalyticAtFunSumCondition.valuationStrictBound (a : AnalyticAtAnalyticAtFunSumCondition 𝕜 F x) {v : E → κ → A} (b : AnalyticAt 𝕜 v x) : AnalyticAt 𝕜 (fun w => F w *ᵥ v w) x :=
  AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun k _ =>
    (a i k).mul ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k)
omit [Fintype κ]
lemma AnalyticAtAnalyticAtFunSumCondition.const (M : Matrix κ κ A) : AnalyticAtAnalyticAtFunSumCondition 𝕜 (fun _ : E => M) x := fun _ _ => analyticAt_const
lemma AnalyticAtAnalyticAtFunSumCondition.add (a : AnalyticAtAnalyticAtFunSumCondition 𝕜 F x) (b : AnalyticAtAnalyticAtFunSumCondition 𝕜 G x) : AnalyticAtAnalyticAtFunSumCondition 𝕜 (fun w => F w + G w) x := fun i j => (a i j).add (b i j)
lemma AnalyticAtAnalyticAtFunSumCondition.intermediateFieldGt (a : AnalyticAtAnalyticAtFunSumCondition 𝕜 F x) (b : AnalyticAtAnalyticAtFunSumCondition 𝕜 G x) : AnalyticAtAnalyticAtFunSumCondition 𝕜 (fun w => F w - G w) x := fun i j => (a i j).sub (b i j)
lemma AnalyticAtAnalyticAtFunSumCondition.existsCharZeroIsAlgClosed (a : AnalyticAtAnalyticAtFunSumCondition 𝕜 F x) : AnalyticAtAnalyticAtFunSumCondition 𝕜 (fun w => -F w) x := fun i j => (a i j).neg
lemma AnalyticAtAnalyticAtFunSumCondition.smul (a : AnalyticAtAnalyticAtFunSumCondition 𝕜 F x) (s : A) : AnalyticAtAnalyticAtFunSumCondition 𝕜 (fun w => s • F w) x := fun i j => analyticAt_const.mul (a i j)
end
lemma AnalyticAtAnalyticAtFunSumCondition.sNeMass (a : AnalyticAtAnalyticAtFunSumCondition 𝕜 F x) : AnalyticAtAnalyticAtFunSumCondition 𝕜 (fun w => F w ^ 2) x := by simp only [pow_two]; exact a.mul a
lemma AnalyticAtAnalyticAtFunSumCondition.det (a : AnalyticAtAnalyticAtFunSumCondition 𝕜 F x) : AnalyticAt 𝕜 (fun w => (F w).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => a _ _)
lemma AnalyticAtAnalyticAtFunSumCondition.fderivIdentity (a : AnalyticAtAnalyticAtFunSumCondition 𝕜 F x) (d : (F x).det ≠ 0) : AnalyticAtAnalyticAtFunSumCondition 𝕜 (fun w => (F w)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]
  refine (a.det.inv d).mul (AnalyticAtAnalyticAtFunSumCondition.det (F := fun w => (F w).updateRow j (Pi.single i 1)) fun p q => ?_)
  rcases eq_or_ne p j with rfl | e
  · simp only [updateRow_self]; exact analyticAt_const
  · simp only [updateRow_ne e]; exact a p q
lemma AnalyticAtAnalyticAtFunSumCondition.ad {n : ℕ} (L : LieLattice n) {v : E → Fin n → A} (b : AnalyticAt 𝕜 v x) : AnalyticAtAnalyticAtFunSumCondition 𝕜 (fun w => ad L A (v w)) x := fun i j => by
  simp only [PureShimura.ad, Matrix.sum_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => ((analyticAt_pi_iff (f := fun k w => v w k)).1 b k).mul analyticAt_const
end

lemma natDegreeNeEval {𝕜 E F : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E →ₗ[𝕜] F) (x : E) : AnalyticAt 𝕜 f x :=
  (LinearMap.toContinuousLinearMap f).analyticAt x

lemma morGtBound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {φ : E → F} {v : E}
    (d : DifferentiableAt ℝ φ v) (h : ∀ w, fderiv ℝ φ v (I • w) = I • fderiv ℝ φ v w) : DifferentiableAt ℂ φ v := by
  have k : ∀ (s : ℂ) w, fderiv ℝ φ v (s • w) = s • fderiv ℝ φ v w := fun s w => by
    rw [← re_add_im s]
    simp only [add_smul, mul_smul, Complex.coe_smul, map_add, map_smul, h]
  exact (differentiableAt_iff_restrictScalars ℝ d).2 ⟨{ fderiv ℝ φ v with map_smul' := k }, rfl⟩

lemma zeroMemLie {n : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) : 0 ∈ Lie.tailGt L J :=
  ⟨zero_mem _, by rw [matrixIdentity_13, map_zero, zero_pow two_ne_zero, sub_zero, mul_one]; exact hJImpl.2⟩

lemma bMemLie {n : ℕ} {L : LieLattice n} {J b₀ : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) (h : b₀ ∈ Lie.tailGt L J) :
    ∀ᶠ b in 𝓝 b₀, b ∈ Lie.pp L J → b ∈ Lie.tailGt L J := by
  have cS : Continuous fun b => Lie.matrixInProof_17 L J * (1 - ad L ℝ b ^ 2) := continuous_matrix fun i j =>
    continuous_iff_continuousAt.2 fun v =>
      ((AnalyticAtAnalyticAtFunSumCondition.const _).mul ((AnalyticAtAnalyticAtFunSumCondition.const 1).intermediateFieldGt (AnalyticAtAnalyticAtFunSumCondition.ad (𝕜 := ℝ) L analyticAt_id).sNeMass) i j).continuousAt
  refine (SymplecticEmbeddingZilberPink.SmulOfPreconnectedSpaceTheory.coneImpl (X := MatrixMvPolynomialCondition n ℝ) (V := MatrixMvPolynomialCondition n ℝ) (E := {q | q.2 ⬝ᵥ (Lie.matrixInProof_17 L J * (1 - ad L ℝ q.1 ^ 2)) *ᵥ q.2 ≤ 0})
    (isClosed_le (continuous_snd.dotProduct ((cS.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
    (fun x v s h => ?_) (x₀ := b₀) fun u k => by_contra fun u0 => (h.2.dotProduct_mulVec_pos u0).not_ge k).mono
      fun x hx m => ⟨m, .of_dotProduct_mulVec_pos ?_ fun u u0 => not_le.1 fun k => u0 (hx u k)⟩
  · change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ 0
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h
  · change (Lie.matrixInProof_17 L J * (1 - ad L ℝ x ^ 2))ᵀ = _
    rw [transpose_mul, show (Lie.matrixInProof_17 L J)ᵀ = Lie.matrixInProof_17 L J from hJImpl.2.1, transpose_sub, transpose_one, pow_two,
      transpose_mul, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, sym hJImpl m, ← mul_assoc, sym hJImpl m, mul_assoc]

variable {D : Dt} (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition)
include hc ce

theorem analyticAtGtSym_2 {y₁ y : MatrixMvPolynomialCondition D.n ℝ} (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : AnalyticAt ℝ (D.co y₁) y := by
  have a : AnalyticAtAnalyticAtFunSumCondition ℝ D.ofRealIdentity_2 y := .ad D.L (natDegreeNeEval (ofRealAmToLinearMap D.n) y)
  have p : AnalyticAtAnalyticAtFunSumCondition ℝ D.pm y := ((a.smul I).intermediateFieldGt a.sNeMass).smul _
  exact ((((p.mul (.const _)).add (((AnalyticAtAnalyticAtFunSumCondition.const 1).intermediateFieldGt p).mul (.const _))).fderivIdentity (matrixNeZero_3 hc ce h₁ h)).valuationStrictBound
    (p.valuationStrictBound analyticAt_const)).const_smul (c := I)

theorem aevalDistinct {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → MatrixMvPolynomialCondition D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) {z : MatrixMvPolynomialCondition D.n ℂ}
    (hz : z = comapIdentity D.y₀ + I • B *ᵥ v) (w : Fin N → ℂ) :
    ad D.L ℂ z *ᵥ comapIdentity (fderiv ℝ pt v w) + I • ad D.L ℂ (B *ᵥ w) *ᵥ comapIdentity (pt v) =
      I • (comapIdentity (fderiv ℝ pt v w) - I • B *ᵥ w) := by
  have mv : ∀ (M : FlipCondition D.n ℂ) {y : ℝ → MatrixMvPolynomialCondition D.n ℂ} {y'}, HasDerivAt y y' 0 → HasDerivAt (fun t => M *ᵥ y t) (M *ᵥ y') 0 :=
    fun M _ _ h => ((LinearMap.toContinuousLinearMap M.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have y : HasDerivAt (fun t : ℝ => comapIdentity (pt (v + t • w))) (comapIdentity (fderiv ℝ pt v w)) 0 :=
    (LinearMap.toContinuousLinearMap (ofRealAmToLinearMap D.n)).hasFDerivAt.comp_hasDerivAt 0
      (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
  have a := (mv (ad D.L ℂ z) y).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_smul ((mv (ad D.L ℂ (B *ᵥ w)) y).fun_const_smul I))
  have b := (y.fun_sub (((hasDerivAt_id' (0 : ℝ)).smul_const (I • B *ᵥ w)).const_add z)).fun_const_smul I
  have := a.unique (b.congr_of_eventuallyEq ?_)
  · simpa only [zero_smul, zero_add, add_zero, one_smul] using this
  filter_upwards [(show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by simpa using l.continuousAt.tendsto).eventually h]
    with t ⟨h1, h2⟩
  have r := (rel hc ce memConnectedComponentInMemMem h1).2
  have s : D.ofRealIdentity_2 (pt (v + t • w)) *ᵥ comapIdentity (pt (v + t • w)) = 0 := by
    have := mulVecDotProductEq (L := D.L) (comapIdentity (pt (v + t • w))) (comapIdentity (pt (v + t • w)))
    change ad D.L ℂ _ *ᵥ _ = 0
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  rw [h2, mulVec_add, mulVec_smul, smul_add, ← add_assoc, ← hz, smul_comm I t] at r
  rw [← r, mulVec_sub, s, zero_sub, mulVec_add, mulVec_smul, mulVec_smul, mulVecDotProductEq z, mulVecDotProductEq (B *ᵥ w), neg_add, smul_neg,
    smul_neg]
  rfl

theorem fderivEqZero {N : ℕ} (B : Matrix (Fin D.n) (Fin N) ℂ) {pt : (Fin N → ℂ) → MatrixMvPolynomialCondition D.n ℝ} {v : Fin N → ℂ}
    (d : DifferentiableAt ℝ pt v) (h : ∀ᶠ x in 𝓝 v, pt x ∈ D.X ∧ D.co D.y₀ (pt x) = B *ᵥ x) (w : Fin N → ℂ) :
    fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := by
  obtain ⟨z, hz⟩ : ∃ z, z = comapIdentity D.y₀ + I • B *ᵥ v := ⟨_, rfl⟩
  have k := aevalDistinct hc ce B d h hz
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  have r := (rel hc ce memConnectedComponentInMemMem h1).2
  rw [h2, ← hz] at r
  have a := k w
  have b := k (I • w)
  rw [mulVec_smul, matrixIdentity_13 (I • _), map_smul (matrixInProof_14 D.L ℂ), smul_mulVec, ← matrixIdentity_13] at b
  have e := (lieIdentity_3 (L := D.L) (J := -pt v) (ξ := comapIdentity (fderiv ℝ pt v w) + I • comapIdentity (fderiv ℝ pt v (I • w))) (by
    rw [comapIdentityIdentity_25 (-_), map_neg, matrixIdentity_13, map_neg, neg_mulVec, neg_smul, neg_inj]
    refine k1Impl (E := (D.ofRealIdentity_2 (pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (expIdentity (yMemPts_2 h1)) (shift r) ?_
    rw [mulVecLin_apply, mulVecLin_apply, matrixIdentity_13 (_ - z), map_sub, sub_mulVec, ← matrixIdentity_13 z, mulVec_add (ad D.L ℂ z),
      mulVec_smul (ad D.L ℂ z)]
    refine congrArg (HSub.hSub (D.ofRealIdentity_2 (pt v) *ᵥ _)) ?_
    linear_combination (norm := module) -a - I • b +
      I_mul_I • (I • ad D.L ℂ (B *ᵥ w) *ᵥ comapIdentity (pt v) + (I * I) • B *ᵥ w))).2
  have := congrArg (sublatticeSub_3 D.n) e
  rw [comapIdentityEqA, Lie.xiImpl, sublatticeSubEqB, sublatticeSubEqB, Lie.colIdentity, matrixIdentity_13, map_neg, neg_mulVec] at this
  exact this.symm

theorem ex (differentiableAtGtFderiv : IsOpenDifferentiableOnCondition_2) (D : Dt) : Nonempty (MatrixIsOpenConvexIsConnectedData D) := by
  obtain ⟨bij, comapIffValuation, valuationLePow, -⟩ := hc _ D.L D.y₀ D.mem
  let V := LinearMap.range (D.pm D.y₀).mulVecLin
  let b := Module.finBasis ℂ V
  let T := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have inj : Function.Injective T := Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨F, hF⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have SubmoduleCondition_4 : ∀ v, F (T v) = v := LinearMap.congr_fun hF
  have IntermediateFieldLeAntisymmIffClass : ∀ v, D.ofRealIdentity_2 D.y₀ *ᵥ T v = -I • T v := fun v => by
    obtain ⟨x, e⟩ := (b.equivFun.symm v).2
    rw [show T v = D.pm D.y₀ *ᵥ x from e.symm]
    exact mulVecSmulMulVecSubEq D.mem x
  have AddSubmonoidTotalDegreeCondition_2 : ∀ ξ, D.ofRealIdentity_2 D.y₀ *ᵥ ξ = -I • ξ → T (F ξ) = ξ := fun ξ e => by
    have : T (b.equivFun ⟨ξ, ξ, xIdentity_16 e⟩) = ξ := by simp [T]
    rw [← this, SubmoduleCondition_4]
  have hPowEqLeMulOfOneLeLeft := LinearMap.toMatrix'_mulVec T
  let R := reLmCompLeft D.n ∘ₗ T.restrictScalars ℝ
  let pt := fun v => Lie.polynomialInProof_2 D.L D.y₀ (R v)
  let cd := fun y => F (D.co D.y₀ y)
  have p1 : ∀ v ∈ R ⁻¹' Lie.tailGt D.L D.y₀, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = T v := fun v h =>
    ⟨bij.mapsTo h, ((ce D _ memConnectedComponentInMemMem).2.2 _ h).1.trans (lieIdentity_3 (IntermediateFieldLeAntisymmIffClass v)).2⟩
  have p2 : ∀ y ∈ D.X, cd y ∈ R ⁻¹' Lie.tailGt D.L D.y₀ ∧ pt (cd y) = y := fun y h => by
    obtain ⟨a, ha, e1, e2⟩ := evalIffAeval hc ce memConnectedComponentInMemMem h
    have : R (cd y) = a := by
      change reLmCompLeft _ (T (F _)) = a
      rw [AddSubmonoidTotalDegreeCondition_2 _ (rel hc ce memConnectedComponentInMemMem h).1, e2, Lie.xiImpl, comapIdentityEqA]
    exact ⟨show R (cd y) ∈ _ from this ▸ ha, (congrArg _ this).trans e1.symm⟩
  have p3Impl : ∀ v ∈ R ⁻¹' Lie.tailGt D.L D.y₀, cd (pt v) = v := fun v h => (congrArg F (p1 v h).2).trans (SubmoduleCondition_4 v)
  have constantSizeCInProof : ∀ v, AnalyticAtAnalyticAtFunSumCondition ℝ (fun v => ad D.L ℝ (R v)) v := fun v => .ad D.L (natDegreeNeEval R v)
  have op : IsOpen (R ⁻¹' Lie.tailGt D.L D.y₀) := isOpen_iff_mem_nhds.2 fun v h =>
    ((natDegreeNeEval R v).continuousAt.eventually (bMemLie D.mem h)).mono fun x hx => hx (lieIdentity_3 (IntermediateFieldLeAntisymmIffClass x)).1
  have a1 : AnalyticOnNhd ℝ pt (R ⁻¹' Lie.tailGt D.L D.y₀) := fun v h =>
    ((((AnalyticAtAnalyticAtFunSumCondition.const 1).intermediateFieldGt (constantSizeCInProof v)).fderivIdentity (mvPolynomialIdentity h)).mul ((AnalyticAtAnalyticAtFunSumCondition.const 1).add (constantSizeCInProof v))).valuationStrictBound analyticAt_const
  have a2 : ∀ y ∈ D.X, AnalyticAt ℝ cd y := fun y h => (natDegreeNeEval (F.restrictScalars ℝ) _).comp (analyticAtGtSym_2 hc ce memConnectedComponentInMemMem h)
  have c : ∀ v ∈ R ⁻¹' Lie.tailGt D.L D.y₀, ∀ w, fderiv ℝ pt v (I • w) = -(ad D.L ℝ (pt v) *ᵥ fderiv ℝ pt v w) := fun v h =>
    fderivEqZero hc ce (LinearMap.toMatrix' T) (a1 v h).differentiableAt
      (mem_of_superset (op.mem_nhds h) fun x hx => ⟨(p1 x hx).1, (p1 x hx).2.trans (hPowEqLeMulOfOneLeLeft x).symm⟩)
  refine ⟨⟨_, LinearMap.toMatrix' T, R ⁻¹' Lie.tailGt D.L D.y₀, pt, cd, ⟨op, comapIffValuation.linear_preimage R, ?_,
    fun v w e => inj (by rwa [hPowEqLeMulOfOneLeLeft, hPowEqLeMulOfOneLeLeft] at e), ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, hPowEqLeMulOfOneLeLeft, xIdentity_16 (IntermediateFieldLeAntisymmIffClass v)]⟩,
    ⟨fun v h => ⟨(p1 v h).1, p3Impl v h⟩, fun y h => ⟨(p2 y h).1, (p2 y h).2, (hPowEqLeMulOfOneLeLeft _).trans (AddSubmonoidTotalDegreeCondition_2 _ (rel hc ce memConnectedComponentInMemMem h).1)⟩⟩,
    ⟨a1, fun y h => (a2 y h).continuousAt.continuousWithinAt⟩, c, fun γ hγ => ?_⟩⟩
  · obtain ⟨K, -, hK⟩ := R.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 fun v w e => inj (by
      rw [← (lieIdentity_3 (IntermediateFieldLeAntisymmIffClass v)).2, ← (lieIdentity_3 (IntermediateFieldLeAntisymmIffClass w)).2]
      exact congrArg _ e))
    exact hK.isBounded_preimage valuationLePow
  let g := LinearMap.toContinuousLinearMap (idealIdentity ℝ γ).mulVecLin
  have d : DifferentiableOn ℂ (fun v => cd (arithmeticAction γ (pt v))) (R ⁻¹' Lie.tailGt D.L D.y₀) := fun v h => by
    have m := arithmeticActionMembership hγ (p1 v h).1
    obtain ⟨m1, prodEqMul⟩ := p2 _ m
    have d1 := g.hasFDerivAt.comp v (a1 v h).differentiableAt.hasFDerivAt
    have d2 : DifferentiableAt ℝ (fun v => cd (arithmeticAction γ (pt v))) v :=
      DifferentiableAt.comp (g := cd) (f := g ∘ pt) v (a2 _ m).differentiableAt d1.differentiableAt
    have d3 := (a1 _ m1).differentiableAt.hasFDerivAt
    have e1 := (HasFDerivAt.comp (g := pt) (f := fun v => cd (arithmeticAction γ (pt v))) v d3 d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq
      (mem_of_superset (op.mem_nhds h) fun x hx => (p2 _ (arithmeticActionMembership hγ (p1 x hx).1)).2))
    have e2 := (HasFDerivAt.comp (g := cd) (f := pt) _ (a2 _ (p1 _ m1).1).differentiableAt.hasFDerivAt d3).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (mem_of_superset (op.mem_nhds m1) p3Impl))
    have e3Impl : ∀ w, fderiv ℝ pt (cd (arithmeticAction γ (pt v))) (fderiv ℝ (fun v => cd (arithmeticAction γ (pt v))) v w) =
        idealIdentity ℝ γ *ᵥ fderiv ℝ pt v w := fun w => congrArg (· w) e1
    refine (morGtBound d2 fun w => Function.LeftInverse.injective (f := fderiv ℝ pt (cd (arithmeticAction γ (pt v))))
      (g := fderiv ℝ cd (pt (cd (arithmeticAction γ (pt v))))) (fun w => congrArg (· w) e2) ?_).differentiableWithinAt
    rw [e3Impl, c v h, c _ m1, e3Impl, prodEqMul, mulVec_neg, mulVec_mulVec, mulVec_mulVec, idealIdentityIdentity_3 hγ]
    rfl
  exact fun v h => AnalyticAt.pi fun p => differentiableAtGtFderiv _ _ _ op (differentiableOn_pi.1 d p) v h

theorem subringInProof_26 (differentiableAtGtFderiv : IsOpenDifferentiableOnCondition_2) : BasisDifferentiableCondition := fun D => by
  obtain ⟨c⟩ := ex hc ce differentiableAtGtFderiv D
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : MatrixMvPolynomialCondition D.n P := c.B.map MvPolynomial.C *ᵥ MvPolynomial.X
  let e : MatrixMvPolynomialCondition D.n P → FlipCondition D.n P := fun Z => 1 + ad D.L P Z + (MvPolynomial.C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 fun i => MvPolynomial.eval v (Z i) := fun v Z => by
    have a : (MvPolynomial.eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => MvPolynomial.eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, Dt.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (MvPolynomial.eval v) _ (Q p q)).trans
      (congrArg (· * MvPolynomial.eval v (Q p q)) (MvPolynomial.eval_C _)))
  have hZImpl : ∀ v i, MvPolynomial.eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (MvPolynomial.eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v =>
    (he v Z).trans (congrArg _ (funext (hZImpl v)))
  have e2 : ∀ v, (MvPolynomial.eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (funext fun i => (map_neg _ _).trans (congrArg _ (hZImpl v i))))
  refine ⟨c, fun M => ⟨fun γ v => c.cd (arithmeticAction γ.1 (c.pt v)), (Units.coeHom _).comp (D.subMembership M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, mulIdentity_73 D.mem⟩⟩
  · exact (congrArg c.cd (congrFun SymplecticEmbeddingZilberPink.matrixInProof_7.arithmeticActionEqEval _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (arithmeticActionMembership (canonicalHeightsMulNonneg γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.differentiableAtGtTop _ (canonicalHeightsMulNonneg γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (SymplecticEmbeddingZilberPink.matrixInProof_7.arithmeticActionIdentity _ _) _)
  · have : (MvPolynomial.eval v).mapMatrix (e (-Z) * e Z) = (MvPolynomial.eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact mulEqOne_11 D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact mulVecSmulMulVecSubEq D.mem _)
    exact congrFun (congrFun this p) q

end PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory
