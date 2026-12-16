import P.PureShimuraBounds.PolydiscPointCounting.MapsToCondition
import P.PureShimuraVarieties.PolydiscPointCounting.QParamSphere
import P.PureShimuraVarieties.LieLattices.CenterInvariant
import P.PureShimuraVarieties.GaloisActionOnPoints.HasDerivAtOfReal
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpIsCompact
import P.PureShimuraVarieties.PolydiscPointCounting.ToFunInvFun

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.mvPolynomialInProof_1028
open PureShimura Matrix Complex Metric Filter Topology Function.Periodic
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition evalEqFderivGt idealSpan_2 idealSpanEqMul_2 gIdentity_4)
open PureShimura.AutomorphicForms.P (SubgroupEquivSubmoduleCondition renameEqCoeff E mvPolynomialEqSum interIdentity mulIdentity_62)
open scoped Real
structure filterInProof_5 : Prop where
  (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (ev : N.ExpSubmoduleCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition)
variable {D : Dt} {x y y' e : MatrixMvPolynomialCondition D.n ℝ} {A g : FlipCondition D.n ℂ}

def submoduleAddSubmonoid (A : FlipCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ D.natDegreeNeEval_2 y * A = A ∧ ∃ u, A * u = D.natDegreeNeEval_2 y
theorem submoduleAddSubmonoid.algebraicIndependentEqZero (h : submoduleAddSubmonoid A x) (a : IsUnitCondition D g) (t : ComapIdentitySubmoduleCondition D g x y) : submoduleAddSubmonoid (g * A) y := by
  obtain ⟨hx, h, u, k⟩ := h
  have m := AutomorphicForms.P.valuationStrictBound hx a t
  refine ⟨t.1, by rw [← h, ← mul_assoc g, mulIdentity_62 m.a], u * (g⁻¹ * D.natDegreeNeEval_2 y), ?_⟩
  rw [mul_assoc, mulIdentity_62 k, m.b, mul_nonsing_inv_cancel_left _ _ m.u]
theorem submoduleAddSubmonoid.to (h : submoduleAddSubmonoid A x) (a : IsUnitCondition D g) (h' : submoduleAddSubmonoid (g * A) y) : ComapIdentitySubmoduleCondition D g x y := by
  obtain ⟨-, h, u, k⟩ := h
  obtain ⟨hy, h', u', k'⟩ := h'
  have s := (a.2 (comapIdentity x)).symm
  have q : evalEqFderivGt (ad D.L ℂ (g *ᵥ comapIdentity x)) * g = g * D.natDegreeNeEval_2 x := by
    simp only [evalEqFderivGt, Dt.natDegreeNeEval_2, Dt.ofRealIdentity_2, sq, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, s, mulIdentity_62 s]
  have t : ∀ {a b}, evalEqFderivGt (ad D.L ℂ b) * evalEqFderivGt (ad D.L ℂ a) = evalEqFderivGt (ad D.L ℂ a) → idealSpan_2 (ad D.L ℂ a) * idealSpan_2 (ad D.L ℂ b) = idealSpan_2 (ad D.L ℂ a) :=
    fun h => transpose_injective (gIdentity_4 (L.detNeZero D.mem) (by rw [transpose_mul, mul_assoc, idealSpanEqMul_2, ← mul_assoc, idealSpanEqMul_2, mul_assoc, h]))
  refine ⟨hy, N.AddEqOfEqSubTransposePowTheory.vIdentity_15 (N.AddEqOfEqSubTransposePowTheory.linearMapIff (N.AddEqOfEqSubTransposePowTheory.expIdentity hy) (t (gIdentity_4 a.1.ne_zero ?_)) (t ?_))⟩
  · rw [mul_assoc, q, ← k, ← mul_assoc g]; exact mulIdentity_62 h' u
  · show _ * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 y
    rw [← k', mul_assoc g, mulIdentity_62 q, mul_assoc, mulIdentity_62 h]
theorem submoduleAddSubmonoid.mul (h : submoduleAddSubmonoid A y) (d : g.det ≠ 0) : submoduleAddSubmonoid (A * g) y :=
  ⟨h.1, mulIdentity_62 h.2.1 g, h.2.2.elim fun u k => ⟨g⁻¹ * u, by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, k]⟩⟩
theorem submoduleAddSubmonoid.smul (h : submoduleAddSubmonoid A y) {t : ℂ} (n : t ≠ 0) : submoduleAddSubmonoid (t • A) y :=
  ⟨h.1, by rw [mul_smul_comm, h.2.1], h.2.2.elim fun u k => ⟨t⁻¹ • u, by rw [smul_mul_smul_comm, mul_inv_cancel₀ n, one_smul, k]⟩⟩
theorem continuousComapIdentity_2 {l : Filter ℂ} [l.NeBot] {a b : ℂ → MatrixMvPolynomialCondition D.n ℝ} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (m : y ∈ D.X)
    (h : ∀ᶠ s in l, ComapIdentitySubmoduleCondition D g (a s) (b s)) : ComapIdentitySubmoduleCondition D g x y := by
  have c : Continuous (comapIdentity : MatrixMvPolynomialCondition D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
  have c2 : Continuous D.natDegreeNeEval_2 := by unfold Dt.natDegreeNeEval_2 Dt.ofRealIdentity_2 ad comapIdentity; fun_prop
  have c3Impl : Continuous fun p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ => comapIdentity p.2 - g *ᵥ comapIdentity p.1 :=
    (c.comp continuous_snd).sub ((continuous_const (y := g)).matrix_mulVec (c.comp continuous_fst))
  have ofNatCond : Continuous fun p : MatrixMvPolynomialCondition D.n ℝ × MatrixMvPolynomialCondition D.n ℝ => D.natDegreeNeEval_2 p.2 := c2.comp continuous_snd
  have := (isClosed_eq (ofNatCond.matrix_mulVec c3Impl) c3Impl).mem_of_tendsto (ha.prodMk_nhds hb) (h.mono fun _ u => u.2)
  exact ⟨m, this⟩

def hcoordEachInl (A : FlipCondition D.n ℂ) (o : Option (Fin D.n × Fin D.n)) : ℂ :=
  o.elim (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) A).det fun q => (A * (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) A).adjugate) q.1 q.2
theorem submonoidConstMem {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → FlipCondition D.n ℂ} (h : submonoidInProof_3 𝓡 A) (o) : (fun s => hcoordEachInl (A s) o) ∈ 𝓡 := by
  have k : submonoidInProof_3 𝓡 fun s => renameEqCoeff (D.natDegreeNeEval_2 D.y₀) (A s) := (((submonoidInProof_3.const _).mul h).mul (submonoidInProof_3.const _)).add (submonoidInProof_3.const _)
  let B : FlipCondition D.n 𝓡 := of fun i j => ⟨_, k i j⟩
  let φ := fun s => (Pi.evalRingHom (fun _ => ℂ) s).comp 𝓡.val.toRingHom
  rcases o with _ | q
  exacts [(congrArg (· ∈ 𝓡) (funext fun s => (φ s).map_det B)).mp B.det.2, h.mul (fun i j => (congrArg (· ∈ 𝓡)
    (funext fun s => congrFun (congrFun ((φ s).map_adjugate B) i) j)).mp (B.adjugate i j).2) q.1 q.2]
theorem addEqMul_33 {Z Z' : MatrixMvPolynomialCondition D.n ℂ} (c : ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z) (t : ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z' = 0)
    (t' : ad D.L ℂ Z * ad D.L ℂ Z * ad D.L ℂ Z' = 0) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' :=
  (congrArg L.toFunInvFun_2 (L.addIdentity_2 _ _)).trans (L.addEqMul_5 c t t')
theorem subNeZero_2 : D.e2 0 = 1 := by rw [Dt.e2, L.valueEqZero]; simp
theorem c3Impl (h : ad D.L ℝ e ^ 3 = 0) : ad D.L ℂ (comapIdentity e) * ad D.L ℂ (comapIdentity e) * ad D.L ℂ (comapIdentity e) = 0 := by
  have := congrArg ofRealHom.mapMatrix h
  rwa [map_pow, map_zero, pow_three', show ofRealHom.mapMatrix _ = _ from (L.comapIdentityEqOfRealHom e).symm] at this
theorem comapIdentityIdentity_36 (h : ad D.L ℝ e ^ 3 = 0) (w z : ℂ) : D.e2 ((w + z) • comapIdentity e) = D.e2 (w • comapIdentity e) * D.e2 (z • comapIdentity e) := by
  rw [add_smul, addEqMul_33] <;> simp only [L.matrixMapSmulEq, smul_mul_smul_comm, c3Impl h, smul_zero, mul_comm w z]

variable (H : filterInProof_5)
include H
theorem submoduleAddSubmonoid.eq (h : submoduleAddSubmonoid A y) (h' : submoduleAddSubmonoid A y') : y' = y := (((H.auImpl D).2.2 y h.1).2.2.2 1 y N.AddEqOfEqSubTransposePowTheory.mulOneOneMulVec (N.AddEqOfEqSubTransposePowTheory.grindInProof h.1)).1 _
  (h.to N.AddEqOfEqSubTransposePowTheory.mulOneOneMulVec ((one_mul A).symm ▸ h'))
theorem interIdentityMulOne (h : y ∈ D.X) : submoduleAddSubmonoid (E D y * D.natDegreeNeEval_2 D.y₀) y :=
  submoduleAddSubmonoid.algebraicIndependentEqZero ⟨mvPolynomialEqSum, interIdentity mvPolynomialEqSum, 1, mul_one _⟩ (AutomorphicForms.P.chartImpl H.ch H.auImpl h).1 (AutomorphicForms.P.chartImpl H.ch H.auImpl h).2.1
theorem isNonarchimedeanIff (h : ad D.L ℝ e ^ 3 = 0) (m : x ∈ D.X) : ComapIdentitySubmoduleCondition D (D.e2 (comapIdentity e)) x (NormedSpace.exp (ad D.L ℝ e) *ᵥ x) :=
  (H.ev.2 D).2 e h ▸ GaloisActionOnPoints.UnivMemAnalyticAtTheory.ofRealInProof_5 ((L.expMembership_2 D e).2 x m)
theorem comapIdentity_53 (h : ad D.L ℝ e ^ 3 = 0) (w : ℂ) : IsUnitCondition D (D.e2 (w • comapIdentity e)) :=
  (H.auImpl D).1 _ (by rw [L.matrixMapSmulEq, smul_pow, pow_three' (ad _ _ _), c3Impl h, smul_zero])
theorem finrankBound (h : ad D.L ℝ e ^ 3 = 0) {w : ℂ} (i : w.im = 0) (m : x ∈ D.X) : ∃ y, ComapIdentitySubmoduleCondition D (D.e2 (w • comapIdentity e)) x y :=
  ⟨_, (show comapIdentity (w.re • e) = w • comapIdentity e from funext fun k => (ofReal_mul _ _).trans (congrArg (· * _) (Complex.ext rfl i.symm))) ▸
    isNonarchimedeanIff H (by rw [L.matrixMapSmulEq, smul_pow, h, smul_zero]) m⟩
theorem mvPolynomialEqAdjoin (D : Dt) : ∃ (n : ℕ) (K : TrdegOverCondition n (Fin D.n × Fin D.n)) (pt : _ → MatrixMvPolynomialCondition D.n ℝ) (B : _ →L[ℂ] MatrixMvPolynomialCondition D.n ℂ),
    (∀ v ∈ K.Ω, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = B v ∧ ContinuousAt pt v) ∧ (∀ y ∈ D.X, ∃ v ∈ K.Ω, pt v = y) ∧
    ∀ A, (TwoFamGenSymData K (hcoordEachInl A) → submoduleAddSubmonoid A (pt (K.Λ (dNotMemAdjoin (hcoordEachInl A))))) ∧ ∀ y, A * D.natDegreeNeEval_2 D.y₀ = A → submoduleAddSubmonoid A y → TwoFamGenSymData K (hcoordEachInl A) := by
  obtain ⟨c, -⟩ := H.addBound_2 D
  have pm : ∀ v, D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := fun v => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have co : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v u => by rw [← (c.bij.2 _ (c.bij.1 v u).1).2.2, (c.bij.1 v u).2]
  obtain ⟨S, hS⟩ := (LinearMap.mulRight ℂ (D.natDegreeNeEval_2 D.y₀) ∘ₗ L.matrixInProof_14 D.L ℂ ∘ₗ c.B.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v z => c.op.2.2.2.1 ((naturalInProof_48.inj mvPolynomialEqSum (pm v) fun u w => by
      rw [← naturalInProof_48.vIdentity_6 w, mulVec_mulVec, show ad D.L ℂ (c.B *ᵥ v) * D.natDegreeNeEval_2 D.y₀ = 0 from z, zero_mulVec]).trans (mulVec_zero _).symm))
  let K : TrdegOverCondition c.N (Fin D.n × Fin D.n) := ⟨c.Ω, fun v q => (D.e2 (c.B *ᵥ v) * D.natDegreeNeEval_2 D.y₀) q.1 q.2, LinearMap.toContinuousLinearMap
    (S ∘ₗ LinearMap.mulLeft ℂ (1 - D.natDegreeNeEval_2 D.y₀ - D.pm D.y₀) ∘ₗ IsLinearMap.mk' (fun φ => of fun i j => φ (i, j)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩),
    ⟨c.op.1, c.op.2.1, c.op.2.2.1⟩, differentiable_pi.2 fun q v => AnalyticAt.differentiableAt ((N.AddEqOfEqSubTransposePowTheory.subalgebraIffAnalyticAt.2
      ((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt v)).e2.mul (submonoidInProof_3.const _) q.1 q.2), fun v =>
    (congrArg S (show _ * (_ * _) = ad D.L ℂ (c.B *ᵥ v) * _ from ext_iff_mulVec.2 fun u => by
      simp only [← mulVec_mulVec]; exact (naturalInProof_48.subIdentity_108 (naturalInProof_48.submoduleInProof_294 mvPolynomialEqSum (pm v)) (SubmoduleCondition_4.submoduleInProof_178 mvPolynomialEqSum u)).2)).trans (LinearMap.congr_fun hS v)⟩
  refine ⟨_, K, c.pt, LinearMap.toContinuousLinearMap c.B.mulVecLin, fun v u => ⟨(c.bij.1 v u).1, co v u, (c.analyticAtGtPolynomial.1 v u).continuousAt⟩,
    fun y u => ⟨_, (c.bij.2 y u).1, (c.bij.2 y u).2.1⟩, fun A => ⟨fun ⟨n, v, u, k⟩ => ?_, fun y a ⟨m, b, u, k⟩ => ?_⟩⟩
  · replace n : (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) A).det ≠ 0 := n
    have := (interIdentityMulOne H (c.bij.1 v u).1).mul n
    rwa [E, co v u, show D.e2 _ * _ = (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) A).det⁻¹ • (A * adjugate (renameEqCoeff _ A)) from Matrix.ext fun i j => congrFun k (i, j),
      smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, inv_smul_smul₀ n, ← K.analyticAtGtPolynomial.2 v, k] at this
  have p := interIdentity (D := D) mvPolynomialEqSum
  have d : (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) A).det ≠ 0 := (isUnit_det_of_right_inverse ((AutomorphicForms.P.mulEqLinearMap p A (u * E D y)).symm.trans (AutomorphicForms.P.oneIdentity_57 (by
    rw [a, mulIdentity_62 k, mul_assoc, mul_assoc, (AutomorphicForms.P.chartMulIdentity H.ch H.auImpl m).a, mulIdentity_62 (AutomorphicForms.P.chartImpl H.ch H.auImpl m).2.2, p])))).ne_zero
  have e1 : E D y * D.natDegreeNeEval_2 D.y₀ * renameEqCoeff (D.natDegreeNeEval_2 D.y₀) A = A := by
    rw [renameEqCoeff, mul_assoc, mul_add, mul_sub, mul_one, p, sub_self, add_zero, mul_assoc, a, mulIdentity_62 p, show D.natDegreeNeEval_2 D.y₀ * A = (E D y)⁻¹ * A by
      rw [← b, mulIdentity_62 (AutomorphicForms.P.natDegreeEqEval H.ch H.auImpl m), mul_assoc], mul_nonsing_inv_cancel_left _ _ (AutomorphicForms.P.chartImpl H.ch H.auImpl m).1.1]
  refine ⟨d, _, (c.bij.2 y m).1, funext fun q => congrFun (congrFun (show D.e2 (c.B *ᵥ c.cd y) * D.natDegreeNeEval_2 D.y₀ =
    (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) A).det⁻¹ • (A * adjugate (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) A)) from ?_) q.1) q.2⟩
  rw [(c.bij.2 y m).2.2, eq_inv_smul_iff₀ d, ← mul_one (D.e2 _ * _), ← mul_smul_comm, ← mul_adjugate, ← mul_assoc, e1]

theorem aIdentity : MatrixPosDefCondition_3 := fun D e h x hx b w i x' hx' => by
  rcases i.eq_or_lt with i | i
  · exact finrankBound H h i.symm hx'
  obtain ⟨n, K, pt, B, d1, d2, d3⟩ := mvPolynomialEqAdjoin H D
  obtain ⟨v₀, m₀, rfl⟩ := d2 x hx
  obtain ⟨v, m, rfl⟩ := d2 x' hx'
  have k : ∀ v ∈ K.Ω, ∀ w : ℂ, TwoFamGenSymData K (hcoordEachInl (D.e2 (w • comapIdentity e) * (D.e2 (B v) * D.natDegreeNeEval_2 D.y₀))) ↔ ∃ y, ComapIdentitySubmoduleCondition D (D.e2 (w • comapIdentity e)) (pt v) y := fun v u w =>
    have s : submoduleAddSubmonoid (D.e2 (B v) * D.natDegreeNeEval_2 D.y₀) (pt v) := (d1 v u).2.1 ▸ interIdentityMulOne H (d1 v u).1
    ⟨fun a => ⟨_, s.to (comapIdentity_53 H h w) ((d3 _).1 a)⟩, fun ⟨y, t⟩ => (d3 _).2 y (by rw [mul_assoc, mul_assoc, interIdentity mvPolynomialEqSum]) (s.algebraicIndependentEqZero (comapIdentity_53 H h w) t)⟩
  have := vEqZero_7 (f := fun q => hcoordEachInl (D.e2 ((q.2 - I) • comapIdentity e) * (D.e2 (B q.1) * D.natDegreeNeEval_2 D.y₀))) (submonoidConstMem ((ElimSubmonoidCondition.e2 fun i => mul_mem
    (sub_mem subringMembership_55 ((subringInProof_36 _).algebraMap_mem I)) ((subringInProof_36 _).algebraMap_mem _)).mul ((ElimSubmonoidCondition.e2 fun i => subringMembership_58 fun v _ =>
      analyticAt_pi_iff.1 (B.analyticAt v) i).mul (submonoidInProof_3.const _)))) (fun v u τ t => (k v u _).2 (finrankBound H h (sub_eq_zero.2 t) (d1 v u).1)) m₀
    (fun τ t => (k _ m₀ _).2 (b _ (sub_nonneg.2 t))) v m (w + I) (lt_add_of_pos_left _ i)
  exact (k v m w).1 (by simpa only [add_sub_cancel_right] using this)

theorem mapsToMemQParam (h : ad D.L ℝ e ^ 3 = 0) {m : ℂ → FlipCondition D.n ℂ} {C : ℝ} {k : ℕ} (a : ∀ z ∈ ValuationMatrixCondition, (∀ i j, DifferentiableAt ℂ (m · i j) z) ∧
      m (z + 1) = m z ∧ m z * D.natDegreeNeEval_2 D.y₀ = m z ∧ ∃ y, submoduleAddSubmonoid (D.e2 (z • comapIdentity e) * m z) y)
    (grImpl : ∀ z : ℂ, 0 < z.im → ∀ i j, ‖m z i j‖ ≤ C * Real.exp (k * z.im)) : ElimInrCondition_2 e ∧ ∃ β : ℂ → MatrixMvPolynomialCondition D.n ℝ, Set.MapsTo β BbImpl D.X ∧
      AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) BbImpl ∧ ∀ z ∈ ValuationMatrixCondition, submoduleAddSubmonoid (m z) (β (qParam 1 z)) := by
  obtain ⟨n, K, pt, B, d1, -, d3⟩ := mvPolynomialEqAdjoin H D
  choose M elimInProof_8 mulBoundInProof_3 using fun i j => differentiableOnIdentity_2 (f := fun z => qParam 1 z ^ k * m z i j) (C := C)
    (fun z u => ((differentiable_qParam z).pow k).mul ((a z u).1 i j)) (fun z u => by
      rw [(a z u).2.1, qParam, qParam, mul_add, add_div, exp_add, ofReal_one, mul_one, div_one (2 * π * I), exp_two_pi_mul_I, mul_one])
    fun z u => by
      rw [norm_mul, norm_pow, norm_qParam, ← Real.exp_nat_mul]
      refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show _ ≤ -(k * z.im) from ?_)) (norm_nonneg _)).trans ?_
      · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by nlinarith [Real.two_le_pi]) k.cast_nonneg
      · rw [Real.exp_neg, inv_mul_le_iff₀' (Real.exp_pos _)]; exact grImpl z u i j
  have q0 : ∀ z, qParam 1 z ^ k ≠ 0 := fun z => pow_ne_zero k (exp_ne_zero _)
  obtain ⟨f, f1, f2⟩ : ∃ f : ℂ × ℂ → _ → ℂ, (∀ o, (f · o) ∈ subringInProof_36 BbImpl) ∧ ∀ z ∈ ValuationMatrixCondition, ∀ w, f (qParam 1 z, w) = hcoordEachInl (qParam 1 z ^ k • (D.e2 (w • comapIdentity e) * m z)) :=
    ⟨fun q => hcoordEachInl (D.e2 (q.2 • comapIdentity e) * of fun i j => M i j q.1), submonoidConstMem ((ElimSubmonoidCondition.e2 fun i => mul_mem subringMembership_55 ((subringInProof_36 _).algebraMap_mem _)).mul
      fun i j => subringMembership_58 (elimInProof_8 i j)), fun z u w => congrArg hcoordEachInl ((congrArg (D.e2 (w • comapIdentity e) * ·) (show _ = qParam 1 z ^ k • m z from
        Matrix.ext fun i j => mulBoundInProof_3 i j z u)).trans (mul_smul_comm _ _ (m z)))⟩
  have g1 : ∀ z ∈ ValuationMatrixCondition, ∀ w, (∀ x ∈ D.X, ∃ y, ComapIdentitySubmoduleCondition D (D.e2 ((w - z) • comapIdentity e)) x y) → TwoFamGenSymData K (f (qParam 1 z, w)) := fun z u w t => by
    obtain ⟨y, s⟩ := (a z u).2.2.2
    obtain ⟨y', t⟩ := t y s.1
    have := (s.algebraicIndependentEqZero (comapIdentity_53 H h _) t).smul (q0 z)
    rw [← mul_assoc, ← comapIdentityIdentity_36 h, sub_add_cancel] at this
    rw [f2 z u w]
    exact (d3 _).2 y' (by rw [smul_mul_assoc, mul_assoc, (a z u).2.2.1]) this
  obtain ⟨F, hcoordEach, NumberFieldLamCondition⟩ := existsAnalyticAtQParam f1 fun z u w i => g1 z u w fun x => finrankBound H h (sub_eq_zero.2 i)
  have g2 : ∀ z ∈ ValuationMatrixCondition, ∀ w, TwoFamGenSymData K (F (qParam 1 z, w)) → submoduleAddSubmonoid (D.e2 (w • comapIdentity e) * m z) (pt (K.Λ (dNotMemAdjoin (F (qParam 1 z, w))))) := fun z u w s => by
    obtain ⟨t, t0, etaleLam⟩ := (hcoordEach _ (qParamIff.2 u) w).2 (exp_ne_zero _)
    rw [etaleLam, f2 z u] at s ⊢
    have := ((d3 _).1 ((iffAndCongrMulNeZeroIffLeft t0).1 s)).smul (inv_ne_zero (q0 z))
    rwa [inv_smul_smul₀ (q0 z), ← mulInvMulMulMulCommEq t0] at this
  have continuousLinearMapInProof : ∀ w, ∀ x ∈ BbImpl, TwoFamGenSymData K (F (x, w)) → K.Λ (dNotMemAdjoin (F (x, w))) ∈ K.Ω ∧ AnalyticAt ℂ (fun x => K.Λ (dNotMemAdjoin (F (x, w)))) x := fun w x u s =>
    ⟨s.2.elim fun v t => by rw [← t.2, K.analyticAtGtPolynomial.2]; exact t.1, (K.Λ.analyticAt _).comp (f := fun x => dNotMemAdjoin (F (x, w)))
      (analyticAtGt_36 (f := fun x => F (x, w)) ((hcoordEach x u w).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) s.1)⟩
  have h0 : ∀ w : ℂ, 0 ≤ w.im → w ∈ ValuationMatrixCondition := fun w u => lt_of_lt_of_le (by norm_num) u
  have m0 : (0 : ℂ) ∈ BbImpl := mem_ball_self (Real.exp_pos _)
  have subgroupInProof_2 : ∀ w ∈ ValuationMatrixCondition, ∀ᶠ x in 𝓝 0, TwoFamGenSymData K (F (x, w)) := fun w u => mem_of_superset (ball_mem_nhds 0 (norm_pos_iff.2 (exp_ne_zero _)))
    fun x v => NumberFieldLamCondition w u x (mem_ball_zero_iff.1 v)
  have decayLog := fun w u => continuousLinearMapInProof w 0 m0 (subgroupInProof_2 w u).self_of_nhds
  have liftExistsNatGe : ∀ w ∈ ValuationMatrixCondition, Tendsto (fun x => pt (K.Λ (dNotMemAdjoin (F (x, w))))) (𝓝[≠] 0) (𝓝 (pt (K.Λ (dNotMemAdjoin (F (0, w)))))) := fun w u =>
    ((d1 _ (decayLog w u).1).2.2.tendsto.comp (decayLog w u).2.continuousAt).mono_left nhdsWithin_le_nhds
  have impLieMem : ∀ z ∈ ValuationMatrixCondition, TwoFamGenSymData K (F (qParam 1 z, 0)) → submoduleAddSubmonoid (m z) (pt (K.Λ (dNotMemAdjoin (F (qParam 1 z, 0))))) := fun z u s => by
    simpa only [zero_smul, subNeZero_2, one_mul] using g2 z u 0 s
  have psImpl : ElimInrCondition_2 e := aIdentity H D e h _ (d1 _ (decayLog 0 (h0 0 le_rfl)).1).1 fun w i => ⟨_, continuousComapIdentity_2 (liftExistsNatGe 0 (h0 0 le_rfl)) (liftExistsNatGe w (h0 w i))
    (d1 _ (decayLog w (h0 w i)).1).1 (eventually_nhdsWithin_iff.2 (((subgroupInProof_2 0 (h0 0 le_rfl)).and ((subgroupInProof_2 w (h0 w i)).and
      (isOpen_ball.mem_nhds m0))).mono fun x u v => by
        obtain ⟨z, hz, rfl⟩ := gEqInl u.2.2 v
        exact (impLieMem z hz u.1).to (comapIdentity_53 H h w) (g2 z hz w u.2.1)))⟩
  have subDep_3 : ∀ x ∈ BbImpl, TwoFamGenSymData K (F (x, 0)) := fun x u => (lt_or_ge ‖x‖ ‖qParam 1 0‖).elim (NumberFieldLamCondition 0 (h0 0 le_rfl) x) fun v => by
    obtain ⟨z, hz, rfl⟩ := gEqInl u (norm_pos_iff.1 ((norm_pos_iff.2 (exp_ne_zero _)).trans_le v))
    obtain ⟨t, t0, etaleLam⟩ := (hcoordEach _ u 0).2 (exp_ne_zero _)
    rw [etaleLam]
    exact (iffAndCongrMulNeZeroIffLeft t0).2 (g1 z hz 0 (psImpl _ (sub_nonneg.2 (diagonalLePow.1 v))))
  exact ⟨psImpl, fun x => pt (K.Λ (dNotMemAdjoin (F (x, 0)))), fun x u => (d1 _ (continuousLinearMapInProof 0 x u (subDep_3 x u)).1).1, fun x u =>
    ((B.analyticAt _).comp (continuousLinearMapInProof 0 x u (subDep_3 x u)).2).congr (mem_of_superset (isOpen_ball.mem_nhds u) fun x u =>
      (d1 _ (continuousLinearMapInProof 0 x u (subDep_3 x u)).1).2.1.symm), fun z u => impLieMem z u (subDep_3 _ (qParamIff.2 u))⟩
end PureShimuraBounds.PolydiscPointCounting.mvPolynomialInProof_1028
