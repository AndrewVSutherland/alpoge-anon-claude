import P.SiegelModularVarieties.UniformizingMaps.PowApplyBij
import P.SiegelModularVarieties.BoundedRealizations.FillMetric
set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex Filter Topology Metric PureShimura
open SiegelModularVarieties.SequenceOfBlowupsCondition (AnalyticOnNhdMatrixCondition PolynomialMvPolynomialCondition_2 SumMemSumFnCondition)
open PureShimura.MonodromyFramework hiding IooCarrierCondition submonoidMatrix
open PureShimura.AutomorphicForms (adjoinEqA)
variable {D : Dt} {c : MatrixIsOpenConvexIsConnectedData D} {M : ℕ} {a : D.subMembership M → (Fin c.N → ℂ) → Fin c.N → ℂ}

theorem isUnitNeAnalyticAt (rangeMemSubring : AutomorphicForms.AtTopDetCondition) (minpolyIdentity : CharZeroCardCondition) (analyticAtLeTrans : SubringMatrixCondition) {ρ TotalDegreeValuationSubringCondition matrixInProof_24} (integrableGt : ArithmeticActionMvPolynomial c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → FlipCondition D.n ℂ) (h : (Fin c.N → ℂ) → ℂ), AnalyticOnNhdMatrixCondition ℂ G {v ∈ c.Ω | θ (c.pt v) c₀ ≠ 0} ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.natDegreeNeEval_2 (c.pt v)) * G v * D.natDegreeNeEval_2 D.y₀ = 0 ∧ ∀ γ, G (a γ v) = adjoinEqA D γ.1 * G v) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → IsUnit (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit (G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => cBImpl (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k y i l) v ∧
        MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) Q' ≠ 0 ∧
        cBImpl (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k v i l =
          MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) Q * (MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, aevalEqPolynomial, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  have pXImpl := fun v hvImpl => (c.bij.1 v hvImpl).1
  have analyticAtGtPolynomial : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((differentiableAtGtTop _).1 ((hH F).1 h).1).congr c.op.1 fun v hvImpl => congrArg F (c.bij.1 v hvImpl).2
  have up : ∀ φ ∈ D.castGtDet, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (powGtMem h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.subringInProof_4 M w φ → CastGtMulMemCondition a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v hvImpl =>
    (congrArg φ (integrableGt.mvPolynomialEqAeval γ hvImpl)).trans (h.2 _ γ.2 _ (pXImpl v hvImpl))⟩
  obtain ⟨k₀, mvPolynomialInProof, full⟩ := hB.full
  have f2 : ∀ {w F}, CastGtMulMemCondition a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, q1Impl, q2Impl⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(integrableGt.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v hvImpl n => ?_⟩
    rw [← OptimalSubvarieties.UniformizingMaps.mvPolynomialIdentity_2 q1Impl, ← congrArg F (c.bij.1 v hvImpl).2, q2Impl _ (pXImpl v hvImpl)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have subringInProof_505 : ∀ k, D.subringInProof_4 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have hCastGtIdentity_2 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.castGt (adjoinEqA D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (subringInProof_505 k)).2
  have hMvPolynomialIsHomogeneous := fun k => (f1 (subringInProof_505 k)).1
  have j0Impl : ∀ γ : D.subMembership M, ∀ v ∈ c.Ω, D.castGt (adjoinEqA D γ.1) (c.pt v) ≠ 0 := fun γ v hvImpl z => hB.model.ne _ (pXImpl _ (h₁ γ v hvImpl).1)
    (funext fun k => (hCastGtIdentity_2 k γ v hvImpl).trans (by rw [z, zero_pow mvPolynomialInProof.ne', zero_mul]; rfl))
  obtain ⟨j, subgroupInProof_15, g1, g2, continuousLinearMapInProof⟩ := ((tendsto_id.const_mul_atTop' mvPolynomialInProof).eventually (rangeMemSubring D M hM h3 _ (pXImpl _ hv1))).exists
  have subgroupInProof_2 : ∀ γ, ∀ v ∈ c.Ω, subgroupInProof_15 (c.pt (a γ v)) = D.castGt (adjoinEqA D γ.1) (c.pt v) ^ (k₀ * j) • (adjoinEqA D γ.1 * subgroupInProof_15 (c.pt v)) :=
    fun γ v hvImpl => (congrArg subgroupInProof_15 (integrableGt.mvPolynomialEqAeval γ hvImpl)).trans ((continuousLinearMapInProof _ (pXImpl v hvImpl)).2 _ γ.2)
  have mG : SumMemSumFnCondition 𝓗 fun v => subgroupInProof_15 (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨submoduleInProof_53, submoduleInProof_37, vAddRingChar⟩ : ∃ submoduleInProof_53, CastGtMulMemCondition a 𝓗 ((c.N + 1) * k₀ + 1) submoduleInProof_53 ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      submoduleInProof_53 v = θ (c.pt v) c₀ ^ (c.N + 1) * (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (analyticAtLeTrans D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => subringInProof_505 _), fun v hvImpl n => by
      rw [(c.bij.1 v hvImpl).2]
      exact fderivIdentity_15 (analyticAtGtPolynomial _ (hMvPolynomialIsHomogeneous c₀) v hvImpl) (fun k => analyticAtGtPolynomial _ (hMvPolynomialIsHomogeneous (f k)) v hvImpl) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero mvPolynomialInProof.ne'
  obtain ⟨h, w, baseSuppIdentity, submoduleGt_4⟩ : ∃ h w, CastGtMulMemCondition a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (subgroupInProof_15 (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * submoduleInProof_53 v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), _root_.cast (congrArg (CastGtMulMemCondition a 𝓗 · _) (by ring))
      (((CastGtMulMemCondition.det mG subgroupInProof_2).mul (f1 (subringInProof_505 c₀))).mul (submoduleInProof_37.pow (k' + 1))), fun _ => rfl⟩
  clear f1 subringInProof_505 full hH differentiableAtGtTop up rangeMemSubring minpolyIdentity analyticAtLeTrans
  obtain ⟨𝓠, le, q1Impl, q2Impl⟩ := mvPolynomialEqEval c.op.1 analyticAtGtPolynomial aevalEqPolynomial baseSuppIdentity.1
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := powGt_66 (j := j) (G := fun v => subgroupInProof_15 (c.pt v)) (fun φ x => (q1Impl φ x).2.1) q2Impl (le (hMvPolynomialIsHomogeneous c₀))
    (fun k => le (hMvPolynomialIsHomogeneous (f k))) (fun i l => le (mG i l)) (le submoduleInProof_37.1) submoduleGt_4 vAddRingChar
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (submoduleGt_4 v ▸ n))
  have n2Impl : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (subgroupInProof_15 (c.pt v)).det ≠ 0) ∧
      IsUnit (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • subgroupInProof_15 (c.pt v)).det := fun v hvImpl n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [submoduleGt_4, vAddRingChar v hvImpl y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  have decayLog : ∀ γ, ∀ y ∈ c.Ω, (θ (c.pt (a γ y)) c₀ ^ j)⁻¹ • subgroupInProof_15 (c.pt (a γ y)) = adjoinEqA D γ.1 * (θ (c.pt y) c₀ ^ j)⁻¹ • subgroupInProof_15 (c.pt y) :=
    fun γ y hy => by
      rw [subgroupInProof_2 γ y hy, hCastGtIdentity_2 c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero ((k' + 1) * j) (j0Impl γ y hy))]
  refine ⟨fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • subgroupInProof_15 (c.pt v), h, fun i l v hvImpl =>
    ((analyticAtGtPolynomial _ (pow_mem (hMvPolynomialIsHomogeneous c₀) j) v hvImpl.1).inv (pow_ne_zero j hvImpl.2)).mul (analyticAtGtPolynomial _ (mG i l) v hvImpl.1), analyticAtGtPolynomial _ baseSuppIdentity.1,
    fun v hvImpl => ⟨by rw [mul_smul_comm, smul_mul_assoc, (continuousLinearMapInProof _ (pXImpl v hvImpl)).1, smul_zero], (decayLog · v hvImpl)⟩, fun x y => ?_,
    fun v hvImpl n => (n2Impl v hvImpl n).2, fun k i l => ?_⟩
  · rw [submoduleGt_4, vAddRingChar v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, iooCarrier⟩ := q1Impl _ (maxLeMaxRightMap k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ baseSuppIdentity.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ baseSuppIdentity.ackBound mF iooCarrier fun γ v hvImpl n => by
    have n' : h (a γ v) ≠ 0 := (baseSuppIdentity.2 γ v hvImpl).trans_ne (mul_ne_zero (pow_ne_zero _ (j0Impl γ v hvImpl)) n)
    have k := fun u hu z => And.intro (n2Impl u hu z).2.1 (And.intro (n2Impl u hu z).2.2
      (And.intro (fun k => (q1Impl _ (m1 k)).1 u hu z) fun i l => (q1Impl _ (prodEqMul i l)).1 u hu z))
    refine ⟨(h₁ γ v hvImpl).1, n', congrFun (congrFun (inlInrEq (z := adjoinEqA D γ.1) (h₁ γ v hvImpl).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ hvImpl n, k _ (h₁ γ v hvImpl).1 n'])
      (mem_of_superset (c.op.1.mem_nhds hvImpl) fun y hy => ⟨decayLog γ y hy, fun k => ?_⟩) _) i) l⟩
    beta_reduce
    rw [hCastGtIdentity_2 _ γ y hy, hCastGtIdentity_2 _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (j0Impl γ y hy))])
  refine ⟨Q, Q', fun v hvImpl n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v hvImpl (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v hvImpl n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v hvImpl (n1 v n), mul_left_comm, ← p2 v hvImpl (n1 v n), Pi.mul_apply, Pi.pow_apply, ← iooCarrier v hvImpl n, pow_succ, mul_assoc]

theorem subgroupIdentity_6 (ch : N.EqvSymCondition) (aut : N.SubfieldCountableCondition) (rangeMemSubring : AutomorphicForms.AtTopDetCondition) (minpolyIdentity : CharZeroCardCondition) (analyticAtLeTrans : SubringMatrixCondition) : SubmoduleCharZeroCondition fun D M g pt _ _ =>
    ∀ (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯 (U : MonodromyFramework.IooCarrierCondition g (Option κ)) P c₀ (f : MonodromyFramework.matrixInProof_34 g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 →
    MonodromyFramework.IsPrimeMvPolynomialCondition_2 U P → (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : MonodromyFramework.submonoidMatrix U v1, (C.f = fun p => some (f p)) ∧
        C.μ = 1 ∧ ∀ γ, ∀ v ∈ U.Ω, C.subgroupInProof_15 (MonodromyFramework.submoduleInProof_13 γ v) = MonodromyFramework.castMatrix ℂ γ * C.subgroupInProof_15 v := by
  intro D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.arrGt_2 1 (one_mem _)
  obtain ⟨G, h, a1, a3, b1Impl, b2Impl, b3Impl, b4Impl⟩ := isUnitNeAnalyticAt rangeMemSubring minpolyIdentity analyticAtLeTrans integrableGt
    (fun γ v hvImpl => ⟨((h₁ v hvImpl).2 γ).1, ((h₁ v hvImpl).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have impMulDivCan : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v hvImpl k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds hvImpl)
      fun y hy => (hU y hy).2 (f k))) w).trans (fderivIdentity_11 (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have generalPositionGt : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (arithmeticEqMvPolynomial (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v hvImpl => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v hvImpl) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => impMulDivCan v hvImpl k w))
  have al : ∀ l, PolynomialMvPolynomialCondition_2 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (coeffNeEval elimCondition_9 fderivGtInlInr hcoordEach_7 fillFillHnorm hscalarInProof_2 _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v hvImpl => z.2 v hvImpl.1⟩
  have eq : ∀ γ, ∀ v ∈ U.Ω, G (MonodromyFramework.submoduleInProof_13 γ v) = MonodromyFramework.castMatrix ℂ γ * G v := fun γ v hvImpl => by
    rw [submoduleIdentity_12 γ (sub v hvImpl)]
    exact ((b1Impl v (sub v hvImpl)).2 γ).trans (congrArg (fun z : FlipCondition D.n ℤ => z.map (Int.cast : ℤ → ℂ) * G v) (integrableGt.1 γ v).2.symm)
  refine ⟨⟨G, 1, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l v hvImpl => a1 i l v ⟨sub v hvImpl, (hU v hvImpl).1⟩,
    fun γ _ v hvImpl => ⟨1, one_ne_zero, (eq γ v hvImpl).trans (one_smul _ _).symm⟩,
    fun v hvImpl => ?_, isOpen_iff_mem_nhds.2 fun v hvImpl => Filter.Eventually.and (U.isOpen.mem_nhds hvImpl.1)
      ((a3 v (sub v hvImpl.1)).continuousAt.eventually_ne hvImpl.2), ⟨hv1, b2Impl (hU _ hv1).1 ((generalPositionGt _ hv1).1 inj)⟩, fun _ hvImpl => hvImpl.1,
    fun v hvImpl => (generalPositionGt v hvImpl.1).2 (b3Impl v (sub v hvImpl.1) hvImpl.2).1, analyticOnNhd_const,
    fun v hvImpl => ⟨one_ne_zero, (b3Impl v (sub v hvImpl.1) hvImpl.2).2.ne_zero⟩, fun k i l v hvImpl => (b4Impl k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v hvImpl.1) hvImpl.2).1, fun v hvImpl z => ?_, al, fun k i l => ?_⟩, rfl, rfl, eq⟩
  · have e := (b1Impl v (sub v hvImpl)).1
    have hvImpl := sub v hvImpl
    change (1 - D.natDegreeNeEval_2 D.y₀) * matrixInProof_24.map (MvPolynomial.eval v) * G v * D.natDegreeNeEval_2 D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(integrableGt.2 v).2, ← c.co hvImpl, mul_assoc, e, ← mul_assoc, mulEqZero_23 ch aut (c.bij.1 v hvImpl).1, zero_mul]
  · simp only [Pi.one_apply, _root_.inv_one, one_smul]
    exact (matrixEqSum_24 (b3Impl v (sub v hvImpl.1) hvImpl.2).1 (b3Impl v (sub v hvImpl.1) hvImpl.2).2 z).trans
      (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (impMulDivCan v hvImpl.1 k z).symm))
  · obtain ⟨Q, Q', p⟩ := b4Impl k i l
    obtain ⟨r1, -, r2, addBound, -⟩ := inlInr_55 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, PolynomialMvPolynomialCondition_2 {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v hvImpl => (congrArg _ ((hU v hvImpl.1).2 k).symm).trans (z.2 v hvImpl)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (addBound _ (r1 _ _ Q' ar) fun v hvImpl => (p v (sub v hvImpl.1) hvImpl.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v hvImpl => (congrArg _ (p v (sub v hvImpl.1) hvImpl.2).2.2).trans (z.2 v hvImpl)⟩
end MixedShimura.A
