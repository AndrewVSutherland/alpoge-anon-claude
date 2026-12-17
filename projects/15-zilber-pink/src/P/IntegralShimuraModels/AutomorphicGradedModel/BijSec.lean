import P.IntegralShimuraModels.AutomorphicGradedModel.IsIntegralElemPrimeSpectrum
import P.IntegralShimuraModels.AutomorphicGradedModel.SubgroupEquiv
import P.IntegralShimuraModels.AutomorphicGradedModel.BijRankOne
import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting
import P.IntegralShimuraModels.AutomorphicGradedModel.FibCountable
import P.IntegralShimuraModels.AutomorphicGradedModel.SMemEval

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.IsIntegralElemRingHomTheory
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.AutomorphicModel.B Filter
open PureShimura.AutomorphicModel.G (filterInProof_5 submoduleInProof_44 mk matrixInProof_30 matrixIdentity_261 mulMembership_5)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6 pullIff mvPolynomialEqSum)
open PureShimura.AdelicGaloisAction.Ab (finrankIdentity lam)
open PureShimura.SubmoduleEqvCondition (aevalIdentity_61)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D D₁ : Dt} {α : Matrix (Fin D.n) (Fin D₁.n) ℚ} {z : MatrixMvPolynomialCondition D.n ℝ} (l : Top.KInProof D₁ D α z)
include l

open Complex in
theorem matrixMembership_59 (Y : filterInProof_5) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (k : f ∈ D.castGtDet) : (fun y => f (matrixInProof_4 α *ᵥ y + z)) ∈ D₁.castGtDet := by
  obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.addBound_2 D₁) (Y.addBound_2 D)
  obtain ⟨o, C, k, b⟩ := k
  have m : ∀ x ∈ c.Ω, matrixInProof_4 α *ᵥ c.pt x + z ∈ D.X := fun x hx => l.mem _ (c.bij.1 x hx).1
  obtain ⟨A, p, e⟩ := (matrixInProof_4 α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(pullIff c).2 ((((pullIff c').1 o).comp (f := fun v => c'.cd (matrixInProof_4 α *ᵥ c.pt v + z)) (fun v h => ?_) fun v h =>
    (c'.bij.2 _ (m v h)).1).congr fun v h => congrArg f (c'.bij.2 _ (m v h)).2.1.symm), |C| * (1 + A + ‖z‖) ^ k, k, fun y hy =>
      (b _ (l.mem y hy)).trans ?_⟩
  · obtain ⟨G, e, -⟩ := finrankIdentity c' Y.hc Y.ce (m v h)
    have a1 : (matrixInProof_4 α).map ofReal * D₁.ofRealIdentity_2 (c.pt v) = D.ofRealIdentity_2 (matrixInProof_4 α *ᵥ c.pt v + z) * (matrixInProof_4 α).map ofReal := by
      rw [Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, L.comapIdentityEqOfRealHom, L.comapIdentityEqOfRealHom]
      exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) ((AdelicGaloisAction.ShimuraDatumOperations.matrixIdentity_623 l.lie _).trans (by
        rw [L.addIdentity_2, Matrix.add_mul, l.cenImpl.1, add_zero]))).trans (Matrix.map_mul (f := ofRealHom)))
    have a2 : (matrixInProof_4 α).map ofReal * D₁.pm (c.pt v) = D.pm (matrixInProof_4 α *ᵥ c.pt v + z) * (matrixInProof_4 α).map ofReal := by
      simp only [Dt.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
    generalize matrixInProof_4 α = g at m e a2 ⊢
    obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c'
    have o := c.op.1.eventually_mem h
    have d1 := ((LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.analyticAtGtPolynomial.1 v h).differentiableAt.hasFDerivAt).add_const z
    have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v :=
      (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v + z) v ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval (F.restrictScalars ℝ) _).comp
        (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.analyticAtGtSym_2 Y.hc Y.ce mvPolynomialEqSum (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
          (o.mono fun x hx => (hF _ (m x hx)).symm)
    obtain ⟨m1, prodEqMul, -⟩ := c'.bij.2 _ (m v h)
    have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v + z)) v
      (c'.analyticAtGtPolynomial.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
        (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal * (D₁.pm (c.pt v) * c.B))).mulVecLin)
      d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
    have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v + z)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
      congrArg (· w) e1
    have q := lam c' Y.hc Y.ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v + z)) v w)
    rw [e2, prodEqMul, L.comapIdentityEqOfReal, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c Y.hc Y.ce h, mulVec_smul] at q
    change (G * _) *ᵥ w = _
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero q, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, e, one_mulVec]
  have : ‖matrixInProof_4 α *ᵥ y + z‖ ≤ A * ‖y‖ + ‖z‖ := (norm_add_le _ _).trans (add_le_add (e y) le_rfl)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y, norm_nonneg z]) k) (by positivity) (abs_nonneg C)
open MvPolynomial Top.LieFibTheory AdelicGaloisAction in
theorem grImpl (lieClosure : F.LieClosureCondition) (pd : divisorsImageImage) (lp : SubMembershipMemPtsCondition) (canonicalHeights_4 : TypCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (natDegreeEqQ : PtsFullCondition) (C : D.BaseBaseIsAlgebraicYData) (C₁ : D₁.BaseBaseIsAlgebraicYData) {x} (hx : x ∈ D₁.X) :
    {x' ∈ D.X | ∀ n (Q : MvPolynomial (_ × _) AlgebraicNumbersImpl), Q.IsHomogeneous n → (∀ y ∈ D₁.X, aeval (fun p => C₁.θ 3 y p.1 *
      C.θ 3 (matrixInProof_4 α *ᵥ y + z) p.2) Q = 0) → aeval (fun p => C₁.θ 3 x p.1 * C.θ 3 x' p.2) Q = 0}.Countable := by
  obtain ⟨E, e, valuationLtOne_3⟩ := pd D₁ D
  obtain ⟨U, -, -, hU⟩ := (sp D₁).1
  obtain ⟨G, grImpl⟩ := (canonicalHeights_4 D₁ D E e valuationLtOne_3).1 U α
  have hSubmoduleIff := ((canonicalHeights_4 D₁ D E e valuationLtOne_3).2.2 U α G grImpl).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (lieClosure D₁).2.2 ⊤ D₁.y₀ ⟨mvPolynomialEqSum, fun _ _ _ _ => trivial, L.yMemSubmodule⟩⟩
  obtain ⟨valuationBound_23, pderivGt⟩ := matrixSubalgebra l.lie l.cenImpl cm (l.mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, differentiableOnGtEval⟩ := natDegreeEqQ D₁ D E e valuationLtOne_3 C₁ C 3 U α G y₁ _ three_pos dvd_rfl pderivGt grImpl
  have sg : ∀ y y', intermediateFieldIdentity e (C₁.θ 3) (C.θ 3) (degreeOfEqMinpoly e y y') = fun p => C₁.θ 3 y p.1 * C.θ 3 y' p.2 := fun y y' =>
    _root_.funext fun p => by rw [intermediateFieldIdentity, inlIdentity_8, inrIdentity_3]
  refine (detLogIff (z := z) e lp valuationLtOne_3 hSubmoduleIff y₁ x).mono fun x' ⟨h1, h2⟩ => t2.ge ⟨(valuationLtOne_3.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩
  obtain ⟨n, P, a, -, rfl⟩ := t1 hf
  refine (Submodule.span_le (p := LinearMap.ker (aeval (intermediateFieldIdentity e (C₁.θ 3) (C.θ 3) (degreeOfEqMinpoly e x x'))).toLinearMap)).2 ?_ (differentiableOnGtEval cm valuationBound_23 n P a fun τ b => (t2.le b).2 _ hf)
  rintro Q ⟨q1Impl, q2Impl, q3Impl⟩
  obtain ⟨Q, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbersImpl ℂ) (x := Q)).2 fun c k => by
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 k; exact ⟨⟨_, q2Impl d⟩, rfl⟩
  refine (aeval_map_algebraMap ℂ _ Q).trans (sg x x' ▸ h2 n Q (.of_map Subtype.val_injective q1Impl) fun y hy => sg y _ ▸
    (aeval_map_algebraMap ℂ _ Q).symm.trans (q3Impl _ (TorCondition.xInclusion _ _ ⟨(valuationLtOne_3.2.1 _ _).2 ⟨hy, l.mem y hy⟩, ?_⟩)))
  rw [submoduleLePow, hSubmoduleIff, add_sub_add_right_eq_sub, mulVec_sub]
  exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
omit l
variable {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) {C : D.BaseBaseIsAlgebraicYData} {M : ℕ} {m : T.AlgebraicNumbersMatrixIntermediate}
theorem secMemSubalgebra (t : ℂˣ) (f : T.R) : (fun y => T.ev (t • o.sec y) f) ∈ subalgebraInProof_6 D := by
  obtain ⟨N, g, d, rfl⟩ := T.grImpl f
  refine Set.mem_of_eq_of_mem (by ext; simp [fun j => aevalEqDiagonal (d j)]) (sum_mem fun j (_ : j ∈ Finset.range N) =>
    (subalgebraInProof_6 D).smul_mem (x := fun y => T.ev (o.sec y) (g j)) ?_ (t.1 ^ j))
  obtain ⟨A, a, b⟩ := T.idealMembership_2 (g j)
  obtain ⟨M, p, q⟩ := (o.op A).1 a
  exact ((o.isHomogeneousIdentity M j _ p).2 ⟨1, fun _ => 1, fun _ => g j, fun _ => ⟨d j, fun a γ s t => b a (q a γ s t)⟩, by simp⟩).1
variable {o}
open MvPolynomial in
theorem aevalDistinct_6 (polynomialMvPolynomial : AutomorphicModel.DimRangeCondition) (p : 0 < M) (t : 3 ∣ M) (is : Is o 1 C M m) (x : T.X) : ∃ (B : _ → MvPolynomial m.κ AlgebraicNumbersImpl) (s : T.X → ℂ), s x ≠ 0 ∧
    ∀ x i, aeval (fun k => T.ev x (m.z k)) (B i) = C.θ 3 (o.pr x) i * s x := by
  obtain ⟨A, l⟩ := existsSubMembershipMat (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := valueNeZero_100 (MBImpl.hk1Impl D).choose_spec p t is polynomialMvPolynomial 3 A three_pos dvd_rfl l
  simp only [MBImpl.mvPolynomialEqAeval, MBImpl.adjoinIff] at vr
  choose s s0 e using vr
  obtain ⟨k, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (stepMembershipMem (o := o) x))
  choose B q using fun I => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full (b I)).1 fun g k =>
    (dg I).2 g ((l g).2 (((is.subMembership g).1 k).imp fun _ => And.imp_left fun s => AdelicGaloisAction.subMembershipLePow t s)))
  exact ⟨fun i => B (Fin.cons i fun _ => k), fun x => s x * C.θ 3 (o.pr x) k ^ a, mul_ne_zero (s0 x) (pow_ne_zero _ n), fun x i =>
    (comp_aeval_apply _ _ _).symm.trans ((congrArg _ (q _)).trans ((e x _).trans (by simp [Fin.prod_univ_succ, mul_left_comm])))⟩
theorem msInProof (Y : filterInProof_5) (relIndexNeZero : AutomorphicModel.IsOpenIsPreconnectedCondition) (polynomialMvPolynomial : AutomorphicModel.DimRangeCondition) (pd : AdelicGaloisAction.divisorsImageImage) (lp : AdelicGaloisAction.SubMembershipMemPtsCondition) (canonicalHeights_4 : AdelicGaloisAction.TypCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (natDegreeEqQ : AdelicGaloisAction.PtsFullCondition) (factorialBoundIdentity : SubgroupExtCondition_2) :
    SubalgebraTopCondition := by
  intro D C M T o m p t is D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ hSec α z l
  obtain ⟨T', m', e, can, factorialBoundIdentity⟩ := factorialBoundIdentity D₁ C₁ M₁ T₁ o₁ m₁ p₁ t₁ hSec
  obtain ⟨c, -⟩ := Y.addBound_2 D₁
  haveI := AutomorphicModel.G.mvPolynomialEqAdjoin Y (D := D₁)
  haveI := AutomorphicModel.G.idealEqLog c Y relIndexNeZero
  choose τ hPowIdentity_20 using fun x => (o₁.im.2 _ x).1 (o₁.sc _ (stepMembershipMem x)).1
  have psImpl : ∀ {T D} (o : SubgroupMatRangeMatData T D) (t : ℂˣ), ∀ y ∈ D.X, o.pr (t • o.sec y) = y := fun o t y k => ((o.im.2 _ _).2 ⟨t, rfl⟩).symm.trans (o.sc y k).1
  have matrixIdentity_5 : ∀ f, (fun y => T.ev (o.sec (matrixInProof_4 α *ᵥ y + z)) f) ∈ D₁.castGtDet := fun f => by simpa only [one_smul] using matrixMembership_59 l Y (secMemSubalgebra o 1 f)
  obtain ⟨S, s1, s2, s3Impl⟩ : ∃ S : mvPolynomialInProof_2 m m₁ (submoduleInProof_44 D₁), (∀ y, S.σ y = o₁.sec y) ∧ (∀ x, S.π x = o₁.pr x) ∧ ∀ y, S.l y = o.sec (matrixInProof_4 α *ᵥ y + z) :=
    ⟨⟨_, fun x => ⟨_, stepMembershipMem x⟩, τ, _, fun x => (hPowIdentity_20 x).symm, fun t y => ⟨Subtype.ext (psImpl o₁ t y y.2), (inv_mul_eq_one.1 (MBImpl.unfoldEqInProof (m := m₁)
      (x := o₁.sec y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 ((hPowIdentity_20 _).trans (by rw [psImpl o₁ t y y.2]))]))⟩, fun t f => (mk (secMemSubalgebra o₁ t f)).2,
      fun f => (mk (matrixIdentity_5 f)).2, fun x₁ => ⟨_, (grImpl l Y.lieClosure pd lp canonicalHeights_4 sp natDegreeEqQ C C₁ (stepMembershipMem (o := o₁) x₁)).image o.sec, fun x h => by
        refine ((o.im.2 _ x).1 (o.sc _ (stepMembershipMem x)).1).imp fun s q => ⟨_, ⟨_, ⟨stepMembershipMem x, fun n Q a b => ?_⟩, rfl⟩, q⟩
        obtain ⟨⟨B, u, u0, i⟩, B₁, v, v0, j⟩ := And.intro (aevalDistinct_6 polynomialMvPolynomial p t is x) (aevalDistinct_6 polynomialMvPolynomial p₁ t₁ hSec x₁)
        have k : ∀ x₁ x, MvPolynomial.aeval (zzImpl m m₁ x₁ x) (MvPolynomial.aeval (fun p => (B₁ p.1).rename .inl * (B p.2).rename .inr) Q) =
            MvPolynomial.aeval (fun p => C₁.θ 3 (o₁.pr x₁) p.1 * C.θ 3 (o.pr x) p.2) Q * (v x₁ * u x) ^ n := fun x₁ x => by
          rw [MvPolynomial.comp_aeval_apply, ← aevalIdentity_61 a]
          simp only [map_mul, MvPolynomial.aeval_rename, zzImpl, Sum.elim_comp_inl, Sum.elim_comp_inr, i, j, mul_mul_mul_comm]
        exact (mul_eq_zero.1 ((k _ _).symm.trans (h _ fun y t s => by
          rw [k, psImpl o₁ t y y.2, psImpl o s _ (l.mem y y.2), b y y.2, zero_mul]))).resolve_right (pow_ne_zero _ (mul_ne_zero v0 u0))⟩⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨b, b0Impl, N, W, ok, evalEqFderiv⟩ := S.valuationIdentity_6
  choose ι n0 using fun y => m.valueNeZero_12 (S.l y)
  obtain ⟨s, ws⟩ : ∃ s : Fin N → D₁.X → ℂ, ∀ a i y, W a i y = s a y * S.η i y :=
    ⟨fun a y => W a (ι y) y / S.η (ι y) y, fun a i y => (eq_div_of_mul_eq (n0 y) ((ok a).2 i _ y)).trans (mul_div_right_comm _ _ _)⟩
  have hs : ∀ a, DifferentiableOn ℂ (fun v => matrixInProof_30 (s a) (c.pt v)) c.Ω := fun a v h => by
    have d := (pullIff c).1 (matrixIdentity_5 (m.z (ι ⟨_, (c.bij.1 v h).1⟩))).1 v h
    have n := s3Impl _ ▸ n0 ⟨_, (c.bij.1 v h).1⟩
    refine (((pullIff c).1 (mulMembership_5 ⟨_, ((ok a).1 (ι ⟨_, (c.bij.1 v h).1⟩)).1⟩).1 v h).mul (d.inv n)).congr_of_eventuallyEq_of_mem ?_ h
    filter_upwards [Tendsto.eventually_ne d.continuousWithinAt n, self_mem_nhdsWithin] with u q r
    refine (eq_mul_inv_iff_mul_eq₀ q).2 ?_
    simp only [matrixIdentity_261 _ (c.bij.1 u r).1, ws, mvPolynomialInProof_2.η, s3Impl]
  have sc : ∀ (t : ℂˣ) y, S.π (e.x (t • y)) = S.π (e.x y) ∧ S.τ (e.x (t • y)) = t * S.τ (e.x y) := fun t y => by
    have := S.e' (t * S.τ (e.x y)) (S.π (e.x y)); rwa [mul_smul, S.e, ← (e.act y).1] at this
  let σ (a y) := (S.τ (e.x y)).1 ^ b * s a (S.π (e.x y))
  let Λ (a) : T.R →ₐ[AlgebraicNumbersImpl] (T'.X → ℂ) := Pi.algHom _ _ fun y =>
    (Polynomial.eval₂AlgHom (T.ev (S.l (S.π (e.x y)))) (σ a y) fun _ => .all _ _).comp T.gam
  have ev : ∀ a j f, T.matrixInProof_16 j f → ∀ y, Λ a f y = σ a y ^ j * T.ev (S.l (S.π (e.x y))) f := fun a j f d y =>
    (congrArg (Polynomial.eval₂ _ _) (gamEqMonomial d)).trans ((Polynomial.eval₂_monomial _ _).trans (mul_comm _ _))
  have hm : ∀ a j f, T.matrixInProof_16 j f → MvPolynomialIsHomogeneousCondition (b * j) (Λ a f) := fun a j f d t y => by
    simp only [ev a j f d, σ, sc, Units.val_mul, mul_pow, pow_mul, mul_assoc]
  have k : ∀ a j f, T.matrixInProof_16 j f → (E T').toRingHom.IsIntegralElem (Λ a f) → Λ a f ∈ (E T').range := fun a j f d ⟨P, q, r⟩ =>
    ((factorialBoundIdentity _ _ (hm a j f d)).2 ⟨(pullIff c).2 ((((hs a).pow j).mul ((pullIff c).1 (matrixIdentity_5 f).1)).congr fun v h => by
      have := S.e' 1 ⟨_, (c.bij.1 v h).1⟩
      rw [one_smul, s1] at this
      simp [ev a j f d, σ, this, matrixIdentity_261 _ (c.bij.1 v h).1, s3Impl]), P, q, fun y =>
      (Polynomial.hom_eval₂ P _ (Pi.evalRingHom (fun _ => ℂ) y) _).symm.trans (congrFun r y)⟩).imp fun _ => funext
  let ψ := (AlgEquiv.ofInjective (E T') fun _ _ q => fIdentity_2 (congrFun q)).symm
  have hValueEqZero_31 : ∀ u, E T' (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (E T').range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (E T').range := m.powBoundInProof_5 (S := ((E T').range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => let ⟨P, q, r⟩ := ((ok a).1 i).2
        k a 1 _ (m.z1Impl i) ⟨_, q.map (e.r : T₁.R →+* T'.R), (Polynomial.eval₂_map _ _ _).trans ((Polynomial.eval₂_congr
          (RingHom.ext fun f => funext fun y => by exact (e.act y).2.2 f) (funext fun y => by simp [ev a 1 _ (m.z1Impl i), σ, ws, mvPolynomialInProof_2.η, mul_assoc]; rfl) rfl).trans
          ((Polynomial.hom_eval₂ P _ (Pi.ringHom fun y => Pi.evalRingHom (fun _ => ℂ) (e.x y)) _).symm.trans ((congrArg _ r).trans (map_zero _))))⟩
    obtain ⟨n, g, d, rfl⟩ := T.grImpl f
    letI := (E T').toRingHom.toAlgebra
    exact map_sum (Λ a) _ _ ▸ sum_mem fun j _ => k a j _ (d j) ((m.isIntegralInProof_2 (g j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (E T').range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => hValueEqZero_31 ⟨_, u f f.2⟩) :)
  refine ⟨T', m', e, ⟨_, N, fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), σ, b, ⟨b0Impl, fun a j f d =>
    ⟨(hValueEqZero_31 ⟨_, r a f⟩).symm.subst (motive := MvPolynomialIsHomogeneousCondition _) (hm a j f d), fun y => (congrFun (hValueEqZero_31 _) y).trans (ev a j f d y)⟩⟩, fun y =>
      (evalEqFderiv (S.π (e.x y))).imp fun a ⟨i, n⟩ => mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (left_ne_zero_of_mul (ws a i _ ▸ n))⟩,
    can, fun y => ?_, fun j f d => ((factorialBoundIdentity j _ d).1 ⟨f, fun _ => rfl⟩).1⟩
  rw [← s2]
  exact (congrArg o.pr (s3Impl _)).trans (o.sc _ (l.mem _ (S.π _).2)).1

end PureShimura.HeckeFrobenius.IsIntegralElemRingHomTheory
