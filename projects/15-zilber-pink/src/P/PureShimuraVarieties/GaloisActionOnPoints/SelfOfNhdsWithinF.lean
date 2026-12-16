import P.PureShimuraBounds.CanonicalModels.ExplicitConstantsFormCondition
import P.PureShimuraVarieties.GaloisActionOnPoints.PosOfDvdOfPosIsPreconnectedConnectedComponentIn
import P.PureShimuraVarieties.GaloisActionOnPoints.FStar
import P.PureShimuraVarieties.GaloisActionOnPoints.HasDerivAtPiOfReal
import P.PureShimuraVarieties.GaloisActionOnPoints.AnalyticOnNhdMetricCondition
import P.IntegralShimuraModels.FrobeniusCongruences.MatCan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.idealMvPowerSeries
open PureShimura PureShimura.Dt PureShimura.GaloisActionOnPoints PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory Matrix Complex Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open AutomorphicForms (adjoinEqA StarCastGtCondition)
open AutomorphicForms.P (mvPolynomialEqSum)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)

structure filterInProof_5 : Prop where
  cn : AutomorphicForms.BasisAevalIdentityCondition
  ch : PureShimura.N.EqvSymCondition
  auImpl : PureShimura.N.SubfieldCountableCondition
  ofRealIdentity : GaloisActionOnPoints.ToRCondition
  matrixIdentityEqToP : LamBijectiveCondition
  mvPolynomialEqEval_2 : ModelHeightCondition
  it : DifferentiableAnalyticOnNhdCondition
  mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition
  ixImpl : mvPolynomialInProof_2.OneCardCondition
  subIsSymm : MatrixSubmoduleCondition_2
  pf : submoduleSubmodule_2
  differentiableOnGtEval : IntermediateFieldCountableCondition
  sp : FullCondition_2
  natDegreeEqQ : ProConditionSubmoduleCondition
  boundedDegreePolynomial : ContractibleSpaceIsPreconnected
  b2Impl : SubmoduleContractibleSpaceCondition
  valuationLePow : ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition
  gp : InvariantKernel.IsHomogeneousAevalCondition
  psImpl : RangeAlgebraMapCondition
  li : CardCondition_2
section
variable {κ : Type} {a b c : κ → ℂ}
theorem invNeZeroInvSmulSmulMap : IdealIndRenameBindData a b → IdealIndRenameBindData b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem mulNeZeroMulSmulMap : IdealIndRenameBindData a b → IdealIndRenameBindData b c → IdealIndRenameBindData a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem zeroSmulMapNeZero {s : ℂ} (n : b ≠ 0) (e : b = s • a) : IdealIndRenameBindData a b := ⟨s, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem mapNeZeroInjectiveMap (σ : ℂ ≃+* ℂ) : IdealIndRenameBindData (σ ∘ a) (σ ∘ b) → IdealIndRenameBindData a b := fun ⟨s, h, e⟩ =>
  ⟨σ.symm s, (map_ne_zero _).2 h, funext fun i => σ.injective ((congrFun e i).trans (by simp))⟩
theorem neIffExistsEqSuccOfNeZero {n : ℕ} {t : ℂ} (n0 : 0 < n) (z : b ≠ 0) (h : ∀ I : Fin n → κ, ∏ l, b (I l) = t * ∏ l, a (I l)) : IdealIndRenameBindData a b := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  refine zeroSmulMapNeZero (s := t * a i ^ n / b i ^ n) z (funext fun j => ?_)
  have := h (Fin.cons j fun _ => i)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hi), this]
  ring
theorem pNeNatDegree {𝓕 : Filter κ} {n : ℕ} {t u : ℂ} (n0 : 0 < n) (l : Tendsto a 𝓕 (𝓝 u)) (h : ∀ᶠ x in 𝓕, a x ^ n = t) : ∀ᶠ x in 𝓕, a x = u := by
  have := (((Polynomial.nthRoots n t).toFinset.finite_toSet.sdiff (t := {u})).isClosed.isOpen_compl.mem_nhds fun m => m.2 rfl)
  filter_upwards [l this, h] with x p q
  exact by_contra fun z => p ⟨by simpa [Polynomial.mem_nthRoots n0] using q, z⟩
end
section
variable {D : Dt} {K : HasDerivAtCondition D} (H : filterInProof_5) {k w r M : ℕ} {θ θ' : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {ψ : MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D.n ℝ} {J f f' : DerivationMatrixCondition D}
  {x y : MatrixMvPolynomialCondition D.n ℝ} {z z' : ℂ × MatrixMvPolynomialCondition D.n ℂ} {ξ : MatrixMvPolynomialCondition D.n ℂ} {s s' : ℂ} {d : numberFieldHeight D} {g : FlipCondition D.n ℝ}
variable (K k z f) in
def mvPowerSeries_7 : DerivationMatrixCondition D := fun y => natDegreeBound K.V z (K.hat k f) (1, K.cd y)
theorem powIdentity_75 (hy : y ∈ D.X) : K.hat k f (s, K.cd y) = s ^ k * f y := congrArg (s ^ k * f ·) (K.bij.2 y hy).2.1
theorem eventuallyEventuallyNhdsWithinAndEq (e : f =ᶠ[𝓝[D.X] y] f') : mvPowerSeries_7 K k f z =ᶠ[𝓝[D.X] y] mvPowerSeries_7 K k f' z :=
  ((eventually_eventually_nhdsWithin.2 e).and self_mem_nhdsWithin).mono fun _ m => (SmulRightLFderivNegTheory.fderivMonoEq (tendstoContinuousAtSndEq K m.2 m.1 1)).eq_of_nhds
theorem valuationStrictBound_4 (hy : y ∈ D.X) (s : ℂ) : Tendsto (fun p : ℂ × _ => K.pt p.2) (𝓝 (s, K.cd y)) (𝓝[D.X] y) :=
  (tendstoInProof_6 K hy).comp (continuous_snd.tendsto (s, K.cd y))
theorem tendstoInProof_3 (a : StarCastGtCondition D g) (hy : y ∈ D.X) : Tendsto (g *ᵥ ·) (𝓝[D.X] y) (𝓝[D.X] (g *ᵥ y)) :=
  have := hy; (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin a.2
variable (K k θ s y) in
def submoduleInProof_146 : Prop := ∀ u, (∀ i, fderiv ℂ (K.hat k (θ · i)) (s, K.cd y) u = 0) → u = 0
variable (K k θ θ' ψ J x) in
structure IsOpenIsConnectedCondition : Prop where
  m : x ∈ D.X
  j : AnalyticAtCondition_2 D J x
  p : ∀ i, AnalyticAtCondition_2 D (fun y => K.cd (ψ y) i) x
  e : ∀ᶠ y in 𝓝[D.X] x, ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
  n : J x ≠ 0
variable (K ψ J) in
def matrixInProof_9 (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) := (p.1 * J (K.pt p.2), K.cd (ψ (K.pt p.2)))
variable (w ψ J f) in
def inrGtEqMatrix : DerivationMatrixCondition D := fun y => J y ^ w * f (ψ y)
namespace IsOpenIsConnectedCondition
variable (l : IsOpenIsConnectedCondition K k θ θ' ψ J x)
include l
theorem analyticAtGtPolynomial (s : ℂ) : AnalyticAt ℂ (matrixInProof_9 K ψ J) (s, K.cd x) := (analyticAt_fst.mul (((analyticAtIff_2 K l.m).1 l.j).comp_of_eq analyticAt_snd rfl)).prod
  ((analyticAt_pi_iff.2 fun i => (analyticAtIff_2 K l.m).1 (l.p i)).comp_of_eq analyticAt_snd rfl)
theorem val (s : ℂ) : matrixInProof_9 K ψ J (s, K.cd x) = (s * J x, K.cd (ψ x)) := by rw [matrixInProof_9, (K.bij.2 x l.m).2.1]
theorem zModIff : ψ x ∈ D.X := (l.e.self_of_nhdsWithin l.m).1
theorem hat (s : ℂ) : K.hat w (inrGtEqMatrix w ψ J f) =ᶠ[𝓝 (s, K.cd x)] K.hat w f ∘ matrixInProof_9 K ψ J :=
  ((valuationStrictBound_4 l.m s).eventually l.e).mono fun p m => ((powIdentity_75 m.1).trans (by rw [mul_pow, mul_assoc]; rfl)).symm
theorem differentiableAtGtTop (h : AnalyticAtCondition_2 D f (ψ x)) : AnalyticAtCondition_2 D (inrGtEqMatrix w ψ J f) x :=
  analyticAtConstCompOfEq K l.m one_ne_zero (((analyticAtInProof_3 K l.zModIff h _).comp_of_eq (l.analyticAtGtPolynomial 1) (l.val 1)).congr (l.hat 1).symm)
theorem polynomialMvPolynomial (i : Fin r) : (θ' · i) =ᶠ[𝓝[D.X] x] inrGtEqMatrix k ψ J (θ · i) := l.e.mono fun _ m => congrFun m.2 i
theorem evalIffAeval : IdealIndRenameBindData (θ (ψ x)) (θ' x) := ⟨_, pow_ne_zero k l.n, (l.e.self_of_nhdsWithin l.m).2⟩
theorem inj (h : ∀ i, AnalyticAtCondition_2 D (θ · i) (ψ x)) (i : submoduleInProof_146 K k θ' x 1) : Function.Injective (fderiv ℂ (matrixInProof_9 K ψ J) (1, K.cd x)) :=
  (injective_iff_map_eq_zero _).2 fun u e => i u fun j => by
    rw [((tendstoContinuousAtSndEq K l.m (l.polynomialMvPolynomial j) 1).trans (l.hat 1)).fderiv_eq, fderiv_comp _ (l.val 1 ▸ (analyticAtInProof_3 K l.zModIff (h j) _).differentiableAt)
      (l.analyticAtGtPolynomial 1).differentiableAt, ContinuousLinearMap.comp_apply, e, map_zero]
theorem idealMembership_2 (i : Function.Injective (fderiv ℂ (matrixInProof_9 K ψ J) (1, K.cd x))) {P : ℂ × (Fin K.N → ℂ) → Prop}
    (h : ∀ᶠ p in 𝓝 (1, K.cd x), P (matrixInProof_9 K ψ J p)) : ∀ᶠ y in 𝓝[D.X] ψ x, P (J x, K.cd y) := by
  have := (l.analyticAtGtPolynomial 1).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 i))
  rw [← eventually_map (P := P), this, l.val, one_mul] at h
  exact (tendsto_const_nhds.prodMk_nhds (K.analyticAtGtPolynomial.2 _ l.zModIff)).eventually h
include H
theorem mvPolynomialIffHyperfilter : Tendsto ψ (𝓝[D.X] x) (𝓝[D.X] ψ x) := ((tendstoInProof_6 K l.zModIff).comp (tendsto_pi_nhds.2 fun i =>
  ((H.it D _).2.1 x l.m (l.p i)).1)).congr' (l.e.mono fun _ m => (K.bij.2 _ m.1).2.1)
theorem isOpenMemTarget : ∀ᶠ y in 𝓝[D.X] x, IsOpenIsConnectedCondition K k θ θ' ψ J y := by
  have := (H.it D _).2.1 x l.m l.j
  filter_upwards [self_mem_nhdsWithin, this.2.1, eventually_all.2 fun i => ((H.it D _).2.1 x l.m (l.p i)).2.1,
    eventually_eventually_nhdsWithin.2 l.e, this.1.tendsto.eventually_ne l.n] with y a b c d e using ⟨a, b, c, d, e⟩
end IsOpenIsConnectedCondition
include H
def subringInProof_34 (p : ℂ × (Fin K.N → ℂ)) : (ℂ × MatrixMvPolynomialCondition D.n ℂ) →ₗ[ℂ] ℂ × (Fin K.N → ℂ) := IsLinearMap.mk' _ ((H.mvPolynomialEqEval_2 D K).2.1 p).1
theorem addIdentity_496 (a : ℂ) : mvPowerSeries_7 K k f (a • z + z') y = a * mvPowerSeries_7 K k f z y + mvPowerSeries_7 K k f z' y :=
  (congrArg _ (((subringInProof_34 H _).map_add _ _).trans (congrArg (· + _) ((subringInProof_34 H _).map_smul _ _)))).trans (by rw [map_add, map_smul]; rfl)
theorem addIdentityAndEq (hy : y ∈ D.X) (h : AnalyticAtCondition_2 D f y) (s : ℂ) : natDegreeBound K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k (mvPowerSeries_7 K k f z) :=
  (addIdentity_324 K hy h s z).trans (tendstoContinuousAtSndEq K hy ((((H.it D f).2.1 y hy h).2.1.and self_mem_nhdsWithin).mono fun _ m =>
    ((addIdentity_324 K m.2 m.1 1 z).eq_of_nhds.trans ((powIdentity_75 m.2).trans (by rw [one_pow, one_mul]))).symm) s)
theorem oneNeZeroAnalyticAt (hy : y ∈ D.X) (h : AnalyticAtCondition_2 D f y) : AnalyticAtCondition_2 D (mvPowerSeries_7 K k f z) y :=
  analyticAtConstCompOfEq K hy one_ne_zero ((SmulRightLFderivNegTheory.analyticAtInProof_10 (analyticAtInProof_12 K) (analyticAtInProof_3 K hy h 1)).congr (addIdentityAndEq H hy h 1))
theorem fIff (j : K.J d k f f') : AnalyticAtCondition_2 D f d.y ∧ AnalyticAtCondition_2 D f' d.y' ∧ ∀ f'', K.J d k f f'' ↔ f' =ᶠ[𝓝[D.X] d.y'] f'' :=
  let a := (H.matrixIdentityEqToP D K d).2.2.2.1 _ _ _ j; ⟨a.1, a.2.1, a.2.2.2.1⟩
theorem analyticAtFIff (j : K.J d k f f') : K.J d k (mvPowerSeries_7 K k f z) (mvPowerSeries_7 K k f' (d.τ z)) :=
  SmulRightLFderivNegTheory.AnalyticAtFilterCondition.congr (SmulRightLFderivNegTheory.AnalyticAtFilterCondition.natDegreeBound (analyticAtInProof_12 K) j z) (addIdentityAndEq H d.ok.1 (fIff H j).1 1) (addIdentityAndEq H d.ok.2.1 (fIff H j).2.1 _)
theorem differentiableAtGtTop (m : f ∈ D.castGtDet) (hx : x ∈ D.X) : AnalyticAtCondition_2 D f x := (H.it D f).1.1 m.1 x hx
theorem ofRealEqIdeal_2 (K : HasDerivAtCondition D) (a : StarCastGtCondition D g) (hx : x ∈ D.X) : isHomogeneousEqEval_3 D (g.map ofReal) k f x = idealInProof D g k f x :=
  congrArg (f · / _) (H.ofRealIdentity D K _ (ofRealInProof_4 a.1) x hx _ (ofRealInProof_5 (a.2 x hx))).1
theorem idealIdentity_34 (a : StarCastGtCondition D g) (hy : y ∈ D.X) (h : AnalyticAtCondition_2 D f (g *ᵥ y)) :
    mvPowerSeries_7 K k (idealInProof D g k f) (0, ξ) y = idealInProof D g k (mvPowerSeries_7 K k f (0, g.map ofReal *ᵥ ξ)) y :=
  ((eventuallyEventuallyNhdsWithinAndEq (eventually_mem_nhdsWithin.mono fun _ => ofRealEqIdeal_2 H K a)).self_of_nhdsWithin hy).symm.trans
    ((((H.ofRealIdentity D K _ (ofRealInProof_4 a.1) y hy _ (ofRealInProof_5 (a.2 y hy))).2.2.2 k f h).2 ξ).trans (ofRealEqIdeal_2 H K a hy))
theorem existsReflOfReal (d : numberFieldHeight D) (a : StarCastGtCondition D g) (hy : y ∈ D.X) : ∃ m : numberFieldHeight D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = g *ᵥ y ∧ m.h = g.map ofReal ∧
    ∀ k f, AnalyticAtCondition_2 D f (g *ᵥ y) → K.J m k (idealInProof D g k f) f := by
  obtain ⟨t, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.2.2.2.2 _ (ofRealInProof_4 a.1) _ hy _ (ofRealInProof_5 (a.2 y hy))
  exact ⟨t, t1, t2, t3Impl, univPiFinset, fun k f o => (((H.matrixIdentityEqToP D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨t3Impl ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => by rw [ltOfLeOfNeSubAddCancel, one_pow, one_smul, univPiFinset, ofRealEqIdeal_2 H K a hx]⟩⟩
theorem submoduleInProof_146.aevalEqPolynomial_2 (i : submoduleInProof_146 K k θ y s) (hy : y ∈ D.X) (h : ∀ i, AnalyticAtCondition_2 D (θ · i) y) (n : s ≠ 0) (n' : s' ≠ 0) : submoduleInProof_146 K k θ y s' := fun u e => by
  have a := fun s j => (addIdentityAndEq (K := K) (k := k) (z := (u.1 / s', K.B *ᵥ u.2)) H hy (h j) s).eq_of_nhds.trans (powIdentity_75 hy)
  simp only [natDegreeBound, mulIdentity_237] at a
  have := i _ fun j => (a s j).trans (by
    rw [(mul_eq_zero.1 ((a s' j).symm.trans (by rw [mul_div_cancel₀ _ n']; exact e j))).resolve_left (pow_ne_zero _ n'), mul_zero])
  simpa [Prod.ext_iff, n, n'] using this
theorem starEqMul (M0 : 0 < M) (M3Impl : 3 ∣ M) (B : BsImpl M k θ) (hy : y ∈ D.X) : submoduleInProof_146 K k θ y 1 := fun u e =>
  (injective_iff_map_eq_zero _).1 (H.psImpl D K M k r θ M0 M3Impl B y hy).1 u (by
    rw [fderiv_pi fun i => (analyticAtInProof_3 K hy (differentiableAtGtTop H (B.2.2.1 i).1 hy) 1).differentiableAt]; exact funext e)
theorem submoduleInProof_146.cjImpl (i : submoduleInProof_146 K k θ d.y 1) (j : K.idealInProof_4 d k θ θ') : submoduleInProof_146 K k θ' d.y' 1 := by
  refine submoduleInProof_146.aevalEqPolynomial_2 H (fun u e => ?_) d.ok.2.1 (fun i => (fIff H (j i)).2.1) d.ok.2.2.2.1 one_ne_zero
  let L := subringInProof_34 H (d.s, K.cd d.y') ∘ₗ LinearMap.prodMap .id (d.h * K.B.map d.σ).mulVecLin
  have a : ∀ u, (∀ i, fderiv ℂ (K.hat k (θ' · i)) (d.s, K.cd d.y') (L u) = 0) → u = 0 := fun u e => by
    have t : d.τ (d.σ.symm u.1, K.B *ᵥ (d.σ.symm ∘ u.2)) = (u.1, (d.h * K.B.map d.σ) *ᵥ u.2) := Prod.ext (d.σ.apply_symm_apply _) (by
      rw [← mulVec_mulVec]; exact congrArg (d.h *ᵥ ·) (funext fun i => by simp [mulVec, dotProduct]))
    have := i _ fun l => (map_eq_zero d.σ).1 ((SmulRightLFderivNegTheory.AnalyticAtFilterCondition.val (SmulRightLFderivNegTheory.AnalyticAtFilterCondition.natDegreeBound (analyticAtInProof_12 K) (j l) _)).trans ((congrArg (natDegreeBound K.V · _ _) t).trans (e l)))
    simpa [mulIdentity_237, Prod.ext_iff, funext_iff] using this
  obtain ⟨u, rfl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L).2 fun u e => a u fun _ => by rw [e, map_zero]) u
  rw [a u e, map_zero]
theorem subgroupEquivEval {U : Set (MatrixMvPolynomialCondition D.n ℝ)} (hy : y ∈ D.X) (u : U ∈ 𝓝[D.X] y) : ∃ S ⊆ U, submoduleInProof_28 D S ∧ IsPreconnected S ∧ y ∈ S :=
  let ⟨ρ, _, a, _, b, _⟩ := (H.boundedDegreePolynomial D y hy).2.2.2 U u
  ⟨_, b, (H.b2Impl D y hy ρ).1, Set.inter_self (fromBlocksIdentity D y ρ) ▸ (H.boundedDegreePolynomial D y hy).2.2.1 y hy ρ, ((H.b2Impl D y hy ρ).2.1 a).1⟩
theorem evalInProof_2 {k' r' a : ℕ} {realInProof_3 : _ → Fin r' → ℂ} (B₀ : BsImpl (D := D) 3 k' realInProof_3) (e : k = k' * a) (M0 : 0 < M) (M3Impl : 3 ∣ M) (B : BsImpl M k θ)
    (S : ProConditionSubmoduleCondition_2 d.σ θ) (hx : x ∈ D.X) (p : IdealIndRenameBindData (d.σ ∘ θ d.y) (θ x)) : ∃ θ' ψ J, K.idealInProof_4 d k θ θ' ∧ IsOpenIsConnectedCondition K k θ θ' ψ J d.y' ∧ ψ d.y' = x := by
  subst e
  choose f j using fun i => (H.differentiableOnGtEval D K _ _ _ d.ok.1 ((H.pf D K _ _ _ B₀ _ d.ok.1 a).1 _
    (EqOfNhdsWithinFgIffTheory.finrankLeMinpoly H.cn H.mulBoundInProof H.ixImpl M0 (B.2.2.1 i) (one_mem _)).2)).1 d rfl
  replace j : K.idealInProof_4 d (k' * a) θ fun y i => f i y := j
  have q := invNeZeroInvSmulSmulMap (mulNeZeroMulSmulMap (EqOfNhdsWithinFgIffTheory.powNeZeroIdeal H.matrixIdentityEqToP j) p)
  obtain ⟨ψ, J, a, b, c, l⟩ := (H.psImpl D K M _ r θ M0 M3Impl B x hx).2.2 _ d.ok.2.1 _ (fun i => (fIff H (j i)).2.1) q fun n P u v => by
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (d.σ : ℂ →+* ℂ) d.σ.surjective P
    have t := mvPolynomialGt_16 K d j (u.of_map d.σ.injective)
    refine (((fIff H t).2.2 _).1 (EqOfNhdsWithinFgIffTheory.eventuallyMemNhdsWithinMono H.matrixIdentityEqToP (EqOfNhdsWithinFgIffTheory.mapSubMapOne H.matrixIdentityEqToP t 0) (fun y m => ?_) fun _ _ => rfl)).mono fun y m => m.trans (by simp)
    obtain ⟨x, o, s, s0, e⟩ := (S y m).1
    have := (hom u s _).trans ((congrArg (MvPolynomial.eval · _) e).symm.trans (v x o))
    rw [mul_eq_zero_iff_left (pow_ne_zero _ s0)] at this
    rw [zero_smul, eq_comm]
    exact (map_eq_zero (d.σ : ℂ →+* ℂ)).1 ((MvPolynomial.map_eval _ _ _).trans this)
  refine ⟨_, ψ, J, j, ⟨d.ok.2.1, b, c, l, fun z => ?_⟩, a⟩
  obtain ⟨s, s0, e⟩ := q
  obtain ⟨_, o, -⟩ := B.1
  exact smul_ne_zero s0 (o.model.ne x hx) (e.symm.trans ((l.self_of_nhdsWithin d.ok.2.1).2.trans (by rw [z, zero_pow B.2.1.ne', zero_smul])))
end

end PureShimuraBounds.CanonicalModels.idealMvPowerSeries
