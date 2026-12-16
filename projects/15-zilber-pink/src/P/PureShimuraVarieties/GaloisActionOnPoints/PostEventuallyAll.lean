import P.PureShimuraVarieties.GaloisActionOnPoints.MemOfMemNhdsWithinTendstoNhdsUniqueOfEventuallyEq
import P.PureShimuraVarieties.GaloisActionOnPoints.BijDenNeZero
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.NhdsWithinProdEqSinPosOfPosOfLeOneTheory
open Matrix Complex Filter Topology PureShimura.L EqLocusMemConsSelfTheory
open AutomorphicForms (StarCastGtCondition)
variable {D : Dt} {K : HasDerivAtCondition D} {k w : ℕ} {f f' φ : DerivationMatrixCondition D} {c d : numberFieldHeight D} {g : FlipCondition D.n ℝ} {u m : FlipCondition D.n ℂ} {x y z : MatrixMvPolynomialCondition D.n ℝ}
  (cn : AutomorphicForms.BasisAevalIdentityCondition) (auImpl : N.SubfieldCountableCondition) (ofRealIdentity : ToRCondition) (matrixIdentityEqToP : LamBijectiveCondition)

theorem trdegEqAdd (h : y ∈ D.X) : N.ComapIdentitySubmoduleCondition D 1 y y := ⟨h, by rw [one_mulVec, sub_self, mulVec_zero]⟩
theorem comapIdentityOfReal {e} (he : SubmoduleSpanCondition_4 D e) (h : u * e.map ofReal = m * e.map ofReal) (hx : x ∈ D.X) (t : N.ComapIdentitySubmoduleCondition D u x y) : N.ComapIdentitySubmoduleCondition D m x y := by
  have : ∀ u : FlipCondition D.n ℂ, u *ᵥ comapIdentity x = (u * e.map ofReal) *ᵥ comapIdentity x := fun u => by rw [← mulVec_mulVec, ← comapIdentityEqOfReal, he.1 x hx]
  rwa [N.ComapIdentitySubmoduleCondition, this, ← h, ← this]
theorem ofRealInProof_9 (a : StarCastGtCondition D g) : N.IsUnitCondition D (g.map ofReal) := mapMatrixInProof_5 ofRealHom a.1
section
include auImpl
theorem mulIdentity_6 (hx : x ∈ D.X) (a : N.IsUnitCondition D u) (b : N.IsUnitCondition D m) (t : N.ComapIdentitySubmoduleCondition D u x y) : N.ComapIdentitySubmoduleCondition D m y z ↔ N.ComapIdentitySubmoduleCondition D (m * u) x z :=
  (((auImpl D).2.2 x hx).2.2.2 u y a t).2.1 m z b
theorem transcendentalInProof_9 (hx : x ∈ D.X) (a : N.IsUnitCondition D u) (t : N.ComapIdentitySubmoduleCondition D u x y) : N.ComapIdentitySubmoduleCondition D u⁻¹ y x :=
  (mulIdentity_6 auImpl hx a (isUnitNonsingInvDetIsUnit a) t).2 (by rw [nonsing_inv_mul _ a.1]; exact trdegEqAdd hx)
include cn ofRealIdentity K
theorem mulIdentity_1224 (hx : x ∈ D.X) (a : N.IsUnitCondition D u) (b : N.IsUnitCondition D m) (t : N.ComapIdentitySubmoduleCondition D u x y) (t' : N.ComapIdentitySubmoduleCondition D m y z) :
    isHomogeneousEqEval_3 D u w (isHomogeneousEqEval_3 D m w f) x = isHomogeneousEqEval_3 D (m * u) w f x := by
  rw [isHomogeneousEqEval_3, isHomogeneousEqEval_3, isHomogeneousEqEval_3, (ofRealIdentity D K u a x hx y t).1, (ofRealIdentity D K m b y t.1 z t').1,
    (ofRealIdentity D K _ (endMulApply b a) x hx z ((mulIdentity_6 auImpl hx a b t).1 t')).1, ((cn D).1 u a x hx y t).2.1 m, mul_pow, div_div]
end
section
include cn ofRealIdentity K
theorem ofRealEqIdeal (a : StarCastGtCondition D g) (hx : x ∈ D.X) : isHomogeneousEqEval_3 D (g.map ofReal) w f x = idealInProof D g w f x := by
  rw [isHomogeneousEqEval_3, (ofRealIdentity D K _ (ofRealInProof_9 a) x hx _ (((cn D).2.1 g a).2 x hx)).1, idealInProof]
theorem wMembership_31 (a : StarCastGtCondition D g) {T W} (t : IsCompact T) (matrixAddBoundGt : T ⊆ D.X) (o : submoduleInProof_28 D W) (h : ∀ x ∈ T, g *ᵥ x ∈ W) :
    ∀ᶠ m in 𝓝 (g.map ofReal), N.IsUnitCondition D m → ∀ x ∈ T, N.ComapIdentitySubmoduleCondition D m x (valuationStrictBound D m x) ∧ valuationStrictBound D m x ∈ W :=
  (t.eventually_forall_of_forall_eventually (P := fun m x => x ∈ D.X → N.IsUnitCondition D m → N.ComapIdentitySubmoduleCondition D m x (valuationStrictBound D m x) ∧ valuationStrictBound D m x ∈ W)
    fun y hy => by
      have := (ofRealIdentity D K _ (ofRealInProof_9 a) y (matrixAddBoundGt hy) _ (((cn D).2.1 g a).2 y (matrixAddBoundGt hy))).2.1 W (o _ (h y hy)).2
      rw [← nhdsWithin_univ, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at this
      exact this.mono fun _ k b => k ⟨trivial, b⟩).mono fun _ k b x hx => k x hx (matrixAddBoundGt hx) b
end
include ofRealIdentity K in
theorem mvPolynomialEqAeval_18 (a : N.IsUnitCondition D u) (hx : x ∈ D.X) (t : N.ComapIdentitySubmoduleCondition D u x y) {P : MatrixMvPolynomialCondition D.n ℝ → Prop} (h : ∀ᶠ z in 𝓝[D.X] y, P z) :
    ∀ᶠ z in 𝓝[D.X] x, N.ComapIdentitySubmoduleCondition D u z (valuationStrictBound D u z) ∧ P (valuationStrictBound D u z) :=
  ((ofRealIdentity D K u a x hx y t).2.1 _ h).curry.self_of_nhds.mono fun _ k => k a
include matrixIdentityEqToP
theorem submoduleEqM (h : K.J d k f f') : K.J d k f φ ↔ f' =ᶠ[𝓝[D.X] d.y'] φ := ((matrixIdentityEqToP D K d).2.2.2.1 k f f' h).2.2.2.1 φ
theorem differentiableAtGtTop (h : K.J d k f f') : AnalyticAtCondition_2 D f' d.y' := ((matrixIdentityEqToP D K d).2.2.2.1 k f f' h).2.1
theorem ackMembership (d : numberFieldHeight D) (a : N.IsUnitCondition D u) (hx : x ∈ D.X) (t : N.ComapIdentitySubmoduleCondition D u x y) : ∃ e : numberFieldHeight D, e.σ = .refl ℂ ∧ e.y = x ∧ e.y' = y ∧ e.h = u ∧
    K.lam e = 1 ∧ ∀ w f, AnalyticAtCondition_2 D f y → ∀ φ, φ =ᶠ[𝓝[D.X] x] isHomogeneousEqEval_3 D u w f → K.J e w φ f := by
  obtain ⟨e, e1, rfl, rfl, rfl, e5⟩ := (matrixIdentityEqToP D K d).2.2.2.2.2.2.2.2.2 u a x hx y t
  exact ⟨e, e1, rfl, rfl, rfl, e5, fun w f h φ k => (((matrixIdentityEqToP D K e).2.2.2.2.2.2.2.2.1 e1).2 w φ f).2 ⟨h, by rwa [e5, one_pow, one_smul]⟩⟩
theorem post (d : numberFieldHeight D) (a : N.IsUnitCondition D u) (hx : x ∈ D.X) (t : N.ComapIdentitySubmoduleCondition D u x d.y') : ∃ e : numberFieldHeight D, e.σ = d.σ ∧ e.y = d.y ∧ e.y' = x ∧
    ∀ w f f', K.J d w f f' → K.J e w f (isHomogeneousEqEval_3 D u w f') := by
  obtain ⟨b, b1Impl, b2Impl, b3Impl, -, -, b4Impl⟩ := ackMembership (K := K) matrixIdentityEqToP d a hx t
  obtain ⟨c, c1, c2, c3Impl, -, -, ofNatCond⟩ := (matrixIdentityEqToP D K b).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, e3Impl, -, -, -, e4⟩ := (matrixIdentityEqToP D K d).2.2.2.2.2.2.2.1 c (c2.trans b3Impl)
  exact ⟨e, by rw [e1, c1, b1Impl]; rfl, e2, e3Impl.trans (c3Impl.trans b2Impl), fun w f f' h =>
    e4 w _ _ _ h ((ofNatCond w _ _).1 (b4Impl w f' (differentiableAtGtTop matrixIdentityEqToP h) _ .rfl))⟩
include cn ofRealIdentity
theorem pre (d : numberFieldHeight D) {a : FlipCondition D.n ℚ} (r : StarCastGtCondition D (matrixInProof_4 a)) (hx : x ∈ D.X) (t : d.y = matrixInProof_4 a *ᵥ x) : ∃ e : numberFieldHeight D, e.σ = d.σ ∧ e.y = x ∧
    e.y' = d.y' ∧ e.h = d.h * idealEqFinrank D a ∧ K.lam e = K.lam d ∧ ∀ w f f', K.J d w f f' → K.J e w (idealInProof D (matrixInProof_4 a) w f) f' := by
  obtain ⟨b, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := ackMembership (K := K) matrixIdentityEqToP d (ofRealInProof_9 r) hx (((cn D).2.1 _ r).2 x hx)
  obtain ⟨e, e1, e2, e3Impl, e4, -, e5, e6⟩ := (matrixIdentityEqToP D K b).2.2.2.2.2.2.2.1 d (t.trans b3Impl.symm)
  refine ⟨e, by rw [e1, b1Impl]; rfl, e2.trans b2Impl, e3Impl, ?_, by rw [e5, pointSubmoduleLePow, map_one, one_mul], fun w f f' h => e6 w _ _ _
    (phiInProof w f (t ▸ ((matrixIdentityEqToP D K d).2.2.2.1 w f f' h).1) _ (eventually_nhdsWithin_of_forall fun y hy => (ofRealEqIdeal (K := K) cn ofRealIdentity r hy).symm)) h⟩
  rw [e4, b4Impl]
  exact congrArg _ (Matrix.ext fun i j => (congrArg d.σ (ofReal_ratCast _)).trans ((map_ratCast _ _).trans (ofReal_ratCast _).symm))
theorem triImpl {a : FlipCondition D.n ℚ} (r : StarCastGtCondition D (matrixInProof_4 a)) (s : d.σ = c.σ) (t : d.y = matrixInProof_4 a *ᵥ c.y) : N.IsUnitCondition D (d.h * idealEqFinrank D a * c.h⁻¹) ∧
    N.ComapIdentitySubmoduleCondition D (d.h * idealEqFinrank D a * c.h⁻¹) c.y' d.y' ∧ ∀ w f f' φ, K.lam d ^ w = K.lam c ^ w → K.J d w f f' →
      K.J c w (idealInProof D (matrixInProof_4 a) w f) φ → φ =ᶠ[𝓝[D.X] c.y'] isHomogeneousEqEval_3 D (d.h * idealEqFinrank D a * c.h⁻¹) w f' := by
  obtain ⟨b, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := pre (K := K) cn ofRealIdentity matrixIdentityEqToP d r c.ok.1 t
  obtain ⟨i, i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12, powDivisibility⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.1
  obtain ⟨e, e1, e2, e3Impl, e4, -, e5, e6⟩ := (matrixIdentityEqToP D K i).2.2.2.2.2.2.2.1 b (b2Impl.trans i3Impl.symm)
  obtain ⟨oneMemPow, powBoundInProof⟩ := (matrixIdentityEqToP D K e).2.2.2.2.2.2.2.2.1 (by rw [e1, i1Impl, b1Impl, s]; exact c.σ.symm_trans_self)
  have oneBound := e.ok.2.2.1
  rw [e4, b4Impl, i4Impl, b1Impl, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _] at oneMemPow powBoundInProof oneBound
  rw [e2, e3Impl, i2Impl, b3Impl] at oneMemPow powBoundInProof
  refine ⟨oneBound, oneMemPow, fun w f f' φ l h h' => ?_⟩
  have := ((powBoundInProof w φ f').1 (e6 w _ _ _ ((powDivisibility w _ _).1 h') (phiInProof w f f' h))).2
  rwa [e5, pointSubmoduleLePow, b1Impl, s, mul_pow, l, ← mul_pow, powBoundInProof_12, one_pow, one_smul] at this

include auImpl
theorem distIdentity_6 (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (el : IsAlgebraicSubDepCondition) (fx : CharZeroIsAlgClosedCondition) (vanishingIdealEqIdeal_2 : DifferentiableAnalyticOnNhdCondition) (rk : ProConditionIdealCondition) (boundedDegreePolynomial : ContractibleSpaceIsPreconnected) (b2Impl : SubmoduleContractibleSpaceCondition) (evalEqSuccAbove : BaseVarSubMembershipCondition) (ar : FilterTendstoCondition) : ProConditionMatrixCondition := by
  intro D K k r θ B p cm
  classical
  obtain ⟨ρ, S, d, n0, T⟩ := evalEqSuccAbove D K k r θ B p cm
  obtain ⟨ρ', n1, n2Impl⟩ := exists_between n0
  obtain ⟨o', m', lamGt_3, cp, -⟩ := b2Impl D p cm.1 ρ'
  obtain ⟨C, c1, c2, c3Impl⟩ := cp ρ n2Impl
  have o := (b2Impl D p cm.1 ρ).1
  have subalgebraUnits := (m' n1).1
  have injectiveIdentity := c2.trans c3Impl
  obtain ⟨e, he, singleIdentity, -, -⟩ := epImpl D
  have aevalMemSubmodule : ∀ {g}, SubsemiringDepSubringCondition D g → StarCastGtCondition D (matrixInProof_4 g) := fun a => ((el D).2.1 _ a).2.1
  have tendstoGtAtTop : ∀ i, CardMonoCondition D k (θ · i) := fun i => ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
    rintro _ ⟨γ, h, rfl⟩
    refine funext fun y => (congrArg (· / _) ((B.2.2.1 i).2 γ h y y.2)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k ?_))
    have := (GaloisActionOnPoints.K.castGtDistinct cn (GaloisActionOnPoints.K.idealIdentity_7 cn h) y.2).1
    rwa [show (idealIdentity ℝ γ).map ofReal = AutomorphicForms.adjoinEqA D γ from Matrix.ext fun _ _ => ofReal_intCast _] at this)⟩
  have submoduleInProof_2 : ∀ {w f g}, k ∣ w → CardMonoCondition D w f → SubsemiringDepSubringCondition D g → CardMonoCondition D w (idealInProof D (matrixInProof_4 g) w f) := fun ⟨j, e⟩ h a => by
    subst e; exact ((rk D K k r θ B).1 j _).1 h _ a
  have hl : ∀ {w f}, k ∣ w → CardMonoCondition D w f → ∀ᶠ σ in finrankEqProd, ∀ x ∈ fromBlocksIdentity D p ρ, AnalyticAtCondition_2 D (S σ w f) x := fun {w f} ⟨j, e⟩ h => by
    subst e
    exact (T.all Unit (fun _ => j) (fun _ => f) fun _ => h).mono fun σ a x hx => (a x hx).elim fun c b => b.1.2.1 ▸ differentiableAtGtTop matrixIdentityEqToP (b.2 ())
  have ty : ∀ q ∈ fromBlocksIdentity D p ρ', Tendsto (fun σ => (d q σ).y') finrankEqProd (𝓝[D.X] q) := fun q m =>
    tendsto_nhdsWithin_iff.2 ⟨(T.existsNumberFieldFinrank q (injectiveIdentity m)).2.1, .of_forall fun σ => (d q σ).ok.2.1⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → (ℂ ≃+* ℂ) → FlipCondition D.n ℂ, ∀ g q σ, (d (matrixInProof_4 g *ᵥ q) σ).h * idealEqFinrank D g * (d q σ).h⁻¹ = μ g q σ :=
    ⟨_, fun _ _ _ => rfl⟩
  have t0 : ∀ g, SubsemiringDepSubringCondition D g → ∀ q ∈ fromBlocksIdentity D p ρ', matrixInProof_4 g *ᵥ q ∈ fromBlocksIdentity D p ρ' → Tendsto (μ g q) finrankEqProd (𝓝 (idealEqFinrank D g)) ∧
      (∀ᶠ σ in finrankEqProd, N.IsUnitCondition D (μ g q σ) ∧ N.ComapIdentitySubmoduleCondition D (μ g q σ) (d q σ).y' (d (matrixInProof_4 g *ᵥ q) σ).y') ∧ ∀ w f, k ∣ w → CardMonoCondition D w f → ∀ᶠ σ in finrankEqProd,
        S σ w (idealInProof D (matrixInProof_4 g) w f) =ᶠ[𝓝[D.X] (d q σ).y'] isHomogeneousEqEval_3 D (μ g q σ) w (S σ w f) := fun g a q m m₁ => by
    have A := ((T.existsNumberFieldFinrank q (injectiveIdentity m)).1.and (T.existsNumberFieldFinrank _ (injectiveIdentity m₁)).1).mono fun σ b => And.intro (b.2.2.2.trans b.1.2.2.symm)
      (triImpl (K := K) cn ofRealIdentity matrixIdentityEqToP (aevalMemSubmodule a) (b.2.1.trans b.1.1.symm) (b.2.2.1.trans (congrArg _ b.1.2.1.symm)))
    have := ((T.existsNumberFieldFinrank _ (injectiveIdentity m₁)).2.2.1.mul_const (idealEqFinrank D g)).mul (EventuallyMemNhdsWithinIffEqOrNeTheory.tendstoGt_10 (T.existsNumberFieldFinrank q (injectiveIdentity m)).2.2.1)
    simp only [hμ, one_mul, mul_one] at A this
    exact ⟨this, A.mono fun σ b => ⟨b.2.1, b.2.2.1⟩, fun w f k1Impl k2Impl => (A.and (((T.existsNumberFieldFinrank _ (injectiveIdentity m₁)).2.2.2.1 w f k1Impl k2Impl).and
      ((T.existsNumberFieldFinrank q (injectiveIdentity m)).2.2.2.1 w _ k1Impl (submoduleInProof_2 k1Impl k2Impl a)))).mono fun σ b => b.1.2.2.2 w f _ _ (by
        obtain ⟨j, rfl⟩ := k1Impl; rw [pow_mul, pow_mul, b.1.1]) b.2.1 b.2.2⟩
  have t1 : ∀ g, SubsemiringDepSubringCondition D g → matrixInProof_4 g *ᵥ p ∈ fromBlocksIdentity D p ρ' → ∀ O ∈ 𝓝[D.X] (matrixInProof_4 g *ᵥ p), ∀ q ∈ fromBlocksIdentity D p ρ', matrixInProof_4 g *ᵥ q ∈ fromBlocksIdentity D p ρ' → ∀ᶠ σ in finrankEqProd,
      ∀ᶠ x in 𝓝[D.X] p, (N.ComapIdentitySubmoduleCondition D (μ g q σ) x (valuationStrictBound D (μ g q σ) x) ∧ valuationStrictBound D (μ g q σ) x ∈ O) ∧
        ∀ i, S σ k (idealInProof D (matrixInProof_4 g) k (θ · i)) x = isHomogeneousEqEval_3 D (μ g q σ) k (S σ k (θ · i)) x := fun g a mp O hO q m m₁ => by
    have relIndexNeZero := ((cn D).2.1 _ (aevalMemSubmodule a)).1
    have caImpl : ∀ x, (matrixInProof_4 g)⁻¹ *ᵥ matrixInProof_4 g *ᵥ x = x := fun x => by rw [mulVec_mulVec, nonsing_inv_mul _ (aevalMemSubmodule a).1.1, one_mulVec]
    have oLeToSubring := (b2Impl D _ (relIndexNeZero.2 p cm.1) ρ').1
    have pc := (boundedDegreePolynomial D p cm.1).2.2.1 _ (relIndexNeZero.2 p cm.1) ρ'
    rw [← lamGt_3 _ relIndexNeZero] at oLeToSubring pc
    have hMulEqMono_2 : submoduleInProof_28 D (fromBlocksIdentity D p ρ' ∩ (matrixInProof_4 g)⁻¹.mulVec '' fromBlocksIdentity D p ρ') := fun x b => ⟨(o' x b.1).1, inter_mem (o' x b.1).2 (oLeToSubring x b.2).2⟩
    obtain ⟨u1, primrecGtUnpair, wittVector⟩ := t0 g a q m m₁
    filter_upwards [primrecGtUnpair, eventually_all.2 fun i => wittVector k _ dvd_rfl (tendstoGtAtTop i), eventually_all.2 fun i => hl dvd_rfl (tendstoGtAtTop i),
      eventually_all.2 fun i => hl dvd_rfl (submoduleInProof_2 dvd_rfl (tendstoGtAtTop i) a), (ty q m).eventually (hMulEqMono_2 q ⟨m, _, m₁, caImpl q⟩).2,
      u1.eventually (wMembership_31 (K := K) cn ofRealIdentity (aevalMemSubmodule a) (c1.image (continuous_const.matrix_mulVec continuous_id (A := fun _ => (matrixInProof_4 g)⁻¹)))
        (by rintro _ ⟨x, b, rfl⟩; exact relIndexNeZero.2 x (c3Impl b).1) o (by
          rintro _ ⟨x, b, rfl⟩
          show matrixInProof_4 g *ᵥ (matrixInProof_4 g)⁻¹ *ᵥ x ∈ _
          rw [mulVec_mulVec, mul_nonsing_inv _ (aevalMemSubmodule a).1.1, one_mulVec]; exact c3Impl b)),
      u1.eventually ((ofRealIdentity D K _ (ofRealInProof_9 (aevalMemSubmodule a)) p cm.1 _ (((cn D).2.1 _ (aevalMemSubmodule a)).2 p cm.1)).2.1 O hO).curry] with σ v1 v2 v3 gLePow isDedekindDomainHeightOneSpectrum v6 hCardEqCardFin
    filter_upwards [hCardEqCardFin, (hMulEqMono_2 p ⟨subalgebraUnits, _, mp, caImpl p⟩).2] with x w1Impl w2Impl
    refine ⟨w1Impl v1.1, fun i => (vanishingIdealEqIdeal_2 D _).2.2 _ _ hMulEqMono_2 pc (fun y b => ⟨gLePow i y (injectiveIdentity b.1), ?_⟩) _ isDedekindDomainHeightOneSpectrum (v2 i) w2Impl⟩
    have := v6 v1.1 y (Set.image_mono c2 b.2)
    exact ((ofRealIdentity D K _ v1.1 y b.1.1 _ this.1).2.2.2 k _ (v3 i _ this.2)).1
  have t2 : ∀ g, SubsemiringDepSubringCondition D g → ∀ q ∈ fromBlocksIdentity D p ρ', matrixInProof_4 g *ᵥ q ∈ fromBlocksIdentity D p ρ' → matrixInProof_4 g *ᵥ p ∈ fromBlocksIdentity D p ρ' → ∀ᶠ σ in finrankEqProd,
      μ g q σ * e.map ofReal = μ g p σ * e.map ofReal := fun g a q m m₁ mp => by
    obtain ⟨O, oneMemPow, powBoundInProof⟩ := (T.existsNumberFieldFinrank _ (injectiveIdentity mp)).2.2.2.2
    filter_upwards [powBoundInProof, t1 g a mp O oneMemPow q m m₁, t1 g a mp O oneMemPow p subalgebraUnits mp, (t0 g a q m m₁).2.1, (t0 g a p subalgebraUnits mp).2.1] with σ v1 v2 v3 gLePow isDedekindDomainHeightOneSpectrum
    have := ((epsilonMulVecMulVec D e he).2.2.2 p cm.1).2 _ (endMulApply (isUnitNonsingInvDetIsUnit isDedekindDomainHeightOneSpectrum.1) gLePow.1) (by
      filter_upwards [v2, v3, self_mem_nhdsWithin] with x w1Impl w2Impl hx
      have j1Impl := pow_ne_zero k ((cn D).1 _ gLePow.1 x hx _ w1Impl.1.1).1
      have j2Impl := pow_ne_zero k ((cn D).1 _ isDedekindDomainHeightOneSpectrum.1 x hx _ w2Impl.1.1).1
      refine (mulIdentity_6 auImpl hx gLePow.1 (isUnitNonsingInvDetIsUnit isDedekindDomainHeightOneSpectrum.1) w1Impl.1.1).1 ?_
      rw [v1 _ w1Impl.1.2 _ w2Impl.1.2 ⟨_, div_ne_zero j2Impl j1Impl, funext fun i => ((div_eq_iff j2Impl).1 ((w2Impl.2 i).symm.trans (w1Impl.2 i))).trans (by
        rw [isHomogeneousEqEval_3, Pi.smul_apply, smul_eq_mul]; ring)⟩]
      exact transcendentalInProof_9 auImpl hx isDedekindDomainHeightOneSpectrum.1 w2Impl.1.1)
    rw [← mul_nonsing_inv_cancel_left (μ g p σ) (_ * _) isDedekindDomainHeightOneSpectrum.1.1, ← mul_assoc (_⁻¹), this]
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := ar D e _ finrankEqProd (fun q σ => (d q σ).h) p he cm _ (o' p subalgebraUnits).2 (fun _ b => b.1) (fun q m =>
    ⟨(T.existsNumberFieldFinrank q (injectiveIdentity m)).2.2.1, by
      filter_upwards [(T.existsNumberFieldFinrank q (injectiveIdentity m)).1, (mem_inf_of_left (mem_principal_self _) : ∀ᶠ σ in finrankEqProd, ∀ z, IsAlgebraic ℚ z → σ z = z)] with σ a b
      exact ⟨(d q σ).ok.2.2.1, (epsilonMulVecMulVec D e he).2.2.1 _ fun i j => a.1.symm ▸ b _ (singleIdentity i j).algebraMap⟩⟩) (by simpa only [hμ] using t2)
  simp only [hμ] at wittVector
  have t3Impl : ∀ q ∈ fromBlocksIdentity D p ρ', D.FiniteDimensionalStarCondition q → ∀ᶠ σ in finrankEqProd, N.ComapIdentitySubmoduleCondition D (u σ) q (d q σ).y' := fun q m c => by
    have e0 := (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 p (one_mulVec p)).eventually
      (eventually_nhdsWithin_iff.1 (o' p subalgebraUnits).2)).eventually_nhds
    obtain ⟨t, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := (((((continuousGtExp (ad D.L ℝ q)).tendsto' 0 1 (by rw [zero_smul, NormedSpace.exp_zero])).eventually
      e0).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
    rw [← matrixMapSmulEq] at univPiFinset
    obtain ⟨O, oneMemPow, powBoundInProof⟩ := fx D q c.1 t fun z => by
      have := congrArg Complex.im z
      rw [Complex.exp_ofReal_mul_I_im] at this
      exact (_root_.Real.sin_pos_of_pos_of_le_one ltOfLeOfNeSubAddCancel.1 ltOfLeOfNeSubAddCancel.2).ne' this
    obtain ⟨_, ⟨d1, valuationIdentity_8⟩, δ, ⟨-, -, d2, d3, -⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 q c).2.2 t) _ ((powBoundInProof O oneMemPow).and univPiFinset)
    obtain ⟨z, -, -, hz⟩ := d1 (aevalMemSubmodule d2).1
    replace valuationIdentity_8 := valuationIdentity_8 ((aevalMemSubmodule d2).2 p cm.1)
    have k := (t0 δ d2 q m (d3.symm ▸ m)).2.1
    rw [d3] at k
    filter_upwards [primrecGtUnpair, wittVector δ d2 (o' _ valuationIdentity_8).2, t2 δ d2 q m (d3.symm ▸ m) valuationIdentity_8, k, ((EventuallyMemNhdsWithinIffEqOrNeTheory.tendstoGt_10 u1).prodMk (ty q m)).eventually
      ((ofRealIdentity D K 1 ⟨by simp, by simp⟩ q c.1 q (trdegEqAdd c.1)).2.1 O oneMemPow)] with σ v1 v2 v3 gLePow isDedekindDomainHeightOneSpectrum
    obtain ⟨w1Impl, w2Impl⟩ := isDedekindDomainHeightOneSpectrum (isUnitNonsingInvDetIsUnit v1.1)
    have submoduleExpSym := transcendentalInProof_9 auImpl (d q σ).ok.2.1 (isUnitNonsingInvDetIsUnit v1.1) w1Impl
    rw [nonsing_inv_nonsing_inv _ v1.1.1] at submoduleExpSym
    have submoduleInProof_20 := (mulIdentity_6 auImpl w1Impl.1 (ofRealInProof_9 (aevalMemSubmodule d2)) v1.1 (((cn D).2.1 _ (aevalMemSubmodule d2)).2 _ w1Impl.1)).2 (comapIdentityOfReal he (by
      rw [mul_assoc, v1.2, ← mul_assoc, v3, mul_assoc, ← v1.2, ← mul_assoc]; exact v2) w1Impl.1 ((mulIdentity_6 auImpl w1Impl.1 v1.1 gLePow.1 submoduleExpSym).1 gLePow.2))
    have hValuationEqMax := (ofRealIdentity D K _ (isUnitNonsingInvDetIsUnit v1.1) _ (d q σ).ok.2.1 _ (transcendentalInProof_9 auImpl ((aevalMemSubmodule d2).2 _ w1Impl.1) v1.1 submoduleInProof_20)).1
    rwa [(hz _ w2Impl hValuationEqMax.symm).trans (hz q (mem_of_mem_nhdsWithin c.1 oneMemPow) d3).symm] at submoduleExpSym
  have arithmeticActionDistBound : ∀ᶠ σ in finrankEqProd, ∀ x ∈ fromBlocksIdentity D p ρ', N.ComapIdentitySubmoduleCondition D (u σ) x (valuationStrictBound D (u σ) x) ∧ valuationStrictBound D (u σ) x ∈ fromBlocksIdentity D p ρ := by
    have := wMembership_31 (K := K) (g := 1) cn ofRealIdentity ⟨⟨by simp, by simp⟩, by simp⟩ c1 (fun _ b => (c3Impl b).1) o fun x b => (one_mulVec x).symm ▸ c3Impl b
    rw [Matrix.map_one _ ofReal_zero ofReal_one] at this
    exact ((u1.eventually this).and primrecGtUnpair).mono fun σ b x hx => b.1 b.2.1 x (c2 hx)
  have univPiFinset : ∀ g, SubsemiringDepSubringCondition D g → matrixInProof_4 g *ᵥ p ∈ fromBlocksIdentity D p ρ' → ∀ w f, k ∣ w → CardMonoCondition D w f → ∀ᶠ σ in finrankEqProd, ∀ c : numberFieldHeight D, c.y' = p →
      (∀ w f f', K.J (d p σ) w f f' → K.J c w f (isHomogeneousEqEval_3 D (u σ) w f')) →
      K.J c w (idealInProof D (matrixInProof_4 g) w f) (idealInProof D (matrixInProof_4 g) w (isHomogeneousEqEval_3 D (u σ) w (S σ w f))) := fun g a m w f k1Impl k2Impl => by
    filter_upwards [primrecGtUnpair, wittVector g a (o' _ m).2, arithmeticActionDistBound, t3Impl p subalgebraUnits cm, (t0 g a p subalgebraUnits m).2.1, (t0 g a p subalgebraUnits m).2.2 w f k1Impl k2Impl,
      (T.existsNumberFieldFinrank p (injectiveIdentity subalgebraUnits)).2.2.2.1 w _ k1Impl (submoduleInProof_2 k1Impl k2Impl a)] with σ v1 v2 v3 gLePow isDedekindDomainHeightOneSpectrum v6 hCardEqCardFin c c1 c2
    rw [submoduleEqM matrixIdentityEqToP (c2 _ _ _ hCardEqCardFin), c1]
    filter_upwards [mvPolynomialEqAeval_18 (K := K) ofRealIdentity v1.1 cm.1 gLePow (v6.and (mvPolynomialEqAeval_18 (K := K) ofRealIdentity isDedekindDomainHeightOneSpectrum.1 gLePow.1 isDedekindDomainHeightOneSpectrum.2 (.of_forall fun _ => trivial))),
      ((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin (aevalMemSubmodule a).2).eventually (o' _ m).2,
      self_mem_nhdsWithin] with x w1Impl w2Impl hx
    have := ((epsilonMulVecMulVec D e he).2.2.2 x hx).1 _ _ v2
    rw [← ofRealEqIdeal (K := K) cn ofRealIdentity (aevalMemSubmodule a) hx, mulIdentity_1224 (K := K) cn auImpl ofRealIdentity hx (ofRealInProof_9 (aevalMemSubmodule a)) v1.1 (((cn D).2.1 _ (aevalMemSubmodule a)).2 x hx) (v3 _ w2Impl).1, isHomogeneousEqEval_3,
      w1Impl.2.1, ← isHomogeneousEqEval_3, mulIdentity_1224 (K := K) cn auImpl ofRealIdentity hx v1.1 isDedekindDomainHeightOneSpectrum.1 w1Impl.1 w1Impl.2.2.1, isHomogeneousEqEval_3, isHomogeneousEqEval_3, this.1, this.2]
    rfl
  refine ⟨_, (o' p subalgebraUnits).2, fun ι _ j f 𝒢 hf fg hg Q aLePow algebraMapIdentity_5 hq => ?_⟩
  have iq : ∀ q ∈ insert p Q, q ∈ fromBlocksIdentity D p ρ' ∧ D.FiniteDimensionalStarCondition q := Set.forall_mem_insert.2 ⟨⟨subalgebraUnits, cm⟩, fun q b => ⟨aLePow b, hq q b⟩⟩
  filter_upwards [primrecGtUnpair, arithmeticActionDistBound, T.all ι j f hf, (eventually_all_finite (algebraMapIdentity_5.insert p)).2 fun q b => ((t3Impl q (iq q b).1 (iq q b).2).and
      (T.existsNumberFieldFinrank q (injectiveIdentity (iq q b).1)).1).and ((eventually_all.2 fun i => (T.existsNumberFieldFinrank q (injectiveIdentity (iq q b).1)).2.2.2.1 k _ dvd_rfl (tendstoGtAtTop i)).and
        (eventually_all.2 fun i => (T.existsNumberFieldFinrank q (injectiveIdentity (iq q b).1)).2.2.2.1 _ _ (dvd_mul_right k _) (hf i))),
    (eventually_all_finite fg).2 fun g b => (eventually_all.2 fun i => univPiFinset g (hg g b).1 (hg g b).2 k _ dvd_rfl (tendstoGtAtTop i)).and
      (eventually_all.2 fun i => univPiFinset g (hg g b).1 (hg g b).2 _ _ (dvd_mul_right k _) (hf i))] with σ v1 v2 v3 gLePow isDedekindDomainHeightOneSpectrum
  refine ⟨fun y i => isHomogeneousEqEval_3 D (u σ) k (S σ k (θ · i)) y, fun i => isHomogeneousEqEval_3 D (u σ) (k * j i) (S σ (k * j i) (f i)), fun x hx => ?_⟩
  by_cases b : x ∈ insert p Q
  · obtain ⟨⟨w1Impl, w2Impl, submoduleExpSym, -⟩, submoduleInProof_20, hValuationEqMax⟩ := gLePow x b
    obtain ⟨c, k1Impl, k2Impl, k3, k4⟩ := post (K := K) matrixIdentityEqToP (d x σ) v1.1 hx.1 w1Impl
    refine ⟨c, ⟨k1Impl.trans w2Impl, k3, fun i => k4 _ _ _ (submoduleInProof_20 i)⟩, fun _ => k2Impl.trans submoduleExpSym, fun i => k4 _ _ _ (hValuationEqMax i), ?_⟩
    rintro rfl g a
    exact ⟨fun i => (isDedekindDomainHeightOneSpectrum g a).1 i c k3 k4, fun i => (isDedekindDomainHeightOneSpectrum g a).2 i c k3 k4⟩
  · obtain ⟨a, ⟨a1, a2, a3⟩, a4Impl⟩ := v3 _ (v2 x hx).2
    obtain ⟨c, c1, -, c3Impl, ofNatCond⟩ := post (K := K) matrixIdentityEqToP a v1.1 hx.1 (a2.symm ▸ (v2 x hx).1)
    exact ⟨c, ⟨c1.trans a1, c3Impl, fun i => ofNatCond _ _ _ (a3 i)⟩, fun z => absurd (.inr z) b, fun i => ofNatCond _ _ _ (a4Impl i),
      fun z => absurd (.inl z) b⟩

end PureShimura.GaloisActionOnPoints.NhdsWithinProdEqSinPosOfPosOfLeOneTheory
