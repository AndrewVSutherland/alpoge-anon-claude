import P.MixedShimuraVarieties.MixedShimuraData.AnalyticWithinAtP
import P.MixedShimuraVarieties.DatumProducts.CompOfEqSumDotProduct
import P.MixedShimuraVarieties.MixedShimuraData.MonoDepGt

set_option autoImplicit false
noncomputable section
namespace MixedShimura.Sc
open Matrix Complex PureShimura PureShimura.L MixedShimura.SeparatingForms MixedShimura.ModelSequenceOfBlowupsCondition Set Filter Topology SubmoduleFinAttributeCandData
open OptimalSubvarieties (co)
open OptimalSubvarieties.UniformizingMaps (elimCard_4 elimCard_2)
theorem prodNeElimCard_2 {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : SiegelModularVarieties.IdealIndRenameBindData (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ elimCard_2 θ c₀ 𝒰 T' = elimCard_2 θ c₀ 𝒰 T := by
  obtain ⟨s, s0, e⟩ := h
  have p : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by simp [e, Finset.prod_mul_distrib]
  refine ⟨fun u => p ▸ mul_ne_zero (pow_ne_zero _ s0) u, funext (Option.rec ?_ fun k => ?_)⟩
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [p, e, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [e]; exact mul_div_mul_left _ _ s0
variable {n g r : ℕ} {B : SubmoduleFinAttributeCandData g} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {𝔲 : OptimalSubvarieties.Sub r} {A : Set (MatrixMvPolynomialCondition n ℂ)}
theorem isForm_9 {Γ k χ} {f : FrameMatrix D μ₀ → ℂ} (h : IsForm D.numberFieldEqOne μ₀ Γ k χ f) : IsForm D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem ofRealIdentity (auImpl : SubfieldCountableCondition) (fx : CharZeroIntermediateFieldCondition_7) (h₀ : μ₀ ∈ pts D) (e : RankMatrixCondition D μ₀ r B 𝔲) : EncArrTopEncData D μ₀ :=
  ⟨(auImpl n D μ₀ h₀).1, fun μ m => ((auImpl n D μ₀ h₀).2.1 μ m).1, fun μ m => (fx n D μ₀ h₀ g r B 𝔲 e μ m).2.elim fun _ u => ⟨_, u.1⟩,
    fun μ F F' u => (fx n D μ₀ h₀ g r B 𝔲 e μ u.1).1 F F' u⟩
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (subringInProof_19 : subringInProof_16) (d : SubMembershipIsFormCondition) (t : BaseVarSubMembershipCondition) (lc : IsCompactSubgroupCondition) (fderivGt : InfinitePlaceModelCondition) (al : MatrixOptCondition) (auImpl : SubfieldCountableCondition) (gp : AddSubgroupMatrixCondition)
  (totalDegreeIffEval : IsAlgClosedMvPolynomialCondition_2) (fx : CharZeroIntermediateFieldCondition_7) (im : ComapIdentityOfRealCondition)
include a y subringInProof_19 d t lc fderivGt al auImpl gp totalDegreeIffEval fx im
theorem mulIdentity_5 (h₀ : μ₀ ∈ pts D) (e : RankMatrixCondition D μ₀ r B 𝔲) {l x} (finrankEqProd : SubSubmoduleCondition l x) (s : A ⊆ hermitianDomain D μ₀) (eA : submoduleSubmodule l x = e.σ '' A) :
    ∃ (Γ : _) (G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus) (ν : MonodromyFramework.submoduleInProof_9 G → _), ConeCondition D μ₀ Γ A (dEqAdd D μ₀) ν := by
  obtain ⟨M₀, M0, h⟩ := OptimalSubvarieties.PrimesPminLogPminData.depGt (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (gp n D μ₀ h₀ g r B 𝔲 e))
    (OptimalSubvarieties.PrimesPminLogPminData.depGt (fderivGt g) (OptimalSubvarieties.PrimesPminLogPminData.depGt (a.b.conjInProof_8 g) (aevalEqZero_6 a d fderivGt al g)))
  obtain ⟨M, M0, M3Impl, NumberFieldValuationCondition⟩ : ∃ M, 0 < M ∧ 3 ∣ M ∧ M₀ ∣ M := ⟨3 * M₀, by omega, dvd_mul_right _ _, dvd_mul_left _ _⟩
  obtain ⟨⟨⟨c, hMinpolyIdentityPar, valuationLtOne⟩, Γ, gp⟩, fderivGt, mu, a0⟩ := h M M0 NumberFieldValuationCondition
  obtain ⟨𝒟⟩ := mu r 𝔲 e.subIsSymm.1
  obtain ⟨κ, θ, hBaseInProof_4, b⟩ := y.base B.D M M0 M3Impl
  have submoduleInProof_8 := a.b.extInProof_2 g r M c hMinpolyIdentityPar valuationLtOne
  obtain ⟨⟨𝒯, minpolyIdentity⟩, -⟩ := fderivGt r 𝔲 𝒟 M3Impl B _ θ hBaseInProof_4 b
  obtain ⟨G, Φ, π, idealIdentity⟩ := aMemIntermediateField a y d t lc subringInProof_19.j2Impl M0 M3Impl finrankEqProd
  have mvPolynomialInProof_9 := (a0 r 𝔲 𝒟 M3Impl B _ θ hBaseInProof_4 b _ _ finrankEqProd).1
  rw [eA] at idealIdentity mvPolynomialInProof_9
  obtain ⟨ι, i⟩ : ∃ ι : B.P r → MatrixMvPolynomialCondition n ℂ, ∀ μ ∈ hermitianDomain D μ₀, ι (e.σ μ) = μ :=
    let ⟨l, _, i⟩ := im n D μ₀ h₀ g r B 𝔲 e; ⟨fun z => l (OptimalSubvarieties.grImpl z.1, comapIdentity z.2), fun μ m => (i μ m).1.symm⟩
  have X : ∀ μ ∈ hermitianDomain D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  have n1 : ∀ v ∈ G.X, ι (Φ v) ∈ A ∧ e.σ (ι (Φ v)) = Φ v := fun v m => by
    obtain ⟨μ, u, w⟩ := idealIdentity.im.1.le ⟨v, m, rfl⟩
    rw [← w, i μ (s u)]; exact ⟨u, rfl⟩
  have oneMemPow := fun μ m μ' m' => (gp.2.2 μ m μ' m').1.trans eqvIffCast
  have c1 : ∀ M k, (fun μ => co M (e.σ μ).1 k) ∈ dEqAdd D μ₀ := fun M k =>
    let ⟨_, f, u, v⟩ := ComapIdentityIsGaloisCondition.existsValFderivOnePos_2 auImpl h₀ e a y M k; ⟨f, fMemSubmoduleFrame u, v⟩
  have c2 : ∀ φ ∈ B.D.castGtDet, (fun μ => φ (e.σ μ).2) ∈ dEqAdd D μ₀ := fun φ h =>
    let ⟨f, u, v⟩ := ComapIdentityIsGaloisCondition.existsValFderivOnePos auImpl h₀ e a y h; ⟨f, fMemSubmoduleFrame u, v⟩
  have c3Impl : ∀ k, (fun μ => intermediateFieldIdentity (co M) θ (e.σ μ) k) ∈ dEqAdd D μ₀ := fun k => mul_mem (c1 M k.1) (c2 _ (b.differentiableAtGtTop k.2))
  refine ⟨Γ, G, fun v => ι (Φ v), gp.1, ⟨idealIdentity.convexOnIcc, Subset.antisymm (image_subset_iff.2 fun v m => (n1 v m).1) fun p u =>
    let ⟨v, m, w⟩ := idealIdentity.im.1.ge ⟨p, u, rfl⟩; ⟨v, m, (congrArg ι w).trans (i p (s u))⟩, s⟩, fun F u v m => ?_, fun q m u => ?_, fun p u => ?_⟩
  · obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ (s (n1 v m).1)).2
    have analyticAtGtPolynomial : AnalyticAt ℂ (fun w i j => MvPolynomial.eval (contDiffAtEqFderiv (Φ w)) (L i j)) v := analyticAt_pi_iff.2 fun _ =>
      analyticAt_pi_iff.2 fun _ => OptimalSubvarieties.UniformizingMaps.P.analyticAtGtMvPolynomial_2 (idealIdentity.analyticAtGtPolynomial v m).1 _
    rw [(n1 v m).2] at f1
    refine analyticAtGt_35 u analyticAtGtPolynomial (((G.op.eventually_mem m).and (rankEqN_4 analyticAtGtPolynomial.continuousAt f1.2.2)).mono fun w z => ⟨s (n1 w z.1).1, ?_, z.2⟩)
    have := f2 _ (s (n1 w z.1).1)
    rw [(n1 w z.1).2] at this
    exact this
  · obtain ⟨_, ⟨k, P, -, -, rfl⟩, f2, f3Impl⟩ := (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 mvPolynomialInProof_9.1).2 _ (X q m) fun ⟨β, u1, δ, primrecGtUnpair, _, ⟨p, w, rfl⟩, z⟩ =>
      let ⟨γ, v, z⟩ := (oneMemPow p (s w) q m).1 ⟨β, u1, δ, primrecGtUnpair, _, rfl, z⟩; u ⟨γ, v, p, w, z⟩
    exact ⟨_, evalMemCard c3Impl P, f2, fun p' ⟨γ, v, p, w, z⟩ => f3Impl _ (lieSubset (singleton_subset_iff.2 (mem_image_of_mem _ w))
      ((oneMemPow p (s w) p' (z ▸ idealIdentityMembership gp.1 v (s w))).2 ⟨γ, v, z⟩))⟩
  obtain ⟨c₀, 𝒰, c0, evalIdentity_4, un⟩ := valuationIdentity_2 a y subringInProof_19 M0 valuationLtOne b minpolyIdentity (X p (s u))
  obtain ⟨U, o⟩ := un _ G Φ π idealIdentity mvPolynomialInProof_9
  have ofNatCond : (fun μ => ∏ k ∈ 𝒰, intermediateFieldIdentity (co M) θ (e.σ μ) k) ∈ dEqAdd D μ₀ := by
    have := prod_mem (S := dEqAdd D μ₀) fun k (_ : k ∈ 𝒰) => c3Impl k
    rwa [Finset.prod_fn] at this
  obtain ⟨O, oMembership⟩ : ∃ O, O = {μ ∈ hermitianDomain D μ₀ | ∏ k ∈ 𝒰, intermediateFieldIdentity (co M) θ (e.σ μ) k ≠ 0} := ⟨_, rfl⟩
  have ofNatCond_2 : ∀ μ ∈ O, intermediateFieldIdentity (co M) θ (e.σ μ) c₀ ≠ 0 := fun μ m => Finset.prod_ne_zero_iff.1 (oMembership.le m).2 _ c0
  have n2Impl := fun v (m : v ∈ U.Ω) => n1 v (o.om.le m).1
  refine ⟨_, _, U, O, fun μ => elimCard_2 (intermediateFieldIdentity (co M) θ) c₀ 𝒰 (e.σ μ), oMembership.ge ⟨s u, evalIdentity_4.2⟩, ⟨_, ofNatCond, oMembership⟩, ⟨o.evalIdentity_18, o.conn, o.om.trans
    (Set.ext fun v => and_congr_right fun m => ?_)⟩, ⟨fun v m => by rw [o.x, (n2Impl v m).2], Option.rec (computableGtMapsToMem (mul_mem (oneMemOneNeZeroMem (pow_mem (c3Impl c₀) 𝒰.card))
      (oneMemInvMulCancelMem ofNatCond fun μ m => (oMembership.le m).2)) fun _ _ => div_eq_mul_inv _ _) fun k => computableGtMapsToMem (mul_mem (oneMemOneNeZeroMem (c3Impl k)) (oneMemInvMulCancelMem (c3Impl c₀) ofNatCond_2))
        fun _ _ => div_eq_mul_inv _ _⟩, fun γ v μ m => ?_, fun v m v' m' z => (oneMemPow _ (s (n2Impl v m).1) _ (s (n2Impl v' m').1)).1 ?_,
          fun Λ le F ⟨k, S, f, f1, f2⟩ => ?_⟩
  · rw [oMembership, mem_preimage, mem_preimage, mem_sep_iff, (n1 v m).2]
    exact and_congr_left' (iff_of_true ((n1 v m).2 ▸ X _ (s (n1 v m).1)) (s (n1 v m).1))
  · have m' := idealIdentityMembership gp.1 v (oMembership.le m).1
    have := prodNeElimCard_2 c₀ 𝒰 (memSep y submoduleInProof_8 b (X μ (oMembership.le m).1) ((oneMemPow μ (oMembership.le m).1 _ m').2 ⟨γ, v, rfl⟩)).1
    exact ⟨oMembership.ge ⟨m', this.1 (oMembership.le m).2⟩, this.2⟩
  · rw [(n2Impl v m).2, (n2Impl v' m').2]; exact o.sep v m v' m' z
  have ofRealIdentity := ofRealIdentity auImpl fx h₀ e
  have f3Impl := fun χ m => isForm_9 (D := D) (f1 χ m).1
  obtain ⟨φ, g1, ⟨q, N, i, j, σ, d1, d2⟩, g2, continuousLinearMapInProof⟩ := existsMatrixTrace a auImpl totalDegreeIffEval fx im h₀ e gp le y.lv submoduleInProof_8 b f3Impl c₀
  obtain ⟨ψ, p1, p2⟩ := maxLeRange ofRealIdentity (σ := σ) (q := q) d1 (fun μ F z => (d2 μ F z).1) f3Impl
  refine ⟨fun μ => φ (e.σ μ), computableGtMapsToMem (mul_mem (pow_mem (oneMemOneNeZeroMem p1) N) (mul_mem
    (pow_mem (oneMemInvMulCancelMem (c1 M c₀.1) fun μ m => left_ne_zero_of_mul (ofNatCond_2 μ m)) i)
    (pow_mem (oneMemInvMulCancelMem (c2 _ (b.differentiableAtGtTop c₀.2)) fun μ m => right_ne_zero_of_mul (ofNatCond_2 μ m)) j))) fun μ m => ?_, fun μ m => ?_, g2, fun β xl => ?_⟩
  · obtain ⟨F, z⟩ := ofRealIdentity.ex μ (oMembership.le m).1
    exact (d2 μ F z).2.trans (congrArg₂ (· * ·) (congrArg (· ^ N) (p2 μ F z).symm) rfl)
  · obtain ⟨F, z⟩ := ofRealIdentity.ex μ (oMembership.le m).1
    exact (g1 μ F z (ofNatCond_2 μ m)).trans (f2 μ F z).symm
  · obtain ⟨C, h⟩ := (continuousLinearMapInProof _ G Φ π 𝒰 U (image_mono s) idealIdentity c0 o).2 β xl
    exact ⟨C, fun u u1 primrecGtUnpair => (congrArg (fun z => ‖φ z‖) (n2Impl _ (xl.2.1 (show 0 < u.im from one_pos.trans_le primrecGtUnpair))).2).trans_le (h u u1 primrecGtUnpair)⟩
theorem closedConditionForms (psImpl : ClosedFormsCondition) (h₀ : μ₀ ∈ pts D) (e : RankMatrixCondition D μ₀ r B 𝔲) {l x} (finrankEqProd : SubSubmoduleCondition l x) (s : A ⊆ hermitianDomain D μ₀) (eA : submoduleSubmodule l x = e.σ '' A)
    (ne : A.Nonempty) (us : SubmoduleMemPtsCondition D A) {Γ} (ar : DimCondition D μ₀ Γ) : SiegelModularVarieties.F.Subvariety (hermitianDomain D μ₀) (forms D μ₀ Γ) (OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) A) :=
  let ⟨_, _, _, k⟩ := mulIdentity_5 a y subringInProof_19 d t lc fderivGt al auImpl gp totalDegreeIffEval fx im h₀ e finrankEqProd s eA
  let ⟨q, σ, q0, d1, d2⟩ := totalDegreeIffEval n D μ₀ h₀ g r B 𝔲 e
  gen (ofRealIdentity auImpl fx h₀ e) (MonodromyFramework.P.existsAddSubgroup a.G.f.conjInProof_12) psImpl h₀ k auImpl (σ := σ) (q := q) q0 d1 (fun μ F z => (d2 μ F z).1) ne us ar
theorem subringFderivGt (psImpl : ClosedFormsCondition) (em : MinpolyIdentityFinrankCondition) (zilberPinkConjectureEqToL : IsAlgClosedDenCondition) : ClosedConditionFormsCondition := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, u1, primrecGtUnpair, ⟨μ, m⟩, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨ad, -, vAddRingChar⟩ := (zilberPinkConjectureEqToL n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u1 μ m
  exact closedConditionForms a y subringInProof_19 d t lc fderivGt al auImpl gp totalDegreeIffEval fx im psImpl h₀ e ⟨ad.1.inlEqMvPolynomial a.l, submoduleSpanInduction ad.2⟩ (fun _ u => u.1) vAddRingChar ⟨μ, m⟩
    (fun s u p v => ⟨((auImpl n D μ₀ h₀).2.1 p v.1).1 s (sMembership_4 u), by
      rw [maxBound_6 v.1 (sMembership_4 u)]; exact add_mem v.2 (Submodule.span_mono (image_mono primrecGtUnpair) u)⟩) ar
end MixedShimura.Sc
