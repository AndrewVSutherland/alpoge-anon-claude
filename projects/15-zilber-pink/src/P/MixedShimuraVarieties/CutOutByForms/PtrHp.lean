import P.MixedShimuraVarieties.MixedCaseAssembly.MonoDepGt3
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedCaseAssembly.MatrixRadicalDecreasingBy
import P.MixedShimuraVarieties.MixedSiegelBounds.ContainsSpecialLinearNumberField
import P.MixedShimuraVarieties.MixedLieSubalgebras.DegreeMemSubgroup

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open MixedShimura PureShimura PureShimura.L MixedShimura.SubmoduleFinAttributeCandData SiegelModularVarieties.F MixedShimura.FinModelModelPData MvPolynomial Module Matrix
open SiegelModularVarieties (IdealIndRenameBindData)
open PureShimuraBounds (ContainsSpecialLinearImpl IsAlgebraicSubringCondition mvPowerSeries_3 casesZero)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem submoduleSubmoduleLtMinpoly_2 (x : LieCanonicalHeightsAddBoundGraphData) (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) {D : Dt} {c N' : ℕ} (hN : ∀ (U V : CoeffConstantZeroCondition D.n) y, D.SubSubmoduleCondition U y → D.SubSubmoduleCondition V y → D.SubSubmoduleCondition (U ⊔ V) y →
    (∃ n ≤ c, D.MatrixSubmoduleCondition U n) → (∃ n ≤ c, D.MatrixSubmoduleCondition V n) → ∃ n ≤ N', D.MatrixSubmoduleCondition (U ⊔ V) n) {U : CoeffConstantZeroCondition D.n} {y y' t} (h : D.SubSubmoduleCondition U y)
    (s : D.submoduleSubmodule U y ⊆ D.submoduleSubmodule (D.subDep y) y) (w : y' ∈ D.submoduleSubmodule U y) (p : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D U t y') (totalDegreeIffEval : ∃ n ≤ c, D.MatrixSubmoduleCondition U n) (smImpl : H.MatrixDerivationCondition D y' c) :
    ∃ V, D.SubSubmoduleCondition V y ∧ D.submoduleSubmodule V y ⊆ D.submoduleSubmodule (D.subDep y) y ∧ D.minpolyIdentity U y < D.minpolyIdentity V y ∧ ∃ n ≤ N', D.MatrixSubmoduleCondition V n := by
  obtain ⟨V, m, v0, v1, v2, v3, gLePow⟩ := smImpl
  have h' := subAddCancelAddMulVec h w
  have nm := submoduleSpanInduction (subDep_2 h.1)
  have am := ((x.dimInProof_5 D _ y).1 (subDep_2 h.1)).1 y' (s w)
  have zModMatrix : V ≤ D.subDep y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.SubSubmoduleCondition (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, b1Impl, b', b2Impl, rfl⟩ := Submodule.mem_sup.1 hb
      rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, mulVecDotProductEq a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b b1Impl) (neg_mem (subDep_7 h' b' (v2 b2Impl) a a1))))
        (add_mem (Submodule.mem_sup_left (subDep_7 h' a' (v2 a2) b b1Impl)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' b2Impl)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [addIdentity_26, mulVec_add, submoduleIdentity_9]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.SubSubmoduleCondition (U ⊔ V) y := subAddCancelAddMulVec k ⟨h.1, submoduleIff_2.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', coordSubset x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k totalDegreeIffEval ⟨m, by exact_mod_cast gLePow, v3⟩⟩
  · obtain ⟨a, a1, b, b1Impl, rfl⟩ := Submodule.mem_sup.1 (submoduleIdentity_9.le hz.1)
    rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (existsIsLocalRingIsUnit h nm (minpolyIdentityBound_5 x h nm s) ⟨wMembership h.2.2 _ (wMembership h.2.2 a a1), _, rfl⟩)
      (wMembership nm.2.2 _ (wMembership nm.2.2 b (submoduleIff_2.2 zModMatrix b1Impl)))
  · have e := ((x.dimInProof_3 D U y' h').2.1 _ k (submoduleSubmoduleInclusion_4 le_sup_left)).2 (((minpolyIdentityBound_2 k' w.1).trans le).trans (minpolyIdentityBound_2 h' h.1))
    have valuationIff_5 := ((x.dimInProof_2 D V y').2 v1).2.2 U y' h' ((submoduleSubmoduleInclusion_4 le_sup_right).trans e.ge)
    have algebraMapIdentity_3 := cenIff.1 ((((oneLtLog D).2 y' w.1).1 _).2 (p.2 _ p.1 (valueEqZero_5 _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := wMembership (W := ⊥) (fun a ha => p.2 a (valuationIff_5 ha) (algebraMapIdentity_3 a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq w.1 hz.2, this, mulVec_zero]; exact zero_mem _
theorem castLeMatrix {D : Dt} {R R' : ℕ} (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem matrixInProof_221 {g : ℕ} {B : SubmoduleFinAttributeCandData g} {R R' : ℕ} (h : genSubgroupEquiv B R) (l : R ≤ R') : genSubgroupEquiv B R' :=
  ⟨castLeMatrix h.1 l, castLeMatrix h.2.1 l, castLeMatrix h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem matrixCastNeZero {g M : ℕ} {a : toLexInProof g M} {R R' : ℕ} (h : repEqTop a R) (l : R ≤ R') : repEqTop a R' := ⟨MixedSiegelBounds.P.leTransSubmodule h.1 l, matrixInProof_221 h.2 l⟩
theorem castNeZeroNe_5 {n : ℕ} (h : 0 < n) : IsAlgebraicSubringCondition n (SiegelModularVarieties.ex (1 / n)) := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero h 1, Polynomial.natDegree_X_pow_sub_C.le, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp <;> omega
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, SiegelModularVarieties.ex, ← Complex.exp_nat_mul, sub_eq_zero]
    exact (congrArg Complex.exp (by field_simp)).trans Complex.exp_two_pi_mul_I
theorem matrixConsImp (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) {S : FinModelModelPData} {R c c' : ℕ} (h : SubringCharZeroCondition_4 S R c) (l : c ≤ c') (m : ∀ p, S.Id c p → S.Id c' p) : SubringCharZeroCondition_4 S R c' :=
  fun μ hμ 𝒢 g a d H t p hp a1 a2 matrixCons => (h μ hμ 𝒢 g a d H t p hp a1 a2 matrixCons).imp (fun ⟨k, n, y, y1Impl, y2, hRLeY⟩ => ⟨k, n, y, y1Impl, y2,
    hRLeY.trans (pow_le_pow_right₀ (by linarith [(MixedSiegelBounds.P.matrixLeT h0 a1).2.2, Nat.cast_nonneg (α := ℝ) d]) l)⟩)
      fun ⟨σ, q, b1Impl, b2Impl, b3Impl⟩ => ⟨σ, q, b1Impl, b2Impl, m q b3Impl⟩

structure submoduleSubmoduleZMod {g M : ℕ} (b : toLexInProof g M) {E' E₂ : Dt} {e' : Fin b.B.DsImpl.n ⊕ Fin b.B.E.n ≃ Fin E'.n} (h : AdelicGaloisAction.SubgroupZModCondition_2 e')
    (e₂ : Fin b.B.E.n ⊕ Fin E'.n ≃ Fin E₂.n) (R : ℕ) where
  l : b.B.L b.r
  (n c : ℕ)
  (𝔮 lieInProof_139 : SiegelModularVarieties.Lie (g + b.r))
  subInProof_23 : OptimalSubvarieties.Sub b.r
  ptrInProof : OptimalSubvarieties.distLeAdd g b.r M subInProof_23
  t : MatrixMvPolynomialCondition b.B.E.n ℤ
  x : b.B.P b.r
  le : R ≤ c
  mulEqCard : MixedSiegelBounds.MatrixPosCardBitsData ptrInProof c
  sc : Sc h e₂ l 𝔮 lieInProof_139 subInProof_23 t c
  valuationLtOne : TwoFamGenSymData b.𝔲 n l x
  q : OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1
abbrev submoduleSubmoduleZMod.ixImpl {g M : ℕ} {b : toLexInProof g M} {E' E₂ : Dt} {e'} (h : AdelicGaloisAction.SubgroupZModCondition_2 (E := E') e') {e₂ : _ ≃ Fin E₂.n} {R : ℕ} (j : submoduleSubmoduleZMod b h e₂ R) : toLexInProof g M :=
  ⟨b.r, j.subInProof_23, j.ptrInProof, b.B.up h⟩

set_option maxHeartbeats 800000 in
theorem facConj (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (y₀ : SubgroupZModSpanIdentityDerivation) (continuousLinearMapProj : MonodromyBounds.MatrixContainsSpecialLinearCondition) (sumMemMap : SubMembershipIsFormCondition) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (aevalEqZero : SubgroupZModSubmoduleCondition) (sg : StarRingEndNcardCondition) (addBoundLieClosure : AlgebraicNumbersCondition_3)
    (finsuppAntidiagIffDegree : ModSpecTheory.ModelSubmoduleSubmoduleCondition 9) (rel : ModSpecTheory.InfinitePlaceSubfieldCondition 9) (finsuppStrictBound : ModSpecTheory.InfinitePlaceSubmoduleCondition 9) (al : ModSpecTheory.MatrixOptCondition 9) (am : OptimalSubvarieties.InfinitePlaceSpecCondition 9) (subringInProof_30 : ∀ g M, MixedSiegelBounds.subringInProof 9 g M → 3 ∣ M) : LieCondition_6 := by
  rintro mvPolynomialEqT Φ S pxImpl ⟨pd, mk, aMembershipReplace, ofNatLeNatCastNatAbs_2, singleMembershipAppIdentity, leRflRel, fac, isIntegralDistinct⟩ g M lv b fb R₀ facInProof
  have grImpl := pxImpl.grImpl.tosubmoduleCompletion
  have cjImpl := y₀.conj
  have h3 := subringInProof_30 g M lv
  have M0 := lv.1
  have lF := fun x => (rStrictBound grImpl x).le
  obtain ⟨E', e', h, toNNRealInProof⟩ := pd _ _ R₀ facInProof.2.2.1 facInProof.2.2.2.1
  obtain ⟨E₂, e₂, h₂, hToNNReal_20⟩ := pd _ _ _ (castLeMatrix facInProof.2.2.2.1 (lF _)) toNNRealInProof
  obtain ⟨R, hR⟩ : ∃ R, R = Φ (Φ R₀) := ⟨_, rfl⟩
  rw [← hR] at hToNNReal_20
  replace toNNRealInProof := castLeMatrix toNNRealInProof ((lF _).trans hR.ge)
  have finiteTypeEqSpec := matrixCastNeZero facInProof (((lF _).trans (lF _)).trans hR.ge)
  obtain ⟨factorialBound, CoreConditionGeneralPosition⟩ := MixedSiegelBounds.P.containsSpecialLinearLeR_2 lv finiteTypeEqSpec.1.1
  replace mk := mk g M (lv.mono (by norm_num) le_rfl) b fb R finiteTypeEqSpec
  replace am := am g M lv
  choose f hf using fac g M lv
  have fj : ∀ j : submoduleSubmoduleZMod b h e₂ R, repEqTop (j.ixImpl h) j.c := fun j => ⟨j.mulEqCard, matrixInProof_221 (B := b.B.up h) ⟨finiteTypeEqSpec.2.2.2.1, finiteTypeEqSpec.2.2.1, toNNRealInProof, finiteTypeEqSpec.2.2.2.2⟩ j.le⟩
  choose s2 subalgebraInProof_9 s3Impl s4Impl using fun j : submoduleSubmoduleZMod b h e₂ R =>
    monoDepGt a x₀ sumMemMap traceMemSpan l1 aevalEqZero sg addBoundLieClosure finsuppAntidiagIffDegree rel finsuppStrictBound al lv h3 h₂ fb (f (j.ixImpl h)) j.valuationLtOne.1 j.q j.valuationLtOne.2.1 j.sc
  replace finsuppAntidiagIffDegree := finsuppAntidiagIffDegree g M lv
  replace al := al g M lv
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : toLexInProof g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hAevalIdentityEqMinpolyIdentity : ∀ (b : toLexInProof g M) (φ : AddSubgroupDiffDifferentiableData S b), ∀ x ∈ b.B.X b.r, φ.aevalIdentity_2.sd x + finrank ℚ b.𝔲 = minpolyIdentity (lieInProof_2 b.𝔲 x) x := fun b _ x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : toLexInProof g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ fixedFieldMemIcc M {p}, x ∈ b.B.X b.r ∧ minpolyIdentity (lieInProof_2 b.𝔲 x) x = minpolyIdentity (lieInProof_2 b.𝔲 p) p ∧
      OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 b.𝔲 x.1) x.1 = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.filterInProof_4 x) = b.B.E.sd (b.B.filterInProof_4 p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.idealMvPolynomial_6 c p → b.idealMvPolynomial_6 c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := OptimalSubvarieties.baseVarInProof_2 a.l u
    have d := subMembershipLePow x₀.lv _ h3 v
    have t := (trdegEqM (𝔲 := b.𝔲) a x₀ traceMemSpan i d).1 p hp
    exact ⟨t.1, (submoduleSubmoduleIdentity_2 traceMemSpan l1 b.𝒟.symm i d hp).2.2, ((OptimalSubvarieties.traceDivisibility a.G a.l i (OptimalSubvarieties.derivationLie a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      arithmeticActionIdentity_38 x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (arithmeticActionInProof_8 a b.𝒟.symm i) (arithmeticActionInProof_10 x₀ continuousLinearMapProj d)⟩
  have comapIffValuation : ∀ (b : toLexInProof g M) (σ : ℂ ≃+* ℂ) p p₁, σ (SiegelModularVarieties.ex (1 / (2 * M ^ 2))) = SiegelModularVarieties.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      ClosedConditionDimCondition_2 (b.B.X b.r) (b.θ S) σ p p₁ → OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 b.𝔲 p₁.1) p₁.1 = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ z1Impl z2Impl ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := neIffMulNeZeroIff (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [intermediateFieldIdentity, map_mul] at h; exact h) (b.𝒟.evalIffFilter h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.subIff_5 _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ z1Impl).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := OptimalSubvarieties.distLeAdd.aevalIdentityEqMinpolyIdentity a.l (D := b.𝒟) (am _ _ _) h1.1
    have e3Impl := OptimalSubvarieties.distLeAdd.aevalIdentityEqMinpolyIdentity a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, x2Impl⟩ := (S.C b.B.D).ex M σ M0 h3 z2Impl
    obtain ⟨y, w, m1, prodEqMul⟩ := x1 _ h1.2
    obtain ⟨-, y1Impl, s, s0, y2⟩ := x2Impl _ _ _ m1 prodEqMul
    obtain ⟨s', hValueNeZero_29, hRLeY⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y y1Impl _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero hValueNeZero_29 (inv_ne_zero s0), by
      rw [y2, hRLeY, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨e3Impl.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, arithmeticActionIdentity_38 x₀ (((x₀.lv _ M).1 δ).1 d).1 y1Impl, (cjImpl S _ σ _ _ _ m1).1]⟩
  let G := fun (j : submoduleSubmoduleZMod b h e₂ R) (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ fixedFieldMemIcc M {p}, ∃ x' ∈ fixedFieldMemIcc (B := b.B.up h) M {p'}, OptimalSubvarieties.IntegralIdentityLogCondition j.𝔮 x.1 ∧ submoduleInProof_25 j.l j.lieInProof_139 j.t x x' ∧ TwoFamGenSymData b.𝔲 j.n j.l x
  have powGt_51 : ∀ c n l, R ≤ c → TotalDegreeCondition l c → ∀ p ∈ b.B.X b.r, ∀ x ∈ fixedFieldMemIcc M {p}, TwoFamGenSymData b.𝔲 n l x → ∃ j p', j.n = n ∧ j.c = Φ c ∧ G j p p' := by
    rintro c n l lc sz p hp x u ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩
    obtain ⟨𝔟, 𝔮, lieInProof_139, subInProof_23, ptrInProof, t, q1Impl, q2Impl, q3Impl, q4Impl, q5⟩ := singleMembershipAppIdentity g M (lv.mono (by norm_num) le_rfl) b fb c (matrixCastNeZero finiteTypeEqSpec lc) E' E₂ e' h e₂ h₂
      (castLeMatrix toNNRealInProof lc) (castLeMatrix hToNNReal_20 lc) l x g1 g2 sz
    have nb : OptimalSubvarieties.SubSubmoduleCondition 𝔟 x.1 := (((a.l.extInProof_3 g b.r).2.2 _ q1Impl.1).2.2.2.1 𝔟 fun A h => q1Impl.2.1 A (q5.sl.le.1 h)).2 ((q1Impl.subDepLeU a.l).trans q5.sl.le.2.1)
    have valuationLtOne : TwoFamGenSymData b.𝔲 n (𝔟, l.2) x := ⟨⟨nb, g1.2⟩, q2Impl, q3Impl.le.trans continuousLinearMapInProof, subgroupInProof_2, by
      rw [← decayLog, le_antisymm ((OptimalSubvarieties.minpolyIdentityBound_3 a.l g1.1 nb q3Impl.ge).trans (OptimalSubvarieties.minpolyIdentityBound inf_le_right _))
        ((OptimalSubvarieties.minpolyIdentityBound_3 a.l nb g1.1 q3Impl.le).trans (OptimalSubvarieties.minpolyIdentityBound inf_le_right _))]⟩
    let j : submoduleSubmoduleZMod b h e₂ R := ⟨_, n, _, 𝔮, lieInProof_139, subInProof_23, ptrInProof, t, x, lc.trans (lF c), q4Impl, q5, valuationLtOne, q1Impl⟩
    obtain ⟨x', w⟩ := (s2 j x valuationLtOne.1 q1Impl).2
    exact ⟨j, x', rfl, rfl, hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', xMembership rfl, q1Impl, w, valuationLtOne⟩
  have g0Impl : ∀ p ∈ b.B.X b.r, TwoFamGenSymData b.𝔲 (finrank ℚ b.𝔲) (OptimalSubvarieties.detNeAlgebraMap g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrankEqMinpolyIdentity n.2
    have z : finrank ℝ ↥(submoduleInProof_2 (⊥ : CoeffConstantZeroCondition b.B.E.n) ⊓ b.B.E.pp (b.B.filterInProof_4 p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrankIdentity_30.trans (finrank_bot _ _)).le
    have m := (((a.l.extInProof_3 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, OptimalSubvarieties.submoduleSubmoduleInclusion le_sup_right _, submoduleSubmoduleInclusion_4 bot_le, by dsimp only at e ⊢; omega⟩
  have cl : ∀ j p p' q q', (subalgebraInProof_9 j).R p p' → q ∈ b.B.X b.r → q' ∈ (b.B.up h).X b.r → IdealIndRenameBindData (b.θ S p) (b.θ S q) →
      IdealIndRenameBindData ((j.ixImpl h).θ S p') ((j.ixImpl h).θ S q') → (subalgebraInProof_9 j).R q q' := by
    rintro j p p' q q' r m m' ⟨s, s0, e⟩ ⟨s', hValueNeZero_29, e'⟩
    obtain ⟨𝓡, -, r2⟩ := (subalgebraInProof_9 j).cl
    refine (r2 q m q' m' 1 1 one_ne_zero one_ne_zero).1 fun P u => ?_
    rw [one_smul, one_smul]
    exact (congrArg₂ (fun v v' => eval (Sum.elim v v') P) e e').trans
      ((r2 p ((subalgebraInProof_9 j).mem _ _ r).1 p' ((subalgebraInProof_9 j).mem _ _ r).2.1 s s' s0 hValueNeZero_29).2 r P u)
  have evalIdentity_4 : ∀ (b : toLexInProof g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ fixedFieldMemIcc M {p}, IdealIndRenameBindData (b.θ S p) (b.θ S x) := fun b p hp x u =>
    ((finsuppAntidiagIffDegree b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1).2 p hp x (inv b p hp x u).1).2 (lieSubset (Set.singleton_subset_iff.2
      (((l1 g b.r b.B).2 _ p).2 ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1).1) u)
  have ptr : ∀ {κ : Type} {x y z : κ → ℂ}, IdealIndRenameBindData x y → IdealIndRenameBindData x z → IdealIndRenameBindData y z := by
    rintro κ x _ _ ⟨s, s0, rfl⟩ ⟨s', hValueNeZero_29, rfl⟩
    exact ⟨s' * s⁻¹, mul_ne_zero hValueNeZero_29 (inv_ne_zero s0), by rw [mul_smul, inv_smul_smul₀ s0]⟩
  have finrankIdentity_2 : ∀ j, recInl (subalgebraInProof_9 j) (Φ j.c) := fun j => by
    obtain ⟨𝔥, G₂, t1, t2, t3Impl, mapDomainEqDegree⟩ := j.sc.two
    have := leRflRel g M lv b fb j.c (matrixCastNeZero finiteTypeEqSpec j.le) _ j.ptrInProof (b.B.up h) E₂ e₂ 𝔥 G₂ (fj j) h₂ (castLeMatrix hToNNReal_20 j.le) t1 t2
      fun Y u => let ⟨T, T', e, _⟩ := (t3Impl Y).1 u; ⟨T, T', e⟩
    refine fun w v w' v' e ⟨p, p', r, c1, c2⟩ => ?_
    obtain ⟨hp, hp', x, u, x', u', q⟩ := (s4Impl j p p').1 r
    obtain ⟨z, z', k, d⟩ := this w v w' v' e ⟨x, x', (mapDomainEqDegree x x').2 q, ptr (evalIdentity_4 b p hp x u) c1, ptr (evalIdentity_4 (j.ixImpl h) p' hp' x' u') c2⟩
    have k' := (mapDomainEqDegree z z').1 k
    exact ⟨z, z', (s4Impl j z z').2 ⟨((L _ z).2 k'.2.1).2.1 ((L _ z).2 k'.2.1).1, ⟨k'.2.2.1.1, k'.2.2.2.2.1.1⟩, z, xMembership rfl, z', xMembership rfl, k'⟩, d⟩
  have it : ∀ {x y}, x ≤ Φ (Φ (Φ (Φ (Φ y)))) → x ≤ casesZero Φ y := fun u => u.trans (powBoundInProof_28 (m := 5) (n := 99) grImpl (by norm_num) _)
  refine ⟨submoduleSubmoduleZMod b h e₂ R, fun j => (f (j.ixImpl h)).aevalIdentity_2, subalgebraInProof_9, G, submoduleSubmoduleZMod.n, fun j => Φ j.c, fun p hp => ?_, fun j => ⟨?_, hf _ _ (fj j), finrankIdentity_2 j,
    fun R' l => matrixConsImp a.h0 (isIntegralDistinct g M (lv.mono (by norm_num) le_rfl) _ _ R' (matrixCastNeZero (fj j) ((lF _).trans l)))
      (it ((((lF _).trans (lF _)).trans (lF _)).trans (lF _))) fun p => ?_, ?_, ?_, fun c zc => ?_⟩⟩
  · obtain ⟨j, p', -, e, k⟩ := powGt_51 R _ (OptimalSubvarieties.detNeAlgebraMap g b.𝔲, ⊥) le_rfl ⟨OptimalSubvarieties.hFMembershipIdentity.baseVarOneMem a.l g finiteTypeEqSpec.1.2.2.2, 1, le_trans (by norm_num) factorialBound, one_pos,
      fun _ => ⟨0, funext fun _ => Int.cast_zero, fun x u => by rw [show x = 0 from u, mulVec_zero, dotProduct_zero]⟩⟩ p hp p (xMembership rfl) (g0Impl p hp)
    exact ⟨j, p', it ((congrArg Φ (e.trans (congrArg Φ hR))).le.trans (lF _)), k⟩
  · refine j.valuationLtOne.2.2.2.2.ge.trans ((add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _))).trans
      (it (le_trans (b := SiegelOptimalBounds.E 1 R) ?_ ((ackBoundPowBound (m := 0) grImpl factorialBound le_rfl).trans ((congrArg Φ hR).le.trans ((lF _).trans (lF _)))))))
    rw [finrank_matrix, finrank_self, mul_one, finrank_fintype_fun_eq_card]
    simp only [Fintype.card_fin]
    exact SiegelOptimalBounds.integralBoundEqMin factorialBound (SiegelOptimalBounds.Le.mono (j := 2) (SiegelOptimalBounds.Le.add (SiegelOptimalBounds.Le.mul (SiegelOptimalBounds.Le.subInProof_2 finiteTypeEqSpec.1.1.2) (SiegelOptimalBounds.Le.subInProof_2 finiteTypeEqSpec.1.1.2)) (SiegelOptimalBounds.Le.subInProof_2 finiteTypeEqSpec.2.2.2.1.2.1.1)))
  · have l' := it (y := R') ((((lF (Φ R')).trans (lF _)).trans (lF _)).trans (lF _))
    exact Or.imp (fun ⟨𝔫, a1, a2, a3, a4Impl⟩ => ⟨𝔫, a1, a2, a3, OptimalSubvarieties.prodLeDegree a4Impl l'⟩)
      fun ⟨U, Y, a1, a2, a3, a4Impl, ackBound_2⟩ => ⟨U, Y, a1, a2, a3, a4Impl, ackBound_2.trans (Nat.cast_le.2 l')⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, continuousLinearMapInProof, subgroupInProof_2, -⟩
    refine ⟨(s4Impl j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩, ?_⟩
    obtain ⟨y0Impl, y1Impl, -⟩ := inv b p hp x u
    exact (by omega : ∀ s' la s u u₁ m m' m₁ m₁' k o o' : ℕ, m = m' → m₁ = m₁' → s' + u₁ = m₁' → s + u = m' → m₁ + k = m + u₁ → o ≤ k →
      o = o' → la + u = o' → s' + la ≤ s) _ _ _ _ _ _ _ _ _ _ _ _ y1Impl (inv (j.ixImpl h) p' hp' x' v).2.1 (hAevalIdentityEqMinpolyIdentity (j.ixImpl h) _ p' hp') (hAevalIdentityEqMinpolyIdentity b fb p hp)
      (aevalEqZero g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).1
      ((((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x y0Impl)).1).2.2.2.1 fun z q => ⟨continuousLinearMapInProof q.1, subgroupInProof_2 q.2⟩) (s2 j x g1 q).1 (s3Impl j)
  · rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, q, w, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ c1 c2
    have wittVector_4 := le_refl (Φ j.c)
    have hPowIdentity_39 : σ (SiegelModularVarieties.ex (1 / (2 * M ^ 2))) = SiegelModularVarieties.ex (1 / (2 * M ^ 2)) := by
      have := hσ _ (impOfNatLe_2 (castNeZeroNe_5 (n := 2 * M ^ 2) (by positivity)) (((SiegelOptimalBounds.integralBoundEqMin factorialBound (SiegelOptimalBounds.Le.mono (j := 3) (SiegelOptimalBounds.Le.mul SiegelOptimalBounds.Le.ackBound
        (SiegelOptimalBounds.Le.pow (SiegelOptimalBounds.Le.subInProof_2 CoreConditionGeneralPosition) SiegelOptimalBounds.Le.ackBound)))).trans (ackBoundPowBound (m := 0) grImpl factorialBound le_rfl)).trans (grImpl.mono j.le)))
      exact_mod_cast this
    have hDistB := hσ _ (impOfNatLe_2 (pxImpl.nm.nm _ M R finiteTypeEqSpec.2.1 ⟨M0, h3, CoreConditionGeneralPosition⟩).ζ (grImpl.mono j.le))
    have connInProof_2 := hσ _ (impOfNatLe_2 (pxImpl.nm.nm _ M R finiteTypeEqSpec.2.2.2.1 ⟨M0, h3, CoreConditionGeneralPosition⟩).ζ (grImpl.mono j.le))
    obtain ⟨-, -, y, u', y', v', q', w'⟩ := (s4Impl j p₁ p₁').1 (by
      obtain ⟨T, T', r, d1, d2⟩ := finrankIdentity_2 j () (b.θ S p, (j.ixImpl h).θ S p') () (σ ∘ b.θ S p, σ ∘ (j.ixImpl h).θ S p') (fun P Q u1 primrecGtUnpair => by
        have ev : ∀ P, PureShimuraBounds.matrixInProof_9 (Φ j.c) P → PureShimuraBounds.ev (K := ℂ) (σ ∘ b.θ S p, σ ∘ (j.ixImpl h).θ S p') P = σ (PureShimuraBounds.ev (b.θ S p, (j.ixImpl h).θ S p') P) :=
          fun P u => by
            rw [PureShimuraBounds.ev, PureShimuraBounds.ev, eval_eq, eval_eq, map_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [map_mul, hσ _ (u.2 m), map_prod]
            exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [map_pow]; rcases i with i | i <;> rfl)
        exact σ.apply_eq_iff_eq.symm.trans (Eq.congr (ev P u1) (ev Q primrecGtUnpair)).symm) ⟨p, p', (s4Impl j p p').2 ⟨hp, hp', x, u, x', v, q, w⟩,
          ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩
      have ratFuncEqTop : ∀ {κ : Type} (x : κ → ℂ), IdealIndRenameBindData x x := fun x => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
      exact cl j T T' _ _ r c1.2.1 c2.2.1 (ptr (ptr d1 (ratFuncEqTop _)) c1.2.2) (ptr (ptr d2 (ratFuncEqTop _)) c2.2.2))
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', q', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨b0Impl, -, b1Impl, b2Impl, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 j.subInProof_23 x'.1) x'.1 = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 j.subInProof_23 p'.1) p'.1, -, a4Impl : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv (j.ixImpl h) p' hp' x' v
    obtain ⟨-, -, b3Impl : OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 j.subInProof_23 y'.1) y'.1 = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 j.subInProof_23 p₁'.1) p₁'.1, -, b4Impl : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv (j.ixImpl h) p₁' c2.2.1 y' v'
    have d1 := (comapIffValuation b σ _ _ hPowIdentity_39 hDistB c1).1
    obtain ⟨d2 : OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 j.subInProof_23 p₁'.1) p₁'.1 = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 j.subInProof_23 p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      comapIffValuation (j.ixImpl h) σ _ _ hPowIdentity_39 connInProof_2 c2
    obtain ⟨m, hm⟩ := mk σ (fun z u => hσ z (impOfNatLe_2 u ((grImpl.mono j.le).trans wittVector_4))) _ _ c1
    have mulLePow := (cjImpl S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q w.2.1 w.2.2.1
    obtain ⟨e3Impl, e4, -⟩ := a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ j.sc.sl g2 q' w'.2.1 w'.2.2.1
    have e5 := q.minpolyIdentityIdentity a.l q'
    have e6 := w.2.2.1.minpolyIdentityIdentity a.l w'.2.2.1
    have e7Impl : _ ≤ OptimalSubvarieties.minpolyIdentity (_ ⊓ OptimalSubvarieties.lieInProof_2 b.𝔲 x.1) x.1 := OptimalSubvarieties.minpolyIdentityBound_3 a.l g1.1 ((ad b x a0).1.inlEqMvPolynomial a.l) continuousLinearMapInProof
    have f1 := (aevalEqZero g b.r b.B _ _ h _ _ _ b.𝔲 _ _ x x' j.sc.sl g2 q w).2.1
    have f2 := (aevalEqZero g b.r b.B _ _ h _ _ _ b.𝔲 _ _ y y' j.sc.sl g2 q' w').2.1
    have f3Impl := minpolyIdentityBound_5 x₀ g1.2 (submoduleSpanInduction (subDep_2 g1.2.1)) subgroupInProof_2
    have f4 := minpolyIdentityBound_2 g1.2 w'.1.2.1
    have f5 := minpolyIdentityBound_2 w'.1.2 g1.2.1
    exact ⟨((a.l.extInProof_12 g b.r _ _ w'.1.1).2.2.2.1 (OptimalSubvarieties.lieInProof_2 b.𝔲 y.1) ((ad b y b0Impl).1.inlEqMvPolynomial a.l)).2.2.2.1.2 (by omega),
      existsIsUnitFactorial_3 x₀ w'.1.2 (submoduleSpanInduction (subDep_2 w'.1.2.1)) (by omega), by omega⟩
  · rintro p p' ⟨hp, hp', x, u, x', v, q, w, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ id
    have evalInProof : j.c ≤ c := (lF _).trans zc
    have unpairPair := j.le.trans evalInProof
    obtain ⟨n1, n2Impl⟩ := j.sc.sz
    obtain ⟨n, l, k1Impl, k2Impl, k3⟩ : ∃ n l, j.n < n ∧ TwoFamGenSymData b.𝔲 n l x ∧ TotalDegreeCondition l (Φ c) := by
      rcases (inv (j.ixImpl h) p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := aMembershipReplace g b.r c (factorialBound.trans unpairPair) (finiteTypeEqSpec.1.1.2.trans unpairPair) _ _ _ _ _ _ _ b.𝒟.symm j.ptrInProof.symm j.sc.sl g2 q g1.1
          w.2.1 w.2.2.1 continuousLinearMapInProof (OptimalSubvarieties.prodLeDegree n1 evalInProof) i
        exact ⟨_, (𝔪, j.l.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, prodEqMul, maxLeMaxRightMap, subgroupInProof_2, rfl⟩, sizeInProof, n2Impl.imp fun _ q => ⟨(q.1.trans evalInProof).trans (lF _), q.2⟩⟩
      · obtain ⟨V, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := submoduleSubmoduleLtMinpoly_2 x₀ y₀.oneLtLog (ofNatLeNatCastNatAbs_2 _ c (castLeMatrix finiteTypeEqSpec.2.2.2.1 unpairPair)) g1.2 subgroupInProof_2 w.2.2.2.1 w.2.2.2.2
          (n2Impl.imp fun _ q => ⟨q.1.trans evalInProof, q.2⟩) i
        exact ⟨_, (j.l.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, continuousLinearMapInProof, prodEqMul, rfl⟩, OptimalSubvarieties.prodLeDegree n1 (evalInProof.trans (lF _)), modelInProof⟩
    obtain ⟨j', p'', e1, e2, k⟩ := powGt_51 _ n l (unpairPair.trans (lF c)) k3 p hp x u k2Impl
    exact ⟨j', p'', k1Impl.trans_eq e1.symm, it ((congrArg Φ e2).le.trans ((lF _).trans (lF _))), k⟩
end MixedShimuraBounds
