import P.MixedShimuraVarieties.MixedCaseAssembly.SubmoduleSubmoduleBound

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura PureShimura.L SubmoduleFinAttributeCandData SiegelModularVarieties.F FinModelModelPData MvPolynomial Module
open SiegelModularVarieties (IdealIndRenameBindData)
open OptimalSubvarieties (PrimesPminLogPminData.mono PrimesPminLogPminData.depGt)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem monicEqAlgebraMap {t : Set ℂ} (ht : t.Finite) (h : t ⊆ AlgebraicNumbersImpl) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ t, σ a = a := by
  obtain ⟨E, e1, e2, e3Impl⟩ := OptimalSubvarieties.finiteDimensionalLeAlgebraic ht h
  obtain ⟨ζ, z⟩ := Field.exists_primitive_element ℚ E
  refine ⟨ζ, OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.1 (e3Impl ζ.2), fun σ s a u => ?_⟩
  have : ∀ b ∈ IntermediateField.adjoin ℚ {ζ}, σ (b : E) = b := fun b hb => by
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact s
    | algebraMap q => simp
    | add _ _ _ _ a b => simp [a, b]
    | inv _ _ a => simp [a]
    | mul _ _ _ _ a b => simp [a, b]
  exact this ⟨a, e2 u⟩ (z.ge trivial)
theorem existsAlgebraicNumbers {S S' : FinModelModelPData} {R : S.A → S'.A → Prop} (cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, OptimalSubvarieties.Over AlgebraicNumbersImpl f) ∧
    ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ AlgebraicNumbersImpl ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ t, σ a = a) →
    ∀ p p' p₁ p₁', R p p' → ClosedConditionDimCondition_2 S.X S.θ σ p p₁ → ClosedConditionDimCondition_2 S'.X S'.θ σ p' p₁' → R p₁ p₁' := by
  obtain ⟨𝓡, r1, r2⟩ := cl
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝓡).1 (IsNoetherian.noetherian (Ideal.span 𝓡))
  refine ⟨⋃ f ∈ s, (fun m => f.coeff m) '' f.support, s.finite_toSet.biUnion fun f _ => f.support.finite_toSet.image _, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun f u => Set.image_subset_iff.2 fun m _ => r1 f (s1 u) m
  rintro σ hσ p p' p₁ p₁' h ⟨a1, a2, c, c0, e⟩ ⟨b1Impl, b2Impl, c', hValueNonneg_32, e'⟩
  refine (r2 p₁ a2 p₁' b2Impl _ _ (inv_ne_zero c0) (inv_ne_zero hValueNonneg_32)).1 fun f hf => ?_
  rw [e, e', inv_smul_smul₀ c0, inv_smul_smul₀ hValueNonneg_32]
  refine (show Submodule.span _ (s : Set _) ≤ RingHom.ker (eval _) from Submodule.span_le.2 fun f u => ?_) (s2.le (Submodule.subset_span hf))
  have := congrArg σ ((r2 p a1 p' b1Impl 1 1 one_ne_zero one_ne_zero).2 h f (s1 u))
  rw [eval_eq, map_sum, map_zero] at this
  refine (eval_eq _ _).trans (Eq.trans (Finset.sum_congr rfl fun m v => ?_) this)
  rw [map_mul, hσ _ (Set.mem_biUnion u ⟨m, v, rfl⟩), map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rcases i with i | i <;> simp
theorem submoduleZModEqAlg {G : Type} [Group G] {H K G₁ : Subgroup G} (h : K ≤ G₁) (f : (H.subgroupOf G₁).FiniteIndex) :
    ∃ T : Set G, T.Finite ∧ ∀ δ ∈ K, ∃ δ' ∈ T, δ' ∈ K ∧ δ'⁻¹ * δ ∈ H := by
  let φ : K → G₁ ⧸ H.subgroupOf G₁ := fun δ => (⟨δ.1, h δ.2⟩ : G₁)
  refine ⟨_, Set.finite_range fun q => (Function.invFun φ q).1, fun δ u => ⟨_, ⟨φ ⟨δ, u⟩, rfl⟩, Subtype.prop _, ?_⟩⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Function.invFun_eq (f := φ) ⟨⟨δ, u⟩, rfl⟩))
theorem neIffMulNeZeroIff {κ κ' : Type} {u u' : κ → ℂ} {v v' : κ' → ℂ} (h : IdealIndRenameBindData (fun i : κ × κ' => u i.1 * v i.2) fun i => u' i.1 * v' i.2)
    (a : u' ≠ 0) (b : v' ≠ 0) : IdealIndRenameBindData u u' ∧ IdealIndRenameBindData v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne (mul_ne_zero hi hj)))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    ⟨s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩⟩

variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}
def TwoFamGenSymData (𝔲 : OptimalSubvarieties.Sub r) (n : ℕ) (l : B.L r) (x : B.P r) : Prop := SubSubmoduleCondition l x ∧ OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 ∧ OptimalSubvarieties.submoduleSubmodule l.1 x.1 ⊆ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.lieInProof_2 𝔲 x.1) x.1 ∧
  B.E.submoduleSubmodule l.2 (B.filterInProof_4 x) ⊆ B.E.submoduleSubmodule (B.E.subDep (B.filterInProof_4 x)) (B.filterInProof_4 x) ∧ OptimalSubvarieties.minpolyIdentity l.1 x.1 + B.E.minpolyIdentity l.2 (B.filterInProof_4 x) = n
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition)
include a x₀ traceMemSpan
theorem trdegEqM {γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r)} (i : OptimalSubvarieties.baseVarInProof γ) {δ : memPts B.D.n} (d : δ ∈ B.D.subMembership 3) :
    (∀ x ∈ B.X r, valuationStrictBound γ δ x ∈ B.X r ∧ B.E.sd (B.filterInProof_4 (valuationStrictBound γ δ x)) = B.E.sd (B.filterInProof_4 x)) ∧
    ∀ l : B.L r, ∃ l' : B.L r, (∀ N, TotalDegreeCondition l N → TotalDegreeCondition l' N) ∧ ∀ n, ∀ x ∈ B.X r, TwoFamGenSymData 𝔲 n l x → TwoFamGenSymData 𝔲 n l' (valuationStrictBound γ δ x) := by
  obtain ⟨η, e, -, t1, t2⟩ := (traceMemSpan g r B).1 γ i δ d
  refine ⟨fun x h => ⟨(t1 x h).1, by rw [(t1 x h).2]; exact arithmeticActionIdentity_38 x₀ e ((B.prodIdentity_2.2.1 _ _).2 ⟨B.singleIdentity_6.2.2.2.2.1.1 h.1.2, h.2⟩)⟩, fun l => ?_⟩
  obtain ⟨l', c1, c2, c3Impl, ofNatCond⟩ := t2 l
  refine ⟨l', c3Impl, fun n x h ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ => ?_⟩
  obtain ⟨-, u1, primrecGtUnpair⟩ := OptimalSubvarieties.traceDivisibility a.G a.l i c1
  obtain ⟨-, -, wittVector, u4⟩ := primrecGtUnpair _ h.1
  have hNLeT_2 := ((OptimalSubvarieties.traceDivisibility a.G a.l i (OptimalSubvarieties.derivationLie a.G a.l i 𝔲 h.1)).2.2 _ h.1).2.2.1
  obtain ⟨-, v1, v2, v3, -⟩ := mulVecLinArithmeticAction_3 x₀ e g1.2
  have gLePow := (mulVecLinArithmeticAction_3 x₀ e (submoduleSpanInduction (subDep_2 g1.2.1))).2.1
  refine ⟨(ofNatCond x g1).1, u1 _ g2, wittVector.ge.trans ((Set.image_mono continuousLinearMapInProof).trans hNLeT_2.le), ?_, ?_⟩
  · rw [(t1 x h).2, c2, v3, ← v1, ← gLePow]; exact Set.image_mono subgroupInProof_2
  · rw [(t1 x h).2, c2, v2, ← decayLog]; exact congrArg (· + _) u4
theorem isOpenIsOpenLt (fractionRingAlgebraMap : MemPtsBaseVarCondition) (singleMembership : SubmoduleSubmoduleCondition_4) {𝒯} (submoduleInProof_8 : OptimalSubvarieties.OffMonoBaseVarTData g r M 𝒯) (M0 : 0 < M) (N : ℕ) : ∃ 𝒩 : Set (B.L r), 𝒩.Finite ∧
    ∀ n l, ∀ x ∈ B.X r, TwoFamGenSymData 𝔲 n l x → TotalDegreeCondition l N → ∃ l' ∈ 𝒩, ∃ z ∈ fixedFieldMemIcc M {x}, TwoFamGenSymData 𝔲 n l' z := by
  obtain ⟨c, F, c0, f, hr⟩ := fractionRingAlgebraMap g r B
  choose 𝒩 n1 n2Impl using fun p : memPts B.E.n × B.D.IsCompactIndLinearIndependentYData => (singleMembership g r B).2 p.1 p.2 c N c0
  obtain ⟨G, hG⟩ := submoduleInProof_8.fin
  obtain ⟨T, t1, t2⟩ := submoduleZModEqAlg (subMembershipLePow x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  choose! τ _ hτ using fun (γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r)) (i : OptimalSubvarieties.baseVarInProof γ) δ d => (trdegEqM (𝔲 := 𝔲) (B := B) (δ := δ) a x₀ traceMemSpan i d).2
  refine ⟨_, ((G.finite_toSet.prod t1).prod (f.biUnion fun p _ => n1 p)).image fun q => τ q.1.1⁻¹ q.1.2⁻¹ q.2, fun n l x h valuationLtOne sz => ?_⟩
  obtain ⟨γ, i, δ, d, p, m, re⟩ := hr x h
  obtain ⟨u1, primrecGtUnpair⟩ := trdegEqM (𝔲 := 𝔲) a x₀ traceMemSpan i d
  obtain ⟨l₁, s1, s2⟩ := primrecGtUnpair l
  obtain ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := s2 n x h valuationLtOne
  obtain ⟨l₂, prodEqMul, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := (n2Impl p _ _ re (s1 N sz)).2 g1
  obtain ⟨γ', q1Impl, q2Impl, q3Impl⟩ := (hG γ i).2
  obtain ⟨δ', q4Impl, q5, q6⟩ := t2 δ d
  have i' := OptimalSubvarieties.baseVarInProof_3 a.l q2Impl
  refine ⟨_, ⟨((γ', δ'), l₂), ⟨⟨q1Impl, q4Impl⟩, Set.mem_biUnion m prodEqMul⟩, rfl⟩, _, ⟨_, q3Impl, _, q6, x, rfl, (mulIdentity_18 a i i' _ _ h).symm⟩,
    hτ _ i' _ (inv_mem q5) l₂ n _ (u1 x h).1 ⟨b3Impl, pointSubmoduleLePow _ g2, b4Impl.le.trans continuousLinearMapInProof, by rw [b2Impl]; exact subgroupInProof_2, ?_⟩⟩
  rw [b2Impl, ← decayLog, le_antisymm (OptimalSubvarieties.minpolyIdentityBound b1Impl _) ((OptimalSubvarieties.minpolyIdentityBound_3 a.l g1.1 b3Impl.1 b4Impl.ge).trans (OptimalSubvarieties.minpolyIdentityBound inf_le_right _))]

omit traceMemSpan in
set_option maxHeartbeats 800000 in
theorem sumLeCardNsmulNsmulEqMul (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) (continuousLinearMapProj : MonodromyBounds.MatrixContainsSpecialLinearCondition) : ClsConditionCondition_4 := by
  classical
  intro cjImpl traceMemSpan fractionRingAlgebraMap l1 singleMembership aevalEqZero al mk sl S g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (al g) (mk S g)) (PrimesPminLogPminData.depGt (sl S g) (PrimesPminLogPminData.depGt (a.b.extInProof_13 g) (a.b.conjInProof_13 g)))) ?_
  rintro M M0 ⟨⟨al, mk⟩, sl, ⟨c₀, 𝒯, hg⟩, am⟩ h3 f b
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : toLexInProof g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hAevalIdentityEqMinpolyIdentity : ∀ (b : toLexInProof g M), ∀ x ∈ b.B.X b.r, (f b).aevalIdentity_2.sd x + finrank ℚ b.𝔲 = minpolyIdentity (lieInProof_2 b.𝔲 x) x := fun b x hx =>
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
  let J := {l : b.B.L b.r × ℕ // ∃ x, TwoFamGenSymData b.𝔲 l.2 l.1 x}
  choose x₁ hx₁ using fun j : J => j.2
  choose 𝔮 lieInProof_139 subInProof_23 ptrInProof t E' e' h s1 s2 R s3Impl s4Impl using fun j : J => sl h3 f b _ _ (hx₁ j).1 (hx₁ j).2.1
  let G := fun (j : J) (p : b.B.P b.r) (p' : (b.B.up (h j)).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up (h j)).X b.r ∧
    ∃ x ∈ fixedFieldMemIcc M {p}, ∃ x' ∈ fixedFieldMemIcc (B := b.B.up (h j)) M {p'}, submoduleInProof_25 j.1.1 (lieInProof_139 j) (t j) x x' ∧ TwoFamGenSymData b.𝔲 j.1.2 j.1.1 x
  have killingFormIdentity_2 : ∀ (j : J), ∀ p ∈ b.B.X b.r, ∀ x ∈ fixedFieldMemIcc M {p}, TwoFamGenSymData b.𝔲 j.1.2 j.1.1 x → ∃ p', G j p p' := fun j p hp x u v =>
    let ⟨x', w⟩ := (s2 j x v.1).2.2
    ⟨x', hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', xMembership rfl, w, v⟩
  have g0Impl : ∀ p ∈ b.B.X b.r, TwoFamGenSymData b.𝔲 (finrank ℚ b.𝔲) (OptimalSubvarieties.detNeAlgebraMap g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrankEqMinpolyIdentity n.2
    have z : finrank ℝ ↥(submoduleInProof_2 (⊥ : CoeffConstantZeroCondition b.B.E.n) ⊓ b.B.E.pp (b.B.filterInProof_4 p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrankIdentity_30.trans (finrank_bot _ _)).le
    have m := (((a.l.extInProof_3 g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, OptimalSubvarieties.submoduleSubmoduleInclusion le_sup_right _, submoduleSubmoduleInclusion_4 bot_le, by dsimp only at e ⊢; omega⟩
  obtain ⟨p₀, hp₀⟩ := ((f b).spec.sub _ (f b).spec.top).1.2.1
  refine ⟨J, _, R, G, fun j => j.1.2, finrank ℂ (SiegelModularVarieties.Pt (g + b.r)) + finrank ℝ (MatrixMvPolynomialCondition b.B.E.n ℝ),
    ⟨⟨(_, _), p₀, g0Impl p₀ hp₀⟩, fun p hp => killingFormIdentity_2 _ p hp p (xMembership rfl) (g0Impl p hp)⟩, fun j => ⟨?_, ?_, ?_, fun c => ?_⟩⟩
  · exact (hx₁ j).2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))
  · rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, continuousLinearMapInProof, subgroupInProof_2, -⟩
    refine ⟨(s4Impl j p hp p' hp').2 ⟨x, u, x', v, w⟩, ?_⟩
    obtain ⟨y0Impl, y1Impl, -⟩ := inv b p hp x u
    have y2 : minpolyIdentity (lieInProof_2 (subInProof_23 j) x') x' = minpolyIdentity (lieInProof_2 (subInProof_23 j) p') p' := (inv ⟨_, _, ptrInProof j, b.B.up (h j)⟩ p' hp' x' v).2.1
    have hRLeY : _ + finrank ℚ (subInProof_23 j) = minpolyIdentity (lieInProof_2 (subInProof_23 j) p') p' := hAevalIdentityEqMinpolyIdentity ⟨_, _, ptrInProof j, b.B.up (h j)⟩ p' hp'
    have maxInProof := hAevalIdentityEqMinpolyIdentity b p hp
    have ofRealInv := (aevalEqZero g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).1
    have hAddEqCastAdd := (((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x y0Impl)).1).2.2.2.1 fun z q => ⟨continuousLinearMapInProof q.1, subgroupInProof_2 q.2⟩
    have hMulEqCastMul := (s2 j x g1).2.1
    have hPowEqPowMul_4 := s3Impl j
    show (f ⟨_, _, ptrInProof j, b.B.up (h j)⟩).aevalIdentity_2.sd p' + (R j).lam ≤ (f b).aevalIdentity_2.sd p
    omega
  · obtain ⟨t₁, t1, t2, t3Impl⟩ := existsAlgebraicNumbers (R j).cl
    obtain ⟨ζ, z1Impl, z2Impl⟩ := mk b.r b.𝔲 b.𝒟 h3 b.B
    obtain ⟨ξ, powMemAddSubmonoid, finCasesExacts⟩ := monicEqAlgebraMap ((((t1.insert ζ).insert (SiegelModularVarieties.ex (1 / (2 * M ^ 2)))).insert ((S.C b.B.D).ζ M)).insert ((S.C b.B.E).ζ M))
      (Set.insert_subset (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.2 (bs _).2) (Set.insert_subset (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.2 (bs _).2)
        (Set.insert_subset (OptimalSubvarieties.powMemAlgebraicNumbers M0) (Set.insert_subset (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.2 z1Impl) t2))))
    refine ⟨ξ, powMemAddSubmonoid, ?_⟩
    rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, w, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ c1 c2
    have connInProof := finCasesExacts σ hσ
    simp only [Set.forall_mem_insert] at connInProof
    obtain ⟨connInProof_2, hDistB, hPowIdentity_39, hAIdentity, connInProof⟩ := connInProof
    obtain ⟨y, u', y', v', w'⟩ := (s4Impl j _ c1.2.1 _ c2.2.1).1 (t3Impl σ connInProof _ _ _ _ ((s4Impl j p hp p' hp').2 ⟨x, u, x', v, w⟩) c1 c2)
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨b0Impl, -, b1Impl, b2Impl, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 (subInProof_23 j) x'.1) x'.1 = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 (subInProof_23 j) p'.1) p'.1, -, a4Impl : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv ⟨_, _, ptrInProof j, b.B.up (h j)⟩ p' hp' x' v
    obtain ⟨-, -, b3Impl : OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 (subInProof_23 j) y'.1) y'.1 = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 (subInProof_23 j) p₁'.1) p₁'.1, -, b4Impl : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv ⟨_, _, ptrInProof j, b.B.up (h j)⟩ p₁' c2.2.1 y' v'
    have d1 := (comapIffValuation b σ _ _ hPowIdentity_39 hDistB c1).1
    obtain ⟨d2 : OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 (subInProof_23 j) p₁'.1) p₁'.1 = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 (subInProof_23 j) p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      comapIffValuation ⟨_, _, ptrInProof j, b.B.up (h j)⟩ σ _ _ hPowIdentity_39 connInProof_2 c2
    obtain ⟨m, hm⟩ := (z2Impl σ hAIdentity p hp).2 _ c1
    have mulLePow := (cjImpl S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j x g1).1 w.2.1 w.2.2.1
    obtain ⟨e3Impl, e4, -⟩ := a.l.conjInProof_7 g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j y w'.1).1 w'.2.1 w'.2.2.1
    have e5 := (s2 j x g1).1.minpolyIdentityIdentity a.l (s2 j y w'.1).1
    have e6 := w.2.2.1.minpolyIdentityIdentity a.l w'.2.2.1
    have e7Impl : _ ≤ OptimalSubvarieties.minpolyIdentity (_ ⊓ OptimalSubvarieties.lieInProof_2 b.𝔲 x.1) x.1 := OptimalSubvarieties.minpolyIdentityBound_3 a.l g1.1 ((ad b x a0).1.inlEqMvPolynomial a.l) continuousLinearMapInProof
    have f1 := (aevalEqZero g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).2.1
    have f2 := (aevalEqZero g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ y y' (s1 j) g2 (s2 j y w'.1).1 w').2.1
    have f3Impl := minpolyIdentityBound_5 x₀ g1.2 (submoduleSpanInduction (subDep_2 g1.2.1)) subgroupInProof_2
    have f4 := minpolyIdentityBound_2 g1.2 w'.1.2.1
    have f5 := minpolyIdentityBound_2 w'.1.2 g1.2.1
    exact ⟨((a.l.extInProof_12 g b.r _ _ w'.1.1).2.2.2.1 (OptimalSubvarieties.lieInProof_2 b.𝔲 y.1) ((ad b y b0Impl).1.inlEqMvPolynomial a.l)).2.2.2.1.2 (by omega),
      existsIsUnitFactorial_3 x₀ w'.1.2 (submoduleSpanInduction (subDep_2 w'.1.2.1)) (by omega), by omega⟩
  · obtain ⟨N, n1, n2Impl⟩ := (singleMembership g b.r b.B).1 _ _ (hx₁ j).1
    obtain ⟨N₁, h1⟩ := submoduleSubmoduleBound a g b.r N c
    obtain ⟨N₂, h2⟩ := submoduleSubmoduleLtMinpoly x₀ continuousLinearMapProj oneLtLog b.B.E N c
    obtain ⟨𝒩, f1, f2⟩ := isOpenIsOpenLt (𝔲 := b.𝔲) (B := b.B) a x₀ traceMemSpan fractionRingAlgebraMap singleMembership (a.b.extInProof_2 g b.r M c₀ 𝒯 hg) M0 (N + N₁ + N₂)
    have hIicIdentity : {j : J | j.1 ∈ 𝒩 ×ˢ Set.Iic (finrank ℂ (SiegelModularVarieties.Pt (g + b.r)) + finrank ℝ (MatrixMvPolynomialCondition b.B.E.n ℝ))}.Finite :=
      (f1.prod (Set.finite_Iic _)).preimage Subtype.val_injective.injOn
    refine ⟨hIicIdentity.toFinset, ?_⟩
    rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ id
    obtain ⟨n, l, k1Impl, k2Impl, k3⟩ : ∃ n l, j.1.2 < n ∧ TwoFamGenSymData b.𝔲 n l x ∧ TotalDegreeCondition l (N + N₁ + N₂) := by
      rcases (inv ⟨_, _, ptrInProof j, b.B.up (h j)⟩ p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := h1 _ _ _ _ _ _ _ b.𝒟.symm (ptrInProof j).symm (s1 j) g2 (s2 j x g1).1 g1.1 w.2.1 w.2.2.1 continuousLinearMapInProof n1 i
        exact ⟨_, (𝔪, j.1.1.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, prodEqMul, maxLeMaxRightMap, subgroupInProof_2, rfl⟩, OptimalSubvarieties.prodLeDegree sizeInProof (by omega),
          n2Impl.imp fun _ q => ⟨by omega, q.2⟩⟩
      · obtain ⟨V, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩ := h2 _ _ _ _ g1.2 subgroupInProof_2 w.2.2.2.1 w.2.2.2.2 n2Impl i
        exact ⟨_, (j.1.1.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, continuousLinearMapInProof, prodEqMul, rfl⟩, OptimalSubvarieties.prodLeDegree n1 (by omega),
          modelInProof.imp fun _ q => ⟨by omega, q.2⟩⟩
    obtain ⟨l', m1, z, prodEqMul, maxLeMaxRightMap⟩ := f2 n l x (inv b p hp x u).1 k2Impl k3
    exact ⟨⟨(l', n), z, maxLeMaxRightMap⟩, hIicIdentity.mem_toFinset.2 ⟨m1, maxLeMaxRightMap.2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _)
      ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))⟩, k1Impl, killingFormIdentity_2 ⟨(l', n), z, maxLeMaxRightMap⟩ p hp z
        (equivMulRight a (Set.singleton_subset_iff.2 hp) (lieSubset (Set.singleton_subset_iff.2 u) prodEqMul)) maxLeMaxRightMap⟩
end MixedShimura
