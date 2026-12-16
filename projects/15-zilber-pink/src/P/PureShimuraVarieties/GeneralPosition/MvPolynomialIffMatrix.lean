import P.MixedShimuraVarieties.MixedShimuraData.BallSub
import P.PureShimuraVarieties.GeneralPosition.BaseRed
import P.PureShimuraVarieties.GeneralPosition.UnivPiFinset

set_option autoImplicit false
noncomputable section
namespace MixedShimura.PosSubmoduleEquivTendstoLocallyData
open Matrix Module PureShimura PureShimura.L PureShimura.Dt PureShimura.AdelicGaloisAction
open OptimalSubvarieties.ThetaGaloisOrbits (rtImpl)

variable {D : Dt} {x y x' y' : MatrixMvPolynomialCondition D.n ℝ} {U b : CoeffConstantZeroCondition D.n}

theorem subInProof_171 (hb : D.Sub b) (hU : D.Sub U) (c : U ≤ D.cenImpl b) : D.Sub (b ⊔ U) := fun p hp q hq => by
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a', ha', z', hz', rfl⟩ := Submodule.mem_sup.1 hq
  rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, cenIff.1 (c hz') a ha, mulVecDotProductEq z a', cenIff.1 (c hz) a' ha', neg_zero,
    add_zero, zero_add]
  exact Submodule.add_mem_sup (hb a ha a' ha') (hU z hz z' hz')

theorem cenBound (addBound_3 : F.LieSubmoduleCondition) {t : MatrixMvPolynomialCondition D.n ℤ} (nb : D.SubSubmoduleCondition b x) (p : IntermediateFieldMatrixSubmoduleData D b t x) (hU : U ≤ D.subDep x) : D.aevalEqPolynomial U ≤ D.cenImpl b := by
  obtain ⟨-, -, ⟨a, ha, hz⟩, notBallCountable, am, -⟩ := addBound_3 D b x nb
  have nm := (addBound_3 D _ x (submoduleSpanInduction am)).2.2.2.1
  have e : ad D.L ℝ a *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 := by
    have h1 : ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt t) = 0 := p.2 _ p.1 (valueEqZero_5 _)
    have h2 := submoduleIff_4.1 hz _ (submoduleMembership p.1)
    rwa [mulVecDotProductEq, subIdentity, sub_mulVec, h1, zero_sub, neg_neg] at h2
  have le : D.subDep x ≤ (b ⊓ D.cenImpl (D.subDep x)) ⊔ D.cenImpl b := sInf_le ⟨subInProof_171 (submoduleIdentityMulVecLinApply nb nm).2.1 notBallCountable.2.1 fun z hz =>
      cenIff.2 fun a ha => cenIff.1 hz a ha.1, by
    rw [submoduleIdentity_9]
    refine Submodule.mem_sup.2 ⟨a, toRMemSubmodule.2 fun φ => ⟨toRMemSubmodule.1 ha φ, (CountGeneralPositionCondition.cenIff_2 nb.1).2 (p.2 _ (toRMemSubmodule.1 ha φ) ?_)⟩, _, hz,
      add_sub_cancel _ _⟩
    rw [← matrixIdentityMapNegEq, e]; exact funext fun _ => φ.map_zero⟩
  refine Submodule.span_le.2 ?_
  rintro _ ⟨m, hm, m', hm', rfl⟩
  obtain ⟨a', ha', z', hz', e'⟩ := Submodule.mem_sup.1 (le (hU hm'))
  obtain ⟨a, ha, z, hz, e⟩ := Submodule.mem_sup.1 (le (hU hm))
  rw [← e', mulVec_add, cenIff.1 ha'.2 m (hU hm), zero_add, ← e, addIdentity_2, add_mulVec, cenIff.1 hz' a ha.1, zero_add]
  exact notBallCountable.2.1 z hz z' hz'

theorem polynomialIdentity_2 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (oneLtLog : MvPolynomialSubgroupCondition) {t : MatrixMvPolynomialCondition D.n ℤ} {N N' : ℕ} (tb : D.valuationPrimes b y) (lb : b ≤ D.subDep y)
    (w : x ∈ D.submoduleSubmodule b y) (p : IntermediateFieldMatrixSubmoduleData D b t x) (nInProof_4 : D.valuationPrimes U x) (hUBound : U ≤ D.subDep x) (ne : U ≠ ⊥) (dbImpl : D.MatrixSubmoduleCondition b N) (logDetGt : D.MatrixSubmoduleCondition U N') :
    D.valuationPrimes (b ⊔ U) y ∧ b ⊔ U ≤ D.subDep y ∧ b < b ⊔ U ∧ D.MatrixSubmoduleCondition (b ⊔ U) (N * N') := by
  obtain ⟨matrixAddBoundGt, evalIdentity, -⟩ := (dimInProof_2 D b y).2 tb
  replace matrixAddBoundGt := matrixAddBoundGt x w
  have c : U ≤ D.cenImpl b := ((dimInProof_2 D U x).2 nInProof_4).2.1.ge.trans (cenBound addBound_3 matrixAddBoundGt.1 p hUBound)
  have o : ∀ a ∈ b, ∀ z ∈ U, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ z = 0 := fun a ha z hz => by
    have := ((oneLtLog D).2 x w.1).2.2 b evalIdentity _ (submoduleMembership ha) _ (submoduleMembership (c hz))
    rw [lamNeZero_2, TorCondition.mulVecDotProductEq_3] at this
    exact_mod_cast this
  have existsSubalgebraIsAlgebraic : D.valuationPrimes (b ⊔ U) x := ⟨⟨w.1, subInProof_171 matrixAddBoundGt.1.2.1 nInProof_4.1.2.1 c, fun q hq => by
      obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
      rw [addIdentity_26, mulVec_add, submoduleIdentity_9]
      exact Submodule.add_mem_sup (matrixAddBoundGt.1.2.2 a ha) (nInProof_4.1.2.2 z hz)⟩, fun V s h => sup_le
    (matrixAddBoundGt.2 V s ((inf_le_inf_right _ (submoduleIff_2.2 le_sup_left)).trans h))
    (nInProof_4.2 V s ((inf_le_inf_right _ (submoduleIff_2.2 le_sup_right)).trans h))⟩
  refine ⟨((dimInProof_2 D _ x).2 existsSubalgebraIsAlgebraic).1 y ⟨tb.1.1, submoduleIff_2.2 le_sup_left (neg_sub x y ▸ neg_mem w.2)⟩,
    sup_le lb (hUBound.trans (sInf_le ⟨(subDep_2 tb.1.1).2.1, ?_⟩)), left_lt_sup.2 fun h => ne ?_, mul_pos dbImpl.1 logDetGt.1, fun a => ?_⟩
  · exact sub_add_cancel x y ▸ add_mem (submoduleIff_2.2 lb w.2) (subDep_2 tb.1.1).2.2
  · exact le_bot_iff.1 fun z hz => TorCondition.wEqZero nInProof_4.1 hz fun q hq => o z (h hz) q hq
  · obtain ⟨p1, m1, oneMemPow⟩ := dbImpl.2 a
    obtain ⟨p2, prodEqMul, powBoundInProof⟩ := logDetGt.2 a
    have e : zeroLocusGt ((N' : ℤ) • p1 + (N : ℤ) • p2) = (N' : ℚ) • zeroLocusGt p1 + (N : ℚ) • zeroLocusGt p2 := by ext i; simp [zeroLocusGt]
    refine ⟨_, e ▸ Submodule.add_mem_sup (b.smul_mem _ m1) (U.smul_mem _ prodEqMul), fun q hq => ?_⟩
    obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
    have a1 := oneMemPow r hr
    have a2 := powBoundInProof z hz
    have a3 := o _ m1 z hz
    have a4Impl := (traceIdentityTraceMulCommEq _ _).trans (o r hr _ prodEqMul)
    rw [e]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, mulVec_add, dotProduct_add, smul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination (N' : ℚ) * a1 + N * a2 - N' * a3 - N * a4Impl

theorem fullEqSingle (re : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (m0 : modelInProof_2) (pt : SubmoduleSubmoduleCondition_2) (t1 : LieCastCondition) (t2 : T2Impl) (t3Impl : SpanBoundArithmeticActionCondition) (C : D.BaseBaseIsAlgebraicYData) :
    ∃ (κ : ℕ) (R : Set (MatrixMvPolynomialCondition D.n ℝ)), (∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, arithmeticAction γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.valuationPrimes U y → D.MatrixSubmoduleCondition U X →
      ∃ x ∈ D.submoduleSubmodule U y, ∃ t, IntermediateFieldMatrixSubmoduleData D U t x ∧ ∃ Q : Finset (MatrixMvPolynomialCondition D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.SrcTgtCoreConditionToRData σ y y u → ∃ x' ∈ Q, ∃ v, C.SrcTgtCoreConditionToRData σ x x' v := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose E leCiSupBddAboveRangeLe using fun P => leCiSupBddAboveRangeLe D P c c0
  choose κ t3Impl using fun P P' => t3Impl D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := CountGeneralPositionCondition.existsEqOfNatOfZeroLeSumNonneg D t
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, E P ≤ A := ⟨PP.sup fun P => ⌈E P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈E P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K, {y | ∃ P ∈ PP, D.KillingFormToSubmoduleCondition P c y}, re, fun y ⟨P, hP, hr⟩ U X tiImpl de => ?_⟩
  obtain ⟨v, hvImpl, idealSpan⟩ := leCiSupBddAboveRangeLe P U y X hr tiImpl.1 de
  obtain ⟨y₁, w, fullEqSingle⟩ := t1 D t U y X v pt tiImpl.1 ⟨de.1, idealSpan⟩
  choose Q countableAlgebraicNumbers hQ using fun P' => t3Impl P P' y U X (B * (A * X ^ 2) ^ 2) hr tiImpl de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (hvImpl p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  refine ⟨y₁, w, _, fullEqSingle, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ fun P' h => (countableAlgebraicNumbers P').trans
    (Nat.pow_le_pow_right (by omega) (hK P hP P' h))).trans (CountGeneralPositionCondition.finrankLeNcard le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, a4Impl⟩ := t2 D _ σ y u U _ y₁ mk tiImpl w fullEqSingle
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (a4Impl ▸ tr) r'⟩, _, ((m0 D (linExpSym C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem cardBound_62 (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) {γ : memPts D.n} (hγ : γ ∈ D.subMembership 3) {X : ℝ} : mulIdentity D X y y' → mulIdentity D X (arithmeticAction γ y) y' := by
  rintro ⟨U, N, tiImpl, le, de, hN, δ, hδ, w, hw, rfl⟩
  have auImpl := (((lv D 3).1 γ).1 hγ).1
  obtain ⟨-, im, -, cm, t⟩ := mulVecLinArithmeticAction D D _ U y ((lv D 3).2 γ auImpl) tiImpl.1
  rw [TorCondition.matrixEqArithmeticAction] at im cm t
  exact ⟨_, N, t tiImpl, (Submodule.map_mono le).trans cm.ge, TorCondition.mulVecLinInProof auImpl de, hN, δ * γ⁻¹, mul_mem hδ (inv_mem hγ), _,
    im.le ⟨w, hw, rfl⟩, by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right]⟩

variable {C : D.BaseBaseIsAlgebraicYData} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}
theorem threePosDvdRflGt (h : σ (C.ζ 3) = C.ζ 3) (m : C.SrcTgtCoreConditionToRData σ x x' u) : rtImpl (C.θ 3 x') = fun i => σ (rtImpl (C.θ 3 x) i) :=
  funext fun _ => (CountGeneralPositionCondition.mulDivMulLeftMulNeZeroIffLeftEq ((C.ex 3 σ three_pos dvd_rfl h).2 x x' u m (C.wf _ _ _ _ m).2.2.1).2.2 _ _).trans
    (map_div₀ σ _ _).symm

theorem rangeIff_3 (hx : x ∈ D.X) (hy : y ∈ D.X) : rtImpl (C.θ 3 y) = rtImpl (C.θ 3 x) ↔ y ∈ fixedFieldMemIcc (D.subMembership 3) {x} := by
  have B := (C.base 3 three_pos dvd_rfl).1
  refine ⟨fun h => ?_, fun ⟨γ, hγ, _, e, e'⟩ => funext fun i => CountGeneralPositionCondition.mulDivMulLeftMulNeZeroIffLeftEq ((B.sep x hx y hy).2 ⟨γ, hγ, e ▸ e'⟩) _ _⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne x hx)
  replace hj : C.θ 3 x j ≠ 0 := hj
  have e : ∀ i, C.θ 3 x i / C.θ 3 x j = C.θ 3 y i / C.θ 3 y j := fun i => (congrFun h (i, j)).symm
  have j0Impl : C.θ 3 y j ≠ 0 := fun z => by
    have := e j
    rw [div_self hj, z, div_zero] at this
    exact one_ne_zero this
  obtain ⟨γ, hγ, e'⟩ := (B.sep x hx y hy).1 ⟨C.θ 3 y j / C.θ 3 x j, div_ne_zero j0Impl hj, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, e, div_mul_cancel₀ _ j0Impl]⟩
  exact ⟨γ, hγ, x, rfl, e'⟩

theorem logLeLogHeight (m0 : modelInProof_2) (h : σ (C.ζ 3) = C.ζ 3) (hx : x ∈ D.X) (hy : y ∈ D.X) (e : rtImpl (C.θ 3 y) = fun i => σ (rtImpl (C.θ 3 x) i)) :
    ∃ u, C.SrcTgtCoreConditionToRData σ x y u := by
  obtain ⟨z, u, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 x hx
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (rangeIff_3 (C.wf _ _ _ _ m).2.1 hy).1 (e.trans (threePosDvdRflGt h m).symm)
  exact ⟨_, ((m0 D (linExpSym C) σ _ _ u m).2.2.1 γ hγ).1⟩

theorem mvPolynomialIffMatrix (cjImpl : LieValuationPrimesCondition_2) (m0 : modelInProof_2) (hK : K) (matrixInProof_26 : ValuationPrimesExpSymCondition) {S : EvenAevalIdentityValuationData} (matrixAddBoundGt : D.valuationPrimes b x) (hy : y ∈ D.submoduleSubmodule b x)
    (h : σ ((S.C D).ζ 3) = (S.C D).ζ 3) (m : (S.C D).SrcTgtCoreConditionToRData σ x x u) (hy' : y' ∈ D.X)
    (e : rtImpl ((S.C D).θ 3 y') = fun i => σ (rtImpl ((S.C D).θ 3 y) i)) : y' ∈ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule b x) := by
  obtain ⟨V, -, caImpl, fr, -, H⟩ := (cjImpl S D σ x x u m).2.2 b matrixAddBoundGt
  obtain ⟨u', wf, -⟩ := (m0 D (linExpSym (S.C D)) σ x x u m).1
  have c := ((hK D u u' wf b b (matrixInProof_26 D _ σ x u b m matrixAddBoundGt)).2.1 b V caImpl).1
  rw [inf_idem] at c
  have le : V ≤ b := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (fr ▸ (hK D u u' wf _ _ c).1))
  obtain ⟨z, hz, v, idealMvPolynomial, -⟩ := H y hy
  obtain ⟨γ, hγ, _, rfl, rfl⟩ := (rangeIff_3 hz.1 hy').1 (e.trans (threePosDvdRflGt h idealMvPolynomial).symm)
  exact ⟨γ, hγ, _, ⟨hz.1, submoduleIff_2.2 le hz.2⟩, rfl⟩
end MixedShimura.PosSubmoduleEquivTendstoLocallyData
