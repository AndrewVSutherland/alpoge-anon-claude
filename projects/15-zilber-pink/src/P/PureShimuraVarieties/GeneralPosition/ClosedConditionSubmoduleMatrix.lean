import P.PureShimuraVarieties.GeneralPosition.LeastSubfield
import P.PureShimuraVarieties.GeneralPosition.CardDimCondition
import P.PureShimuraVarieties.GeneralPosition.BaseRed
import P.PureShimuraVarieties.GeneralPosition.UnivPiFinset
import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubmoduleIffSubmodule
import P.PureShimuraVarieties.GeneralPosition.SchemeBranchSmoothCurveIntegralData

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IdealMvPolynomialCondition_12
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction Set
open SiegelModularVarieties.F (isHomogeneousIdentity)
variable {D : Dt} {U V W : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ}

def SubalgebraFinrankCondition_5 (S : EvenAevalIdentityValuationData) (D : Dt) : Prop := ∃ c : ℕ, ∀ y k, (S.C D).subalgebraInProof k y → D.FiniteDimensionalStarCondition y → ∃ N, D.EncArrTopEncData y N ∧ N ≤ (finrank ℚ k + 2) ^ c

theorem submoduleBound_27 (h : D.SubSubmoduleCondition U y) (h' : D.SubSubmoduleCondition V y) (l : V ≤ U) (m : D.minpolyIdentity U y ≤ D.minpolyIdentity V y) : submoduleInProof_2 U ⊓ D.pp y ≤ submoduleInProof_2 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleIff_2.2 l)) (by rw [finrankEqMinpolyIdentity h, finrankEqMinpolyIdentity h']; omega)).ge.trans inf_le_left
theorem vLeMatrix (h : D.SubSubmoduleCondition U y) (t : D.valuationPrimes V y) (l : V ≤ U) (m : D.minpolyIdentity U y ≤ D.minpolyIdentity V y) : V ≤ matrixInProof_96 D U V := by
  have p := submoduleBound_27 h t.1 l m
  have i : ∀ v, v ∈ matrixInProof_96 D U V ↔ ∀ u ∈ U, ad D.L ℚ u *ᵥ v ∈ V := fun v => by simp [matrixInProof_96, Submodule.mem_iInf]
  refine (t.2 (V ⊓ matrixInProof_96 D U V) (fun a a1 b b1Impl => ⟨t.1.2.1 a a1.1 b b1Impl.1, (i _).2 fun u c => ?_⟩) fun w a =>
    submoduleIdentity_4.ge ⟨a.1, toRMemSubmodule.2 fun φ => (i _).2 fun u c => ?_⟩).trans inf_le_right
  · rw [arithmeticEqMvPolynomial]
    exact add_mem (t.1.2.1 _ ((i a).1 a1.2 u c) b b1Impl.1) (t.1.2.1 a a1.1 _ ((i b).1 b1Impl.2 u c))
  · rw [← matrixIdentity_24, ← matrixIdentity_12]
    have n := wMembership h.2.2 _ (h.2.2 u c)
    obtain ⟨a1, w, rfl : ad D.L ℝ y *ᵥ w = _⟩ := a
    have z : ad D.L ℝ (isAdicCompleteIdeal u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ isAdicCompleteIdeal u) *ᵥ y = 0 := by
      rw [mulVecDotProductEq, mulVec_add, mulVecLinApplyMulVecMulVecEq h.1 (x := ad D.L ℝ y *ᵥ isAdicCompleteIdeal u) ⟨_, rfl⟩, add_neg_cancel, neg_zero]
    have j := arithmeticEqMvPolynomial (L := D.L) (isAdicCompleteIdeal u + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ isAdicCompleteIdeal u) y w
    rw [z, valueEqZero, zero_mulVec, zero_add] at j
    have k := p ⟨lieSub_2 h.2.1 _ (add_mem (submoduleMembership c) n) _ (submoduleIff_2.2 l a1), _, j.symm⟩
    rw [Lie.colIdentity, addIdentity_2, add_mulVec] at k
    exact toRMemSubmodule.1 ((add_mem_cancel_right (lieSub_2 t.1.2.1 _ (p ⟨n, _, rfl⟩) _ a1)).1 k) φ
theorem wLeV (addBound_3 : F.LieSubmoduleCondition) (h : D.SubSubmoduleCondition U y) (t : D.valuationPrimes V y) (l : V ≤ U) (m : D.minpolyIdentity U y ≤ D.minpolyIdentity V y) (h' : D.SubSubmoduleCondition U x)
    (t' : D.valuationPrimes W x) (l' : W ≤ U) : W ≤ V := by
  have ir := submoduleMembership_3 (L := D.L) (U := U) (V := V) (W := submoduleInProof_2 V) fun u a v b =>
    submoduleMembership ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (vLeMatrix h t l m b) u) a)
  have n : D.SubSubmoduleCondition V x := ⟨h'.1, t.1.2.1, fun v b => by
    obtain ⟨a, a1, a2⟩ := (addBound_3 D U x h').2.2.1
    have := submoduleIff_4.1 a2 _ (submoduleMembership (l b))
    rw [mulVecDotProductEq, neg_eq_zero, subIdentity, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (submoduleMembership b)⟩
  exact t'.2 V t.1.2.1 ((inf_le_inf_right _ (submoduleIff_2.2 l')).trans (submoduleBound_27 h' n l ((minpolyIdentityBound_2 h h'.1).trans (m.trans (minpolyIdentityBound_2 n h.1)))))
theorem arithmeticActionIdentity_20 {Γ : Subgroup (memPts D.n)} {γ} (g : γ ∈ Γ) (S : Set (MatrixMvPolynomialCondition D.n ℝ)) : fixedFieldMemIcc Γ (arithmeticAction γ '' S) = fixedFieldMemIcc Γ S := Subset.antisymm
  (by rintro _ ⟨δ, a, _, ⟨z, b, rfl⟩, rfl⟩; exact ⟨δ * γ, mul_mem a g, z, b, (TorCondition.arithmeticActionIdentity _ _ _).symm⟩)
  (by rintro _ ⟨δ, a, z, b, rfl⟩; exact ⟨δ * γ⁻¹, mul_mem a (inv_mem g), _, ⟨z, b, rfl⟩, by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right]⟩)
theorem fMembership_7 {Γ : Subgroup (memPts D.n)} {γ} (g : γ ∈ Γ) {S : Set (MatrixMvPolynomialCondition D.n ℝ)} (h : x ∈ fixedFieldMemIcc Γ S) : arithmeticAction γ x ∈ fixedFieldMemIcc Γ S :=
  let ⟨δ, a, z, b, e⟩ := h; ⟨γ * δ, mul_mem g a, z, b, by rw [TorCondition.arithmeticActionIdentity, e]⟩
theorem normBoundInProof_59 (lv : F.CanonicalHeightsImpl) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (h : D.SubSubmoduleCondition U y) (a : x ∈ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y)) : ∃ V, D.SubSubmoduleCondition V x ∧
    fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule V x) = fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y) ∧ (D.valuationPrimes U y → D.valuationPrimes V x) ∧ ∀ N, D.MatrixSubmoduleCondition U N → D.MatrixSubmoduleCondition V N := by
  obtain ⟨γ, g, z, b, rfl⟩ := a
  have auImpl := (((lv D 3).1 γ).1 g).1
  obtain ⟨c1, c2, -⟩ := TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction auImpl (subAddCancelAddMulVec h b)
  refine ⟨_, c1, by rw [← c2, arithmeticActionIdentity_20 g, TorCondition.matrixIdentity_28 b.2], fun t => ?_, fun N => TorCondition.mulVecLinInProof auImpl⟩
  have := (mulVecLinArithmeticAction D D _ U z ((lv D 3).2 γ auImpl) (subAddCancelAddMulVec h b)).2.2.2.2 (((dimInProof_2 D U y).2 t).1 z b)
  rwa [TorCondition.matrixEqArithmeticAction] at this
theorem submoduleIffEqBotIff {t} (h : D.SubSubmoduleCondition U y) (a : D.IntegralIdentityLogCondition V y) (l : U ≤ V) (m : D.minpolyIdentity V y ≤ D.minpolyIdentity U y) (p : IntermediateFieldMatrixSubmoduleData D U t y) : D.FiniteDimensionalStarCondition y := by
  refine (submoduleIff_57 h.1).2 (eq_bot_iff.2 fun w b => neg_eq_zero.1 ?_)
  have c := (CountGeneralPositionCondition.cenIff_2 h.1).2 (p.2 _ p.1 (valueEqZero_5 _))
  have : ad D.L ℝ y *ᵥ w = 0 := wMembership (W := ⊥) (U := U ⊓ D.subDep y) (fun z e => p.2 z e.1 (cenIff.1 c z e.2)) w
    (submoduleIdentity_4.ge ⟨submoduleBound_27 (submoduleSpanInduction a) h l m ⟨submoduleIff_2.2 (sInf_le a.2) b.1, b.2⟩, b.1⟩)
  rw [← mulVecLinApplyMulVecMulVecEq h.1 b.2, this, mulVec_zero]

theorem subalgebraLeFinrank_2 (re : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (m0 : modelInProof_2) (pt : SubmoduleSubmoduleCondition_2) (t1 : LieCastCondition) (t2 : T2Impl) (t3Impl : SpanBoundArithmeticActionCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (C : D.BaseBaseIsAlgebraicYData) (X : ℕ) :
    ∃ c : ℕ, ∀ y₀ k, C.subalgebraInProof k y₀ → ∃ γ ∈ D.subMembership 3, ∀ U, D.valuationPrimes U (arithmeticAction γ y₀) → D.MatrixSubmoduleCondition U X → ∃ y₁ ∈ D.submoduleSubmodule U (arithmeticAction γ y₀), ∃ t k₁,
      IntermediateFieldMatrixSubmoduleData D U t y₁ ∧ C.subalgebraInProof k₁ y₁ ∧ finrank ℚ k₁ ≤ finrank ℚ k * c := by
  classical
  obtain ⟨c, PP, c0, re⟩ := re D
  choose A leCiSupBddAboveRangeLe using fun P => leCiSupBddAboveRangeLe D P c c0
  choose κ t3Impl using fun P P' => t3Impl D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := CountGeneralPositionCondition.existsEqOfNatOfZeroLeSumNonneg D t
  refine ⟨PP.sup fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P', fun y₀ k hk => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk.1
  replace hk := (univPiFinset D _ k y₀ hk).1 γ hγ
  refine ⟨γ, hγ, fun U tiImpl de => ?_⟩
  generalize arithmeticAction γ y₀ = y at *
  obtain ⟨v, hvImpl, idealSpan⟩ := leCiSupBddAboveRangeLe P U y X hr tiImpl.1 de
  obtain ⟨y₁, w, fullEqSingle⟩ := t1 D t U y X v pt tiImpl.1 ⟨de.1, idealSpan⟩
  choose Q countableAlgebraicNumbers hQ using fun P' => t3Impl P P' y U X (B * ⌈A P * X ^ 2⌉₊ ^ 2) hr tiImpl de
  have tr := hB v ⌈A P * X ^ 2⌉₊ fun p q => by exact_mod_cast (hvImpl p q).trans (Nat.le_ceil _)
  obtain ⟨k₁, i₁, d₁⟩ := (univPiFinset D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (univPiFinset D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, a4Impl⟩ := t2 D _ σ y u U _ y₁ mk tiImpl w fullEqSingle
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (a4Impl ▸ tr) r'⟩, _,
      ((m0 D (linExpSym C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  exact ⟨y₁, w, _, k₁, fullEqSingle, i₁, d₁.trans (Nat.mul_le_mul_left _ ((Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun P' _ => countableAlgebraicNumbers P')).trans (Finset.le_sup 
      (f := fun P => ∑ P' ∈ PP, (X + B * ⌈A P * X ^ 2⌉₊ ^ 2 + 2) ^ κ P P') hP)))⟩
theorem powBoundInProof_11 {a b d e : ℕ} (d0 : 0 < d) (c : ℕ) : (a * d ^ e + b) ^ c ≤ (a + b) ^ c * d ^ (e * c) := by
  rw [pow_mul, ← mul_pow, add_mul]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos d0 e)) _) c

def ClosedConditionSubmoduleMatrix (S : EvenAevalIdentityValuationData) (D : Dt) : Prop := ∀ V, SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity ((S.C D).θ 3)) V → {Q | PrimrecConstCondition D.subMembershipSubalgebra V Q}.Finite
theorem baseThreePos_3 (n1 : SiegelModularVarieties.F.submoduleMatrix) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (p3Impl : SiegelModularVarieties.F.subIff) (a0 : ModelSpecCondition_7) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition)
    (dimInProof_2 : F.LieValuationPrimesCondition) (dimInProof_5 : F.LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (lieClosure : F.LieClosureCondition) (fkImpl : F.IsCompactRelBoundCondition) (t0 : F.LieArithmeticActionCondition) (re : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (al : CharZeroFamCondition)
    (rangeLeStar : NumberFieldSubmoduleCondition) (sc : IsDomainFiniteTypeCondition) (finsuppStrictBound : G.BaseConditionSubmoduleCondition) (ge : G.IdealMvPolynomialCondition_8) (m0 : modelInProof_2) (pt : SubmoduleSubmoduleCondition_2) (t1 : LieCastCondition) (t2 : T2Impl) (t3Impl : SpanBoundArithmeticActionCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (ltOfLeOfNeSubAddCancel : PrimesIntegralIdentityCondition)
    (powBoundInProof_10 : PrimesSubCondition) (S : EvenAevalIdentityValuationData) (ofRealIdentity : SubalgebraFinrankCondition_5 S D) : ClosedConditionSubmoduleMatrix S D := fun V v => by
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨s1, s2⟩ := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  replace al := al D 3 _ _ _ three_pos dvd_rfl B
  obtain ⟨𝒰, f, ge⟩ := ge D 3 _ _ _ three_pos dvd_rfl B V v
  have f' := f.biUnion (t := fun U => {W | ∃ y, D.SubSubmoduleCondition U y ∧ W ≤ U ∧ D.valuationPrimes W y ∧ D.minpolyIdentity U y ≤ D.minpolyIdentity W y}) fun U _ =>
    Set.Subsingleton.finite fun W ⟨x, a1, a2, a3, a4Impl⟩ W' ⟨y, b1Impl, b2Impl, b3Impl, b4Impl⟩ =>
      (wLeV addBound_3 b1Impl b3Impl b2Impl b4Impl a1 a3 a2).antisymm (wLeV addBound_3 a1 a3 a2 a4Impl b1Impl b3Impl b2Impl)
  choose! X hX using fun (W : CoeffConstantZeroCondition D.n) (h : ∃ y, D.SubSubmoduleCondition W y) => (addBound_3 D W _ h.choose_spec).1
  choose c pd using subalgebraLeFinrank_2 re leCiSupBddAboveRangeLe m0 pt t1 t2 t3Impl univPiFinset (S.C D)
  obtain ⟨M, hM⟩ := (f'.image fun W => X W + c (X W)).bddAbove
  obtain ⟨e, fl⟩ := CountGeneralPositionCondition.detIdentity_2 (κ := Fin ((S.C D).r 3)) hζ
  obtain ⟨c₁, ofRealIdentity⟩ := ofRealIdentity
  obtain ⟨c₂, powBoundInProof_10⟩ := powBoundInProof_10 D
  refine a0 _ _ _ _ _ _ _ _ _ B.model (sc S D) (rangeLeStar D _ _ _ B) V v.1
    ⟨((e * M + 2) ^ c₁ + (M + 2)) ^ c₂, 1 * c₁ * c₂, fun Q q d x hx g => ?_⟩
  obtain ⟨U₂, y₂, hThreePos, e₂⟩ := (s1 Q).1 q.1.1
  have ws : G.submoduleInProof_61 D 3 Q := ⟨U₂, y₂, submoduleSpanInduction hThreePos, e₂⟩
  obtain ⟨U, u, y, n, i⟩ := ge Q (sInfDim n1 (kroneckerMapEqTrace _ _ _ _ _ B.model).1 (finsuppStrictBound D 3 _ _ _ three_pos dvd_rfl B).1 ⟨⟨ws, q.1.2⟩, by
    rintro _ ⟨⟨U, y, n, rfl⟩, t⟩ l
    obtain ⟨z, z1Impl, z2Impl⟩ := closure_nonempty_iff.1 ⟨_, (lieClosure D).2.2 U₂ y₂ hThreePos⟩
    obtain ⟨W, n', e', -⟩ := normBoundInProof_59 lv dimInProof_2 mulVecLinArithmeticAction n (l (e₂.ge (TorCondition.xInclusion _ _ z1Impl)))
    obtain ⟨k1Impl, k2Impl⟩ := (dimInProof_5 D W z).2 n'
    rw [((lieClosure D).2.1 z z1Impl.1).1 z2Impl] at k2Impl
    exact q.2 ⟨(s1 _).2 ⟨_, z, k1Impl, by rw [← e', ((dimInProof_3 D W z n').2.1 _ (submoduleSpanInduction k1Impl) fun w a =>
      ⟨a.1, submoduleIff_2.2 le_sup_left a.2⟩).2   (by omega)]⟩, t⟩ l⟩)
  obtain ⟨W, w1Impl, w2Impl, submoduleExpSym⟩ := (dimInProof_2 D U y).1 n
  have eQImpl : Q = fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule W y) := submoduleExpSym ▸ i.1.2.antisymm (i.2 ⟨ws, subset_rfl⟩)
  have hm : X W + c (X W) ≤ M := hM ⟨W, mem_biUnion u ⟨y, n, w1Impl, w2Impl, ((dimInProof_3 D U y n).2.1 W w2Impl.1 submoduleExpSym.ge).1⟩, rfl⟩
  obtain ⟨d0, k, k1Impl, k2Impl, k3, derivationMvPolynomial⟩ := fl d _ g
  obtain ⟨γ, hγ, pd⟩ := pd (X W) x k ⟨(SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 v.1).1 (q.1.2 hx), k1Impl, k2Impl, k3⟩
  obtain ⟨W', n', e', tiImpl, de⟩ := normBoundInProof_59 lv dimInProof_2 mulVecLinArithmeticAction w2Impl.1 (fMembership_7 hγ (eQImpl.le hx))
  replace tiImpl := tiImpl w2Impl
  replace de := de _ (hX W ⟨y, w2Impl.1⟩)
  obtain ⟨y₁, a1, t, k₁, a2, a3, a4Impl⟩ := pd W' tiImpl de
  generalize arithmeticAction γ x = x' at *
  rw [← eQImpl] at e'
  obtain ⟨δ, hδ, constantCoeffEqAdd⟩ := (fkImpl D U₂ y₂ (submoduleSpanInduction hThreePos)).2 3 W' x' n' ((TorCondition.xInclusion _ _).trans (e'.trans e₂).le)
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction (((lv D 3).1 δ).1 hδ).1 (submoduleSpanInduction hThreePos)
  rw [b2Impl] at constantCoeffEqAdd
  have le := ((dimInProof_2 D W' x').2 tiImpl).2.2 _ _ b1Impl constantCoeffEqAdd
  have hSubmoduleSubmoduleIdentity_9 := fun z (a : z ∈ D.submoduleSubmodule W' x') => ((dimInProof_5 D _ _).1 ⟨b1Impl.1, b1Impl.2.1, TorCondition.arithmeticActionMemSubmodule hThreePos.2.2⟩).1 z (constantCoeffEqAdd a)
  have m₃ := fun z (a : z ∈ D.submoduleSubmodule W' x') => (((dimInProof_3 D _ _ b1Impl).1 z (constantCoeffEqAdd a)).2.trans b3Impl).trans (al _ _ (submoduleSpanInduction hThreePos)).2.symm
  rw [← e₂] at m₃
  obtain ⟨N₁, c1, c2⟩ := ofRealIdentity y₁ k₁ a3 (submoduleIffEqBotIff (subAddCancelAddMulVec n' a1) (hSubmoduleSubmoduleIdentity_9 _ a1) le (by
    rw [m₃ _ a1, ((dimInProof_3 D _ _ n').1 _ a1).2, ← (al _ _ n').2, e']) a2)
  obtain ⟨p, p1, -, p2⟩ := gen p2 p3Impl B.model (sc S D) rNeEval q.1.1
  obtain ⟨β, hβ, p₀, p3Impl, rfl⟩ := e'.ge p1
  have e₀ : D.lieMvPolynomial p₀ = Q := ((s2 p₀ p3Impl.1).1.2 ⟨q.1.1, e'.le (TorCondition.xInclusion _ _ p3Impl)⟩).antisymm (p2.ge.trans
    ((s2 _ ((SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 v.1).1 (q.1.2 p1))).1.2 ⟨(s2 p₀ p3Impl.1).1.1.1, fMembership_7 hβ (s2 p₀ p3Impl.1).1.1.2⟩))
  obtain ⟨N, c3Impl, ofNatCond⟩ := powBoundInProof_10 W' p₀ y₁ _ N₁ (subAddCancelAddMulVec n' p3Impl) ((((dimInProof_2 D W' x').2 tiImpl).1 p₀ p3Impl).2 _ (subDep_2 p3Impl.1).2.1
    ((inf_le_inf_right _ (submoduleIff_2.2 le)).trans (submoduleBound_27 (submoduleSpanInduction (hSubmoduleSubmoduleIdentity_9 _ p3Impl)) (submoduleSpanInduction (subDep_2 p3Impl.1)) (sInf_le (hSubmoduleSubmoduleIdentity_9 _ p3Impl).2)
      (by rw [m₃ _ p3Impl, ← e₀]; exact (s2 p₀ p3Impl.1).2.1.le)))) ((TorCondition.matrixIdentity_28 p3Impl.2).ge a1) de c1
  refine ⟨N, ofNatCond.trans (le_trans (Nat.pow_le_pow_left ?_ _) (powBoundInProof_11 d0 c₂)),
    e₀ ▸ ((s2 p₀ p3Impl.1).2.2 N).2 (((ltOfLeOfNeSubAddCancel D).2 p₀ p3Impl.1).2 N c3Impl).2⟩
  have : N₁ ≤ (e * M + 2) ^ c₁ * d ^ (1 * c₁) := c2.trans (le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (a4Impl.trans
    ((Nat.mul_le_mul derivationMvPolynomial (show _ ≤ M by omega)).trans_eq (by ring))) 2) _) (powBoundInProof_11 d0 c₁))
  omega

open mvPolynomialInProof_2 in
theorem subMembership (n1 : SiegelModularVarieties.F.submoduleMatrix) (aLePow : SiegelModularVarieties.F.SubgroupClosedCondition) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (lv : F.CanonicalHeightsImpl) (subringInProof_18 : CharZeroFamCondition_2) (ixImpl : OneCardCondition) (ho : CastGtContinuousOnCondition) (psImpl : SubMembershipClosedCondition)
    (fr : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (sp : mvPolynomialInProof_2.SubringCharZeroCondition_3) (isUnitEqMul : InlIdentityUnivCondition) (S : EvenAevalIdentityValuationData) (h : ∀ D, ClosedConditionSubmoduleMatrix S D) : CardDimCondition := by
  suffices k : ∀ (D : Dt) Γ, DimCondition D.L D.y₀ Γ → ∀ V, Subvariety D.L D.y₀ Γ V → {Q | PrimrecConstCondition (Special D.L D.y₀ Γ) V Q}.Finite ∧
      ∀ T, Special D.L D.y₀ Γ T → T ⊆ V → ∃ Q, PrimrecConstCondition (Special D.L D.y₀ Γ) V Q ∧ T ⊆ Q from
    fun n L J Γ m ar => ⟨isUnitEqMul n L J Γ m ar, k ⟨n, L, J, m⟩ Γ ar⟩
  intro D Γ ar V v
  obtain ⟨Λ, g1, expLeNorm, le, ltAckRightAck, nm, c, c', n0, n', -, sp, e⟩ := evalEqPow (D := D) n1 kroneckerMapEqTrace p2 lv subringInProof_18 ixImpl ho psImpl fr sp
    ((S.C D).base 3 three_pos dvd_rfl).1 ar
  have s : ∀ Q, Special D.L D.y₀ Λ Q → SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Λ) Q := by
    rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
    obtain ⟨k1Impl, k2Impl⟩ := submoduleSubmoduleIdentity (D := D) ⟨b.1, a, b.2⟩
    exact (congrArg (fun W => SiegelModularVarieties.F.Subvariety D.X (coeffEqSign D Λ) (fixedFieldMemIcc Λ W)) k2Impl).mpr (sp U x k1Impl)
  have s2 : ∀ Q, Special D.L D.y₀ Γ Q ↔ ∃ T, Special D.L D.y₀ Λ T ∧ Q = SiegelModularVarieties.F.inrBound (fun γ : Γ => arithmeticAction γ.1) ⊤ T := fun Q => by
    simpa only [topIdentity_2 (D := D)] using isSymmPowBound (D := D) le Q
  have n2Impl := (aLePow _ _ (fun γ : Γ => arithmeticAction γ.1) ⊤ D.X (coeffEqSign D Λ) (coeffEqSign D Γ) _ (fun Q => ∃ T, _ ∧ Q = _) n' c'.act c'.arrGt c'.cl
    (fun T t γ g => SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedCondition_2 c'.act c'.arrGt g t) (fun _ => Iff.rfl)
    ⟨fun _ t => t, fun W w => ⟨W, ⟨w, subset_rfl⟩, fun _ t => t.2⟩⟩).1
  refine ⟨imageInrBound n1 n' c' s s2 (closedConditionWInclusion n1 n' c s
    (fun Q => by simpa only [topIdentity_2 (D := D)] using isSymmPowBound (D := D) ltAckRightAck Q) n0 ?_ (h D)) (e ▸ v.1), fun T => valuationBoundDistinct n1 n2Impl fun Q q => ?_⟩
  · rintro _ ⟨U, a, b, rfl⟩ γ
    obtain ⟨U', a', e⟩ := subIdentity_15 (D := D) lv (expLeNorm γ.2) a
    exact ⟨U', a', e ▸ b.image _, (subgroupIdentity_2 nm (expLeNorm γ.2) _).trans (congrArg _ e)⟩
  · obtain ⟨T, t, rfl⟩ := (s2 Q).1 q
    exact c'.intermediateFieldGt (s T t)
end PureShimura.IdealMvPolynomialCondition_12
