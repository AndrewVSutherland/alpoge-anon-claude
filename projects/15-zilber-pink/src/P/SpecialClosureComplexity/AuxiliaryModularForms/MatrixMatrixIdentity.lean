import P.SpecialClosureComplexity.AuxiliaryModularForms.SumCongrDotProductSmulEq
import P.SpecialClosureComplexity.AuxiliaryModularForms.MulVecMulVecCommuteOfMemAdjoinOfForallMemCommute
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubringMvPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module PureShimura.AdelicGaloisAction IsUltrametricDist Filter Topology
open PureShimura.E.IsRegularIsAdicCompleteCondition hiding algebraMapIdentity_2 mapMatrixIdentity
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition
open W (PrimeMatrixCondition aevalIff_2 IsStarProjectionCondition)
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open Algebra (adjoin)
section
variable {l : ℕ} [Fact l.Prime] {D₀ D : Dt} {ι : submoduleInProof_31 D₀ D} {C : D₀.BaseBaseIsAlgebraicYData} {k : snocLast} {y : MatrixMvPolynomialCondition D₀.n ℝ} {g : FlipCondition D₀.n ℚ_[l]}
theorem submoduleMemAdjoin (logLeNatAbs : EncArrCondition) (n : ∀ u, DualCondition C k y u → expSym (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ subfieldOneMem l C k y) :
    ∃ a, submoduleInProof_23 D₀.L g a ∧ g ∈ adjoin ℚ_[l] {ad D₀.L ℚ_[l] a} :=
  let ⟨⟨a, p⟩, q⟩ := logLeNatAbs _ D₀.L l g ⟨_, D₀.mem⟩ (adjugateMatrix_3 m)
  ⟨a, p, (q a p).2.2 (unitMapOne (j := 0) (normBoundInProof_37 (fun u v => ⟨_, mvPolynomialPolynomial 2, dvd_rfl, n u v⟩) m))⟩
theorem existsIntermediateFieldSubgroup (x : submoduleZModEqCol ι) {u : IsHomogeneousAevalCondition D₀.n l} (a : u ∈ intermediateFieldInProof_13 l D₀.L ⊓ subgroupInProof_24 l D₀.L) : ∃ u' ∈ intermediateFieldInProof_13 l D.L ⊓ subgroupInProof_24 l D.L, u'.1 = x.ex _ u.1 :=
  let ⟨u', p, q⟩ := gIdentity_16 (x.adjugateMatrix_5 a.2.2 (intermediateFieldIffAdjugateMatrix.1 a.1))
  ⟨u', ⟨p, p.1, q ▸ x.injMatrixMem a.2.2⟩, q⟩
theorem gIdentity_48 (a : adjugateMatrix D₀.L g) (b : ProjectiveVarietiesCondition_3 D₀ g) : ∃ u ∈ intermediateFieldInProof_13 l D₀.L ⊓ subgroupInProof_24 l D₀.L, u.1 = g :=
  let ⟨u, p, q⟩ := gIdentity_16 a
  ⟨u, ⟨p, p.1, q ▸ evalIff_10.1 b⟩, q⟩
theorem commuteCanonicalHeights (logLeNatAbs : EncArrCondition) (t1 : CoreConditionSpanInsertCondition) (x : submoduleZModEqCol ι) {𝔱} (a : D₀.IntegralIdentityLogCondition 𝔱 y) (c : D₀.cenImpl 𝔱 = 𝔱) {t : FlipCondition D.n ℚ} (h : MvPolynomialIsHomogeneousCondition D.L t)
    (f : ∀ a ∈ 𝔱, t *ᵥ ι *ᵥ a = ι *ᵥ a) (n : ∀ u, DualCondition C k y u → expSym (l ^ 2) (u (l ^ 2)) 1) (m : g ∈ subfieldOneMem l C k y) :
    Commute (x.ex _ g) (canonicalHeights_3 t) := by
  obtain ⟨b, p, q⟩ := submoduleMemAdjoin logLeNatAbs n m
  have u := yMemSubmodule_4 (U := 𝔱) (y := b) fun s v => LT.A.K.valueEqZero_82 (valueEqZero_136 p (expConditionConstEq t1 m (submoduleIffSubmoduleMembershipMem c a.2.2) v))
  rw [c] at u
  have e : canonicalHeights_3 t *ᵥ mvPolynomialInProof_5 ℚ_[l] ι *ᵥ b = mvPolynomialInProof_5 ℚ_[l] ι *ᵥ b := (Submodule.span_le (p := LinearMap.eqLocus ((mvPolynomialInProof_5 ℚ_[l] t).mulVecLin ∘ₗ
    (mvPolynomialInProof_5 ℚ_[l] ι).mulVecLin) (mvPolynomialInProof_5 ℚ_[l] ι).mulVecLin)).2 (Set.image_subset_iff.2 fun s v => show mvPolynomialInProof_5 ℚ_[l] t *ᵥ mvPolynomialInProof_5 ℚ_[l] ι *ᵥ subIffIdeal _ s = mvPolynomialInProof_5 ℚ_[l] ι *ᵥ subIffIdeal _ s by
      rw [mvPolynomialIdentity_22, mvPolynomialIdentity_22, f s v]) u
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute (x.adjoinMembership_13 q) ((mapMatrixInProof_3 (Rat.castHom ℚ_[l]) h _).trans
    (congrArg (ad D.L _ · * _) e))).symm
theorem primrecGtFactorial {n : ℕ} {L : LieLattice n} {γ w g g₀ W : IsHomogeneousAevalCondition n l} {r : ℝ} (a : g ∈ intermediateFieldInProof_13 l L) (b : g₀ ∈ intermediateFieldInProof_13 l L) (c : w ∈ intermediateFieldInProof_13 l L) (d : W ∈ intermediateFieldInProof_13 l L)
    (p : ‖g.1 * γ.1 - g₀.1‖ ≤ r) (q : ‖W.1 - w.1‖ ≤ r) : ‖(γ * w * (g⁻¹ * W * (w⁻¹ * (g₀ * w)))⁻¹).1 - 1‖ ≤ r := by
  have k := inv_mem (mul_mem (mul_mem (inv_mem a) d) (mul_mem (inv_mem c) (mul_mem b c)))
  have e : (γ * w).1 - (g⁻¹ * W * (w⁻¹ * (g₀ * w))).1 = g⁻¹.1 * ((g.1 * γ.1 - g₀.1) * w.1 - (W.1 - w.1) * (w⁻¹ * (g₀ * w)).1) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv_cancel_left]
    abel
  rw [Units.val_mul, ← (g⁻¹ * W * (w⁻¹ * (g₀ * w))).mul_inv, ← sub_mul, e]
  refine (finrankEqProd k.2.1 _).trans ((nlImpl a.2.2 _).trans (triImpl (b := 0) ?_ ?_))
  · rw [sub_zero]; exact (finrankEqProd c.2.1 _).trans p
  · rw [zero_sub, norm_neg]; exact (finrankEqProd (mul_mem (inv_mem c) (mul_mem b c)).2.1 _).trans q
end

set_option maxHeartbeats 1000000 in
theorem matrixMatrixIdentity_6 (valuationLePow : GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (sp : MvPolynomialSubgroupCondition) (primeInProof : YUCondition) (t1 : CoreConditionSpanInsertCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (m0 : modelInProof_2)
    (mulBoundInProof : E.DerivationCondition) (ul : PrimeCoprimeCondition) (isMaximalIffAlgebraMap : MapsToBallCondition) (logLeFinrank : BinaryPolynomialTopCondition) (logLeNatAbs : EncArrCondition) (subInProof_11 : SubalgebraExpSymCondition) (differentiableOnIdentity : AdicIndexBounds.SubalgebraSubMembershipCondition) {S : EvenAevalIdentityValuationData} (w2Impl : InvariantKernel.EtaleCoordinatesCondition S) (hm : SubalgebraFinrankCondition_2 S) :
    LieSubCoprimeCondition S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st D ι ε t W' 𝔥 𝔰 h Z M powerSeriesCardLe _ maxLeMaxRightMap matrixInProof_8 matrixIdentity_5
  classical
  obtain ⟨⟨smImpl, ⟨Y, toAffinePoint⟩, pl, aevalEqSpan⟩, ⟨ht, addBoundMinpolyIdentity, lt, finiteTypeEqSpec, hAppLEIdentity, lw', submoduleInProof_59⟩, ⟨⟨ε', inrAevalIff, elimIdentity_3, hSecLie⟩, hLwSubmodule, hLwSubmodule_2⟩, baseSuppIdentity, fs, z1Impl, -, powMemAddSubmonoid, tendstoGtCoeff⟩ := powerSeriesCardLe
  obtain ⟨matrixInProof_30⟩ := submoduleMemSpanSet toAffinePoint aevalEqSpan
  have hι : D₀.Hom D ι := ⟨toAffinePoint.2.2.1, toAffinePoint.2.2.2.1⟩
  obtain ⟨W, kw, rfl⟩ := gIdentity_48 (adjugateMatrix_4 st) (fderivExpSym tendstoGtAtTop_2 st)
  obtain ⟨W', -, rfl⟩ := gIdentity_16 hAppLEIdentity
  have eW : matrixInProof_30.ex _ W.1 = W'.1 := matrixInProof_30.expIdentity_7 kw.2.2 (evalIff_10.1 lw') submoduleInProof_59
  obtain ⟨t, rfl⟩ := addBoundMinpolyIdentity.isUnit
  rw [show W'.1 * canonicalHeights_3 t.1 * W'.1⁻¹ = (W' * AdicIndexBounds.existsCastSubmatrix l t * W'⁻¹).1 by rw [← coe_units_inv]; rfl] at hLwSubmodule hLwSubmodule_2 fs
  have cardLeIntermediateField : t ∈ AdicIndexBounds.Q D := qParamIff ht (mulIff_10.2 fun ω u => Matrix.map_injective (Rat.cast_injective (α := ℚ_[l]))
    ((mvPolynomialIdentity_15 _ _).trans ((lt ω u).trans (mvPolynomialIdentity_15 _ _).symm)))
  have hw : W' ∈ subgroupInProof_24 l D.L := ⟨hAppLEIdentity.1.2, evalIff_10.1 lw'⟩
  have hT := mul_mem (mul_mem hw (subgroupMembership_3 cardLeIntermediateField)) (inv_mem hw)
  have hIsOfFinOrderEqBy : IsOfFinOrder (W' * AdicIndexBounds.existsCastSubmatrix l t * W'⁻¹).1 := by
    obtain ⟨N, inlInr_2, e⟩ := isOfFinOrder_iff_pow_eq_one.1 addBoundMinpolyIdentity
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, inlInr_2, ?_⟩
    rw [← Units.val_pow_eq_pow_val, conj_pow, ← map_pow, show t ^ N = 1 from Units.ext e, map_one, mul_one, mul_inv_cancel, Units.val_one]
  have t0 : t ≠ 1 := fun z => hLwSubmodule_2.elim fun a u => u (by simp [z])
  obtain ⟨d, dt⟩ : ∃ d, MvPolynomialIsHomogeneousCondition_2 d t.1 := let ⟨d, A, B, p, q⟩ := existsElimInl_2 t.1 t.1⁻¹
    ⟨d, p, ((isUnit_iff_isUnit_det _).1 t.isUnit).ne_zero, A, B, q⟩
  obtain ⟨isIntegralZMod, ixImpl, axImpl, addBound_2⟩ := st.pt
  obtain ⟨k₁, k1Impl, i1Impl, n1⟩ := subInProof_11 D₀ _ k y _ isIntegralZMod (mvPolynomialPolynomial (l := l) 2)
  obtain ⟨k₂, k2Impl, i2Impl, n2Impl⟩ := subInProof_11 D₀ _ k₁ x _ (valuationLeOne_6 ixImpl k1Impl i1Impl.2.1) (mvPolynomialPolynomial (l := l) 2)
  obtain ⟨η, hη⟩ := existsNeIffBase (valuationLeOne_6 i1Impl k2Impl i2Impl.2.1)
  obtain ⟨k', k3, -, i3Impl, -⟩ := (hm D₀ D ι hι).choose_spec y k₂ η (valuationLeOne_6 i1Impl k2Impl i2Impl.2.1) hη
  have kkImpl := k1Impl.trans (k2Impl.trans k3)
  refine ⟨k', kkImpl, i3Impl, fun c X₀ => ?_⟩
  have notBallCountable := ExistsSubsetImageFiniteAndNonsingTheory.notBallCountable sp smImpl
  have hOutIdentity := (Fact.out : l.Prime).two_le
  have lieSubalgebraLieSpan : ∀ β ∈ subfieldInProof_2 D l M, β ∈ isHomogeneousMemAlgebraMap D.L ℚ := fun β u => mulIff_10.2 (ul D l M Fact.out maxLeMaxRightMap matrixInProof_8 β u)
  have hAddEqAddMul := mvPolynomialIff_2.2 pl.1.2.1
  have c' := mvPolynomialIff_2.2 inrAevalIff.1.2.1
  have b' := (ExistsSubsetImageFiniteAndNonsingTheory.normIff_8 one_pos.le).1 inrAevalIff.2
  have hLowIff : ∀ a ∈ 𝔥, ε' *ᵥ a = a := fun a u =>
    (linearMapIff_2 inrAevalIff.1.1).1 ((hSecLie.trans_le ((Submodule.span_le (p := LinearMap.range ε'.mulVecLin)).2 fun _ ⟨_, _, _, _, r⟩ => ⟨_, r.symm⟩)) u)
  have mvPolynomialIff : ∀ g ∈ subfieldOneMem l (S.C D₀) k' y, ∀ a ∈ 𝔥, matrixInProof_30.ex _ g *ᵥ a ∈ 𝔥 := fun g u => hSecLie.trans_le ((Submodule.span_le
    (p := 𝔥.comap (matrixInProof_30.ex _ g).mulVecLin)).2 fun _ ⟨ω, q, a, m, r⟩ => hSecLie.ge (Submodule.subset_span ⟨ω, q, _, lieSubMembership tendstoGtAtTop_2 (gMembership_9 kkImpl u) a m, by
      have e := evalIff_10.1 (fderivExpCondition tendstoGtAtTop_2 u)
      rw [r, mulVecLin_apply, mulVec_mulVec, coefficientNormIffAddSubgroup.1 (matrixInProof_30.injMatrixMem e) _ c', ← mulVec_mulVec, mulVec_mulVec _ (matrixInProof_30.ex _ g),
        evalIff_10.2 (matrixInProof_30.injMatrixMem e) ω q, ← mulVec_mulVec, mulVec_mulVec a, show matrixInProof_30.ex ℚ_[l] g * SpecialClosureComplexity.idealSpan_2 (l := l) ι = SpecialClosureComplexity.idealSpan_2 (l := l) ι * g from matrixInProof_30.mvPolynomialIdentity_84 e, ← mulVec_mulVec]⟩))
  have off : ∀ b, ε *ᵥ b = b → ∀ v, ε *ᵥ v = 0 → ad D.L _ b *ᵥ v = 0 := fun b u v z => by rw [← u, mulVecMulVecPolynomialIdentityEq hAddEqAddMul, z, mulVec_zero]
  have pa : ∀ g ∈ subfieldOneMem l (S.C D₀) k' y, matrixInProof_30.ex _ g ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ inlEqMvPolynomial D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) :=
    fun g u => by
      obtain ⟨a, p, q⟩ := submoduleMemAdjoin logLeNatAbs n1 (gMembership_9 (k2Impl.trans k3) u)
      refine Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ ?_)) (matrixInProof_30.adjoinMembership_13 q)
      have z : ε *ᵥ (mvPolynomialInProof_5 _ ι *ᵥ a - ε *ᵥ mvPolynomialInProof_5 _ ι *ᵥ a) = 0 := by rw [mulVec_sub, mulVec_mulVec _ ε ε, pl.1.1, sub_self]
      rw [← add_sub_cancel (ε *ᵥ mvPolynomialInProof_5 _ ι *ᵥ a) (mvPolynomialInProof_5 _ ι *ᵥ a)]
      exact add_mem (tendstoGtCoeff a (lie_mem' (gMembership_9 kkImpl u) p)) (Submodule.mem_sup_left ⟨countableInProof.2 (off _ (fs h (.inl rfl)).1 _ z),
        subDepIff.2 fun b m => LT.A.K.valueEqZero_82 (off _ (fs b (.inr m)).1 _ z) ▸ zero_mem _⟩)
  obtain ⟨lam, cl, mvPolynomialInProof_1020, e, e0, ilImpl, wl⟩ := lamIdentity_54 valuationLePow fractionRingAlgebraMap l2Impl notBallCountable (by omega) matrixInProof_8 baseSuppIdentity
  obtain ⟨c₁, sg⟩ := sig mulBoundInProof notBallCountable ⟨matrixInProof_8, pl, ul D l M Fact.out maxLeMaxRightMap matrixInProof_8⟩ (by omega) matrixIdentity_5 cl ilImpl (fun v z => ⟨by
    simpa using wl 0 v (countableInProof.2 (off _ (fs h (.inl rfl)).1 v z)), off _ (fs Z (.inr z1Impl)).1 v z⟩) powMemAddSubmonoid
  obtain ⟨C₁, b1Impl⟩ := isMaximalIffAlgebraMap _ D.L l h Z 𝔰 _ lam e e0 baseSuppIdentity wl ⟨Units.isUnit _, hT.1⟩ (fun a u => (fs a u).2) z1Impl powMemAddSubmonoid
  obtain ⟨C₂, b2Impl⟩ := isMaximalIffAlgebraMap _ D.L l h Z 𝔰 _ lam e e0 baseSuppIdentity wl ⟨Units.isUnit _, (inv_mem hT).1⟩ (fun a u =>
    (congrArg _ (fs a u).2).symm.trans (by rw [mulVec_mulVec, Units.inv_mul, one_mulVec])) z1Impl powMemAddSubmonoid
  obtain ⟨s₀, hs⟩ := pow_unbounded_of_one_lt (max C₁ C₂) (ExistsSubsetImageFiniteAndNonsingTheory.expLeY (l := l))
  obtain ⟨r, submoduleSubsetSpan, hInrIdentity_22⟩ := comapDistinct l valuationLePow notBallCountable
  obtain ⟨d₀, c₄, cn⟩ := logLeFinrank _ D.L l 𝔥 _ ⟨_, D.mem⟩ ⟨Units.isUnit _, hT.1⟩ hIsOfFinOrderEqBy hLwSubmodule hLwSubmodule_2 r submoduleSubsetSpan
  obtain ⟨c₀, rr, z, hw2Impl⟩ := w2Impl D₀ st.existsMvPolynomialIdeal.2.1 D.n
  obtain ⟨⟨w₀, em, -⟩, -⟩ := hw2Impl D ι (Y + 3) 3 smImpl le_rfl (mulLeMin toAffinePoint (by omega) (by omega)) three_pos dvd_rfl (by omega)
  obtain ⟨C, ofRealIdentity_2⟩ := existsAdjugateMatrixMatrix differentiableOnIdentity ul em (d * l ^ s₀) c' inrAevalIff.1.1 b' hLowIff (coefficientNormIffAddSubgroup.1 hT.2 _ c')
  obtain ⟨J, LamAlgebraicNumbersCondition⟩ : ∃ J, J = c₁ * (6 * c + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨m, m0', hn⟩ := ackBound (Fact.out : l.Prime).one_lt (c₄ * c₄ * C + 1) (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) (c + 1)
  obtain ⟨α₀, a0, A, A1, A2, BallEncardCondition⟩ := sg ((6 * c + 1) * m) _ (pow_pos (tendstoGtAtTop (l := l)) m) normLeOneInProof_10
  obtain ⟨⟨s₁, s1, s1'⟩, s₂, s2, s2'⟩ := cn m
  have finValuation : c₁ * ((6 * c + 1) * m + 1) ≤ J * m ∧ m ≤ J * m := by
    have := Nat.mul_le_mul_left c₁ m0'
    constructor <;> nlinarith [Nat.zero_le (c₁ * c * m)]
  have totalDegreeGt : 15 + J * m * l + ⌈X₀⌉₊ + (Y + 1) ≤ (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m := by
    nlinarith [Nat.mul_le_mul_left ⌈X₀⌉₊ m0', Nat.mul_le_mul_left Y m0']
  generalize (15 + J * l + ⌈X₀⌉₊ + (Y + 1)) * m = X at hn totalDegreeGt
  generalize J * m = j at finValuation totalDegreeGt
  have valueEqZero_22 : Real.log ((15 * l ^ j : ℕ) : ℝ) ≤ X := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    refine (add_le_add (Real.log_le_self (by positivity)) (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
      (by positivity))).trans ?_
    exact_mod_cast (by omega : 15 + j * l ≤ X)
  have disjointCen : ∀ β ∈ A, MvPolynomialIsHomogeneousCondition_2 (l ^ j) β := fun β u => mapOneCastNatCast (A2 β u).2.1 (pow_dvd_pow l finValuation.1) (mvPolynomialPolynomial j)
  have p1 : 0 < 15 * l ^ j := Nat.mul_pos (by decide) (mvPolynomialPolynomial j)
  refine ⟨X, (Nat.le_ceil X₀).trans (Nat.cast_le.2 (by omega)), singleIdentityLeD m 𝔥, 15 * l ^ m, j, A.image (· * ι), _, s₂.card * C, α₀, a0,
    ⟨smImpl, le_rfl, mulPosDvd_5 finValuation.2, by exact_mod_cast (by omega : 2 ≤ X), valueEqZero_22, le_trans ?_ valueEqZero_22, ι, Y + 1, mulLeMin toAffinePoint (by omega) (by omega),
      Nat.cast_le.2 (by omega), fun α u => ?_⟩, mulPosDvd_5 le_rfl, mul_dvd_mul_left 15 (pow_dvd_pow l finValuation.2), idealEqLog m0 (fun g u => ?_)
      (Nat.mul_pos (by decide) (mvPolynomialPolynomial m)) (Dvd.dvd.mul_right (by decide) _) (dvd_mul_left _ _), ofRealIdentity_2 m s₂ _ s2' ?_, ?_, ?_, fun s α u v q =>
        let ⟨γ, g, β, b, e⟩ := BallEncardCondition s α u v q; ⟨γ, g, _, Finset.mem_image_of_mem _ b, by rw [e, Matrix.mul_assoc]⟩⟩
  · have := (Finset.card_image_le (f := (· * ι))).trans (A1.trans (Nat.pow_le_pow_right (by omega) finValuation.1))
    exact Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 (Finset.insert_nonempty _ _)))
      (Nat.cast_le.2 ((Finset.card_insert_le _ _).trans (by omega)))
  · obtain ⟨β, b1Impl, b2Impl, rfl⟩ : ∃ β ∈ subfieldInProof_2 D l M, MvPolynomialIsHomogeneousCondition_2 (l ^ j) β ∧ α = β * ι := (Finset.mem_insert.1 u).elim (fun e => ⟨_, subfieldMembership ExistsSubsetImageFiniteAndNonsingTheory.mvPolynomialPolynomial
      (one_mem _), mapOneCastNatCast (onePosIsUnitIffIsUnitDet 1) (one_dvd _) (mvPolynomialPolynomial j), e.trans ((congrArg (· * ι) idealIdentityEqOne).trans (Matrix.one_mul ι)).symm⟩) fun u =>
        let ⟨β, b, e⟩ := Finset.mem_image.1 u; ⟨β, (A2 β b).1, disjointCen β b, e.symm⟩
    exact denMemSubmodule matrixInProof_30 (mulLeMin toAffinePoint le_rfl Y.le_succ) aevalEqSpan b1Impl.1 (lieSubalgebraLieSpan β b1Impl) (mapOneCastNatCast b2Impl (dvd_mul_left _ _) p1)
  · obtain ⟨g, u', rfl⟩ := existsExistsSubfieldPrime primeInProof tendstoGtAtTop_2 univPiFinset matrixInProof_30 hι (st.existsMvPolynomialIdeal.2.2.1 ▸ st.existsMvPolynomialIdeal.1.1) (valuationLeOne_6 isIntegralZMod kkImpl i3Impl.2.1) u
    exact mvPolynomialIff g u'
  · rintro _ ⟨_, arithmeticActionDistBound, γ₀, g0Impl, u, u₀, ⟨σ, f, mu⟩, ⟨σ₀, f₀, setoidInProof_21⟩, cg, rfl⟩
    obtain ⟨β, ub, rfl⟩ := Finset.mem_image.1 arithmeticActionDistBound
    obtain ⟨hLocBoundIdentity, -, s, κ, constantCoeffEqAdd, realInProof_50, hPowEqMulLeMulLeft, hMulEqLeMulOfPosRight⟩ := A2 β ub
    have dbImpl := disjointCen β ub
    obtain ⟨b, rfl⟩ := (isUnit_iff_isUnit_det β).2 dbImpl.2.1.isUnit
    have matrixSingle := (st.prodEqZero (3 * j)).1
    obtain ⟨γ', gcdInProof_2, gcdInProof_3, hzInProof_3⟩ := mulIdentity_765 l ul matrixInProof_30 hι (mul_mem g0Impl matrixSingle)
    obtain ⟨g, tg⟩ := existsSubfield (l := l) mu
    obtain ⟨g₀, hExistsSubfield⟩ := existsSubfield (l := l) setoidInProof_21
    have lamBinEntropy : g ∈ subfieldOneMem l (S.C D₀) k' y := ⟨u, ⟨σ, f, mu⟩, tg⟩
    have hM0InProof : g₀ ∈ subfieldOneMem l (S.C D₀) k' _ := ⟨u₀, ⟨σ₀, f₀, setoidInProof_21⟩, hExistsSubfield⟩
    obtain ⟨g, neBotIffMemIff, rfl⟩ := gIdentity_48 (adjugateMatrix_3 lamBinEntropy) (fderivExpCondition tendstoGtAtTop_2 lamBinEntropy)
    obtain ⟨g₀, hGIdentityAdjugateMatrix, rfl⟩ := gIdentity_48 (adjugateMatrix_3 hM0InProof) (fderivExpCondition tendstoGtAtTop_2 hM0InProof)
    have auxTerm : g⁻¹.1 ∈ subfieldOneMem l (S.C D₀) k' y := let ⟨_, a, b⟩ := mulEqOne_62 lamBinEntropy; Units.inv_eq_of_mul_eq_one_left b ▸ a
    have mv := mulMembership_43 matrixSingle axImpl.1 hM0InProof
    rw [← memPtsIdentity, ← memPtsIdentity, map_inv, ← Units.val_mul, ← Units.val_mul] at mv
    have kl : ∀ γ ∈ D₀.subMembership 3, memPts_2 l γ ∈ intermediateFieldInProof_13 l D₀.L ⊓ subgroupInProof_24 l D₀.L := fun γ u =>
      ⟨memPtsMemIntermediateField u, subgroupMembership_3 (qParamIff (g := AdicIndexBounds.existsIsUnitFactorial γ) (subfieldMembership two_pos u).1 (primeTwoLeRflMem ul u))⟩
    have natDegreeBound : l ^ (3 * j) ∣ (15 * l ^ j) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm j]; exact dvd_mul_left _ _
    have p0 : 0 ≤ ‖(l : ℚ_[l])‖ ^ (3 * j) := by positivity
    have hMemPtsIdentity := primrecGtFactorial (γ := memPts_2 l γ₀) neBotIffMemIff.1 hGIdentityAdjugateMatrix.1 (kl _ matrixSingle).1 kw.1 (triImpl (triImpl (by
      rw [memPtsIdentity, mulIdentity_413, ← sub_mul]
      exact (finrankEqProd (nz γ₀.1) _).trans ((normLeHouse p0).2 (normBoundInProof_40 mu tg (pow_pos p1 3) natDegreeBound expSym_3))) ((normLeHouse p0).2 (expSymIffNorm.1 (expSym_4 natDegreeBound cg))))
        ((norm_sub_rev _ _).trans_le ((normLeHouse p0).2 (normBoundInProof_40 setoidInProof_21 hExistsSubfield (pow_pos p1 3) natDegreeBound expSym_3))))
      (by rw [memPtsIdentity]; exact (normLeHouse p0).2 ((expConditionGt st).isOpenMemTarget (expSym_24 (fun j => (st.prodEqZero j).2.1) _)))
    have submatrixEqMul := mul_mem (inv_mem (kl _ matrixSingle)) (mul_mem hGIdentityAdjugateMatrix (kl _ matrixSingle))
    generalize (memPts_2 l (w (3 * j)))⁻¹ * (g₀ * memPts_2 l (w (3 * j))) = v₀ at mv hMemPtsIdentity submatrixEqMul
    have condInrFilterGt := inv_mem neBotIffMemIff
    have hMulMemIdentity_7 := mul_mem (mul_mem (kl _ g0Impl) (kl _ matrixSingle)) (inv_mem (mul_mem (mul_mem condInrFilterGt kw) submatrixEqMul))
    rw [← memPtsIdentity, map_mul, ← inv_mul_cancel_right (memPts_2 l γ₀ * _) (g⁻¹ * W * v₀)] at hzInProof_3
    generalize memPts_2 l γ₀ * memPts_2 l (w (3 * j)) * (g⁻¹ * W * v₀)⁻¹ = measureInProof_22 at hMemPtsIdentity hMulMemIdentity_7 hzInProof_3
    obtain ⟨ν, hNeInProof_2, hLeAddLeftIdentity⟩ := existsIntermediateFieldSubgroup matrixInProof_30 hMulMemIdentity_7
    obtain ⟨g', g1, g2⟩ := existsIntermediateFieldSubgroup matrixInProof_30 condInrFilterGt
    obtain ⟨v', -, v2⟩ := existsIntermediateFieldSubgroup matrixInProof_30 submatrixEqMul
    rw [Units.val_mul, matrixInProof_30.mulIdentity_46 hMulMemIdentity_7.2.2 (mul_mem (mul_mem condInrFilterGt kw) submatrixEqMul).2.2, Units.val_mul, matrixInProof_30.mulIdentity_46 (mul_mem condInrFilterGt kw).2.2 submatrixEqMul.2.2,
      Units.val_mul, matrixInProof_30.mulIdentity_46 condInrFilterGt.2.2 kw.2.2, eW, ← hLeAddLeftIdentity, ← g2, ← v2, ← mul_assoc, ← mul_assoc] at hzInProof_3
    have evalFderiv : ∀ x ∈ ({g'.1, g'.1⁻¹} : Set _), x ∈ adjoin ℚ_[l] (ad D.L ℚ_[l] '' ↑(wt D.L h 0 ⊓ inlEqMvPolynomial D.L 𝔰 ⊔ ⨆ i > 0, wt D.L h i)) := by
      rintro _ (rfl | rfl)
      · exact g2 ▸ pa _ auxTerm
      · rw [g2, inv_eq_right_inv (matrixInProof_30.expEqOne_4 condInrFilterGt.2.2 g.inv_mul)]
        exact pa _ lamBinEntropy
    have valuationLtOne_3 : aevalIff_2 (b.1 * ι) (arithmeticAction γ₀ (arithmeticAction (w (3 * j)) x)) = aevalIff_2 (b * AdicIndexBounds.existsIsUnitFactorial γ').1 (aevalIff_2 ι x) := by
      rw [← TorCondition.arithmeticActionIdentity, ← aevalIffEqArithmeticAction_4, ← aevalIffIdentity, ← aevalIffIdentity, Matrix.mul_assoc, ← gcdInProof_3, ← Matrix.mul_assoc, Units.val_mul]
    refine ⟨aevalIffIdentity b.1 ι _ ▸ hLocBoundIdentity.1.2 _ (hι.2 _ (arithmeticActionMembership g0Impl (arithmeticActionMembership matrixSingle axImpl.1))), _, sumCongrDotProductSmulEq c' inrAevalIff.1.1 b' hLowIff (qParamIff hLocBoundIdentity.1 (lieSubalgebraLieSpan _ hLocBoundIdentity)) cardLeIntermediateField gcdInProof_2 t0 dbImpl
      ((ExistsSubsetImageFiniteAndNonsingTheory.detIff hLocBoundIdentity).1 dbImpl) dt m0' finValuation.2 realInProof_50 hPowEqMulLeMulLeft (ext_iff_mulVec.2 fun v => by
        rw [← mulVec_mulVec, hMulEqLeMulOfPosRight _ (by rw [mulVec_mulVec, elimIdentity_3, zero_mulVec]), mulVec_mulVec]) (Units.ext hzInProof_3) hNeInProof_2.2 (by
          rw [hLeAddLeftIdentity, ← matrixInProof_30.xEqN, ← map_sub]; exact (matrixInProof_30.rangeLePow _).trans hMemPtsIdentity) g1.2 ⟨g1.1, matrixInProof_472 (g2 ▸ mvPolynomialIff _ auxTerm)⟩
      (Units.ext (show Commute v'.1 (canonicalHeights_3 t.1) from v2 ▸ commuteCanonicalHeights logLeNatAbs t1 matrixInProof_30 axImpl addBound_2 ht.1 finiteTypeEqSpec n2Impl (gMembership_9 k3 mv))) ?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact (normLeHouse (by positivity)).2 fun i i' => (b1Impl _ (intermediateFieldIffAdjugateMatrix.1 g1.1) evalFderiv _ s constantCoeffEqAdd i i').trans ((le_max_left _ _).trans hs.le)
      · exact (normLeHouse (by positivity)).2 fun i i' => (b2Impl _ (intermediateFieldIffAdjugateMatrix.1 g1.1) evalFderiv _ s constantCoeffEqAdd i i').trans ((le_max_right _ _).trans hs.le)
    · rw [valuationLtOne_3, ← aevalIffIdentity, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, aevalIffIdentity, ← aevalIffIdentity t.1]
      exact congrArg _ ((submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 (t.1 * ι)).mulVecLin (matrixInProof_4 ι).mulVecLin)).2 (fun b u => (matrixIdentity_8 _ b).trans
        ((congrArg isAdicCompleteIdeal ((mulVec_mulVec _ _ _).symm.trans (finiteTypeEqSpec b u))).trans (matrixIdentity_8 _ b).symm)) axImpl.2.2)
  · have q : c₄ * c₄ * C * X ^ c < l ^ m := (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) c.le_succ)).trans_lt hn
    have : c₄ * (s₂.card * C * X ^ c) < c₄ * (singleIdentityLeD m 𝔥).relIndex (D.subMembership 3) :=
      calc c₄ * (s₂.card * C * X ^ c) ≤ c₄ * (c₄ * l ^ (m * d₀) * C * X ^ c) := by gcongr
        _ = c₄ * c₄ * C * X ^ c * l ^ (m * d₀) := by ring
        _ < l ^ m * l ^ (m * d₀) := Nat.mul_lt_mul_of_pos_right q (mvPolynomialPolynomial _)
        _ = l ^ (m * (d₀ + 1)) := by ring
        _ ≤ _ := s1.trans (Nat.mul_le_mul_left _ (hInrIdentity_22 𝔥 m s₁ s1'))
    exact_mod_cast Nat.lt_of_mul_lt_mul_left this
  · have q : X < l ^ m := ((Nat.le_self_pow c.succ_ne_zero X).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans_lt hn
    have q' : 15 * l ^ m + X + 2 ≤ l ^ (m + 5) := by
      have := Nat.mul_le_mul_left (l ^ m) (Nat.pow_le_pow_left hOutIdentity 5)
      rw [pow_add]
      omega
    have : (15 * l ^ m + X + 2) ^ c < l ^ ((6 * c + 1) * m) := (Nat.pow_le_pow_left q' c).trans_lt (by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right hOutIdentity (by nlinarith [Nat.mul_le_mul_left c m0']))
    exact_mod_cast this
end PureShimura.E7
