import P.MixedShimuraVarieties.MixedLieSubalgebras.InfDistCondition
import P.MixedShimuraVarieties.MixedLieSubalgebras.BallCondition2
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedLieSubalgebras.AutHasDerivAtPi
import P.MixedShimuraVarieties.MixedLieSubalgebras.MatrixIdentity
import P.MixedShimuraVarieties.MixedLieSubalgebras.FinrankIdentityIdealIdentity
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.C.TotalDegreeCRawTheory
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial Metric PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open PureShimuraBounds (A ContainsSpecialLinearImpl mvPowerSeries_3 mvPowerSeries submoduleCompletion casesZero)
open PureShimuraBounds.ValInvImpTheory (evalGtIdentity coeffEqSupport powIdentity_2 up)
open MixedShimura.N (CardSubMembershipCondition subalgebraInProof_9 idealMatrix_2 subalgebraIffMul minpolyIdentityGt)
open MixedShimura.J (jjImpl b2Impl tIdentity_15)
open PureShimura.N.EventuallyNhdsIffBallGermTheory (y0Impl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r g' r' M k e N R R' : ℕ} {B : SubmoduleFinAttributeCandData g} {B' : SubmoduleFinAttributeCandData g'} {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} {D : Dt}

theorem intermediateFieldGt {σ τ : Type} (s : σ → τ ⊕ ℂ) (P : MvPolynomial σ ℂ) : ∃ P' : MvPolynomial τ ℂ, P'.totalDegree ≤ P.totalDegree ∧
    ∀ w w', (∀ i, (s i).elim w id = w' i) → eval w P' = eval w' P := by
  refine ⟨bind₁ (fun i => (s i).elim MvPolynomial.X C) P, (OptimalSubvarieties.hFMembershipIdentity.bindLeTotalDegree (b := 1) le_rfl fun i => ?_).trans_eq (mul_one _), fun w w' h =>
    (eval₂Hom_bind₁ (RingHom.id ℂ) w _ P).trans (congrArg (eval · P) (funext fun i => .trans ?_ (h i)))⟩
  · cases s i
    exacts [(totalDegree_X _).le, (totalDegree_C _).trans_le zero_le_one]
  · cases s i
    exacts [eval_X _, eval_C _]
theorem castLeMatrix (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j =>
    let ⟨P, a, b, c, d⟩ := h.2.2 j; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem matrixInProof_221 (h : genSubgroupEquiv B R) (l : R ≤ R') : genSubgroupEquiv B R' :=
  ⟨castLeMatrix h.1 l, castLeMatrix h.2.1 l, castLeMatrix h.2.2.1 l, fun i j k =>
    let ⟨P, a, b, c, d⟩ := h.2.2.2 i j k; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩⟩
theorem castPosLtOfLtOfLe (a : SubmoduleFrameSubalgebraEmbGraphData) {y} (h : mvPowerSeries D R y) (b : ContainsSpecialLinearImpl R) (l : R ≤ R') : mvPowerSeries D R' y := by
  obtain ⟨P, s, m, χ, w⟩ := h
  have p : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) b)
  have q : (R : ℝ) ≤ R' := Nat.cast_le.2 l
  exact ⟨P, fun i j => ⟨(s i j).1.trans (Int.ofNat_le.2 l), (s i j).2.trans (Int.ofNat_le.2 l)⟩, m, χ,
    (a.G.f.conjInProof_19 _ Unit _ _ χ (one_div_pos.2 p) w).1 _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q)⟩
theorem polynomialIdentityUnfold (a : SubmoduleFrameSubalgebraEmbGraphData) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (grImpl : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (l : g + r ≤ R) {T : SiegelModularVarieties.Pt (g + r)} (h : MixedSiegelBounds.MorGtSubringCondition T) : OptimalSubvarieties.MorGtSubmoduleCondition (1 / F R) T := by
  have p : (0 : ℝ) < SiegelModularVarieties.N.polynomialIdentity g := by unfold SiegelModularVarieties.N.polynomialIdentity; positivity
  have q : (SiegelModularVarieties.N.polynomialIdentity g : ℝ) ≤ F R := Nat.cast_le.2 ((MixedSiegelBounds.S.mulBoundInProof_14 b (le_self_add.trans l)).trans (ackBoundPowBound (m := 0) grImpl b le_rfl))
  exact ⟨h.1, (a.G.f.submoduleCondition_5 _).2.1 _ _ _ (one_div_pos.2 (p.trans_le q)) (one_div_le_one_div_of_le p q) ((finrankIdentity_2 g).2 _ h.2.1), h.2.2⟩
theorem topEqLam (grImpl : submoduleCompletion F) (b : ContainsSpecialLinearImpl k) (h1 : g + r ≤ k) (h2 : B.E.n ≤ k) : ∃ m, (∀ U (T : SiegelModularVarieties.Pt (g + r)), OptimalSubvarieties.bMemV U T < m ∧ OptimalSubvarieties.rNeDistBound U T < m) ∧
    (m + m + 2) * 3 ≤ F k ∧ Fintype.card (MixedShimura.N.toLexInProof B r) ≤ F k ∧ m * m * (F (F k) * k) ≤ F (F (F k)) := by
  have m1 : 4 * ((g + r) * (g + r)) + 1 ≤ A 3 k := PureShimuraBounds.ValInvImpTheory.ad b (evalGtIdentity b (coeffEqSupport b (by norm_num)) (evalGtIdentity b (j := 0) h1 h1)) (coeffEqSupport b (by norm_num))
  have prodEqMul := evalGtIdentity b (PureShimuraBounds.ValInvImpTheory.ad b (j := 0) h1 h1) (PureShimuraBounds.ValInvImpTheory.ad b (j := 0) h1 h1)
  have l1 := (rStrictBound grImpl k).le
  have l2Impl := (rStrictBound grImpl (F k)).le
  have b2Impl : ContainsSpecialLinearImpl (F (F k)) := b.trans (l1.trans l2Impl)
  have maxLeMaxRightMap := ((up m1).trans (grImpl.le k)).trans l2Impl
  refine ⟨4 * ((g + r) * (g + r)) + 1, fun U T => ?_, (up (evalGtIdentity b (PureShimuraBounds.ValInvImpTheory.ad b (PureShimuraBounds.ValInvImpTheory.ad b m1 m1) (coeffEqSupport b (a := 2) (by norm_num)))
    (coeffEqSupport b (a := 3) (by norm_num)))).trans (grImpl.le k), le_trans ?_
    ((up (PureShimuraBounds.ValInvImpTheory.ad b (evalGtIdentity b prodEqMul prodEqMul) (evalGtIdentity b (powIdentity_2 h2) (powIdentity_2 h2)))).trans (grImpl.le k)),
    (up (evalGtIdentity b2Impl (evalGtIdentity b2Impl (j := 0) maxLeMaxRightMap maxLeMaxRightMap) (evalGtIdentity b2Impl (j := 0) le_rfl (l1.trans l2Impl)))).trans (grImpl.le _)⟩
  · have tendstoGtAtTop : OptimalSubvarieties.bMemV U T ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
    have r1 : OptimalSubvarieties.rNeDistBound U T ≤ 4 * ((g + r) * (g + r)) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
    omega
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, le_refl]

structure submoduleInProof_31 (j : B.P r → B'.P r') : Prop where
  mem : ∀ x ∈ B.X r, j x ∈ B'.X r'
  inj : Function.Injective j
  co : ∀ i', ∃ o : _ ⊕ ℂ, ∀ x ∈ B.X r, contDiffAtEqFderiv (j x) i' = o.elim (contDiffAtEqFderiv x) id
  back : ∀ i, ∃ i', ∀ x ∈ B.X r, contDiffAtEqFderiv (j x) i' = contDiffAtEqFderiv x i
theorem ballInProof_12 {x : ℂ → B.P r} (h : MetricBallCondition x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem submoduleInProof_31.constantCoeffEqAlgebraMap {j : B.P r → B'.P r'} (h : submoduleInProof_31 j) {x : ℂ → B.P r} (u : MetricBallCondition x) : MetricBallCondition fun t => j (x t) := by
  have o : SiegelModularVarieties.OpensDifferentiableAtToMulData fun t => contDiffAtEqFderiv (j (x t)) := fun i => by
    obtain ⟨(c | c) | c, w⟩ := h.co i
    exacts [(u.1.1 c).congr fun t m => w _ (ballInProof_12 u t m), (u.2.1 c).congr fun t m => w _ (ballInProof_12 u t m),
      (differentiableOn_const c).congr fun t m => w _ (ballInProof_12 u t m)]
  exact ⟨⟨fun i => o (.inl i), fun t m => (h.mem _ (ballInProof_12 u t m)).1⟩, fun i => o (.inr i), fun t m => (h.mem _ (ballInProof_12 u t m)).2,
    u.2.2.2.imp fun t m => ⟨m.1, h.inj.ne m.2⟩⟩
theorem linearMapEqAlgHom : submoduleInProof_31 fun x : B.P r => x := ⟨fun _ => id, fun _ _ => id, fun i => ⟨.inl i, fun _ _ => rfl⟩, fun i => ⟨i, fun _ _ => rfl⟩⟩
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData)
include a b
theorem submoduleInProof_593 {B₂ : SubmoduleFinAttributeCandData (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : AdelicGaloisAction.SubgroupZModCondition_2 e) {s : B.P r} (hs : s ∈ B.X r) : submoduleInProof_31 (jjImpl e s) := by
  have k : ∀ i, ∀ x ∈ B.X r, contDiffAtEqFderiv (jjImpl e s x) (.inr (e i)) = Sum.elim (B.D.co B.D.y₀ s.2) (B.D.co B.D.y₀ x.2) i := fun i x m => by
    change B₂.D.co B₂.D.y₀ (elimBound_2 e s.2 x.2) (e i) = _
    rw [elimBoundIdentity_17 q, elimBoundIdentity_14 q b.ch y0Impl hs.2 y0Impl m.2, elimBoundEqElim]
  have k' : ∀ i j, ∀ x ∈ B.X r, contDiffAtEqFderiv (jjImpl e s x) (.inl (OptimalSubvarieties.elimBoxEq g r g r i, OptimalSubvarieties.elimBoxEq g r g r j)) = Matrix.fromBlocks s.1 0 0 x.1 i j :=
    fun i j x _ => by simp [contDiffAtEqFderiv, OptimalSubvarieties.padicIntIffValuation, jjImpl, OptimalSubvarieties.boundedDegreeMembership]
  refine ⟨fun x m => ⟨((a.l.lieCondition g r g r).1 _ _).1.2 ⟨hs.1, m.1⟩, (q.2.1 _ _).2 ⟨hs.2, m.2⟩⟩, fun x y h => Prod.ext
    ((tIdentity_15 s.1 x.1).symm.trans ((congrArg (fun z => b2Impl z.1) h).trans (tIdentity_15 _ _))) ((elimBoundIdentity (e := e) s.2 x.2).symm.trans
      ((congrArg (fun z i => z.2 (e (.inr i))) h).trans (elimBoundIdentity (e := e) s.2 y.2))), ?_, ?_⟩
  · rintro (⟨i, j⟩ | i)
    · obtain ⟨i | i, rfl⟩ := (OptimalSubvarieties.elimBoxEq g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (OptimalSubvarieties.elimBoxEq g r g r).surjective j
      exacts [⟨.inr _, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inr 0, k' _ _⟩, ⟨.inl (.inl (i, j)), k' _ _⟩]
    · obtain ⟨i | i, rfl⟩ := e.surjective i
      exacts [⟨.inr (B.D.co B.D.y₀ s.2 i), k _⟩, ⟨.inl (.inr i), k _⟩]
  · rintro (⟨i, j⟩ | i)
    exacts [⟨_, k' (.inr i) (.inr j)⟩, ⟨_, k (.inr i)⟩]

variable (l1 : LieMinpolyIdentityCondition) (rel : MvPolynomialCardCondition) (grImpl : submoduleCompletion F) {κ β : Type} {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {𝔉 : MatrixMvPolynomialCondition B.D.n ℝ → Prop}
include l1 rel grImpl
theorem sMemEval (l2Impl : MinpolyIdentityIsOpenCondition) {j : B.P r → B'.P r'} (matrixMvPolynomial : submoduleInProof_31 j) (bkImpl : ContainsSpecialLinearImpl k) (raw : submoduleValuationSubring_2 r M B θ 𝔉 (F k) (F (F k))) (h1 : g' + r' ≤ k)
    (h2 : B'.E.n ≤ k) {T : Finset (B.P r)} {l : B.P r → B'.L r'} {f : β → MvPolynomial (OptimalSubvarieties.elimAddCases g r M × κ) ℂ} (e0 : 0 < e) (e1 : e ≤ k)
    (n1 : 1 ≤ N) (hf : ∀ i, SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ (F k) (f i)) (hT : ∀ p ∈ T, MixedSiegelBounds.MorGtSubringCondition p.1 ∧ 𝔉 p.2 ∧ p ∈ B.X r ∧ IntegralIdentityLogCondition (l p) (j p) ∧
      (∀ i, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ p) (f i) = 0) ∧ ∃ v, CardSubMembershipCondition (l p) (k * N ^ k) v) (hc : F (F (F k)) * (N : ℝ) ^ (1 / (e : ℝ)) < T.card) :
    ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → B.P r, MetricBallCondition x ∧ x 0 = p ∧ j p ∈ submoduleSubmodule (l p') (j p') ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ i, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ (x t)) (f i) = 0) ∧ ∀ 𝔨, SubSubmoduleCondition 𝔨 (j p) → (∀ t ∈ ball (0 : ℂ) 1, j (x t) ∈ submoduleSubmodule 𝔨 (j p)) →
        SiegelModularVarieties.MvPolynomialMetricCondition (1 + minpolyIdentity (𝔨 ⊓ l p') (j p)) fun t => contDiffAtEqFderiv (x t) := by
  obtain ⟨m, hm, m1, prodEqMul, maxLeMaxRightMap⟩ := topEqLam grImpl bkImpl h1 h2
  obtain ⟨μ, T', s1, s2, s3Impl⟩ := OptimalSubvarieties.N.logPos_2 (fun _ : Fin m × Fin m => ((F (F k) * k : ℕ) : ℝ)) (fun μ p => idealMatrix_2 (l p) (j p) = (μ.1.1, μ.2.1))
    (fun p _ => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), rfl⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast maxLeMaxRightMap) (by positivity)) hc)
  obtain ⟨L, Q, q1Impl, q2Impl⟩ := rel g' r' B' (μ.1.1, μ.2.1)
  choose o ho using matrixMvPolynomial.co
  choose w hw using matrixMvPolynomial.back
  choose Q' u1 primrecGtUnpair using fun i => intermediateFieldGt (τ := MixedShimura.N.toLexInProof B' r' ⊕ OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n)
    (Sum.elim (fun i => .inl (.inl i)) fun i => (o i).map .inr id) (Q i)
  have wittVector : ∀ d, ∀ x ∈ B.X r, (∀ i, eval (Sum.elim d (contDiffAtEqFderiv x)) (Q' i) = 0) ↔ subalgebraInProof_9 (μ.1.1, μ.2.1) d (j x) := fun d x m =>
    (forall_congr' fun i => by
      rw [primrecGtUnpair i _ (Sum.elim d (contDiffAtEqFderiv (j x))) (Sum.rec (fun _ => rfl) fun c => by
        rw [Sum.elim_inr, Sum.elim_inr, ho c x m]; cases o c <;> rfl)]).trans (q2Impl d _ (matrixMvPolynomial.mem x m))
  choose! v hvImpl using fun p m => (hT p m).2.2.2.2.2
  have mvPolynomialInProof : 0 < k := lt_of_lt_of_le (by norm_num) bkImpl
  have k1Impl : (1 : ℝ) ≤ k := Nat.one_le_cast.2 mvPolynomialInProof
  have k2Impl : (1 : ℝ) ≤ (k * e : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos mvPolynomialInProof e0)
  obtain ⟨_, hp, p', hp', x, d, r1, r2, rfl, addBound, zMod_4, hboundaryEq⟩ := raw (k * e) _ L β (k * N ^ k) T' v f Q' (Nat.mul_pos mvPolynomialInProof e0)
    ((up (evalGtIdentity bkImpl (j := 0) le_rfl e1)).trans (grImpl.le k)) prodEqMul (one_le_mul_of_one_le_of_one_le k1Impl (one_le_pow₀ (Nat.one_le_cast.2 n1))) hf
    (fun i => (u1 i).trans ((q1Impl i).trans (le_trans (by have := μ.1.2; have := μ.2.2; dsimp only; omega) m1))) (fun p m =>
      let ⟨t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, _⟩ := hT p (s1 m)
      ⟨t1, t2, ltOfLeOfNeSubAddCancel, (wittVector _ p t3Impl).2 (s2 p m ▸ (subalgebraIffMul a b (hvImpl p (s1 m)) univPiFinset (matrixMvPolynomial.mem p t3Impl)).2 univPiFinset), (hvImpl p (s1 m)).valuationLePow⟩) (lt_of_le_of_lt (by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        show (k : ℝ) * (1 / (k * e : ℕ)) = 1 / e by push_cast; field_simp, Nat.cast_mul (F _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le k1Impl
        ((div_le_one (by linarith)).2 k2Impl)).trans_eq (Real.rpow_one _)) (by positivity)) (Nat.cast_nonneg _)) s3Impl)
  obtain ⟨t1, t2⟩ := minpolyIdentityGt a b l1 l2Impl (hvImpl p' (s1 hp')) (hT p' (s1 hp')).2.2.2.1 (matrixMvPolynomial.constantCoeffEqAlgebraMap r1) r2 addBound zMod_4 fun t m =>
    (s2 p' hp').symm ▸ (wittVector _ _ (ballInProof_12 r1 t m)).1 (hboundaryEq t m).2
  exact ⟨_, s1 hp, p', s1 hp', x, r1, rfl, t1, fun t m => (hboundaryEq t m).1, fun 𝔨 n s i => (t2 𝔨 n s (w ∘ i)).imp fun P h => ⟨h.1, fun t m =>
    (congrArg (eval · P) (funext fun c => (hw (i c) _ (ballInProof_12 r1 t m)).symm)).trans (h.2 t m)⟩⟩
omit a b l1 rel in
theorem mulEqDiagonal (rw : SubringSubgroupZModCondition_3 F S) (lv : MixedSiegelBounds.subringInProof 6 g M) {i : toLexInProof g M} (finiteTypeEqSpec : repEqTop i R) : R + R ≤ F R ∧ F R ≤ F (F R) ∧ R ≤ F (F (F R)) ∧
    (F (F (F (F (F R)))) : ℝ) ≤ casesZero F R ∧ submoduleValuationSubring_2 i.r M i.B ((S.C i.B.D).θ M) (mvPowerSeries i.B.D (F (F (F R)))) (F (F (F R))) (F (F (F (F R)))) := by
  have l : R ≤ F (F (F R)) := powBoundInProof_28 (m := 0) (n := 3) grImpl (by norm_num) R
  exact ⟨(up (PureShimuraBounds.ValInvImpTheory.ad finiteTypeEqSpec.2.1.1 (j := 0) le_rfl le_rfl)).trans (grImpl.le R), (rStrictBound grImpl _).le, l, Nat.cast_le.2 (powBoundInProof_28 (m := 5) (n := 99) grImpl (by norm_num) R),
    rw g M lv _ _ _ ⟨finiteTypeEqSpec.1.1.1.trans l, finiteTypeEqSpec.1.1.2.trans l⟩ (castLeMatrix finiteTypeEqSpec.2.1 l)⟩
variable (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (rw : SubringSubgroupZModCondition_3 F S) (dt : SubmoduleCompletionCondition_11 F)
include finrankIdentity_2 rw dt
theorem addGtImp_2 (l2Impl : MinpolyIdentityIsOpenCondition) : BinaryPolynomialTopCondition_2 (casesZero F) S := fun g M lv i _ R finiteTypeEqSpec e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, s3Impl, s4Impl, cardGt⟩ := mulEqDiagonal grImpl rw lv finiteTypeEqSpec
  have factorialBoundIdentity := finiteTypeEqSpec.2.1.1
  have h1 := finiteTypeEqSpec.1.1.2
  have h2 := finiteTypeEqSpec.2.2.2.1.2.1.1
  exact sMemEval a b l1 rel grImpl l2Impl linearMapEqAlgHom (factorialBoundIdentity.trans (by omega)) cardGt (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans s3Impl, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := hT p m
      ⟨t1, castPosLtOfLtOfLe a t2 factorialBoundIdentity s3Impl, ⟨t1.1, t2.choose_spec.2.1⟩, t3Impl, ltOfLeOfNeSubAddCancel, dt g _ _ _ (by omega) (matrixInProof_221 finiteTypeEqSpec.2 (by omega)) N _ p n1 (polynomialIdentityUnfold a finrankIdentity_2 grImpl factorialBoundIdentity h1 t1)
        (castPosLtOfLtOfLe a t2 factorialBoundIdentity (by omega)) t3Impl univPiFinset⟩) ((mul_le_mul_of_nonneg_right s4Impl (by positivity)).trans_lt hc)
theorem existsMulAutConj (l2Impl : MinpolyIdentityIsOpenCondition) (fractionRingAlgebraMap : C.SubgroupZModSubalgebraCondition F) : SubringSubgroupZModCondition (casesZero F) S := fun g M lv i _ R finiteTypeEqSpec B₂ e₂ s q mulBoundInProof j1Impl j2Impl e β N T l f e0 e1 n1 hf hT hc => by
  obtain ⟨s1, s2, s3Impl, s4Impl, cardGt⟩ := mulEqDiagonal grImpl rw lv finiteTypeEqSpec
  have factorialBoundIdentity := finiteTypeEqSpec.2.1.1
  have h1 := finiteTypeEqSpec.1.1.2
  have h2 := mulBoundInProof.2.2.1.2.1.1
  exact sMemEval a b l1 rel grImpl l2Impl (submoduleInProof_593 a b q ⟨j1Impl.1, j2Impl.choose_spec.2.1⟩) (factorialBoundIdentity.trans (by omega)) cardGt (by omega) (by omega) e0 (by omega) n1
    (fun k => ⟨(hf k).1.imp fun _ h => ⟨h.1.trans s3Impl, h.2⟩, (hf k).2⟩) (fun p m =>
      let ⟨t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := hT p m
      ⟨t1, castPosLtOfLtOfLe a t2 factorialBoundIdentity s3Impl, ⟨t1.1, t2.choose_spec.2.1⟩, t3Impl, ltOfLeOfNeSubAddCancel, dt _ _ _ _ (by omega) (matrixInProof_221 mulBoundInProof (by omega)) N _ (jjImpl e₂ s p) n1
        (((a.l.lieCondition g _ g _).1 _ _).2.1 _ (polynomialIdentityUnfold a finrankIdentity_2 grImpl factorialBoundIdentity h1 j1Impl) (polynomialIdentityUnfold a finrankIdentity_2 grImpl factorialBoundIdentity h1 t1)) (fractionRingAlgebraMap.1 _ _ _ e₂ R _ _ q finiteTypeEqSpec.2.1 finiteTypeEqSpec.2.1 j2Impl t2) t3Impl univPiFinset⟩)
    ((mul_le_mul_of_nonneg_right s4Impl (by positivity)).trans_lt hc)
theorem uniformPoints_8 (fx : SubmoduleSubmoduleCondition_4) : AlgebraicIndependentIsIntegral (casesZero F) S := fun g M lv i _ R finiteTypeEqSpec l V T ⟨𝒢, hf, hV⟩ hT hc => by
  subst hV
  obtain ⟨s1, s2, s3Impl, s4Impl, cardGt⟩ := mulEqDiagonal grImpl rw lv finiteTypeEqSpec
  have factorialBoundIdentity := finiteTypeEqSpec.2.1.1
  have h1 := finiteTypeEqSpec.1.1.2
  have h2 := finiteTypeEqSpec.2.2.2.1.2.1.1
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hc)
  obtain ⟨t1, t2, t3Impl, -⟩ := hT p hp
  obtain ⟨N, sz⟩ := (fx g _ _).1 l p (((l1 g _ _).2 _ _).1 t3Impl).1
  obtain ⟨v, hvImpl⟩ := dt g _ _ _ (by omega) (matrixInProof_221 finiteTypeEqSpec.2 (by omega)) N l p (sz.2.elim fun _ h => h.2.1.trans_le h.1) (polynomialIdentityUnfold a finrankIdentity_2 grImpl factorialBoundIdentity h1 t1)
    (castPosLtOfLtOfLe a t2 factorialBoundIdentity (by omega)) t3Impl sz
  obtain ⟨m, hm, m1, -⟩ := topEqLam (B := i.B) (r := i.r) (k := F (F R)) grImpl (factorialBoundIdentity.trans (by omega)) (by omega) (by omega)
  obtain ⟨L, Q, q1Impl, q2Impl⟩ := rel g i.r i.B (idealMatrix_2 l p)
  choose Q' u1 primrecGtUnpair using fun c => intermediateFieldGt (τ := Empty ⊕ OptimalSubvarieties.AlgebraicNumbersCondition (g + i.r) ⊕ Fin i.B.D.n)
    (Sum.elim (fun c => .inr (v c : ℂ)) fun c => .inl (.inr c)) (Q c)
  have wittVector : ∀ d, ∀ x ∈ i.B.X i.r, (∀ c, eval (Sum.elim d (contDiffAtEqFderiv x)) (Q' c) = 0) ↔ IntegralIdentityLogCondition l x := fun d x m =>
    ((forall_congr' fun c => by rw [primrecGtUnpair c _ (Sum.elim (fun c => (v c : ℂ)) (contDiffAtEqFderiv x)) (Sum.rec (fun _ => rfl) fun _ => rfl)]).trans
      (q2Impl _ x m)).trans (subalgebraIffMul a b hvImpl t3Impl m)
  obtain ⟨_, hp, -, -, x, d, r1, -, rfl, -, -, hboundaryEq⟩ := cardGt 1 Empty L 𝒢 1 T (fun _ => Empty.elim) Subtype.val Q' one_pos
    (le_trans (le_trans (by norm_num) factorialBoundIdentity) s3Impl) (by simp) le_rfl (fun k => ⟨(hf _ k.2).1.imp fun _ h => ⟨h.1.trans s3Impl, h.2⟩, (hf _ k.2).2⟩)
    (fun c => (u1 c).trans ((q1Impl c).trans (le_trans (Nat.mul_le_mul_right 3 (Nat.add_le_add_right
      (Nat.add_le_add (hm _ _).1.le (hm _ _).2.le) 2)) m1))) (fun p m =>
      let ⟨t1, t2, t3Impl, univPiFinset⟩ := hT p m
      ⟨t1, castPosLtOfLtOfLe a t2 factorialBoundIdentity s3Impl, fun k => univPiFinset.2 _ k.2, (wittVector _ p univPiFinset.1).2 t3Impl, fun c => c.elim⟩) (by
      rw [Real.one_rpow, mul_one]
      exact ((Nat.cast_le.2 (rStrictBound grImpl _).le).trans s4Impl).trans_lt (Nat.cast_lt.2 hc))
  exact ⟨x, r1, hp, fun t m => ⟨⟨ballInProof_12 r1 t m, fun P k => (hboundaryEq t m).1 ⟨P, k⟩⟩, (wittVector _ _ (ballInProof_12 r1 t m)).1 (hboundaryEq t m).2⟩⟩
omit rel grImpl rw dt in
theorem submonoidValuePos (l2Impl : MinpolyIdentityIsOpenCondition) (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData) : InfDistCondition F S := fun rel grImpl rw fractionRingAlgebraMap dt =>
  ⟨addGtImp_2 a b l1 rel grImpl finrankIdentity_2 rw dt l2Impl, existsMulAutConj a b l1 rel grImpl finrankIdentity_2 rw dt l2Impl fractionRingAlgebraMap⟩
end MixedShimuraBounds.C.TotalDegreeCRawTheory
