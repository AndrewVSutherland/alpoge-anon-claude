import P.IntegralShimuraModels.MaximalSpecialFiniteness.SubgroupEquiv
import P.IntegralShimuraModels.MaximalSpecialFiniteness.MvPolynomialIdentity2

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.hInlGt
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.IntegralExpansions
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv ValuationPrimesFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero ActValidCondition MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition Bd subfieldInProof_2 OverValuationCondition_2 SubmoduleSubmoduleValuationCondition)
open Filter Topology
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {T T' : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {m' : T'.AlgebraicNumbersMatrixIntermediate} {M r p : ℕ} {Δ : Subgroup T.G} {x : T.X} {y : T'.X} {t : ℂˣ}
  {V : ValuationSubring ℂ}

theorem secAdjoinIffEq (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem towerImpl (detMatrix : MatrixMatrixCondition_3) (C : D.BaseBaseIsAlgebraicYData) (M0 : 0 < M) (M3Impl : 3 ∣ M) : ∃ (T : subgroupInProof) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate), Is o 1 C M m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := detMatrix D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => M) one_pos fun _ =>
    ⟨⟨1, one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩, M0, M3Impl⟩
  ⟨T, o, h 0⟩
theorem multiplicativeIff (lv : F.CanonicalHeightsImpl) (is : Is o 1 C M m) (g : submoduleCompletion o (EqvCenCondition D r M) Δ) : m.Γ ≤ Δ := fun a h => (g a).2 (by
  have e : ∀ a ∈ m.Γ, ∃ γ ∈ D.subMembership M, o.mat a = isAlgebraicIff γ.1 := fun a h => by simpa using (is.subMembership a).1 h
  obtain ⟨γ, k, e1⟩ := e a h
  obtain ⟨γ', -, e2⟩ := e _ (inv_mem h)
  obtain ⟨d, -, h1, β, h2, h3, h4, -⟩ := (o.inj.2 _).1 ⟨a, rfl⟩
  obtain rfl : β = o.mat a⁻¹ := left_inv_eq_right_inv h3 (by rw [← map_mul, mul_inv_cancel, map_one])
  choose A hA using (((lv D M).1 γ).1 k).2
  refine ⟨⟨0, one_pos, h1, _, h2, h3, h4, fun i j => by simp [e1, e2]⟩, 0, of A, Matrix.ext fun i j => ?_⟩
  simpa [e1, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hA i j))
theorem matInProof (colIdentityIntegrableGt : CoprimeSubalgebraConditionCondition_2) {S} (al : matrixInProof_3.PrimeValuationSubringCondition_2 S) (M0 : 0 < M) (M3Impl : 3 ∣ M) (is : Is o 1 (S.C D) M m) (hr : r.Prime) :
    FiniteDimensionalValuationSubring fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, DenEqvCondition D D (r ^ j) (o.mat η)) → intermediateFieldAlgebraicClosure m v.V Δ := by
  obtain ⟨N, inlInr_2, h⟩ := al D D
  refine impValuationSubring (maxGt (maxGt (impPrime (colIdentityIntegrableGt _ _ _ _ o m M0 M3Impl is)) (powGt_6 D.n hr.pos)) (algebraicNumbersIsFractionRingGt inlInr_2)) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a (h p hp c v).2.1 _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem secGt (M0 : 0 < M) (is : Is o 1 C M m) (i) : D.OpensDifferentiableAtToMulData fun y => T.ev (o.sec y) (m.z i) := ((o.isHomogeneousIdentity M 1 _ M0).2
  ⟨1, 1, fun _ => m.z i, fun _ => ⟨m.z1Impl i, fun a γ h e => m.fMembership_2 i a ((is.subMembership a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩).1.1
variable (L : matrixInProof_25 T T')
theorem algebraMapIdentity (ry : m'.RationalPointInProof AlgebraicNumbersImpl y) (submatrixInProof : m.RationalPointInProof AlgebraicNumbersImpl x) (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), m'.RationalPointInProof AlgebraicNumbersImpl (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨a, a0⟩ := L.evalEqFderiv y
  obtain ⟨i, i0⟩ := valueNeZero_12 m x
  have w := L.ev.2 a 1 _ (m.z1Impl i)
  have g : T'.ev y (L.lam a (m.z i)) ≠ 0 := by
    obtain ⟨u, rfl⟩ := h 1
    rw [renameEqAeval, one_smul] at i0
    exact w.2 y ▸ mul_ne_zero (pow_ne_zero _ a0) (right_ne_zero_of_mul i0)
  have b0Impl := Nat.mul_pos L.ev.1 one_pos
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (m.z i) / T'.ev y (L.lam a (m.z i))) b0Impl
  have s1 : s ∈ AlgebraicNumbersImpl := mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (e ▸ div_mem (submatrixInProof i) (totalDegreeEqAeval ry _))).of_pow b0Impl)
  lift s to ℂˣ using (ne_zero_pow b0Impl.ne' (e ▸ div_ne_zero i0 g)).isUnit
  obtain ⟨u, rfl⟩ := h s
  refine ⟨s, u, a, fun k => renameEqAeval s y k ▸ mul_mem s1 (ry k), mul_right_cancel₀ (right_ne_zero_of_mul (renameEqAeval u _ i ▸ i0)) ?_, rfl⟩
  rw [← renameEqAeval, ← pow_one (L.s a _), ← w.2, show T'.ev (s • y) _ = _ from w.1 s y, e, div_mul_cancel₀ _ g]
theorem derivMemW (u0 : U0Impl) (G : TwoFamGenSymData m' V p) {I₁ τ} (c : OverValuationCondition m' V y I₁ τ) {a} (e : t.1 = L.s a y) (I : toLexInProof m) {κ : ℂˣ} (hx : t • L.l y = κ • x)
    {W : Submodule ℂ (Fin (T.n + 1) → ℂ)} (hW : ∀ k, (fun b => coeff (.single k 1) (τ (L.lam a (m.z (I b))))) ∈ W) :
    (fun b => T.ev x (m.z (I b))) ∈ W ∧ ∀ (γ : ℂ → T'.X) (β : ℂ → T.X), γ 0 = y → β 0 = x →
      (∀ j f, T'.matrixInProof_16 j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) → (∀ i, DifferentiableAt ℂ (fun s => T.ev (β s) (m.z i)) 0) →
      (∀ᶠ s in 𝓝 0, ∃ u : ℂˣ, L.l (γ s) = u • β s) → (fun b => deriv (fun s => T.ev (β s) (m.z (I b))) 0) ∈ W := by
  have k : ∀ γ : ℂ → T'.X, γ 0 = y → (∀ j f, T'.matrixInProof_16 j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) →
      (fun b => deriv (fun s => T'.ev (γ s) (L.lam a (m.z (I b)))) 0) ∈ W := fun γ g d => by
    convert W.sum_mem fun k (_ : k ∈ Finset.univ) => W.smul_mem (deriv (fun s => T'.ev (γ s) (m'.z (I₁ k))) 0) (hW k) using 2 with b
    simp only [pderivEqTotalDegree u0 G c g d (L.lam a _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have w := fun i => L.ev.2 a 1 _ (m.z1Impl i)
  have v : ∀ i, T'.ev y (L.lam a (m.z i)) = κ * T.ev x (m.z i) := fun i => by rw [aevalIdentity_92 L e, hx, renameEqAeval]
  have d : ∀ j f, T'.matrixInProof_16 j f → HasDerivAt (fun s => T'.ev (Units.mk0 _ (Complex.exp_ne_zero s) • y) f) (j * T'.ev y f) 0 := fun j f h => by
    simpa [show ∀ s, T'.ev (s • y) f = _ from (h · y)] using ((Complex.hasDerivAt_exp 0).fun_pow j).mul_const (T'.ev y f)
  have r : (fun b => T.ev x (m.z (I b))) ∈ W := (W.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_pos L.ev.1 one_pos).ne') κ.ne_zero)).1 (by
    convert k _ (by simp) fun j f h => (d j f h).differentiableAt using 2 with b
    rw [(d _ _ (w _).1).deriv, v, ← mul_assoc]; rfl)
  refine ⟨r, fun γ β g g' d d' ev => ?_⟩
  obtain ⟨i, i0⟩ := valueNeZero_12 m x
  refine (W.smul_mem_iff (mul_ne_zero κ.ne_zero i0)).1 ?_
  convert W.add_mem (W.smul_mem (T.ev x (m.z i)) (k γ g d)) (W.smul_mem (κ * deriv (fun s => T.ev (β s) (m.z i)) 0 -
    deriv (fun s => T'.ev (γ s) (L.lam a (m.z i))) 0) r) using 1
  funext b
  have := EventuallyEq.deriv_eq (f := fun s => T'.ev (γ s) (L.lam a (m.z i)) * T.ev (β s) (m.z (I b)))
    (f₁ := fun s => T'.ev (γ s) (L.lam a (m.z (I b))) * T.ev (β s) (m.z i)) (ev.mono fun s ⟨u, h⟩ => by simp only [(w _).2, h, renameEqAeval]; ring)
  rw [deriv_fun_mul (d _ _ (w _).1) (d' _), deriv_fun_mul (d _ _ (w _).1) (d' _), g, g', v, v] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -this

theorem detMatrixInj (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (rangeLeStar : N.NumberFieldSubmoduleCondition) (lv : F.CanonicalHeightsImpl) (tm : MBImpl.ForAllDataIsLocalRingCondition) (injSubringIdentity : SubringIsDomainCondition) : FullConditionDynamicalSetting := by
  intro detMatrix submoduleFiniteDimensional subtypeEqIdeal _ u0 sub inj cardEqNatDegree cp rangeGam matrixMemSubgroup valuationCen oneLtLog derivationIdentity_6 inlLeExp adjoinIffDetMatrix pderivGt iffNeZero valuationLeFinrank ext msInProof colIdentityIntegrableGt S al D c 𝔱 M T o m factorialBoundIdentity M0 M3Impl is
  have := (pderivGt D c 𝔱 factorialBoundIdentity).2.1.to_subtype
  refine impValuationSubring (maxGtLeISup (R := fun (U : {U | ValuationPrimesFinrankCondition c 𝔱 U}) r _ => ElimSubmoduleCondition (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_) fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, differentiableAtInProof_34, φ, z, l⟩ := valuationLeFinrank D c 𝔱 U factorialBoundIdentity rk
  obtain ⟨T₁, o₁, m₁, hSec⟩ := towerImpl detMatrix (S.C D₁) three_pos dvd_rfl
  obtain ⟨ρ⟩ := cardEqNatDegree _ _ l.one.1
  obtain ⟨T', m', e, L, can, lp, differentiableAtGtTop⟩ := msInProof _ _ _ _ o m M0 M3Impl is _ _ _ _ o₁ m₁ three_pos dvd_rfl hSec _ z l.natDegreeEqQ.1
  refine impValuationSubring (maxGt (inlLeExp _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl hSec) (algebraicNumbersIsFractionRingGt three_pos)) fun r _ hr ⟨den, addBound⟩ x pxImpl submatrixInProof I => ?_
  have c1 : c = matrixInProof_4 (φ.map Int.cast) *ᵥ D₁.y₀ + z := matrixEqCast_5 (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, pyImpl, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.RationalPointInProof AlgebraicNumbersImpl y ∧ o₁.pr (e.x y) = D₁.y₀ ∧ t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (adjoinIffDetMatrix _ _ _ _ o₁ m₁ three_pos dvd_rfl hSec).1 _ (pderivGt _ _ _ l.one.1.1).1
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := algebraMapIdentity L (m' := m') (y := y) (fun i => by rw [e.minpolyIdentity.1, (e.act y).2.2]; exact r1 _) submatrixInProof fun t =>
      (o.im.2 _ _).1 (by rw [lp, (e.act y).1, secAdjoinIffEq, p1, pxImpl, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, secAdjoinIffEq, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := existsExistsInfinitePrimesIdeal (submoduleFiniteDimensional T' m' can) ((subtypeEqIdeal T' m' m').2 y ry)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _,
    by rintro _ ⟨k, rfl⟩ b; exact (rangeGam _ _ _ _ G₀ y I₁ τ₁ c₀).1 ry _ _, ?_, ?_⟩
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c factorialBoundIdentity.1.1).1.trans pxImpl.symm)
    obtain ⟨w1Impl, w2Impl⟩ := derivMemW L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, finsuppStrictBound, k, rfl⟩)
    · exact w1Impl
    obtain ⟨w₁, b0Impl, b1Impl, b2Impl⟩ := differentiableAtGt_5 ch auImpl rangeLeStar l a finsuppStrictBound k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans pyImpl.symm)
    refine w2Impl (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, b0Impl, h']))
      (congrArg _ finsuppStrictBound) (fun j f d => ?_) (fun i => differentiableAtGt_3 (secGt M0 is i) a.2.1 (differentiableOnGtBall a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (b2Impl _ (differentiableAtGtTop j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, secAdjoinIffEq, e.x.apply_symm_apply, (o₁.sc _ (b1Impl s u).1).1, (o.sc _ (a.2.1 s u)).1, matrixEqCast_5, (b1Impl s u).2])
  obtain ⟨A, submoduleSubfield_3, specInProof⟩ := m'.intCard fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2)
  obtain ⟨u, u1, primrecGtUnpair⟩ := c₀.2.1
  obtain ⟨Δ₁, -, g₁, -⟩ := (iffNeZero _ _ _ _ o₁ m₁ three_pos dvd_rfl hSec).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (fun t => addBound t.dvd) M0
  refine impValuationSubring (maxGt (maxGt (maxGt (impPrime (adjoinIffDetMatrix _ _ _ _ o m M0 M3Impl is).2) (maxGt (impPrimeGt_2 (submoduleFiniteDimensional T₁ m₁ o₁.can.1)) (impPrimeGt_2 (submoduleFiniteDimensional T' m' can))))
    (maxGt (impPrimeGt_2 (oneLtLog T T' m m' L).1) (maxGt (impPrimeGt_2 (cp _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl hSec)) (impPrimeGt_2 ((subtypeEqIdeal T m m).2 x submatrixInProof)))))
    (maxGt (maxGt (impPrimeGt_2 ((subtypeEqIdeal T' m' m').2 y ry)) (maxGt (valuationEqOne_43 (totalDegreeEqAeval ry (prodMemF m' u I₁)) fun t => by simp [t] at primrecGtUnpair)
      (algebraicNumbersIsFractionRingGt (Nat.pos_of_ne_zero (m'.op.2 A submoduleSubfield_3.op))))) (maxGt (matInProof colIdentityIntegrableGt al M0 M3Impl is hr) (maxGt (matInProof colIdentityIntegrableGt al three_pos dvd_rfl hSec hr) den))))
    fun p v hp ⟨⟨⟨⟨G, colIdentity, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, MvPolynomialCarrier_2⟩, ⟨TotalDegreeMatrixCondition, wittVector, n⟩, K, K₁, den⟩ => ?_
  have integrableGt : ∀ a i y I τ, OverValuationCondition m' v.V y I τ → subringInProof_21 v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (injSubringIdentity T' m' _ p G' A submoduleSubfield_3.op submoduleSubfield_3.le (tm T' m' _ p G' A ⟨submoduleSubfield_3.op, submoduleSubfield_3.le, submoduleSubfield_3.idealEqLog⟩ n)).1 y I τ c _
      (m'.valuationBound_12.2 ⟨specInProof (a, i), (m'.valuationBound_12.1 (b a _ (m.topBound bot_le (m.lamMembership _ i)))).2⟩)
  obtain ⟨f1, f2, f3Impl⟩ := derivationIdentity_6 _ _ m₁ m' e _ p G₁ G'
  have natDegreeEqQ : ∀ y' ∈ D.submoduleSubmodule U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.Pt v.V y ∧ t.1 = L.s a y ∧ m.Pt v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := existsValuationSubringAlgebraMap (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [secAdjoinIffEq, lp, (e.act _).1, secAdjoinIffEq, e.x.apply_symm_apply, (o₁.sc _ k').1, matrixEqCast_5]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f b1Impl f' b2Impl d d' h valuationBound_4 => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := natDegreeEqQ y' k
    exact (colIdentity _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : OverValuationCondition m' v.V y I₁ τ₁ := ⟨TotalDegreeMatrixCondition, ⟨u, u1, wittVector⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.matrixInProof_16 j f → (∀ y I τ, OverValuationCondition m v.V y I τ → subringInProof_21 v.V (τ f)) → (∀ a, ConeConditionCastAddCondition m' v.V (L.lam a f)) →
      (∀ y, m.Pt v.V y → o.pr y ∈ D.submoduleSubmodule U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, OverValuationCondition m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f b1Impl d h nlImpl =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := natDegreeEqQ _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [valuationIdentity_47 d (valuationEqOne_20 h3 P), ← aevalIdentity_92 L h2]
      exact (valuationCen T' m' _ p G').1 _ (b a f b1Impl) (nlImpl a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := matrixMemSubgroup T' m' _ p G' y I₁ τ₁ c₁
      rw [← (oneLtLog T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (subringLam L sub inj G q integrableGt d h a c₁)).2.1 (nlImpl a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (aevalEqZero_2 L sub inj G b q integrableGt valuationCen G' (Δ' := subgroupEquiv_3 o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) MvPolynomialCarrier_2
    ((f3Impl Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => multiplicativeIff lv hSec g₁ ((e.minpolyIdentity.2.1 a).1 k)) TotalDegreeMatrixCondition ((f3Impl Δ₁).2 y (den Δ₁ _ g₁ pyImpl ((f1 y).1 TotalDegreeMatrixCondition)))
    (f2 cp) ry (comapDistinct (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    b1Impl b2Impl d d' h valuationBound_4).elim (fun n => ⟨f, .inl rfl, fn j f b1Impl d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' b2Impl d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, secAdjoinIffEq, (e.act _).2.1, o.eqv, o₁.eqv, pxImpl, pyImpl, c1]
    show matrixInProof_4 _ *ᵥ _ = _ *ᵥ matrixInProof_4 (μ η') *ᵥ _ + _
    rw [mulVec_add, mvPolynomialIdentity_115 l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← PureShimura.L.mulIdentity_4, ← PureShimura.L.mulIdentity_4, w]

end PureShimura.HeckeFrobenius.hInlGt
