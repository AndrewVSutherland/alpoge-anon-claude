import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial
import P.SiegelThetaBounds.IntegralClosureBounds.ValuationConditionAlgebraMap
import P.SiegelThetaBounds.ThetaNullValues.RedOneLeTwo
import P.SiegelModularVarieties.ThetaCharacteristicMaps.ExpCondition

set_option autoImplicit false

noncomputable section
namespace MixedSiegelBounds.G
open SiegelModularVarieties SiegelModularVarieties.N SiegelOptimalBounds SiegelOptimalBounds.G Matrix

theorem addLeM_5 {k g M : ℕ} (h : subringInProof k g M) : ContainsSpecialLinearImpl (g + 65536) ∧ (∀ a, 0 < a → a ≤ E k (g + 65536) → a ∣ M) ∧
    E k (g + 65536) ≤ M :=
  ⟨Nat.le_add_left _ _, fun _ h0 l => (Nat.dvd_factorial h0 l).trans h.2,
    (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)⟩

theorem valuationCondition_63 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (coreInProof_16 : SequenceOfBlowupsCondition.LieSubalgebraSubmoduleCondition) (t3Impl : SequenceOfBlowupsCondition.SpanBoundArithmeticActionCondition) (conn : SequenceOfBlowupsCondition.ClosureIsPreconnectedCondition) (powBoundInProof_184 : SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition_9)
    (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {g M R : ℕ} (hM : 0 < M) (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (natDegreeBound : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M)
    (varsX_2 : E 4 R ≤ M) : SiegelOptimalBounds.ValuationCondition g M (E 20 M) := by
  obtain ⟨hred, hbase, hconj, heightLeFinrank, hrel⟩ := nontrivialTensorProduct
  have bM : ContainsSpecialLinearImpl M := (hR.E 4).mono varsX_2
  have intermediateFieldInProof_7 : g ≤ M := (cardLeMinpoly 4 hg).trans varsX_2
  have tendstoGtAtTop := polynomialIdentityPos g
  have r1 := mulBoundInProof_14 hR hg
  have hLeTransIdentity_32 : polynomialIdentity g ≤ M := le_trans (by omega) ((up r1).trans varsX_2)
  have dBImpl : ∀ n, n ≤ E 1 R → relInProof_3 g n * polynomialIdentityFactorial_2 g ∣ M := fun n hn => natDegreeBound _ (Nat.mul_pos (valuePos_71 g n) (valuePos_99 g))
    (up (j := 2) (addIdentity_3 1 1 R ▸ mulBoundInProof_126 (hR.E 1) (cardLeMinpoly 1 hg) (by omega) hn))
  obtain ⟨mulLePow, b1Impl, supportEqUpdate⟩ := hbase g (polynomialIdentity g) M tendstoGtAtTop hM ((dvd_mul_right _ _).trans (dBImpl _ (by omega)))
  obtain ⟨-, aclInProof, -⟩ := hbase g (8 * polynomialIdentity g) M (by omega) hM ((dvd_mul_right _ _).trans (dBImpl _ r1))
  have c0 : (0 : ℝ) < 1 / polynomialIdentity g := by positivity
  rw [show (1 : ℝ) / ((8 * polynomialIdentity g : ℕ) : ℝ) = 1 / polynomialIdentity g / 8 by push_cast; ring] at aclInProof
  have hL : MatrixZModCondition g M (univFilter_2 g M) := ⟨hM, mulLePow, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((hred g).1 τ hτ).imp fun γ h => (hred g).2 _ h, normIdentity_33 g _ c0, aclInProof⟩
  have s1 := (heightLeFinrank g).2 M hM (natDegreeBound _ (heightLeFinrank g).1 (factorialBoundPolynomialIdentityLe_2 subgroupSize hR hg (subalgebraBound hR)))
  have s2 := rangePolynomialIdentityLe subgroupSize bM intermediateFieldInProof_7 le_rfl (subalgebraBound bM)
  have q1Impl := (hrel g).2 M hM (natDegreeBound _ (hrel g).1 (up (unfoldRepeatLe hR hg)))
  have q2Impl : rel g M ≤ E 20 M := up (relLeLab bM intermediateFieldInProof_7 le_rfl)
  have e1 : mulEqSubring g (polynomialIdentity g) ≤ E 20 M := up (unfoldRepeatLe_2 bM intermediateFieldInProof_7 hLeTransIdentity_32)
  have s3Impl : factorialRange_4 PosDefIsUnitTheory.size g M ≤ E 20 M := up s2.1
  have s4Impl : rangeFactorial_8 PosDefIsUnitTheory.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := rBound 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (lowBound bM intermediateFieldInProof_7 le_rfl).2
  generalize E 20 M = b at q2Impl e1 s3Impl s4Impl h1 h2 ⊢
  generalize factorialRange_4 PosDefIsUnitTheory.size g M = A at s1 s3Impl
  generalize rangeFactorial_8 PosDefIsUnitTheory.size g = B at s1 s4Impl
  have e0 : (0 : ℝ) < mulEqSubring g (polynomialIdentity g) := Nat.cast_pos.2 (by unfold mulEqSubring; positivity)
  have e2 : (mulEqSubring g (polynomialIdentity g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have e3Impl : 1 / (b : ℝ) ≤ 1 / mulEqSubring g (polynomialIdentity g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (lowBound hR hg hg).1).trans varsX_2, ⟨h1, h2⟩, natDegreeBound 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    ThetaGaloisAction.factorialDvdPowSelf l1 l2Impl (fun L h h' => ?_) (hconj g) hM (dBImpl 1 (by omega)), SequenceOfBlowupsCondition.ballMemBallSelf j2Impl coreInProof_16 t3Impl conn powBoundInProof_184 hL,
    ⟨(hred g).1, (hred g).2, hLeTransIdentity_32.trans h1⟩, b1Impl, fun τ hτ => ?_, fun τ k _ c₀ y k1Impl k2Impl k3 => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨k1Impl, k2Impl, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at k2Impl
    exact ⟨k1Impl, _, k2Impl⟩
  · obtain ⟨⟨i, k1Impl⟩, k2Impl, k3⟩ := supportEqUpdate τ hτ
    refine ⟨⟨i, e3Impl.trans k1Impl⟩, fun i => (k2Impl i).trans e2, fun T hT => (k3 T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right e3Impl
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y k1Impl k2Impl k3).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 s3Impl)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) s4Impl) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, psImpl, idealSpan⟩ := q1Impl.1 c
    exact ⟨P, p0, psImpl.mono q2Impl (pow_le_pow_right₀ one_le_two q2Impl), fun τ hτ s => idealSpan s τ hτ⟩
  · obtain ⟨P, p0, psImpl, idealSpan⟩ := q1Impl.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ psImpl).1.trans q2Impl), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, valuationLtOne, ← det_transpose]
      exact idealSpan s τ hτ

def SubringValuationConditionCondition_2 : Prop := ∀ g M, subringInProof 5 g M → SiegelOptimalBounds.ValuationCondition g M (E 20 M)

theorem valuationCondition_54 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (coreInProof_16 : SequenceOfBlowupsCondition.LieSubalgebraSubmoduleCondition) (t3Impl : SequenceOfBlowupsCondition.SpanBoundArithmeticActionCondition) (conn : SequenceOfBlowupsCondition.ClosureIsPreconnectedCondition) (powBoundInProof_184 : SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition_9)
    (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {g M : ℕ} (h : subringInProof 4 g M) : SiegelOptimalBounds.ValuationCondition g M (E 20 M) :=
  valuationCondition_63 l1 l2Impl j2Impl coreInProof_16 t3Impl conn powBoundInProof_184 p1 h.1 (subringInProof.factorialBound g) (Nat.le_add_right _ _) (fun _ => h.aDvdM) h.le

theorem valuationConditionConn (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (coreInProof_16 : SequenceOfBlowupsCondition.LieSubalgebraSubmoduleCondition) (t3Impl : SequenceOfBlowupsCondition.SpanBoundArithmeticActionCondition) (conn : SequenceOfBlowupsCondition.ClosureIsPreconnectedCondition) (powBoundInProof_184 : SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition_9)
    (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) : SubringValuationConditionCondition_2 := fun _ _ h => valuationCondition_54 l1 l2Impl j2Impl coreInProof_16 t3Impl conn powBoundInProof_184 p1 (h.mono (by norm_num) le_rfl)

theorem wittVectorIdentity_23 {g M : ℕ} (τ : Pt g) (c : toLexInProof g M) (z : Fin g → ℂ) :
    OptimalSubvarieties.ThetaGaloisOrbits.tendstoGtAtTop_2 M τ c z = OptimalSubvarieties.B.wittVector_6 τ (fun i => ((c i : ℕ) : ℝ) / M) z := by
  refine tsum_congr fun n => ?_
  have ha : (fun j => -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = -OptimalSubvarieties.B.coeffIdentity_3 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [OptimalSubvarieties.B.coeffIdentity_3]
  have hb : (fun j => ((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = OptimalSubvarieties.B.coeffEqConstantCoeff fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [OptimalSubvarieties.B.coeffEqConstantCoeff]
  have hu : (fun j => (n j : ℂ) + -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      OptimalSubvarieties.B.ofRealEqOne n - OptimalSubvarieties.B.coeffIdentity_3 fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [OptimalSubvarieties.B.coeffIdentity_3, OptimalSubvarieties.B.ofRealEqOne, sub_eq_add_neg]
  simp only []
  rw [hu, ha, hb, OptimalSubvarieties.B.coeffIdentityWittVector, neg_dotProduct]
  congr 1; ring

open SiegelModularVarieties.SchemeSettingImpl Arithmetic.AbelianHeights MvPolynomial in
theorem aevalEqZero_176 {g M : ℕ} (hM : 0 < M) (hd : dualRel g ∣ M) (f : Option (SequenceOfBlowupsCondition.matrixInProof_34 g) → toLexInProof g M) (c : Fin (g + 2) → toLexInProof g M) :
    ∃ P : MvPolynomial (Option (SequenceOfBlowupsCondition.matrixInProof_34 g) ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ IntegralClosureBounds.submoduleInProof_10 P (rel g M) (2 ^ rel g M) ∧
      ∀ τ ∈ pNeEval g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
        aeval (Sum.elim (fun i => s * spanBound M τ (f i)) fun j => s' * OptimalSubvarieties.ThetaGaloisOrbits.tendstoGtAtTop_2 M τ (c j) z) P = 0 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨P, p0, pb, idealSpan⟩ := (SpecialLinearGroupData.slopeInProof idealMvPolynomial_11 hM hd).2.2.2 (fun i => subMemSubmodule (f i))
    fun j => subMemSubmodule (c j)
  obtain ⟨R, tendstoGtAtTop, normLeC, zMod_7⟩ := spaceNeMvPolynomial (n := 8 * M ^ 2) (by positivity) p0 (submoduleInProof_346 pb)
    (fun o => (subringIdentity (Sum.elim f c o))⁻¹) fun o => by rw [inv_pow, subringIdentityEqOne, inv_one]
  refine ⟨R, tendstoGtAtTop, normLeC, fun τ hτ z s s' => zMod_7 _ ?_⟩
  refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (idealSpan ((s, s'), τ, z) hτ)
  rcases o with i | j
  · have := subringIdentityNeZero (f i)
    simp only [Sum.elim_inl, spanBoundIdentity_2]; field_simp
  · have := subringIdentityNeZero (c j)
    simp only [Sum.elim_inr, wittVectorIdentity_23, OptimalSubvarieties.B.wittVectorEqSubringIdentity]; field_simp

theorem expBound_110 {R g D : ℕ} (hR : ContainsSpecialLinearImpl R) (hg : g ≤ R) (hD : D ≤ R) : HMFractAddFloorTheory.expInProof_95 g D ≤ E 1 R ∧ HMFractAddFloorTheory.expInProof_88 g D ≤ E 1 R := by
  unfold HMFractAddFloorTheory.expInProof_95 HMFractAddFloorTheory.expInProof_88
  refine ⟨integralBoundEqMin hR ?_, integralBoundEqMin hR ?_⟩
  all_goals repeat' first | exact Le.subInProof_2 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.primrecGtFactorial | apply Le.max | apply Le.intermediateFieldGt | apply lamDivLeSelf) | exact Le.ackBound

theorem leAddRightValuationCondition (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (coreInProof_16 : SequenceOfBlowupsCondition.LieSubalgebraSubmoduleCondition) (t3Impl : SequenceOfBlowupsCondition.SpanBoundArithmeticActionCondition) (conn : SequenceOfBlowupsCondition.ClosureIsPreconnectedCondition) (powBoundInProof_184 : SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition_9)
    (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) (hq : ∀ g M, 0 < M → ∀ T, T ∈ univFilter_2 g M ↔ GaloisOrbitLemmas.CardSubalgebraCondition T) (evalMemMul : ValuationConditionSubringCondition_2) (eqn : ValuationConditionSubringCondition) (ht : SubringValuationConditionCondition) : SubringSubCondition_2 := by
  intro g M h
  obtain ⟨hR, natDegreeBound, hCardIdentity_13⟩ := addLeM_5 h
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have hM := h.1
  generalize g + 65536 = R at hR natDegreeBound hCardIdentity_13 hg
  have valuationLtOne := valuationCondition_63 l1 l2Impl j2Impl coreInProof_16 t3Impl conn powBoundInProof_184 p1 hM hR hg (fun a h0 l => natDegreeBound a h0 (up l)) ((up le_rfl).trans hCardIdentity_13)
  have bM : ContainsSpecialLinearImpl M := (hR.E 6).mono hCardIdentity_13
  have intermediateFieldInProof_7 : g ≤ M := (cardLeMinpoly 6 hg).trans hCardIdentity_13
  obtain ⟨e1, -⟩ := evalMemMul g M _ valuationLtOne
  have lv : GaloisOrbitLemmas.subringInProof g M := ⟨dvd_trans ⟨4, rfl⟩ valuationLtOne.dvd, ⟨_, valuationLtOne.maxIdentity, hq g M hM⟩, valuationLtOne.overSpec, _, e1⟩
  have e2 := eqn g M _ valuationLtOne lv
  rw [addIdentity_3] at e1 e2
  have lamIdentity : ∀ k, 50 ≤ k → ValuationConditionSubringCondition_3 g M (E k M) := fun k hk =>
    ⟨valuationLtOne.mono (monotoneNatOfLeSuccXBoundLe (by omega) M), e1.mono (monotoneNatOfLeSuccXBoundLe hk M), e2.mono (monotoneNatOfLeSuccXBoundLe (by omega) M)⟩
  have h1 := ht g M _ lv (lamIdentity 55 (by norm_num))
  rw [addIdentity_3] at h1
  have r1 := mulBoundInProof_14 hR hg
  obtain ⟨w1Impl, w2Impl⟩ := expBound_110 (D := polynomialIdentity g) (hR.E 1) (cardLeMinpoly 1 hg) (by omega)
  rw [addIdentity_3] at w1Impl w2Impl
  have lw := HMFractAddFloorTheory.expCondition_4 (C := (E 95 M : ℕ)) (polynomialIdentityPos g) ((up w1Impl).trans hCardIdentity_13) (Nat.cast_le.2 (cardLeMinpoly 95 ((up w2Impl).trans hCardIdentity_13)))
  have q2Impl : rel g M ≤ E 95 M := up (relLeLab bM intermediateFieldInProof_7 le_rfl)
  refine ⟨⟨lamIdentity 95 (by norm_num), h1⟩, ⟨valuationLtOne.maxIdentity, ⟨one_div_pos.2 (Nat.cast_pos.2 (polynomialIdentityPos g)), fun τ hτ =>
    (valuationLtOne.red.1 τ hτ).imp fun γ h => valuationLtOne.red.2.1 _ h⟩, valuationLtOne.base, ⟨_, Nat.cast_pos.2 (hM.trans_le (rBound 95 M)), lw⟩, valuationLtOne.overSpec⟩,
    lw, fun f c => ?_⟩
  obtain ⟨P, p0, psImpl, idealSpan⟩ := aevalEqZero_176 hM (natDegreeBound _ (dualRelRel g).1 (up (unfoldRepeatLe hR hg))) f c
  exact ⟨P, p0, psImpl.mono q2Impl (pow_le_pow_right₀ one_le_two q2Impl), idealSpan⟩

end MixedSiegelBounds.G
