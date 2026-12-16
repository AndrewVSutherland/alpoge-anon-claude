import P.SiegelThetaBounds.IntegralClosureBounds.WithReducibleRepeat
import P.SiegelThetaBounds.IntegralClosureBounds.BallMemBallSelf
import P.SiegelSubdomainBounds.MumfordTateBounds.XBoundRepeat
import P.SiegelThetaBounds.IntegralClosureBounds.IsIntegralElemSuccMul
import P.SiegelThetaBounds.IntegralClosureBounds.BinaryPolynomial

set_option autoImplicit false

noncomputable section
namespace SiegelOptimalBounds.G
open SiegelModularVarieties SiegelModularVarieties.N Matrix

theorem ackBound_15 (k x : ℕ) : iteratedTower k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, addEqPow, pow_add]
    have h1 : 2 ^ iteratedTower k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ iteratedTower k x = z at h1 ⊢
    omega

theorem ackBound_16 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, addIdentity_47]
    refine (ackBound_15 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem addLeAck_7 (g : ℕ) : 65536 + g ≤ ack 5 (g + 14) := by
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) le_rfl)
  have h3 := g.lt_two_pow_self
  rw [ack_three, add_assoc, pow_add]
  generalize 2 ^ g = y at h3 ⊢
  omega

theorem valuationConditionAlgebraMap (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (coreInProof_16 : SequenceOfBlowupsCondition.LieSubalgebraSubmoduleCondition) (t3Impl : SequenceOfBlowupsCondition.SpanBoundArithmeticActionCondition) (conn : SequenceOfBlowupsCondition.ClosureIsPreconnectedCondition) (powBoundInProof_184 : SequenceOfBlowupsCondition.SubmoduleSubmonoidMatrixCondition_9)
    (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) : SubMembershipValuationCondition := by
  intro g M hM hd
  obtain ⟨hred, hbase, hconj, heightLeFinrank, hrel⟩ := nontrivialTensorProduct
  obtain ⟨R, hR, hg, hA⟩ : ∃ R, ContainsSpecialLinearImpl R ∧ g ≤ R ∧ E 4 R ≤ ack 5 (g + 99) := ⟨65536 + g, Nat.le_add_right _ _,
    Nat.le_add_left _ _, (ackBound_16 (addLeAck_7 g) 4).trans (ack_le_ack le_rfl (by omega))⟩
  have natDegreeBound : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M := fun a h0 h => (Nat.dvd_factorial h0 (h.trans hA)).trans hd
  have varsX_2 : E 4 R ≤ M := hA.trans ((Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd))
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

end SiegelOptimalBounds.G
