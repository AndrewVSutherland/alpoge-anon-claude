import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition
import P.SpecialClosureComplexity.AuxiliaryModularForms.MvPolynomialLogPos
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.BSpan

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex PureShimura.Z.subringInProof
open SubgroupZModCondition (MvPolynomialIsHomogeneousCondition_2)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition SubmoduleMvPolynomialCondition PowLePowRightOneLeTwoCondition CardCondition Le KeepKeepData RankMatrixCondition ZsImpl EtaleCoordinates existsFderivContDiff)
open InvariantKernel (PlaceValuationIdentityCondition)
open W.BaseChangeLmulCharpolyBaseChangeTheory (mvPolynomialLin)
open SpecialClosureComplexity (submoduleInProof_31 CardConditionLogCondition)
open PureShimura.AlgebraicCoordinates.T
variable {D₀ D : Dt} {S : EvenAevalIdentityValuationData} {n c : ℕ} {r : Dt → ℕ → ℕ} {z : ∀ D M, MatrixMvPolynomialCondition D.n ℝ → Fin (r D M) → ℂ}
theorem existsSubmoduleAlg {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (s0 : IsStarProjectionCondition D₀) (_ : c ≤ submoduleInProof_30) (kl : (isKillingDistinct D₀.L ℤ).det.natAbs ≤ PureShimuraBounds.A 6 submoduleInProof_30)
    (mvPolynomialInProof_7 : PureShimuraBounds.NumberFieldFullCondition.TrueCondition S D₀ ((PureShimuraBounds.NumberFieldFullCondition.detBound D₀ + 5) ^ c) submoduleInProof_30 (z D₀ 3)) (h : PureShimuraBounds.NumberFieldFullCondition.minimalInProof S D₀ (n + D₀.n) c r z) : ∃ c ≤ PureShimuraBounds.A 30 submoduleInProof_30, PureShimuraBounds.NumberFieldFullCondition.algInProof_3 S D₀ n c := by
  replace h := fun D ι X a b c d => h D ι X 3 a b c three_pos dvd_rfl d
  obtain ⟨c₀, -⟩ := addBound_2 D₀
  have b0Impl := detNatAbs (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) b0Impl (by omega)).1
  obtain ⟨ρ, d₀, k, _, ackBound_4, d0, -, mvPolynomialInProof, t0, -⟩ := mvPolynomialInProof_7 _ e0
  obtain ⟨b, _, hb⟩ : ∃ b ≤ submoduleInProof_30, (submoduleInProof_30 : ℝ) ≤ b := ⟨_, le_rfl, le_rfl⟩
  clear mvPolynomialInProof_7
  generalize (isKillingDistinct D₀.L ℤ).det.natAbs = a at b0Impl e0 kl
  have : w₀ ≤ PureShimuraBounds.A 9 submoduleInProof_30 := (le_self_add.trans e0.pos.2.2.2.2).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  have finrankEqSubmodule : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (powBoundInProof_29 (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have existsIsUnitFactorial_2 : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := finrankEqSubmodule X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun D ι X s l toAffinePoint => ?_⟩
  obtain ⟨⟨w, e1, z1Impl, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (impOfNatLe_3 toAffinePoint (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (impOfNatLe_3 b0Impl (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, supIdentityBound e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (existsIsUnitFactorial_2 X)), z1Impl, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (existsIsUnitFactorial_2 X)), fun N α mulLeMulLeftInlInr dα inlInr_2 => ?_⟩
  · have analyticAtInProof : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ a => ⟨etaleCoordinates_3 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (finrankEqSubmodule X _ analyticAtInProof)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N inlInr_2
  obtain ⟨j, hj, t1, t2⟩ := h3 α (impOfNatLe_3 mulLeMulLeftInlInr le_rfl (by omega)) dα
  have analyticAtInProof := Real.log_natCast_nonneg N
  refine ⟨⟨mulLeMulLeftInlInr.2.2.1, mulLeMulLeftInlInr.2.2.2.1⟩, mul_pos p1 mvPolynomialInProof, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (AutomorphicForms.P.pullIff c₀).2 (((((((AutomorphicForms.P.pullIff c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ d0)
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ ackBound_4) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => generalPositionDominates (addGtPow (t1 i) t0 mvPolynomialInProof z0.1) (le_trans ?_ (finrankEqSubmodule X _ analyticAtInProof)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (supIdentityEqNone e0 q)
    have := (valueNonposIsIntegral (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
theorem existsSubmodule_44 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (s0 : IsStarProjectionCondition D) (_ : c ≤ submoduleInProof_30) (kl : (isKillingDistinct D.L ℤ).det.natAbs ≤ PureShimuraBounds.A 6 submoduleInProof_30)
    (mvPolynomialInProof_7 : PureShimuraBounds.NumberFieldFullCondition.TrueCondition S D ((PureShimuraBounds.NumberFieldFullCondition.detBound D + 5) ^ c) submoduleInProof_30 (z D 3)) (h : PureShimuraBounds.NumberFieldFullCondition.minimalInProof S D (n + D.n) c r z) : ∃ c ≤ PureShimuraBounds.A 30 submoduleInProof_30, PureShimuraBounds.NumberFieldFullCondition.LogDetBoundCondition S D c := by
  obtain ⟨c₀, -⟩ := addBound_2 D
  have b0Impl := detNatAbs (D := D)
  obtain ⟨⟨w, e0, -⟩, h3⟩ := h D 1 _ 3 s0 (by omega) b0Impl three_pos dvd_rfl (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D 1 3 s0 b0Impl three_pos dvd_rfl (by omega)
  obtain ⟨ρ, d₀, k, _, ackBound_4, d0, totalDegreeEqElim, mvPolynomialInProof, t0⟩ := mvPolynomialInProof_7 w e0
  obtain ⟨-, -, -, finsuppStrictBound, analyticAtInProof⟩ := e0.pos
  obtain ⟨ρ₁, e1⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w₂) p1
  have : w ≤ PureShimuraBounds.A 9 submoduleInProof_30 := (le_self_add.trans analyticAtInProof).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  have : w₁ ≤ PureShimuraBounds.A 9 submoduleInProof_30 := (le_self_add.trans lw).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  have : w₂ ≤ PureShimuraBounds.A 9 submoduleInProof_30 := (le_add_self.trans lw).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  have kw := mul_pos mvPolynomialInProof finsuppStrictBound
  refine ⟨(k + w + (w * w₁ + k * w * w₂)) * ((w₁ + w₂ + (w + k * w)) * (w * submoduleInProof_30 + 1)) + (w + w * w₁ * k + k * w * w₂ * w) +
    ((isKillingDistinct D.L ℤ).det.natAbs + 3 + 1) * c, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, w, w * w₁ * k, k * w * w₂ * w, finsuppStrictBound, by positivity, by positivity,
    le_add_self.trans le_self_add, fun N inlInr_2 => ?_⟩
  obtain ⟨d, d1, sumSubDistribSubEqAddNegGt, h3⟩ := h3 N inlInr_2
  have l1 := Real.log_natCast_nonneg N
  have f := powBoundInProof_29 (t := Real.log N + 2) (by linarith) ((isKillingDistinct D.L ℤ).det.natAbs + 3) ((k + w + (w * w₁ + k * w * w₂)) *
    ((w₁ + w₂ + (w + k * w)) * (w * submoduleInProof_30 + 1)) + (w + w * w₁ * k + k * w * w₂ * w)) c
  rw [add_assoc _ (Real.log N), add_comm _ (Real.log N + 2)] at sumSubDistribSubEqAddNegGt h3
  have u : 1 ≤ (Real.log N + 2 + ((isKillingDistinct D.L ℤ).det.natAbs + 3 : ℕ)) ^ c := one_le_pow₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _))
  generalize (Real.log N + 2 + ((isKillingDistinct D.L ℤ).det.natAbs + 3 : ℕ)) ^ c = T at f sumSubDistribSubEqAddNegGt h3 u
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (w * submoduleInProof_30 + 1) * T := ⟨_, rfl⟩
  have w1Impl : (1 : ℝ) ≤ w := Nat.one_le_cast.2 finsuppStrictBound
  have intermediateFieldFrame : (submoduleInProof_30 : ℝ) ≤ w * submoduleInProof_30 := le_mul_of_one_le_left submoduleInProof_30.cast_nonneg w1Impl
  have B1Impl : (w * submoduleInProof_30 : ℝ) ≤ B := hB ▸ (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) u)
  have B2Impl : T ≤ B := hB ▸ le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_left (by positivity))
  have constantZeroImpl : 0 ≤ B := by linarith
  have MatrixDetCondition : (submoduleInProof_30 : ℝ) ≤ (w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B := (intermediateFieldFrame.trans B1Impl).trans (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left constantZeroImpl (Nat.one_le_cast.2 (by omega))))
  have z1Impl := W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.pow totalDegreeEqElim w) B1Impl
  have z2Impl := W.ConsInjectiveIffLinearIndependentTheory.mono sumSubDistribSubEqAddNegGt B2Impl
  have powMemAddSubmonoid := W.ConsInjectiveIffLinearIndependentTheory.mul (W.ConsInjectiveIffLinearIndependentTheory.pow z1Impl (w₁ + w₂)) (W.ConsInjectiveIffLinearIndependentTheory.pow z2Impl (w + k * w))
  have finCasesExacts := W.ConsInjectiveIffLinearIndependentTheory.mono totalDegreeEqElim MatrixDetCondition
  replace f := le_trans (a := (k + w : ℕ) * ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B) + (w * w₁ + k * w * w₂ : ℕ) *
    ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B)) (by
      rw [Nat.cast_add (_ * _) (w + _ + _), add_assoc, add_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by rw [hB]; push_cast; ring)) (by positivity)) f
  refine ⟨_, mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ d0)) (pow_ne_zero _ d1))) (pow_ne_zero _ d0),
    W.ConsInjectiveIffLinearIndependentTheory.mono (W.ConsInjectiveIffLinearIndependentTheory.mul (W.ConsInjectiveIffLinearIndependentTheory.pow powMemAddSubmonoid _) (W.ConsInjectiveIffLinearIndependentTheory.pow finCasesExacts _)) f, fun α b dα => ?_⟩
  obtain ⟨j, hj, t⟩ := h3 α b dα
  have t1 : KeepKeepData D.X B (d₀ ^ w) w (k * w) (fun y i => (S.C D).θ 3 (aevalIff_2 α y) i ^ w) fun y => ρ • z D 3 (aevalIff_2 α y) :=
    ⟨fun i => generalPositionDominates (impGt_2 (mvPolynomialLin _ _ Unit _ _ 0 _ _ _ _ 0 finsuppStrictBound (t0.2 i)).2.2.1 b.2.2.2.1) B1Impl fun _ _ => (mul_pow _ _ _).symm,
      fun i => generalPositionDominates (impGt_2 (mvPolynomialLin _ _ Unit _ _ 0 _ _ _ _ 0 finsuppStrictBound (t0.1 i)).2.1 b.2.2.2.1) B1Impl fun _ _ => by rw [mul_pow, pow_mul]⟩
  have t2 := onePosLeRflGt t1 (σ := fun y => (ρ₁ / ρ * j y) ^ k) (τ := fun y => ρ₁ / ρ * j y) fun _ => (pow_mul _ _ _).symm
  rw [show (fun y => (ρ₁ / ρ * j y) • ρ • z D 3 (aevalIff_2 α y)) = fun y => ρ₁ • j y • z D 3 (aevalIff_2 α y) from funext fun y => by
    rw [smul_smul, smul_smul, mul_right_comm, div_mul_cancel₀ _ ackBound_4]] at t2
  exact ⟨_, (AutomorphicForms.P.pullIff c₀).2 ((((AutomorphicForms.P.pullIff c₀).1 hj).const_mul (ρ₁ / ρ)).pow k), leRflMulPow (mulCommLeOfEq (mulCommLeOfEq t2
    (onePosLeRflGt (leRflMulPow t B2Impl) (σ := fun _ => ρ₁) (τ := fun _ => ρ) fun _ => e1) z1Impl z2Impl finsuppStrictBound kw p1 p2) (leRflMulPow t0 MatrixDetCondition) powMemAddSubmonoid finCasesExacts
      (mul_pos finsuppStrictBound p1) (mul_pos kw p2) mvPolynomialInProof finsuppStrictBound) f⟩
theorem algInProof_11 (h : PureShimuraBounds.NumberFieldFullCondition.LogDetBoundCondition S D c) : PureShimuraBounds.NumberFieldFullCondition.algInProof_4 S D (c + (0 + 1) * c) := fun y q η α N hValuePos_3 p hm totalDegreeIffEval => by
  obtain ⟨e, w, w', e0, finsuppStrictBound, -, l, h⟩ := h
  obtain ⟨d, d0, -, h⟩ := h N totalDegreeIffEval.1
  have dα := denDvdQ_2 totalDegreeIffEval.1 (detIff.1 totalDegreeIffEval).2.2.1
  obtain ⟨j, -, t⟩ := h α (detNatAbs_2 (idealIsGeneral hm totalDegreeIffEval.2.1) totalDegreeIffEval.1 dα) dα
  have analyticAtInProof := Real.log_natCast_nonneg N
  obtain ⟨n0, s, s0, hs⟩ := cardCondition_20 t d0 finsuppStrictBound (by positivity) q p
  obtain ⟨τ, a⟩ := IsAlgClosed.exists_pow_nat_eq (s * j y) e0
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 n0
  refine ⟨(b3Impl _).model.ne _ (hm.2 y q), τ, ne_zero_pow e0.ne' (a.trans_ne (mul_ne_zero s0 (left_ne_zero_of_mul n1))), fun i =>
    natAbsInProof_3 e0 (by positivity) ?_⟩
  rw [mul_pow, a, mul_assoc]
  refine W.ConsInjectiveIffLinearIndependentTheory.mono (hs i) (le_trans ?_ (powBoundInProof_29 (by linarith) 0 c c))
  rw [Nat.cast_zero, add_zero, add_one_mul, add_comm]
  exact add_le_add (mul_le_mul (Nat.cast_le.2 (by omega)) (le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))) hValuePos_3
    c.cast_nonneg) (pow_le_pow_left₀ (by linarith) (by linarith) c)
theorem _root_.PureShimuraBounds.NumberFieldFullCondition.mvPolynomialAddBound (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (S : EvenAevalIdentityValuationData) : PureShimuraBounds.NumberFieldFullCondition.AlgEtaleCoordinatesCondition S := by
  rintro D n submoduleInProof_30 ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ factorialBoundIdentity sz ⟨c, l, r, z, h, mvPolynomialInProof_7⟩
  have k := existsSubmodule_44 factorialBoundIdentity addBound_2 s0 l (PureShimuraBounds.ValInvImpTheory.detBound_2 factorialBoundIdentity sz) mvPolynomialInProof_7 h
  exact ⟨existsSubmoduleAlg factorialBoundIdentity addBound_2 s0 l (PureShimuraBounds.ValInvImpTheory.detBound_2 factorialBoundIdentity sz) mvPolynomialInProof_7 h, k, k.elim fun c ⟨_, a⟩ => ⟨_, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, algInProof_11 a⟩⟩
end PureShimura.IsAlgebraicSubringCondition_2.Q
