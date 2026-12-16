import P.SiegelModularVarieties.ProductLieSubalgebras.PowBound
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubringAffineHeightCondition
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearMvPolynomial
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearExpCondition
import P.SiegelThetaBounds.ThetaNullValues.IdealMvPolynomialCondition
import P.SiegelModularVarieties.AnalyticDiscs.ISqEval
import P.SiegelModularVarieties.AnalyticDiscs.NormOneClassToC
import P.SiegelModularVarieties.AnalyticDiscs.AddBoundCard
import P.SiegelModularVarieties.AnalyticDiscs.RowCoordinates
import P.SiegelModularVarieties.AnalyticDiscs.PropGramCard
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.MbFour
import P.SiegelModularVarieties.AnalyticDiscs.AMemIntermediateField
set_option autoImplicit false
noncomputable section
section
namespace SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def PolynomialCondition_4 : Prop := ∃ r₀ r₁ : ℂ, |‖r₀‖| ≤ 65536 ∧ |‖r₁‖| ≤ 65536 ∧ ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A),
  b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 → b * (a - b) - (a - b) * b = (2 * I) • (a - b) →
    uniqInProof a = uniqInProof a * (r₀ • 1 + r₁ • b) * uniqInProof b
open Polynomial in
theorem polynomialCondition_6 : PolynomialCondition_4 := by
  refine ⟨-7 * I / 192, -1 / 128, by norm_num [abs_le], by norm_num [abs_le], fun A _ _ a b hq hn => ?_⟩
  have hI : I ^ 2 = -1 := I_sq
  have ev : ∀ (x : A) (p q : ℂ[X]), (∀ z : ℂ, p.eval z = q.eval z) → aeval x p = aeval x q :=
    fun x p q h => by rw [Polynomial.funext h]
  have e1 := ev a (X * (X - C (2 * I)) * (X - C (4 * I))) ((X - C (4 * I)) * ((X - C (2 * I)) * X))
    fun z => by simp only [eval_mul]; ring
  have e2 := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X - C (4 * I)) * ((X - C (2 * I)) * (X * ((X + C (2 * I)) * (X + C (4 * I)))))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have e3Impl := ev b (X * (X ^ 2 + 4) * (X ^ 2 + 16))
    ((X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640) * (X - C (6 * I)) + C (3840 * I)) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat]
      generalize I = j at hI
      grind
  have e4 := ev b 1 ((C (-7 * I / 192) + C (-1 / 128) * X) * (X * (X - C (2 * I)) * (X - C (4 * I))) +
      (X + C (2 * I)) * (X + C (4 * I)) * (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8))) fun z => by
      simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]
      generalize I = j at hI
      grind
  generalize (X ^ 4 + C (6 * I) * X ^ 3 - 16 * X ^ 2 - C (96 * I) * X + 640 : ℂ[X]) = s at e3Impl
  generalize (C (1 / 128) * X ^ 2 - C (11 * I / 192) * X - C (1 / 8) : ℂ[X]) = r at e4
  generalize ((X + C (2 * I)) * (X + C (4 * I)) : ℂ[X]) = p at e2 e4
  simp only [aeval_mul, aeval_add, aeval_sub, aeval_X_pow, aeval_X, aeval_C, aeval_one, map_ofNat,
    Algebra.algebraMap_eq_smul_one, smul_one_mul] at e1 e2 e3Impl e4
  rw [hq] at e2 e3Impl
  have hc : ∀ w : A, (b - (6 * I) • 1) * w = 0 → w = 0 := fun w hw => by
    have h1 := congrArg (· * w) e3Impl
    simp only [zero_mul, add_mul, mul_assoc, hw, mul_zero, zero_add, smul_one_mul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
  generalize aeval b p = u at e2 e4
  have hs : ∀ (t t' : ℂ) (w : A), t' = t + 2 * I → (b - t' • 1) * ((a - b) * w) = (a - b) * ((b - t • 1) * w) := by
    intro t t' w ht
    rw [← mul_assoc, ← mul_assoc, ht]
    congr 1
    generalize a - b = n at hn
    rw [sub_mul, mul_sub, smul_one_mul, mul_smul_comm, mul_one, add_smul, ← hn]
    abel
  have sp : ∀ (t : ℂ) (w : A), (a - t • 1) * w = (b - t • 1) * w + (a - b) * w := fun t w => by
    rw [← add_mul]; congr 1; abel
  have z0 : ∀ x : A, x = x - (0 : ℂ) • 1 := fun x => by rw [zero_smul, sub_zero]
  have h1 : (b - (4 * I) • 1) * ((b - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [z0 a, sp, mul_add, mul_add, mul_add, hs 0 _ _ (by ring), hs (2 * I) _ _ (by ring),
      hs (4 * I) _ _ (by ring), ← z0 b, ← e2, mul_zero, mul_zero, add_zero])
  have h2 : (b - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, mul_add, hs (2 * I) _ _ (by ring), hs (4 * I) _ _ (by ring), h1, mul_zero, mul_zero,
      add_zero])
  have h3 : (a - (4 * I) • 1) * ((a - (2 * I) • 1) * (a * u)) = 0 := hc _ (by
    rw [sp, mul_add, hs (4 * I) _ _ (by ring), h2, mul_zero, mul_zero, add_zero])
  have h4 : uniqInProof a * u = 0 := by rw [uniqInProof, e1, mul_assoc, mul_assoc, h3]
  have h5 := congrArg (fun z => uniqInProof a * z) e4
  beta_reduce at h5
  rw [mul_one, mul_add, ← mul_assoc (uniqInProof a) u, h4, zero_mul, add_zero, ← mul_assoc] at h5
  exact h5
end SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem coefficientNormPolynomialCondition : coefficientNormImpl → ContainsSpecialLinearAevalIdentity → CoreConditionSpanInsertCondition → PolynomialCondition_4 → ContainsSpecialLinearSubmodule_9 := by
  intro l1 valuationEqOne_5 _ ⟨r₀, r₁, b₁, b₂, ops⟩ g R₀ hR hg₀
  obtain ⟨C, b₀, hC, hE⟩ := valuationEqOne_5 g R₀ hR hg₀
  set m : ℝ := (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := SiegelOptimalBounds.powBoundInProof_26 ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 1 hg₀)
    have b1Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (j := j) (zero_le_one.trans hC) (SiegelOptimalBounds.castLeRBound (k := 1) b₀)
    have b2Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat (j := j) (R := SiegelOptimalBounds.E 1 R₀) (b₁)
    have b3Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat (j := j) (R := SiegelOptimalBounds.E 1 R₀) (b₂)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR ?_)
    rw [e₁, hm]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun y => ⟨fun w => uniqInProof (Dd (fromBlocksInProof (sym w)) (fromBlocksInProof (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : logDet fun _ : submoduleInProof_9 g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.polynomialIdentity_2 (4 * I)).polynomialIdentity_2 (2 * I)
    exact fun p q => (logDetGtFromBlocks.mul h1 p q).sub (h1.mul logDetGtFromBlocks p q)
  change (Dd (ofRealIdentity (sym w)) (ofRealIdentity (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → Bd B (ofRealIdentity (sym w)) →
    _ ∧ (_ → Bd _ ((Dd (ofRealIdentity (sym w)) (ofRealIdentity (sym w)) ^ 2) y))
  have hτ : sym w ∈ pNeEval g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (ofRealIdentity τ) * toC (ofRealIdentity τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := mulIdentity_731 (fromBlocksInProof τ) (toC (ofRealIdentity τ))
  rw [fromBlocksEqToC l1 hτ, linearMapSmulApplyEq, subIdentity_12] at hb
  have hr := toCEqOfReal (ofRealIdentity τ)
  have oneMemPow : ∀ B, Bd B (ofRealIdentity τ) → MonoCondition (4 * m * B) (Dd (toC (ofRealIdentity τ)) (toC (ofRealIdentity τ))) := fun B h => monoConditionCard_2 (ofRealIff.2 h)
  have q1Impl := powEqZero_9 _ hsq
  have q2Impl := powEqZero_9 _ (fromBlocksIdentity_19 τ)
  have powBoundInProof : ∀ B, Bd B (fromBlocksInProof τ) → MonoCondition (4 * m * B) (Dd (fromBlocksInProof τ) (fromBlocksInProof τ)) := fun B h => monoConditionCard_2 h
  generalize Dd (toC (ofRealIdentity τ)) (toC (ofRealIdentity τ)) = D at *
  generalize Dd (fromBlocksInProof τ) (fromBlocksInProof τ) = E at *
  generalize Dd (ofRealIdentity τ) (ofRealIdentity τ) = D₀ at *
  have k1Impl := ops _ E D q1Impl (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have k2Impl := ops _ D E q2Impl (by rw [← hb]; noncomm_ring)
  have k3 : uniqInProof D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [uniqInProof, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB hJImpl => ?_⟩
  · have z : (0 : DerivationConstLinOrdCases g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [k1Impl, Module.End.mul_apply, k3, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have hBBound_12 := (hE τ hτ).2.1 B (by linarith) hJImpl
  have hTLeH : Bd (2 * (C * B ^ 2)) (fromBlocksInProof τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : Pt g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (matrixInProof_122 i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [hBBound_12 i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have isBigOInProof : MonoCondition K E := powBoundInProof _ hTLeH
  have isOpenInProof_36 : MonoCondition K D := oneMemPow _ (xLePow hJImpl (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have subgroupInProof_124 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((monoCondition isBigOInProof).mono (le_trans ?_ hK1)) μ _ (ofRealIff.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right subgroupInProof_124 (by nlinarith)
  · have oneBound := ((monoCondition isOpenInProof_36).mul ((monoConditionEnd.smul r₀).add (isBigOInProof.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) subgroupInProof_124) hK1)
    have h1 := oneBound μ _ hF p q
    rw [← Module.End.mul_apply, ← k2Impl, k3] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]
end SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
end

section
set_option linter.deprecated false
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas.G
theorem mEqPow (A B : ℕ) : ∃ m, m = 2 * (2 * A + B) ∧ A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), rfl, ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]
theorem addBoundPowBoundMap : LieSubmoduleCondition → LieSubmoduleSubmoduleCondition_3 → BallEqvCondition → AevalIdentityArithmeticAction → ContainsSpecialLinearLieCondition_6 → ContainsSpecialLinearExpCondition_4 := by
  intro addBound_3 dimInProof_5 ha2Impl valuationEqOne_5 addBoundCard_2 g c₀ R₀ hR hg₀ hLe_138
  obtain ⟨C0, -, hE⟩ := valuationEqOne_5 g
  obtain ⟨C, b₀, hC, hT⟩ := addBoundCard_2 g R₀ hR hg₀
  obtain ⟨c1, e₁, h1⟩ := SiegelOptimalBounds.powBoundInProof_26 (16 * C) 4
  set n := Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) with hn
  obtain ⟨m, e₀, hm⟩ := mEqPow (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have hMaxBound_2 : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, e₂, h2⟩ := SiegelOptimalBounds.powBoundInProof_26 p 1
  obtain ⟨c3Impl, e₃, h3⟩ := SiegelOptimalBounds.powBoundInProof_26 ((D + 6) ^ c₀) c₀
  refine ⟨c2 + c3Impl, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 2 hg₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 2 hLe_138)
    have b2Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (j := j) (zero_le_one.trans hC) (SiegelOptimalBounds.castLeRBound (k := 2) b₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR ?_)
    rw [e₂, e₃, hD, hp, e₀, e₁, hn]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ algebraMapInProof_154 => ?_⟩
  clear e₀ e₁ e₂ e₃
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := hG.base
  have hY := hG.two
  have hR := b1Impl.1
  have hZ1 : 1 ≤ Z := by linarith
  set E := Real.exp Z with hEImpl
  have hZE : Z + 1 ≤ E := Real.add_one_le_exp Z
  have hE1 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 algebraMapInProof_154
  have hHahnSeriesIdentity : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with hJImpl
  have q1Impl : 18 * E ≤ q := Nat.le_ceil _
  have LamAlgebraicNumbersCondition : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have J0Impl : 0 < J := Nat.ceil_pos.2 (by positivity)
  have hAevalGtElim : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 J0Impl
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have q2Impl : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have NumberFieldIsCMCondition : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ hE1
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp hAevalGtElim, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul q2Impl NumberFieldIsCMCondition (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul b3Impl hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ hAevalGtElim, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [b2Impl, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : DerivationConstLinOrdCases g ℤ, j < J → Bd (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, LieValuationPrimesCondition_3 𝔥 (τ false) ∧ AddSubmonoidFormIsHomogeneousData 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + c3Impl) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.evalMemMul j (q * J) (mul_pos q0 J0Impl)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((dimInProof_5 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, hvImpl⟩ := ((addBound_3 g 𝔥 _ hN).2.2.2.1 N).1 a2
    have a4Impl : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := ha2Impl g a b1Impl (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, b2Impl, ← pointSubmoduleLePow] at e1
    have e2 := ((hE _ (hG.evalEqZero_3.mem _ b4Impl false)).2.2.2 _ a1.1.1).2
    have e3Impl := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨xLePow ((hT 𝔥 _ N v hN hvImpl).2.2.1 _ (by linarith) e3Impl) ?_, τ, hτ1, hτ2, 𝔥, N, a1, hvImpl, ?_⟩⟩
    · have ackBound_2 : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := a4Impl.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (hMaxBound_2.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) ackBound_2 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at a4Impl
      exact (a4Impl.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ hZ1 (by omega))
  choose v hvImpl using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : DerivationConstLinOrdCases g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    cardEqW J v (E ^ p) E (one_le_pow₀ hE1) (by linarith) (fun j hj => (hvImpl j hj).1) (by
    refine le_trans ?_ LamAlgebraicNumbersCondition
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨j0Impl, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 J0Impl).ne')).1 h
  · refine xLePow ((p2 j0Impl hj0).2 ▸ (hvImpl j0Impl (p2 j0Impl hj0).1).1) ?_
    rw [hEImpl, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ hZ1 (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (hvImpl j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)
end SiegelModularVarieties.GaloisOrbitLemmas
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Pointwise in
theorem coefficientNormInProof_11 : coefficientNormImpl → TendstoFilterCondition → ContainsSpecialLinearCardCondition_12 → CoreConditionSpanInsertCondition → ContainsSpecialLinearCondition_8 → FamClosureCondition → ContainsSpecialLinearFamCondition_2 := by
  intro l1 l2Impl gram _ aevalEqSpan proveClosedDistanceConstraints_2 g R₀ hR hg₀
  obtain ⟨c₁, b₁, hs⟩ := aevalEqSpan g R₀ hR hg₀
  obtain ⟨c₂, b₂, hg⟩ := gram ((idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) × (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) (SiegelOptimalBounds.E 1 R₀) (hR.E 1) (SiegelOptimalBounds.integralBoundEqMin hR (SiegelOptimalBounds.Le.cardInProof_26 (SiegelOptimalBounds.Le.subInProof_2 hg₀)))
  rw [SiegelOptimalBounds.addIdentity_3] at b₂
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, e₁, h₃⟩ := SiegelOptimalBounds.powBoundInProof_26 (2 * (c₁ + 1) * ((16 * m ^ 2 + 20) * m ^ 2)) (2 + e * 2 + e * c₂)
  refine ⟨c₃ + c₁, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 2 hg₀)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) b₁)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) b₂)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR ?_)
    rw [e₁, hm, he]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A B η v F hA hB depInProof_133 hvImpl τ hτ hJImpl h0 hη hw
  obtain ⟨hbdImpl, n, w, hn, hWLeD, hli, hspImpl⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB hvImpl fun a ha => by
    have h := depInProof_133 a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact ⟨h.2, h.1, h.2, h.1⟩
  have hA' : ∀ γ : G, γ ∈ Submonoid.closure A⁻¹ := fun γ => by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _
  set y : G → DerivationConstLinOrdCases g ℤ := fun γ => kroneckerMapCast_2 (ρ false γ) * v * kroneckerMapCast_2 (ρ false γ)⁻¹ with hy
  have hy1 : y 1 = v := by simp only [hy, map_one, inv_one, oneIdentity_74, one_mul, mul_one]
  have hΛ : ∀ γ, ∀ z ∈ Set.range y, kroneckerMapCast_2 (ρ false γ) * z * kroneckerMapCast_2 (ρ false γ)⁻¹ ∈ Set.range y := by
    rintro γ _ ⟨δ, rfl⟩
    exact ⟨γ * δ, by simp only [hy, map_mul, _root_.mul_inv_rev, mulIdentity_89, mul_assoc]⟩
  have hW : submoduleInProof_67 (Set.range y) = Submodule.span ℝ (Set.range fun i => spanInsert (y (w i))) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
      have h := hspImpl γ (hA' γ)
      rwa [submoduleInProof_67, ← Set.range_comp] at h
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩
  have hs0 : Stab (Dd (ofRealIdentity (τ false)) (ofRealIdentity (τ false))) (Set.range y) := by
    refine fun z hz => (Submodule.span_le (p := (submoduleInProof_67 (Set.range y)).comap _)).2 ?_ hz
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ((proveClosedDistanceConstraints_2 g).2 G ρ 𝒯 F).2 false false _ hΛ τ hτ v ⟨1, hy1⟩ (by rw [h0]; exact Submodule.zero_mem _) γ
  have hs1 : ∀ τ' ∈ 𝒯, Stab (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (Set.range y) := by
    intro τ' hτ' z hz
    have h := (submoduleInProof_67 (Set.range y)).add_mem (F.key false false _ hΛ τ' hτ' τ hτ z hz) (hs0 z hz)
    rwa [subIdentity_12, LinearMap.sub_apply, sub_add_cancel] at h
  have hB1 : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hB1 (Nat.le_succ _)
  have hB2 : 2 ≤ B ^ e := hB.trans (le_self_pow₀ hB1 (by rw [he]; exact Nat.succ_ne_zero _))
  have hAevalGt_2 := mulBoundInProof_244 ((hg _ hB2).1 n) (fun i => y (w i)) (fun i => xLePow (hbdImpl _ _ (hWLeD i)).1 hBe) hli
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (B ^ e) ^ c₂ := ⟨_, rfl⟩
  rw [← hK] at hAevalGt_2
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (c₁ + 1) * K) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hq := fun τ' (hτ' : τ' ∈ 𝒯) => mulIdentity_571 _ (powEqZero_9 _ ((l1 g).1 _ (F.mem τ' hτ' false)).1)
  have hz : ∀ τ' ∈ 𝒯, (∀ i, Bd ε (endInProof_15 (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (spanInsert (y (w i))))) →
      ∀ i, endInProof_15 (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (spanInsert (y (w i))) = 0 := by
    intro τ' hτ'
    refine valueEqZero_565 _ _ (hq τ' hτ').1 (fun i => ?_) K ε hAevalGt_2 ?_
    · rw [← hW, addIdentity_610]
      have h := hs1 τ' hτ'
      have h2 := h _ (h _ (Submodule.subset_span ⟨_, ⟨w i, rfl⟩, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (h _ (h _ h2)) (Submodule.smul_mem _ _ h2))
    · have h1 : (n : ℝ) ≤ c₁ := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
      rw [hε, mul_one_div, ← mul_div_assoc, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right (by linarith) hK0
  have inlInProof_57 := hz τ hτ fun i p q => by
    obtain ⟨L, hL1Impl, hL2, hL3⟩ := hWLeD i
    have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
      rw [List.length_reverse, List.length_map]; exact hL1Impl.trans (Nat.le_add_left _ _), fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
        exact hL2 b hb, by rw [← hL3, List.prod_inv_reverse]⟩
    rw [map_inv, (toRIdentity l2Impl _ (F.mem τ hτ false)).2] at h1
    have hValueNonneg_21 : 0 ≤ η := (norm_nonneg _).trans (h1 p q)
    obtain ⟨-, b1Impl, b2Impl⟩ := hbdImpl _ _ (hWLeD i)
    refine le_trans (powTwoEnd _ _ v hm hB hJImpl (xLePow b1Impl hBe) (xLePow b2Impl hBe) h1 p q) ?_
    rw [hε, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans
      (pow_le_pow_right₀ hB1 (Nat.le_add_right c₃ c₁))) hValueNonneg_21).trans hη)
    rw [pow_add, pow_add, pow_mul, pow_mul, ← hK]
    generalize B ^ e = E
    ring
  have hcx : ContinuousOn (fun τ' : Bool → Pt g => ofRealIdentity (τ' false)) 𝒯 :=
    (l1 g).2.2.1.comp (continuous_apply false).continuousOn fun t ht => F.mem t ht false
  have hallImpl := valueEqZero_497 F.conn (fun τ' i => endInProof_15 (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (spanInsert (y (w i))))
    (fun i => (continuousGt_14 (spanInsert (y (w i)))).comp_continuousOn' hcx) hε0 hz hτ inlInProof_57
  intro τ' hτ'
  have h2 : endInProof_15 (Dd (ofRealIdentity (τ' false)) (ofRealIdentity (τ' false))) (spanInsert v) = 0 := by
    have h3 : spanInsert v ∈ submoduleInProof_67 (Set.range y) := Submodule.subset_span ⟨_, ⟨1, hy1⟩, rfl⟩
    rw [hW] at h3
    refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker _)).2 ?_ h3)
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (hallImpl τ' hτ' i)
  rw [← (hq τ' hτ').2, Module.End.mul_apply, h2, map_zero]
end SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem cEqFactorial (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ,
    c = ⌈(K * (1 + L) + 1) * (2 ^ (c₁ + 1 + 1) * (c₁ + 1 + 1).factorial) + 2 * M + 1⌉₊ + 1 ∧ ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have hPolynomialGtAlgebraMap : 0 ≤ W := by positivity
  obtain ⟨c, e₁, hc⟩ := SiegelOptimalBounds.powBoundInProof_26 (W + 2 * M + 1) 1
  refine ⟨c, e₁, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have hZImpl : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ hZImpl (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ hZImpl (Nat.succ_ne_zero _)
  have h6Impl : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (h6Impl.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]
theorem propGramCardMap : SequenceOfBlowupsCondition.NumberFieldIsCMCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleSubmoduleCondition_3 → ContainsSpecialLinearAevalIdentity → EqvSymCondition → LieSpanInsertCondition → DifferentiableBoundCondition → ContainsSpecialLinearSubmodule_9 → ContainsSpecialLinearExpCondition_4 → ContainsSpecialLinearFamCondition_2 → ContainsSpecialLinearExpCondition_2 := by
  intro j2Impl logLeMul dimInProof_5 valuationEqOne_5 ch t3Impl prop baseSuppIdentity addBoundCard gramCard g c₀ R₀ hR hg₀ hLe_138
  obtain ⟨C, b₀, hC, hE⟩ := valuationEqOne_5 g R₀ hR hg₀
  obtain ⟨C₃, -, hT⟩ := t3Impl g
  obtain ⟨cF, b₃, hF⟩ := baseSuppIdentity g R₀ hR hg₀
  obtain ⟨c₁, b₁, h₁⟩ := addBoundCard g c₀ R₀ hR hg₀ hLe_138
  obtain ⟨c₂, b₂, h₂⟩ := gramCard g R₀ hR hg₀
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, e₁, hc⟩ := cEqFactorial ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 3) b₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 3) b₂)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 3) b₃)
    have b3Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (j := j) (zero_le_one.trans hC) (SiegelOptimalBounds.castLeRBound (k := 3) b₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_⟩
  clear e₁
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨algebraMapInProof_154, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, hvImpl, hallImpl⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb algebraMapInProof_154
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, hLe_54, 𝔥, N, hLowIff, hpr, hN⟩ := hallImpl t₁ ht₁
  have F := D.evalEqZero_3
  obtain ⟨hok, hc0, -, isSymmInProof_32, h0⟩ := D.base
  rw [← hc0] at h0
  have hCardIdentity_4 := F.mem τ₀ isSymmInProof_32 false
  have hS := F.mem τ hτ false
  have inlEqMvPolynomial : ∀ (t : Pt g) (𝔩 : Lie g), LieValuationPrimesCondition_3 𝔩 t → SubSubmoduleCondition 𝔩 t := fun t 𝔩 h => ((dimInProof_5 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, hLowIff, ⟨hpr.1, fun X => ⟨eNNRealIdentity v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have hKeyIdentity : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have hAddLePmin : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (powLeExp_4 k').trans (Real.exp_le_exp.2 hKeyIdentity)
  have hPowEqOneLePow_4 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have hZ0 : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have extInProof : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have hB2 : 2 ≤ B := extInProof.trans (xLeExp_5 U)
  have mvPolynomialInProof_12 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have b1Impl : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact xLeExp_5 C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have b2Impl : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact xLeExp_5 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have b3Impl : Bd B v := xLePow hvImpl (Real.exp_le_exp.2 (by nlinarith))
  have hJImpl : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ pNeEval g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → Bd B (ofRealIdentity t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine xLePow ((((hE _ hCardIdentity_4).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ b2Impl)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 hAddLePmin (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, castAddCard_2⟩ := hF (spanInsert v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen hB2 (fun γ hγ => by
      have h := (((hE _ hCardIdentity_4).2.2.2 _ (F.mem _ (F.adjoinLeSubmodule γ τ₀ isSymmInProof_32) false)).2 _ mvPolynomialInProof_12 (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨xLePow h.1 b1Impl, xLePow h.2 b1Impl⟩) b3Impl τ hτ
    (hJImpl 0 (Nat.zero_le _) _ hS (by
      rw [hLe_54]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ hok (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (inlEqMvPolynomial _ _ hLowIff) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a hok).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : arithmeticActionImpl (ρ false γ).1 (τ false) ∈ pNeEval g := F.mem _ (F.adjoinLeSubmodule γ τ hτ) false
      have hw : sym (submoduleInProof_13 (ρ false γ) (a.β t₁)) = arithmeticActionImpl (ρ false γ).1 (τ false) := by
        rw [submoduleInProof_13, ← hLe_54, (j2Impl g).1 _ hS']
      have hw' : submoduleInProof_13 (ρ false γ) (a.β t₁) ∈ submoduleInProof_11 g := by
        change sym _ ∈ pNeEval g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P hok (hΦ p q) hst
        (fun w hw he => ((castAddCard_2 w hw).2 B B hB2 (hJImpl k' le_rfl _ hw he)).1 (iffCast.2 b3Impl) p q)
        (fun z hz => by
          obtain ⟨z1Impl, t, ht, z2Impl, 𝔩, N', powMemAddSubmonoid, finCasesExacts, -⟩ := hallImpl z hz
          have h1 := (hT 𝔩 _ N' v (inlEqMvPolynomial _ _ powMemAddSubmonoid) finCasesExacts).1
          have h2 := F.mem t ht false
          rw [z2Impl] at h1 h2
          exact ⟨z1Impl, by rw [(castAddCard_2 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((castAddCard_2 _ hw').2 B _ hB2 (hJImpl k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, hLowIff.1.2.1,
    ((logLeMul g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (inlEqMvPolynomial _ _ hLowIff) hpr).2.2.2.1 _ (key τ' hτ'))⟩
end SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.G
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem existsSubmonoidClosure (aevalEqSpan : ContainsSpecialLinearCondition_8) (gp : ContainsSpecialLinearSubmonoid) (g c₁ c₂ R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : g ≤ R₀) (b₁ : c₁ ≤ SiegelOptimalBounds.E 4 R₀)
    (b₂ : c₂ ≤ SiegelOptimalBounds.E 4 R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧ ∀ (G : Type) [Group G] (σ σ' : G →* submoduleAddSubmonoid g) (A : Set G)
    (y : DerivationConstLinOrdCases g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, CoreCondition 4 (σ γ).1 1) → (∀ γ, CoreCondition 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → Bd (Real.exp Y ^ c₁) y → submoduleInProof_7 σ A (Real.exp Y ^ c₁) → submoduleInProof_7 σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ mulIdentity → ∀ v v' : DerivationConstLinOrdCases g ℤ, ((∀ γ, Dv l (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹ * v - v' * (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹))) →
        l ∣ m) → ArithmeticSubmoduleMatrixCondition K c fun γ => Dv l (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹ * v - v' * (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹)) := by
  obtain ⟨c₃, b₃, aevalEqSpan⟩ := aevalEqSpan g R₀ hR hg₀
  obtain ⟨c₄, b₄, gp⟩ := gp g R₀ hR hg₀
  obtain ⟨c, e₁, hc⟩ := SiegelOptimalBounds.powBoundInProof_26 (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 4) b₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 4) b₂)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 4) b₃)
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 4) b₄)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 prodEqMul => ?_⟩
  obtain ⟨b, -⟩ := aevalEqSpan G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (matrixInProof_174 σ σ' f f' y) (hB.trans (bLePow_2 hB _))
    fun k γ hw => xLePow (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * mulIdentity, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul prodEqMul n2Impl (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (toNNRealSubmodule l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (ncardLeNcardToFiniteMap (fun _ k => k) (by omega))
theorem existsExpCore (en : SubringAffineHeightCondition) (genIdentity : ContainsSpecialLinearExpCondition_2) (g c₀ R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : g ≤ R₀) (hLe_138 : c₀ ≤ R₀) :
    ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 5 R₀ ∧ ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 A a τ₀ (Y : ℝ),
    TwoFamGenSymData c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (ofRealIdentity (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, LieValuationPrimesCondition_3 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → MatrixDerivationCondition (s false) (Y ^ c) := by
  obtain ⟨c₁, b₁, en⟩ := en g R₀ hR hg₀
  obtain ⟨c₂, b₂, genIdentity⟩ := genIdentity g c₀ R₀ hR hg₀ hLe_138
  refine ⟨(c₂ + 2) * c₁, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 4) b₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 4) b₂)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, lieInProof_140, N, h1, h2, h3, h4⟩ := genIdentity G ρ 𝒯 A a τ₀ Y D hb
  refine sizeInProof_2 ?_ (en G ρ 𝒯 𝔥 lieInProof_140 N D.evalEqZero_3 s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have h6Impl : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
theorem eLePow_5 (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, c = ⌈C⌉₊ + 4 ∧ ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, e₁, hc⟩ := SiegelOptimalBounds.powBoundInProof_26 C 4
  refine ⟨c, e₁, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
theorem genIdentityFinMap : TendstoFilterCondition → LieSubmoduleSubmoduleCondition_3 → ContainsSpecialLinearAevalIdentity → CoreConditionSpanInsertCondition → ContainsSpecialLinearCondition_8 → LieSpanInsertCondition → ContainsSpecialLinearSubmonoid → ContainsSpecialLinearFamCondition_3 → SubringAffineHeightCondition → ContainsSpecialLinearExpCondition_2 → ArithmeticActionCondition_6 → ContainsSpecialLinearExpCondition_3 := fun l2Impl dimInProof_5 valuationEqOne_5 _ aevalEqSpan t3Impl gp r2 en genIdentity matrixEqArithmeticAction_2 g c₀ R₀ hR hg₀ hLe_138 => by
  obtain ⟨C, b₀, hC, valuationEqOne_5⟩ := valuationEqOne_5 g R₀ hR hg₀
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  obtain ⟨c₁, e₁, sz⟩ := eLePow_5 C hC
  obtain ⟨c₂, b₂, r2⟩ := r2 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := existsSubmonoidClosure aevalEqSpan gp g c₁ c₂ R₀ hR hg₀ (by
    have b0Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (j := j) (zero_le_one.trans hC) (SiegelOptimalBounds.castLeRBound (k := 1) b₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)) b₂
  obtain ⟨c₄, b₄, cardDistinct⟩ := existsExpCore en genIdentity g c₀ R₀ hR hg₀ hLe_138
  refine ⟨2 * (c₃ + c₄), (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 5) b₃)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 5) b₄)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 hDLeMax => ?_⟩
  have D' := (matrixEqArithmeticAction_2 g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (matrixEqArithmeticAction_2 g).2 α _ ha.1.1
  obtain ⟨lieInProof_140, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (t3Impl 𝔥 _ N v ((dimInProof_5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α lieInProof_140 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := expBound_27 D'.two
  obtain ⟨z1Impl, -, powMemAddSubmonoid, finCasesExacts⟩ := sz _ hE
  have m0 := D.evalEqZero_3.mem _ D.base.2.2.2.1 false
  have m1 := (toRIdentity l2Impl α m0).1
  have hb' := xLePow hb le
  have valuationLePow : ∀ γ : submoduleAddSubmonoid g, Eqv (Real.exp (Y + 1)) (arithmeticActionImpl α.1 (τ₀ false)) (arithmeticActionImpl γ.1 (arithmeticActionImpl α.1 (τ₀ false))) → _ := fun γ h =>
    (((valuationEqOne_5 _ m1).2.2.2 _ (toRIdentity l2Impl γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : submoduleInProof_7 (mulAutConj α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨xLePow (valuationLePow _ (D'.eq x hx false)).1 powMemAddSubmonoid, xLePow (valuationLePow _ (D'.eq x hx false)).2 powMemAddSubmonoid⟩
  have e : ∀ γ, (mulAutConj α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, mulEqOne_28]; rfl
  have traceEnd : Bd (Real.exp (Y + 1) ^ c₁) (kroneckerMapCast ((mulAutConj α (ρ false) T).1 - 1)) := by
    refine xLePow (matrixPowBound (normSubLeAddLeAdd (valuationLePow _ ?_).1 matrixInProof_122)) finCasesExacts
    have k := (((valuationEqOne_5 _ m0).2.2.2 _ (toRIdentity l2Impl _ m0).1).2 _ (by linarith [expBound_27 hY]) hT).2.1 _ le
    have := (((valuationEqOne_5 _ m0).2.2.2 _ (toRIdentity l2Impl _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← arithmeticActionIdentity l2Impl _ _ m0, mulIdentity_186, inv_mul_cancel_right, arithmeticActionIdentity l2Impl _ _ m0]
  refine (r2 G _ _ A _ T lieInProof_140 N _ D'.evalEqZero_3 D.gen (hE.trans z1Impl) sh traceEnd (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((dimInProof_5 g _).2.1 lieInProof_140 ha'.1).1 hp' (hN.trans (le.trans z1Impl))).imp
    (fun h => g1 _ (sizeInProof_2 (up hY (by omega)) (cardDistinct G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ lieInProof_140 ha' h)))
    fun ⟨m, k1Impl, k2Impl, k3⟩ => ?_
  · simpa [mulIdentity_186] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * mulEqOne_33 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : submoduleAddSubmonoid g, castMatrix ℤ γ = γ.1 := fun γ => by ext; simp [castMatrix]
    have := transposeTransposeMul α _ hDLeMax
    rwa [castMatrixMatrix, z, z] at this
  · obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := fin G _ _ A _ _ K m D.gen (D'.evalEqZero_3.four false) (D'.evalEqZero_3.four false) D'.two
      (hE.trans z1Impl) traceEnd sh sh k1Impl k2Impl
    refine ⟨mulIdentity, n1, n2Impl.trans (Real.exp_le_exp.2 ?_), fun l hl hd => ncardLeNcardToFiniteMap (fun γ h => ?_) (by omega)
      (toNNRealSubmodule l hl hd _ _ fun h => k3 l fun γ => by simpa only [mulIdentity_198] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [mulIdentity_198, e, ← mulIdentity_179]
      convert matrixMulApply (matrixMulApply_2 (kroneckerMapCast_2 α) h) (kroneckerMapCast_2 α⁻¹) using 1
      generalize kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) kroneckerMapCast_2 α * x * mulEqOne_30 α * v * kroneckerMapCast_2 α⁻¹ - kroneckerMapCast_2 α * v * mulEqOne_30 α * x * kroneckerMapCast_2 α⁻¹
theorem genIdentityFinMap_2 : TendstoFilterCondition → LieSubmoduleSubmoduleCondition_3 → ContainsSpecialLinearAevalIdentity → CoreConditionSpanInsertCondition → ContainsSpecialLinearCondition_8 → LieSpanInsertCondition → ContainsSpecialLinearSubmonoid → FamClosureCondition → ContainsSpecialLinearFamCondition → SubringAffineHeightCondition → ContainsSpecialLinearExpCondition_2 → ArithmeticActionCondition_6 → ContainsSpecialLinearExpCondition := fun l2Impl dimInProof_5 valuationEqOne_5 _ aevalEqSpan t3Impl gp traceEqZero r1 en genIdentity matrixEqArithmeticAction_2 g c₀ R₀ hR hg₀ hLe_138 => by
  obtain ⟨C, b₀, hC, valuationEqOne_5⟩ := valuationEqOne_5 g R₀ hR hg₀
  obtain ⟨_, -, t3Impl⟩ := t3Impl g
  obtain ⟨c₁, e₁, sz⟩ := eLePow_5 C hC
  obtain ⟨c₂, b₂, r1⟩ := r1 g R₀ hR hg₀
  obtain ⟨c₃, b₃, fin⟩ := existsSubmonoidClosure aevalEqSpan gp g c₁ c₂ R₀ hR hg₀ (by
    have b0Impl := fun j => SiegelOptimalBounds.AbsOfNonnegLeRflCondition.subInProof_2 (j := j) (zero_le_one.trans hC) (SiegelOptimalBounds.castLeRBound (k := 1) b₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)) b₂
  obtain ⟨c₄, b₄, cardDistinct⟩ := existsExpCore en genIdentity g c₀ R₀ hR hg₀ hLe_138
  refine ⟨2 * (c₃ + c₄), (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 5) b₃)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 5) b₄)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 5) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN submoduleInProof_8 cl q0 q1Impl ne => ?_⟩
  let β : Bool → submoduleAddSubmonoid g := fun j => cond j (α * κ⁻¹) α
  have D' := (matrixEqArithmeticAction_2 g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (matrixEqArithmeticAction_2 g).2 α _ ha.1.1
  obtain ⟨lieInProof_140, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (t3Impl 𝔥 _ N v ((dimInProof_5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α lieInProof_140 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := expBound_27 D'.two
  have hEImpl : 1 ≤ Real.exp Y := by linarith [expBound_27 hY]
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid, -⟩ := sz _ hE
  have m0 := D.evalEqZero_3.mem _ D.base.2.2.2.1
  have m1 := D'.evalEqZero_3.mem _ D'.base.2.2.2.1
  have mb' := (toRIdentity l2Impl α submoduleInProof_8).1
  have mk := (toRIdentity l2Impl κ submoduleInProof_8).1
  have evalIdentity : arithmeticActionImpl (α * κ⁻¹).1 (arithmeticActionImpl κ.1 b) = arithmeticActionImpl α.1 b := by rw [← arithmeticActionIdentity l2Impl _ _ submoduleInProof_8, inv_mul_cancel_right]
  have hb' := xLePow hb le
  have b1Impl := (((valuationEqOne_5 _ (m1 false)).2.2.2 _ mb').2 _ hEImpl ((((valuationEqOne_5 _ (m0 false)).2.2.2 _ submoduleInProof_8).2 _ hEImpl q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have q2Impl := (((valuationEqOne_5 _ (m0 true)).2.2.2 _ mk).2 _ hEImpl q1Impl).2.2.2.1 (α * κ⁻¹)
  rw [evalIdentity] at q2Impl
  have b2Impl := xLePow ((((valuationEqOne_5 _ mb').2.2.2 _ (m1 true)).2 _ hEImpl
    (((valuationEqOne_5 _ (m1 true)).2.2.2 _ mb').2 _ hEImpl q2Impl).1).2.2.2.2.1 _ b1Impl)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have valuationLePow : ∀ j, ∀ x ∈ A, ∀ B, Bd B (ofRealIdentity (valuationStrictBound β τ₀ j)) → _ := fun j x hx B h =>
    (((valuationEqOne_5 _ (m1 j)).2.2.2 _ (toRIdentity l2Impl _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, submoduleInProof_7 (mulAutConj (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨xLePow (valuationLePow false x hx _ hb').1 powMemAddSubmonoid, xLePow (valuationLePow false x hx _ hb').2 powMemAddSubmonoid⟩
    · exact ⟨xLePow (valuationLePow true x hx _ b2Impl).1 z2Impl, xLePow (valuationLePow true x hx _ b2Impl).2 z2Impl⟩
  have hContinuousEqContinuousOfFinite : (fun _ => arithmeticActionImpl α.1 b) ∈ closure (valuationStrictBound β '' 𝒯) := by
    have co : ContinuousOn (valuationStrictBound β) {τ | ∀ j, τ j ∈ pNeEval g} := continuousOn_pi.2 fun j => by
      simp only [valuationStrictBound, (l2Impl g).1]
      exact ((l2Impl g).2.2.2 _ ((l2Impl g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (arithmeticActionImpl κ.1 b) b) (by rintro (_ | _); exacts [submoduleInProof_8, mk])).mono
      D.evalEqZero_3.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact evalIdentity.symm
  have hs' : valuationStrictBound β s ∈ valuationStrictBound β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ lieInProof_140 N _ ((traceEqZero g).2 G _ _ D'.evalEqZero_3).1 D.gen (hE.trans z1Impl) sh ⟨hContinuousEqContinuousOfFinite, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.evalEqZero_3.mem _ hs'⟩ ((dimInProof_5 g _).2.1 lieInProof_140 ha'.1).1 hp' (hN.trans (le.trans z1Impl)) fun h => ne ?_).imp
    (fun h => g1 _ (sizeInProof_2 (up hY (by omega)) (cardDistinct G _ _ A _ _ _ D' hb' _ hs' lieInProof_140 ha' h)))
    fun ⟨m, k1Impl, k2Impl, k3⟩ => ?_
  · have : arithmeticActionImpl (κ * α⁻¹).1 (arithmeticActionImpl (α * κ⁻¹).1 (s true)) = arithmeticActionImpl (κ * α⁻¹).1 (arithmeticActionImpl α.1 (s false)) := congrArg _ h
    rwa [← arithmeticActionIdentity l2Impl _ _ (D.evalEqZero_3.mem s hs _), ← arithmeticActionIdentity l2Impl _ _ (D.evalEqZero_3.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, arithmeticActionEqEval l2Impl] at this
  · obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := fin G _ _ A 1 _ K m D.gen (D'.evalEqZero_3.four true) (D'.evalEqZero_3.four false) D'.two
      (hE.trans z1Impl) (xLePow matrixInProof_122 (by linarith)) (sh true) (sh false) k1Impl k2Impl
    refine ⟨mulIdentity, n1, n2Impl.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => ncardLeNcardToFiniteMap (fun γ h => ?_) (by omega)
      (toNNRealSubmodule l hl hd _ (kroneckerMapCast_2 (α * κ⁻¹) * v' * kroneckerMapCast_2 (α * κ⁻¹)⁻¹) fun h => k3 l _ fun γ => by
        simpa only [mul_one, ← mulIdentity_89] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : kroneckerMapCast_2 (mulAutConj (β true) (ρ true) γ) * 1 * kroneckerMapCast_2 (mulAutConj (β false) (ρ false) γ)⁻¹ =
          kroneckerMapCast_2 (α * κ⁻¹) * kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹) * kroneckerMapCast_2 α⁻¹ := by
        simp only [mul_one, ← mulIdentity_89, mulIdentity_186, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert matrixMulApply (matrixMulApply_2 (kroneckerMapCast_2 (α * κ⁻¹)) h) (kroneckerMapCast_2 α⁻¹) using 1
      generalize kroneckerMapCast_2 (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) kroneckerMapCast_2 δ * x * mulEqOne_30 α * v * kroneckerMapCast_2 α⁻¹ - kroneckerMapCast_2 δ * v' * mulEqOne_30 δ * x * kroneckerMapCast_2 α⁻¹
end SiegelModularVarieties.GaloisOrbitLemmas.G
end

section
set_option linter.deprecated false
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
variable {g : ℕ}
theorem submoduleConditionWittVectorMap : SequenceOfBlowupsCondition.NumberFieldIsCMCondition → MapsToCondition → ContainsSpecialLinearMvPolynomial_3 → ContainsSpecialLinearExpCondition → ContainsSpecialLinearExpCondition_3 → IdealMvPolynomialCondition_13 := by
  intro j2Impl _ submoduleCondition_4 wittVector_7 valuationLtPow g c₀ d _ R₀ hR hg₀ hLe_138 _
  obtain ⟨c1, b₁, h1⟩ := submoduleCondition_4 g c₀ R₀ hR hg₀ hLe_138
  obtain ⟨c2, b₂, h2⟩ := wittVector_7 g c₀ R₀ hR hg₀ hLe_138
  obtain ⟨c3Impl, b₃, h3⟩ := valuationLtPow g c₀ R₀ hR hg₀ hLe_138
  refine ⟨(c1 + 2) * (c2 + c3Impl) + 2, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 6) b₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 6) b₂)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 6) b₃)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 6) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun e _ X h S Γ ρ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe => ?_⟩
  obtain ⟨r, y, n, β, mapsToIdentity, T, A, a, τ₀, hP, hG, hXY, ⟨α, hα⟩, hE⟩ := h1 d e X h S Γ ρ hX a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe
  refine ⟨r, y, n, β, mapsToIdentity, T, hP, fun s hs 𝔥 N v K κ b1Impl b2Impl b3Impl => ?_⟩
  by_cases hsmImpl : MatrixDerivationCondition (sym (symSubmatrix false s.2.1)) (X ^ ((c1 + 2) * (c2 + c3Impl) + 2))
  · exact Or.inl hsmImpl
  have hX1 : 1 ≤ X := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hW1Impl : 1 ≤ X + K := by linarith
  have hno : ∀ c ≤ c2 + c3Impl, ¬ MatrixDerivationCondition (sym (symSubmatrix false s.2.1)) ((X ^ c1) ^ c) := fun c hc h => hsmImpl (symInProof_3 h (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX1 (by nlinarith [Nat.mul_le_mul_left c1 hc])))
  have hW : X ^ c1 + K ≤ (X + K) ^ (c1 + 2) := by
    have e1 : X ^ c1 ≤ (X + K) ^ (c1 + 1) :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ hW1Impl (Nat.le_succ _))
    have e2 : X + K ≤ (X + K) ^ (c1 + 1) := le_self_pow₀ hW1Impl (Nat.succ_ne_zero _)
    rw [pow_succ _ (c1 + 1)]
    nlinarith
  have hB : ∀ c ≤ c2 + c3Impl, Real.exp ((X ^ c1 + K) ^ c) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + c3Impl))) :=
    fun c hc => Real.exp_le_exp.2 (by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hW _).trans (pow_le_pow_right₀ (one_le_pow₀ hW1Impl) hc))
  have hN := b3Impl.trans (Real.exp_le_exp.2 hXY)
  have honeImpl : ((1 : ℕ) : ℝ) ≤ Real.exp ((X + K) ^ ((c1 + 2) * (c2 + c3Impl))) := by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  refine Or.inr ((existsMulIdentityExp (B := (X + K) ^ ((c1 + 2) * (c2 + c3Impl))) _ _ (fun i => ?_) fun i => ?_).imp
    fun mulIdentity h => ⟨h.1, h.2.1.trans (Real.exp_le_exp.2 ?_), h.2.2⟩)
  · by_cases hb : ∃ b, subfieldInProof_3 (fun u => symSubmatrix false (β i u).1) b ∧ subfieldInProof_3 (fun u => symSubmatrix true (β i u).1) (submoduleInProof_13 (κ i) b)
    swap
    · exact ⟨1, one_pos, honeImpl, fun _ _ _ h => absurd h hb⟩
    by_cases hNeInProof : symSubmatrix true s.2.1 = submoduleInProof_13 (κ i) (symSubmatrix false s.2.1)
    · exact ⟨1, one_pos, honeImpl, fun _ _ _ _ h => absurd hNeInProof h⟩
    obtain ⟨b, l1, l2Impl⟩ := hb
    have hk := symEqArithmeticAction_3 j2Impl (κ i) l1.1
    obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := (h2 Γ ρ (asIdealLeFinrank S) A a τ₀ _ α (κ i) (sym b) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1Impl b2Impl hN l1.1
      (mem_closure_of_tendsto (f := fun (t : ℝ) j => sym (symSubmatrix j (β i (t * I)).1)) (b := atTop)
        (tendsto_pi_nhds.2 fun j => by
          cases j
          · exact (continuousSym_2.tendsto _).comp l1.2
          · rw [← hk]
            exact (continuousSym_2.tendsto _).comp l2Impl.2)
        ((eventually_gt_atTop 0).mono fun t ht => ⟨_, (hP.colIdentity i).2 (t * I) (by simpa [HsInProof] using ht), rfl⟩))
      ((hE i false).2 b l1) (hk ▸ (hE i true).2 _ l2Impl)
      fun h => hNeInProof (((j2Impl g).2.1 _).1.symm.trans (congrArg isTranscendenceBasisEqTrdeg h))).resolve_left (hno _ (by omega))
    exact ⟨mulIdentity, n1, n2Impl.trans (hB _ (by omega)), fun l hl hd _ _ v' => lamInProof_54 (toNNRealSubmodule l hl hd v') (by nlinarith)⟩
  · by_cases hNeInProof : ρ false (T i) = 1
    · exact ⟨1, one_pos, honeImpl, fun _ _ _ h => absurd hNeInProof h⟩
    obtain ⟨mulIdentity, n1, n2Impl, toNNRealSubmodule⟩ := (h3 Γ ρ (asIdealLeFinrank S) A a τ₀ _ α (T i) 𝔥 N v K hG hα _ ⟨s, hs, rfl⟩ b1Impl b2Impl hN (hE i false).1
      hNeInProof (hP.aevalIdentity i false).1 (hP.aevalIdentity i false).2).resolve_left (hno _ (by omega))
    exact ⟨mulIdentity, n1, n2Impl.trans (hB _ (by omega)), fun l hl hd _ => lamInProof_54 (toNNRealSubmodule l hl hd) (by nlinarith)⟩
  · have := hP.card
    calc (n : ℝ) * (2 * (X + K) ^ ((c1 + 2) * (c2 + c3Impl)))
        ≤ (X + K) * ((X + K) * (X + K) ^ ((c1 + 2) * (c2 + c3Impl))) := by gcongr <;> linarith
      _ = _ := by ring
end SiegelModularVarieties.GaloisOrbitLemmas
end
