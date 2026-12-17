import P.MixedShimuraVarieties.MixedLieSubalgebras.BallCondition2
import P.MixedShimuraVarieties.LieAlgebraLifts.Ambient
import P.MixedShimuraVarieties.MixedLieSubalgebras.FinrankIdentityIdealIdentity
import P.SiegelSubdomainBounds.SiegelReductionTheory.CardFactorial2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimuraBounds.matrixInProof_16
open Matrix Module PureShimura PureShimura.L MixedShimura MixedShimura.L MixedShimura.D
open PureShimura.AdelicGaloisAction.arithmeticActionSubring (rangeInclusion rangeInclusionIdentity AlgebraicNumbersMatrixIntermediate LtImpl)
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity derivationInProof toR submoduleInProof_3)
open PureShimuraBounds (subringMvPolynomial)
open SiegelOptimalBounds (E Le)
open MixedSiegelBounds.S (ad evalGtIdentity evalIdentity_4)
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower

theorem matrixSurjective (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    ∀ (f : κ' → κ) (Q : Matrix κ' κ' ℝ) (R : Matrix κ κ ℝ) χ, f.Surjective → submoduleInProof_3 c Q (χ ∘ f) →
      (∀ m m', m ⬝ᵥ R *ᵥ m' = t * ((m ∘ f) ⬝ᵥ Q *ᵥ (m' ∘ f))) → submoduleInProof_3 (c / (t * ((Fintype.card κ' : ℝ) ^ 2 + 1))) R χ := by
  have k1Impl : (1 : ℝ) ≤ t * ((Fintype.card κ' : ℝ) ^ 2 + 1) := one_le_mul_of_one_le_of_one_le ht (le_add_of_nonneg_left (by positivity))
  intro f Q R χ s ⟨w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ e
  have p : ∀ i, 0 < χ i := s.forall.2 w2Impl
  refine ⟨mvPolynomialIdentity_4 fun u v => ?_, p, fun i j => ?_, fun m => ?_⟩
  · rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, e, e, dotProduct_mulVec, ← mulVec_transpose, w1Impl, dotProduct_comm]
  · have : c * |(Pi.single i 1 ∘ f) ⬝ᵥ Q *ᵥ (Pi.single j 1 ∘ f)| ≤ ∑ _p : κ', ∑ _q : κ', χ i := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) hc.le).trans ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      by_cases u : f a = i <;> by_cases v : f b = j <;> simp [u, v, (p i).le]
      exact u ▸ submoduleExpSym a b
    rw [show R i j = Pi.single i 1 ⬝ᵥ R *ᵥ Pi.single j 1 by simp, e, abs_mul, abs_of_pos (one_pos.trans_le ht), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left this (zero_le_one.trans ht), p i]
  · obtain ⟨σ, r⟩ := s.hasRightInverse
    have n : ∀ i, 0 ≤ χ i * m i ^ 2 := fun i => mul_nonneg (p i).le (sq_nonneg _)
    have a1 : ∑ i, χ i * m i ^ 2 ≤ ∑ a, χ (f a) * m (f a) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.map ⟨σ, r.injective⟩) fun a => n (f a))
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, r _]
    have a2 := (mul_le_mul_of_nonneg_left a1 hc.le).trans (submoduleInProof_20 (m ∘ f))
    have a3 := Finset.sum_nonneg (s := Finset.univ) fun i _ => n i
    rw [e]
    exact (mul_le_mul_of_nonneg_right (div_le_self hc.le k1Impl) a3).trans
      (a2.trans (le_mul_of_one_le_left ((mul_nonneg hc.le a3).trans a2) ht))
theorem memPtsSubgroupZMod (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : AdelicGaloisAction.SubgroupZModCondition_2 e) {c : ℝ} (hc : 0 < c) :
    ∀ P P' (η : memPts E.n) y y', η.1 = AdelicGaloisAction.fromBlocksIdentity e P.1 P'.1 → D.KillingFormToSubmoduleCondition P c y → D'.KillingFormToSubmoduleCondition P' c y' → 
      E.KillingFormToSubmoduleCondition η (c / (1 * ((Fintype.card (Fin D.n ⊕ Fin D'.n) : ℝ) ^ 2 + 1))) (AdelicGaloisAction.degreeOfEqMinpoly e y y') := by
  have k := matrixSurjective (Fin E.n) (Fin D.n ⊕ Fin D'.n) hc le_rfl
  refine fun P P' η y y' q ⟨m, χ, w⟩ ⟨m', χ', w'⟩ => ⟨(h.2.1 _ _).2 ⟨m, m'⟩, AdelicGaloisAction.degreeOfEqMinpoly e χ χ', k e _ _ _ e.surjective
    ((funext elimIdentity_16 : AdelicGaloisAction.degreeOfEqMinpoly e χ χ' ∘ e = _).symm ▸ ((s3Impl _ _ c _ χ hc w).2 _ χ' w').2) fun u v => ?_⟩
  obtain ⟨u, u', rfl⟩ := uIdentity_2 e u
  obtain ⟨v, v', rfl⟩ := uIdentity_2 e v
  have t : ∀ (A : FlipCondition D.n ℝ) B, (AdelicGaloisAction.fromBlocksIdentity e A B).trace = A.trace + B.trace := fun A B => by
    simp [trace, ← e.sum_comp, fromBlocksIdentity_6]
  rw [(funext elimIdentity_16 : AdelicGaloisAction.degreeOfEqMinpoly e u u' ∘ e = _), (funext elimIdentity_16 : AdelicGaloisAction.degreeOfEqMinpoly e v v' ∘ e = _), fromBlocks_mulVec, singleIdentity_8, q,
    AdelicGaloisAction.ShimuraDatumOperations.castIdentity_5 _ Int.cast_zero]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, sumElim_dotProduct_sumElim, singleIdentity_8, traceIdentity_2, h.1, surjectiveMulVecEq,
    AdelicGaloisAction.ShimuraDatumOperations.eIdentity_5, t]
  ring
theorem submoduleMembership_114 (a : SubmoduleFrameSubalgebraEmbGraphData) {g : ℕ} {D : Dt} {b : Fin D.n → matrixSymplecticGroup g ℤ} {π} (h : AlgebraicNumbersMatrixIntermediate D b π) {c₁ : ℝ} (p₁ : 0 < c₁) :
    ∃ P : memPts D.n, (∀ k i, ∃ p q, |P⁻¹.1 k i| = |b i p q|) ∧ ∀ τ ∈ pNeEval g,
      submoduleInProof_3 c₁ (SiegelModularVarieties.matrixInProof_17 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) →
        D.KillingFormToSubmoduleCondition P (c₁ ^ 2 / ((2 * g + 2) * ((Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) : ℝ) ^ 2 + 1))) (π τ) := by
  have k₂ := matrixSurjective (Fin D.n) (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (t := 2 * g + 2) (pow_pos p₁ 2) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])
  obtain ⟨f, P, s, ch, e⟩ := rangeInclusionIdentity_3 h.toLtImpl
  refine ⟨P, fun k i => ?_, fun τ t w => ⟨h.bij.1 t, ?_⟩⟩
  · obtain ⟨⟨p, q⟩, rfl⟩ := s k
    have u : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map (Int.cast : ℤ → ℝ) = 1 :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (by rw [P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    have := congrFun₂ (e (P⁻¹.1.map Int.cast *ᵥ Pi.single i 1)) p q
    rw [mulVec_mulVec, u, one_mulVec, rangeInclusion, Fintype.linearCombination_apply_single, one_smul, of_apply, mulVec_single_one] at this
    change _ = ((P⁻¹.1 (f (p, q)) i : ℤ) : ℝ) at this
    refine ⟨p, q.swap, Int.cast_injective (α := ℝ) ?_⟩
    rw [Int.cast_abs, Int.cast_abs, ← this]
    rcases q with q | q <;> simp [J, mul_apply, one_apply]
  obtain ⟨χ, q⟩ := ch (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im)
  refine ⟨χ, k₂ f _ _ χ s (q.symm ▸ ((a.G.f.conjInProof_19 _ _ _ _ _ p₁ w).2 _ _ w).1) fun u v => ?_⟩
  have j := (((a.G.f.coefficientNormInProof_4 g).1 τ t).1)
  have j' : ∀ X : matrixSymplecticGroup g ℝ, J (Fin g) ℝ * (J (Fin g) ℝ * X) = -X := fun X => by rw [← mul_assoc, J_squared, neg_one_mul]
  rw [singleIdentity_8, traceIdentity_2, traceEqRangeInclusion h.toLtImpl, traceEqRangeInclusion h.toLtImpl, h.colIdentity, h.colIdentity, show (u ∘ f) ⬝ᵥ _ *ᵥ (v ∘ f) = _ from kroneckerMapEqTrace (of fun p q => u (f (p, q)))
    (of fun p q => v (f (p, q))) _, ← e, ← e, w.1, transpose_mul, mulIdentity_794 (h.castMatrix _), J_transpose, SiegelModularVarieties.matrixInProof_17, h.ofRealIdentity τ t]
  rw [h.ofRealIdentity τ t] at j
  generalize rangeInclusion ℝ b (π τ) = Y at *
  generalize rangeInclusion ℝ b (_ *ᵥ u) = A
  generalize rangeInclusion ℝ b (_ *ᵥ v) = B
  have k1Impl := congrArg (fun X => (A * (X * B)).trace) j
  have k2Impl := congrArg (fun X => (A * (B * X)).trace) j
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, j', neg_mul, mul_neg, neg_neg, trace_sub, trace_neg, trace_smul,
    smul_neg, smul_eq_mul, one_mul, mul_one] at k1Impl k2Impl ⊢
  linear_combination (-(g : ℝ) - 1) * (k1Impl + k2Impl)

theorem signIdentity_3 {n x : ℕ} (P : memPts n) (h : ∀ i j, |P⁻¹.1 i j| ≤ (x + 1 : ℕ)) : subringMvPolynomial (n.factorial * (x + 1) ^ n + (x + 1)) P := fun i j => by
  have e : P⁻¹.1.adjugate = P⁻¹.1.det • P.1 := by
    rw [← Matrix.one_mul P⁻¹.1.adjugate, ← P.mul_inv, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have d : |P⁻¹.1.det| = 1 := Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 P⁻¹.isUnit)
  have k := det_le (A := P⁻¹.1.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := ((x + 1 : ℕ) : ℤ)) fun a b => by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · simp
    · simp; positivity
    · exact h a b
  rw [← adjugate_apply, e, Matrix.smul_apply, smul_eq_mul, AbsoluteValue.abs_apply, abs_mul, d, one_mul, Fintype.card_fin, nsmul_eq_mul] at k
  exact ⟨k.trans (by exact_mod_cast Nat.le_add_right _ _), (h i j).trans (by exact_mod_cast Nat.le_add_left _ _)⟩
theorem impCastLe {n x y : ℕ} {P : memPts n} (h : subringMvPolynomial x P) (l : x ≤ y) : subringMvPolynomial y P := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem subgroupZModLeX {D D' E : Dt} (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n) {x : ℕ} {A : FlipCondition D.n ℤ} {B : FlipCondition D'.n ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ x) (i j) : |AdelicGaloisAction.fromBlocksIdentity e A B i j| ≤ x := by
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [AdelicGaloisAction.ShimuraDatumOperations.fromBlocksIdentity_6]
  rcases i with i | i <;> rcases j with j | j
  exacts [h i j, Int.natCast_nonneg x, Int.natCast_nonneg x, h' i j]

theorem containsSpecialLinearPolynomial (a : SubmoduleFrameSubalgebraEmbGraphData) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) : SubgroupZModSubalgebraCondition := by
  rintro g r ⟨D, DsImpl, E', _, π, e, s, p⟩ R hg ⟨s1, s2, s3Impl, s4Impl⟩ x m ⟨P, u, v⟩
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  dsimp only at *
  have hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R := s1.1
  have intermediateFieldFrame : 65536 ≤ R := hR
  obtain ⟨c₁, c1, c0, k₁⟩ := SiegelModularVarieties.cardFactorial_3 g (1 / SiegelModularVarieties.N.polynomialIdentity g) (by unfold SiegelModularVarieties.N.polynomialIdentity; positivity) (E 1 R) (hR.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 hg)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (MixedSiegelBounds.S.mulBoundInProof_14 hR hg))
  rw [SiegelOptimalBounds.addIdentity_3] at c1
  obtain ⟨P₁, q1Impl, q2Impl⟩ := submoduleMembership_114 a h c0
  have t := (finrankIdentity_2 g).2 _ m.2.1
  have A : ∀ {y}, y ≤ R → Le 0 (E 3 R) y := fun l => .subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 3 l)
  have n1 : Le 0 (E 3 R) 1 := .ackBound
  have n2Impl : Le 0 (E 3 R) 2 := .ackBound
  have up : ∀ {k y}, Le k (E 3 R) y → k ≤ 99 → y ≤ E 9 R := fun l o => SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 hR (l.mono o))
  have g1 : subringMvPolynomial (E 9 R) P₁ := impCastLe (signIdentity_3 (x := R) P₁ fun k i => by
    obtain ⟨p, q, o⟩ := q1Impl k i
    obtain ⟨Q, oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ := s4Impl i p q
    rw [AdelicGaloisAction.arithmeticActionSubring.rangeInclusionEqDerivation] at mulBoundInProof_4
    have := (denIsIntegral R (algebraMap ℚ ℂ (b i p q)) ⟨Q, oneMemPow, powBoundInProof, oneBound, (Polynomial.aeval_algebraMap_apply ℂ _ Q).trans
      ((congrArg _ mulBoundInProof_4).trans (map_zero _))⟩).1
    rw [map_intCast, Complex.norm_intCast] at this
    rw [o]; exact_mod_cast this) (up (ad (evalGtIdentity (A s2.2.1.1).primrecGtFactorial (evalIdentity_4 (ad (A le_rfl) n1) (A s2.2.1.1))) (ad (A le_rfl) n1)) (by norm_num))
  have g2 := impCastLe u (SiegelOptimalBounds.rBound 9 R)
  have cg : Le 2 (E 3 R) (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) := (evalGtIdentity (ad (A hg) (A hg)) (ad (A hg) (A hg))).lamInProof_2 (by simp)
  have ce : Le 1 (E 3 R) (Fintype.card (Fin DsImpl.n ⊕ Fin D.n)) := (ad (A s2.2.1.1) (A s1.2.1.1)).lamInProof_2 (by simp)
  have nu := up (evalGtIdentity (evalGtIdentity (evalIdentity_4 (Le.subInProof_2 (j := 0) le_rfl) n2Impl) (evalGtIdentity (ad (evalGtIdentity n2Impl (A hg)) n2Impl) (ad (evalIdentity_4 cg n2Impl) n1))) (ad (evalIdentity_4 ce n2Impl) n1)) (by norm_num)
  have expLeNorm := SiegelOptimalBounds.rBound 3 R
  have k := fun c c0 => memPtsSubgroupZMod a.G.f.conjInProof_19 p (c := c) c0 P₁ P ⟨AdelicGaloisAction.fromBlocksIdentity e P₁.1 P.1, AdelicGaloisAction.fromBlocksIdentity e P₁⁻¹.1 P⁻¹.1,
    by rw [AdelicGaloisAction.ShimuraDatumOperations.eIdentity_5, P₁.mul_inv, P.mul_inv, AdelicGaloisAction.ShimuraDatumOperations.matrixEqOne_26], by rw [AdelicGaloisAction.ShimuraDatumOperations.eIdentity_5, P₁.inv_mul, P.inv_mul, AdelicGaloisAction.ShimuraDatumOperations.matrixEqOne_26]⟩ (π (OptimalSubvarieties.rankLeMinpoly x.1)) x.2 rfl
  replace q2Impl := q2Impl _ t.1 (k₁ _ t).1
  have dimInProof_3 := SiegelOptimalBounds.rBound 9 R
  generalize E 3 R = Q at *
  generalize E 9 R = Q' at *
  generalize Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) = y at *
  generalize Fintype.card (Fin DsImpl.n ⊕ Fin D.n) = z at *
  have LatticeSubmoduleCondition : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  have IsNoetherianRingIsAlgebraicCondition : (0 : ℝ) < Q' := Nat.cast_pos.2 (by omega)
  have c2 : (0 : ℝ) < 1 / (Q ^ 2 * ((2 * g + 2) * (y ^ 2 + 1))) := by positivity
  refine ⟨_, fun i j => ⟨subgroupZModLeX e (fun i j => (g1 i j).1) (fun i j => (g2 i j).1) i j, subgroupZModLeX e (fun i j => (g1 i j).2) (fun i j => (g2 i j).2) i j⟩,
    hcMulLeMulOfNonnegRight a (by positivity) ?_ (k _ c2 (hcMulLeMulOfNonnegRight a c2 ?_ q2Impl) (hcMulLeMulOfNonnegRight a c2 ?_ v))⟩
  · rw [one_mul, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast nu)
  · rw [← div_div, one_div, ← inv_pow]
    gcongr
    exact inv_le_of_inv_le₀ c0 c1
  · refine one_div_le_one_div_of_le (Nat.cast_pos.2 (by omega)) ?_
    exact_mod_cast expLeNorm.trans ((Nat.le_self_pow two_ne_zero Q).trans (Nat.le_mul_of_pos_right _ (by positivity)))
end MixedShimuraBounds.matrixInProof_16
