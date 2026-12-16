import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint
import P.SiegelModularVarieties.UniformOptimalBounds.DetIdentityLeM

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P
open SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds SiegelZilberPink Matrix Complex IntermediateField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem centerInvariantContainsSpecial.centerInvariant (impLieMem : MinpolyIdentitySubDepCondition) {g M R₀ : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hκ : g ≤ R₀) (evalMemMul : SiegelOptimalBounds.SubalgebraSubIffCondition g M R₀) (lt : SiegelOptimalBounds.SubalgebraValuationPrimesCondition_2 g M R₀)
    (ht : SiegelOptimalBounds.SubalgebraSubIffCondition_2 g M R₀) : ∃ b ≤ SiegelOptimalBounds.E 2 R₀, ∀ (τ : Pt g) k, subalgebraInProof M k τ →
      ∃ N, EncArrTopEncData τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ SiegelOptimalBounds.iteratedTower (99 * r) R₀ ∧ ∀ (τ : Pt g) k, subalgebraInProof M k τ → Module.finrank ℚ (subDep τ) < r →
      ∃ N, EncArrTopEncData τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, singleIdentity⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := nLePow_5 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, SiegelOptimalBounds.aLeAdd_2 hR (by
        rw [singleIdentity]; have := SiegelOptimalBounds.xBound (99 * r) R₀; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), fun τ k hk hr => ?_⟩
      clear β
      have e := (impLieMem g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, valuationIdentity_7, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := evalMemMul τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((powBoundInProof_68 (by positivity)
          (addLePow_3 p2 (addLePow_3 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((impLieMem g τ hk.1).2.2.2.2 𝔫 valuationIdentity_7 nm nn) nm n0 nd
        obtain ⟨N₁, c1, b1Impl⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (powBoundInProof_68 (by positivity) (addLePow_3 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast b1Impl).trans
          (powBoundInProof_68 (by positivity) (addLePow_3 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((powBoundInProof_68 (by positivity)
          (addLePow_3 p2 (addLePow_3 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (matrixSymplecticGroup g ℚ) + 1)
  replace β := β.trans (SiegelOptimalBounds.valuationConditionContainsSpecialLe (SiegelOptimalBounds.integralBoundEqMin hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)))
  exact ⟨b, β, fun τ k hk => key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (subDep τ).toSubmodule))⟩

open SiegelOptimalBounds in
theorem leRflSubMembership (num : PrimrecPrimrecRelCondition_2) : MatrixSubgroupCondition := by
  intro g R k τ s f o
  obtain ⟨q1Impl, q2Impl, q3Impl⟩ := s.2 g le_rfl
  have hM : 0 < subMembership g := Nat.factorial_pos _
  have valuationLtOne := coefficientNormSubgroupRel_2 g _ hM dvd_rfl
  have kkImpl : E 80 (E 20 (subMembership g)) ≤ R := by
    rw [addIdentity_3]
    exact ((ackBound_12 (lt_ack_right 5 _).le _).trans (ack_le_ack le_rfl (by norm_num))).trans q1Impl
  clear q1Impl
  generalize subMembership g = M at hM valuationLtOne kkImpl
  generalize E 20 M = b at valuationLtOne kkImpl
  have factorialBoundIdentity := valuationLtOne.factorialBound
  obtain ⟨e1, e2⟩ := cardMembershipSubmoduleMatrix J.subIffFrame cardToSubmodule g M b valuationLtOne
  have lv : GaloisOrbitLemmas.subringInProof g M := ⟨dvd_trans ⟨4, rfl⟩ valuationLtOne.dvd, ⟨_, valuationLtOne.maxIdentity, J.iffSchemeSetting g M hM⟩, valuationLtOne.overSpec, _, e1⟩
  have h := J.subIff_4 g M _ lv ⟨valuationLtOne.mono (rBound 30 b), e1, (sumMemSubmodule_2.eqn (powerSeriesSubIff ⟨⟩) sumMemSubmodule_2.cut g M b valuationLtOne lv).mono (up le_rfl)⟩
  rw [addIdentity_3] at h
  obtain ⟨β, hβ, key⟩ := centerInvariantContainsSpecial.centerInvariant (subIff_28 ⟨⟩) (factorialBoundIdentity.E _) (cardLeMinpoly _ valuationLtOne.subalgebraBound_2) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [addIdentity_3] at hβ
  replace hβ : β ≤ R := (up hβ).trans kkImpl
  obtain ⟨C, hC, univPiFinset⟩ := T.univPiFinset_2 zmultiplesInProof (subIff_32 ⟨⟩) (cardMembership.hF1Impl cardMembership.hcomapImpl) g M _ _ valuationLtOne.base hM b factorialBoundIdentity valuationLtOne.le.1 valuationLtOne.le.2
  have htFinrankBound : 8 * M ^ 2 * C ≤ R := le_trans (up (polynomialIdentity_2 (k := 1) factorialBoundIdentity
    (Le.mul (Le.mul Le.ackBound (Le.pow (Le.subInProof_2 (cardLeMinpoly 1 valuationLtOne.le.1)) Le.ackBound)) (Le.subInProof_2 hC)))) kkImpl
  clear kkImpl h e1 e2 hC
  have pr := isPrimitiveRoot_2 hM
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := (pr.isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  have totalDegreeEqElim : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ 8 * M ^ 2 := by
    rw [adjoin.finrank existsEqNegOfNatSmul, ← Polynomial.cyclotomic_eq_minpoly_rat pr (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain ⟨k₁, a, d₁⟩ := univPiFinset τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance
    (le_sup_left (b := k) (mem_adjoin_simple_self _ _)) fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := o.2 σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  have d₂ : Module.finrank ℚ k₁ ≤ finrankEqSubmodule 1 R (Module.finrank ℚ k) := by
    refine le_trans ?_ ((num.2.1 0 R _ s.1).2.2 R le_rfl).1
    rw [Finset.card_singleton, mul_one] at d₁
    refine (d₁.trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ totalDegreeEqElim)))).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (htFinrankBound.trans ((Nat.le_mul_self R).trans (Nat.lt_pow_self (by norm_num)).le))
  obtain ⟨N, cN, hN⟩ := key τ k₁ a
  replace hN : N ≤ finrankEqSubmodule 2 R (Module.finrank ℚ k) := (hN.trans (Nat.pow_le_pow_right (by omega) hβ)).trans
    (num.1 0 1 2 R _ _ s.1 (by omega) (by omega) d₂)
  obtain ⟨γ, hγ⟩ := valuationLtOne.red.1 τ o.1
  have fractionRingAlgebraMap := valuationLtOne.red.2.1 _ hγ
  obtain ⟨𝔥, a1, a2⟩ := (subIffSubgroup ⟨⟩ g γ τ).1 N cN
  have residueEqZero : (0 : ℝ) < SiegelModularVarieties.N.polynomialIdentity g := by exact_mod_cast SiegelModularVarieties.N.polynomialIdentityPos g
  obtain ⟨κ, hκ, liftExistsNatGe⟩ := leRfl_6 submoduleInProof_102 coefficientNormSubmodule g _ (one_div_pos.2 residueEqZero) R s.1 (by omega)
    (by rw [one_div, inv_inv]; exact_mod_cast q2Impl)
  have l : (N + 2) ^ κ ≤ finrankEqSubmodule 16 R (Module.finrank ℚ k) := (Nat.pow_le_pow_right (by omega) hκ).trans
    (num.1 13 2 16 R _ _ s.1 (by omega) (by omega) hN)
  refine ⟨γ, 𝔥, fractionRingAlgebraMap, a1, fun x m => Submodule.span_mono ?_
    ((liftExistsNatGe 𝔥 _ ((submoduleCoefficientNorm g _).2.1 𝔥 a1.1).1).1 N fractionRingAlgebraMap a2 m)⟩
  rintro y ⟨y1Impl, z, y2, hRLeY⟩
  exact ⟨y1Impl, z, y2, fun i j => (hRLeY i j).trans (by exact_mod_cast l)⟩

end TorsionPoints.P
