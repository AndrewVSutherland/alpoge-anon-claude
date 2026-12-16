import P.SiegelSubdomainBounds.MumfordTateBounds.ExistsIsPrimitiveRootPowEqOneIffDvd
import P.SiegelSubdomainBounds.MumfordTateBounds.UnivPiFinset
import P.MumfordTateHeights.ThetaFunctions.LamIdentity
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleMatrix
import P.SiegelSubdomainBounds.MumfordTateBounds.CBoundImp
import P.MumfordTateHeights.ThetaFunctions.CardMembershipHcomap

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem keySubalgebra (impLieMem : MinpolyIdentitySubDepCondition) (finrankPosTransLe : AddValuationWithTopCondition) : SiegelOptimalBounds.ContainsSpecialLinearCondition_3 := by
  intro g M R₀ hR hκ hM naturalInProof_41 evalMemMul lt ht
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
  have β' : (8 * M ^ 2 + 2) ^ b ≤ SiegelOptimalBounds.E 3 R₀ := SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR (by have := SiegelOptimalBounds.cardLeMinpoly 2 naturalInProof_41; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)
  intro d τ hτ hd
  obtain ⟨d0, k, hk, derivationMvPolynomial⟩ := finrankPosTransLe.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (subDep τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (impLieMem g τ hτ).2.1 𝔥 a, D,
    hN.trans (le_trans ?_ (Nat.mul_le_mul β' (Nat.pow_le_pow_right d0 (SiegelOptimalBounds.up β))))⟩
  clear β β'
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem eBound_17 (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_2 : LieValuationPrimesCondition) (jSquaredOneApply : StdIntermediateFieldCondition) (d2 : HasDerivAtCondition_2) (d0 : ThetaFunctions.D0Impl) (d3 : ThetaFunctions.MatrixIntermediateFieldCondition_2) (e5 : ThetaFunctions.ContainsSpecialLinearCardCondition_23)
    (a4Impl : CoreConditionRingEquivCondition) (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (g2 : idealMvPowerSeries_3) (continuousLinearMapInProof : MvPolynomialIdealCondition) (subgroupInProof_2 : subgroupInProof_6) (decayLog : SiegelOptimalBounds.ValuationConditionPolynomial) (impLieMem : MinpolyIdentitySubDepCondition) (subDep_3 : ContainsSpecialLinearLieCondition_7) {g M R₀ : ℕ}
    (G : SiegelOptimalBounds.ValuationCondition g M R₀) : ∃ e, e ≤ SiegelOptimalBounds.E 15 R₀ ∧ SiegelOptimalBounds.SubalgebraSubIffCondition g M e := by
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR G
  obtain ⟨c, -, -, polynomialEqMvPolynomial, c0, hcR, B, red, -⟩ := SiegelOptimalBounds.spanBoundLeExp G
  have hM := G.maxIdentity.1
  have g1 := existsIsPrimitiveRootPowEqOneIffDvd a4Impl jSquaredOneApply c2 hM G.maxIdentity.2.1 B G.overSpec
  generalize univFilter_2 g M = 𝒯 at B
  replace decayLog := decayLog g M R₀ G
  rw [← polynomialEqMvPolynomial] at decayLog
  obtain ⟨m, rfl⟩ := G.maxIdentity.2.1
  obtain ⟨C, eCImpl⟩ : ∃ C : ℝ, C = SiegelOptimalBounds.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, hAevalEqDFunLike, hn⟩ : ∃ n : ℕ, n ≤ SiegelOptimalBounds.E 5 R₀ ∧ |C| + (g + Fintype.card (idealMvPowerSeries_2 g)) < 2 ^ n := ⟨_, le_rfl,
    SiegelOptimalBounds.xLtPow (SiegelOptimalBounds.xLeAdd (k := 4) hR (by rw [eCImpl]; have := le_refl (SiegelOptimalBounds.E 4 R₀); have := SiegelOptimalBounds.up (k := 4) (SiegelOptimalBounds.cardBound_14 hR hκ); have := SiegelOptimalBounds.cardLeMinpoly 4 hκ; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound))⟩
  rw [← eCImpl] at decayLog
  obtain ⟨κ, hCardEqPolynomialIdentity, subDep_3⟩ := subDep_3 g c c0 R₀ hR hκ hcR
  obtain ⟨a, hCardEqPolynomialIdentity_2, e5⟩ := e5 (idealMvPowerSeries_2 g) _ (hR.E 1) (SiegelOptimalBounds.cardBound_14 hR hκ)
  rw [SiegelOptimalBounds.addIdentity_3] at hCardEqPolynomialIdentity_2
  suffices h : ∀ (τ : Pt g) k η, MatrixIsSymmHermiteHermiteData c τ → subalgebraInProof (4 * m) k τ → DerivationMvPolynomialCondition (4 * m) k τ η → ∃ N, EncArrTopEncData τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, SiegelOptimalBounds.polynomialIdentity_2 (k := 14) hR (by have := SiegelOptimalBounds.up (k := 14) hAevalEqDFunLike; have := SiegelOptimalBounds.up (k := 14) hCardEqPolynomialIdentity_2; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
      fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (subgroupInProof_2 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, arithmeticActionIdentity_2 l2Impl γ hk.1 ▸ (subgroupInProof_2 g γ⁻¹ _).1 N cN, hN⟩
  clear hAevalEqDFunLike hCardEqPolynomialIdentity hCardEqPolynomialIdentity_2 eCImpl polynomialEqMvPolynomial hcR hκ hR G
  intro τ k η hr hk hh
  have hJImpl := decayLog τ k η hr hk hh
  obtain ⟨hValuePos_3, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (impLieMem g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (addBound_3 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (jSquaredOneApply g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := powEqI m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-ofRealIdentity τ) _ s s0).2.1 g (d2 g τ hk.1)) hI hValuePos_3 (fun c => by
    have : (s • intermediateFieldInProof_9 τ) (ThetaFunctions.mulMemOfReal c) = s * spanBound (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [spanBound, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [ThetaFunctions.mulMemOfReal]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have hslInProof : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := e5 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (jSquaredOneApply g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (hJImpl i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((dimInProof_2 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | ofRealIdentity τ ∈ submoduleInProof_2 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-ofRealIdentity τ) _ _ t0).2.2 _ _ ((d0 _ _ (-ofRealIdentity τ) _ s s0).2.2 _ _ fun σ hσ N inlInr_2 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have natDegreeBound : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (continuousLinearMapInProof g σ τ u N mk inlInr_2).1, fun ψ h i j => natDegreeBound.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((continuousLinearMapInProof g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => natDegreeBound.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := subDep_3 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have valuationLtOne_3 : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have pxImpl : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd valuationLtOne_3 pxImpl ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have existsIsUnitFactorial_2 : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have g0Impl : (0 : ℝ) ≤ g + Fintype.card (idealMvPowerSeries_2 g) := by positivity
  refine powBoundInProof_68 (by positivity) (addLePow_3 p2 (powBoundInProof_68 (by positivity) (addLePow_3 p2 (addLePow_3 p2
    (addLePow_3 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact addLePow_3 p2 valuationLtOne_3 (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) pxImpl x0 (by positivity)

theorem eBound_12 (l2Impl : TendstoFilterCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) (liftInProof_8 : SiegelOptimalBounds.ContainsSpecialLinearCondition_5) (jSquaredOneApply : StdIntermediateFieldCondition) (a4Impl : CoreConditionRingEquivCondition)
    (c2 : ThetaFunctions.MatrixIntermediateFieldCondition) (z2Impl : ThetaFunctions.ContainsSpecialLinearCardCondition_21) (subgroupInProof_2 : subgroupInProof_6) (liftExistsNatGe : ContainsSpecialLinearLieCondition_3) (t1 : LieCastCondition) (t2 : T2Impl) (t3Impl : ContainsSpecialLinearCardCondition_36) (univPiFinset : BaseContainsSpecialLinearCondition) (ltOfLeOfNeSubAddCancel : PrimesIntegralIdentityCondition) {g M R₀ : ℕ}
    (G : SiegelOptimalBounds.ValuationCondition g M R₀) : ∃ e, e ≤ SiegelOptimalBounds.E 16 R₀ ∧ SiegelOptimalBounds.SubalgebraValuationPrimesCondition_2 g M e := by
  obtain ⟨hR, hκ⟩ := SiegelOptimalBounds.containsSpecialLinearLeR G
  obtain ⟨c, -, -, polynomialEqMvPolynomial, c0, hcR, B, red, -⟩ := SiegelOptimalBounds.spanBoundLeExp G
  have hM := G.maxIdentity.1
  have g1 := existsIsPrimitiveRootPowEqOneIffDvd a4Impl jSquaredOneApply c2 hM G.maxIdentity.2.1 B G.overSpec
  generalize univFilter_2 g M = 𝒯 at B
  obtain ⟨C, A, hAevalEqDFunLike, hA, liftInProof_8⟩ : ∃ (C : ℝ) (A : ℕ), A ≤ SiegelOptimalBounds.E 12 R₀ ∧ C ≤ A ∧ SiegelOptimalBounds.FlipConditionCondition g c C :=
    ⟨_, _, le_rfl, le_rfl, liftInProof_8 g c R₀ hR hκ c0 hcR⟩
  obtain ⟨κ, hCardEqPolynomialIdentity, t3Impl⟩ := t3Impl g c c0 R₀ hR hκ hcR
  obtain ⟨C₄, hCardEqPolynomialIdentity_2, univPiFinset⟩ := univPiFinset g M c 𝒯 B hM R₀ hR G.le.1 G.le.2
  obtain ⟨κ', hFinrankEqBy_7, powBoundInProof_10⟩ := T.powBoundInProof_896 l2Impl logLeMul dimInProof_3 dimInProof_5 mulVecLinArithmeticAction z2Impl subgroupInProof_2 liftExistsNatGe c0 red hR hκ hcR
  refine ⟨C₄ + (Fintype.card (idealMvPowerSeries_2 g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', SiegelOptimalBounds.polynomialIdentity_2 (k := 15) hR (by have := SiegelOptimalBounds.up (k := 15) hAevalEqDFunLike; have := SiegelOptimalBounds.up (k := 15) hCardEqPolynomialIdentity_2; have := SiegelOptimalBounds.up (k := 15) hFinrankEqBy_7; have := SiegelOptimalBounds.up (k := 15) (SiegelOptimalBounds.cardBound_14 hR hκ); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound),
    fun τ₀ k cardInProof_149 X hk₀ hUnfoldIdentity_5 hLe_70 hMulNeZero cardInProof_148 => ?_⟩
  clear hAevalEqDFunLike hCardEqPolynomialIdentity hCardEqPolynomialIdentity_2 hFinrankEqBy_7 polynomialEqMvPolynomial hcR hκ hR G
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((subgroupInProof_2 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, e3Impl⟩ := mulVecLinArithmeticAction g _ ((l2Impl g).2.1 γ).1
  obtain ⟨𝔫, cjImpl⟩ := e1 cardInProof_149
  have cm := (e2 τ₀ hk₀.1).1
  have tiImpl := ((e3Impl _ _ cjImpl).2.2 τ₀ hk₀.1).2.1 hUnfoldIdentity_5
  have de := (e3Impl _ _ cjImpl).2.1 γ rfl X cardInProof_148
  have isHomogeneousIdentity := (e3Impl _ _ cm).1
  have fn := (e3Impl _ _ cjImpl).1
  rw [← (l2Impl g).1] at cm tiImpl isHomogeneousIdentity
  have back := fun N h => arithmeticActionIdentity_2 l2Impl γ hk₀.1 ▸ (subgroupInProof_2 g γ⁻¹ (arithmeticActionImpl γ.1 τ₀)).1 N h
  have lieLeNorm : derivationInProof γ.1 * derivationInProof γ⁻¹.1 = 1 := mul_eq_one_comm.1 (mulEqOne_9 γ)
  have le : 𝔫 ≤ subDep (arithmeticActionImpl γ.1 τ₀) := fun Y hY => by
    have e : derivationInProof γ.1 * (derivationInProof γ⁻¹.1 * Y * derivationInProof γ.1) * (derivationInProof γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv lieLeNorm, ← mul_assoc, ← mul_assoc, lieLeNorm, one_mul, mul_assoc, lieLeNorm, mul_one]
    exact e ▸ (cm _).1 (hLe_70 ((cjImpl _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine hMulNeZero (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (matrixSymplecticGroup g ℚ)
  generalize arithmeticActionImpl γ.1 τ₀ = τ at *
  obtain ⟨v, hvImpl, idealSpan⟩ := liftInProof_8 𝔫 τ X hr tiImpl.1 de
  obtain ⟨τ₁, w, fullEqSingle⟩ := t1 g 𝔫 τ X _ tiImpl.1 de.1 (idealSpan _).1 (idealSpan _).2
  obtain ⟨S, cS, hS⟩ := t3Impl τ X (Fintype.card (idealMvPowerSeries_2 g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := traceCard_3 v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (hvImpl p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := univPiFinset τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨hAckBound_7, t', τ', u', a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk tiImpl de w fullEqSingle
    obtain ⟨δ, hδ⟩ := red τ' a4Impl.tgt
    exact ⟨τ', u', δ, a4Impl, hS hAckBound_7 t' τ' δ a1 a2 a3 ackBound_2 (by rw [ackBound_3]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((finrankLeNcard cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), isHomogeneousIdentity ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (subDep τ₁).toSubmodule) (t := (subDep τ).toSubmodule) (ltOfLeOfNeSubAddCancel g 𝔫 _ τ τ₁ tiImpl le ne w fullEqSingle), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := powBoundInProof_10 𝔫 τ τ₁ X N₁ tiImpl.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem cardMembershipHcomap : SiegelOptimalBounds.ValuationConditionPolynomial := finrankBoundMulLeMulOfNonnegRight (cardMembership.hMap_2 cardMembership.hcomapImpl)

theorem cardMatrixCardMembership : ThetaFunctions.ContainsSpecialLinearCardCondition_21 := ThetaFunctions.Z.cardMatrix_2 cardMembership.hR1

theorem keySubalgebraCardMembership (f : Frame) : SiegelOptimalBounds.ContainsSpecialLinearCondition_3 := keySubalgebra (cardMembership.coefficientNormInProof_5 f.hL1Impl f.hL3 f.frameInProof_5 f.frameInProof_10 f.frameInProof_13 f.frameInProof_19 f.frameInProof_16) cardMembership.frameInProof_17

theorem cardMembershipSubmoduleMatrix (f : Frame) (lamIdentity : SiegelOptimalBounds.ContainsSpecialLinearCardCondition_20) : SiegelOptimalBounds.ValuationConditionSubringCondition_2 := fun g M R₀ G => by
  have h := cardMembership
  have c2 := h.submoduleMatrix_60 h.hA1
  have d := h.coefficientNormInProof_12 f.hL1Impl f.frameInProof_26 (h.hD1 f.hL1Impl)
  have liftInProof_8 := cBoundImp f.hL1Impl f.frameInProof_10
  have subgroupInProof_2 := h.subgroupInProof_13 f.hL2 f.frameInProof_20
  have liftExistsNatGe := leRfl_6 f.frameInProof_10 liftInProof_8
  have impLieMem := h.coefficientNormInProof_5 f.hL1Impl f.hL3 f.frameInProof_5 f.frameInProof_10 f.frameInProof_13 f.frameInProof_19 f.frameInProof_16
  have P := ThetaFunctions.submoduleMatrix_102 h.hA1 (h.submoduleMatrix_8 h.hA1 (h.hA3 h.hA2) (h.hMap_12 h.hB1 h.hB2 h.frameInProof_3 h.frameInProof_8) h.hcomapImpl c2
    (h.hMap_19 h.hC0Impl c2) h.frameInProof_28) (h.submoduleMatrix_21 h.hA1 (h.hMap_10 h.frameInProof_4)) (h.submoduleMatrix_28 h.hA1)
  obtain ⟨a, a1, a2⟩ := eBound_17 f.hL2 f.frameInProof_10 f.frameInProof_19 d h.hD2Impl (h.hD0 h.hA1) h.frameInProof_9
    (ThetaFunctions.lamIdentity_30 h.hC0Impl ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq cardMatrixCardMembership lamIdentity (h.hE2Impl h.frameInProof_25 h.hR1) (ThetaFunctions.addIdentityCard P h.frameInProof_25) (ThetaFunctions.cardRepeatAddIdentity h.frameInProof_25 h.hR1)) f.frameInProof_37 c2
    (h.hG2Impl f.hL1Impl f.frameInProof_31 h.hF0) (h.hG3 f.frameInProof_19 f.frameInProof_35 d) subgroupInProof_2 cardMembershipHcomap impLieMem (T.cardBound_189 f.frameInProof_5 f.frameInProof_16 d cardMatrixCardMembership liftExistsNatGe impLieMem) G
  obtain ⟨b, b1Impl, b2Impl⟩ := eBound_12 f.hL2 f.frameInProof_5 f.frameInProof_13 f.frameInProof_16 f.frameInProof_20 liftInProof_8 d f.frameInProof_37 c2 cardMatrixCardMembership subgroupInProof_2 liftExistsNatGe
    (h.coefficientNormInProof f.hL1Impl f.hL3 f.frameInProof_10 f.frameInProof_14 f.frameInProof_24 f.frameInProof_29 f.frameInProof_13)
    (h.hT2Impl f.hL2 f.hL3 f.frameInProof_10 f.frameInProof_19 f.frameInProof_20 f.frameInProof_31 f.frameInProof_35 (h.hK0 h.hR1) h.hK1)
    (T.leRfl_18 f.hL1Impl f.hL2 f.hL3 f.frameInProof_5 f.frameInProof_10 f.frameInProof_13 f.frameInProof_19 f.frameInProof_20 liftInProof_8 d cardMatrixCardMembership liftExistsNatGe (T.hcMulBound f.hL1Impl f.hL2 f.frameInProof_10 f.frameInProof_2)
      (h.coefficientNormInProof_18 f.hL1Impl f.hL3 f.frameInProof_5 f.frameInProof_13 f.frameInProof_16)) (T.univPiFinset_2 f.hL2 d (h.hF1Impl h.hcomapImpl)) (h.coefficientNormInProof_3 f.hL1Impl f.frameInProof_5 f.frameInProof_19) G
  replace a1 := SiegelOptimalBounds.up (k := 30) a1
  replace b1Impl := SiegelOptimalBounds.up (k := 30) b1Impl
  generalize SiegelOptimalBounds.E 30 R₀ = e at a1 b1Impl ⊢
  refine ⟨fun τ k η h1 h2 => (a2 τ k η h1 h2).imp fun N hN => ⟨hN.1, hN.2.trans (pow_le_pow_right₀
    (by linarith [h2.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]) a1)⟩,
    fun τ k 𝔫 X h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨τ₁, k₁, i1Impl, i2Impl, i3Impl, i4Impl⟩ := b2Impl τ k 𝔫 X h1 h2 h3 h4 h5
    exact ⟨τ₁, k₁, i1Impl, i2Impl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) b1Impl)), i3Impl, fun N₁ h =>
      (i4Impl N₁ h).imp fun N hN => ⟨hN.1, hN.2.trans (Nat.pow_le_pow_right (by omega) b1Impl)⟩⟩

theorem powBoundCardMembership (f : Frame) (fractionRingAlgebraMap : N.ArithmeticActionPolynomialIdentity) : ContainsSpecialLinearLieCondition_10 := fun g R₀ hR hκ => by
  have := N.polynomialIdentityPos g
  obtain ⟨κ, β, H⟩ := T.powBoundInProof_896 f.hL2 f.frameInProof_5 f.frameInProof_13 f.frameInProof_16 f.frameInProof_20 cardMatrixCardMembership (cardMembership.subgroupInProof_13 f.hL2 f.frameInProof_20)
    (leRfl_6 f.frameInProof_10 (cBoundImp f.hL1Impl f.frameInProof_10)) (c := 1 / N.polynomialIdentity g) (by positivity)
    (fun τ h => ((fractionRingAlgebraMap g).1 τ h).imp fun _ => (fractionRingAlgebraMap g).2 _) (hR.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 hκ) (by
      rw [one_div, inv_inv, N.polynomialIdentity]; exact Nat.cast_le.2 (SiegelOptimalBounds.integralBoundEqMin hR (by repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound)))
  rw [SiegelOptimalBounds.addIdentity_3] at β
  exact ⟨κ, SiegelOptimalBounds.up β, H⟩

end SiegelModularVarieties.MumfordTateBounds
