module
public import P.GaloisPrimeEstimates.PrimeDigitElements.TowerConstantsLeMul
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixLeToNNReal
public import P.GaloisReductionEstimates.RationalPointHeights.MulLeDist
public import P.GaloisPrimeEstimates.PrimeDigitElements.SpanRange
public import P.GaloisPrimeEstimates.ResidueCoordinates.IntegralEqSum
public import P.GaloisPrimeEstimates.PrimeDigitElements.LawOneBound
public import P.GaloisPrimeEstimates.TruncatedTowers.CoefficientNormPowLePowRight
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound
public import P.GaloisPrimeEstimates.TruncatedTowers.ExistsScTowerConstants2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem existsScTowerConstants (hR : ZeroFreeHalfPlane.Field.QuantitativeImpl.PrimesCardCondition L) : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (sc sc' : UltrafilterTendstoAtTopRepData)
    (g : TendstoFinsetSumCondition) (p₀ : valuationSubringInProof L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof)
    (C : MvPolynomialReflMoveIntegerCases g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T))) (G₀ e₀ ε₀ : ℝ),
    G.SignIdentityWittVectorCondition w c sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (G.N : ℝ) → (G.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β →
    sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < G.n →
    (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T →
    ∀ (submoduleSubmoduleZMod : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc'.ω τ' (G.submoduleInProof_18 k) sc'.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc'.τ ε₀)
      (Jm : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc'.ω τ' (G.M k) sc'.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k τ' (X : MixedSampleSpace → expIdentity w.D (G.submoduleInProof_18 k)), IsUniformLocal X → radius ((submoduleSubmoduleZMod r k τ').Y X) ≤ 2 * √sc.T) →
    ∀ (N₀ : ℕ) [NeZero N₀], Nat.Coprime N₀ (G.q₀ : ℕ) → (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T →
    (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.equivPerm_2, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
      (G.N : ℝ) * w.algebraMapInProof ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) →
    ∀ κ : ℝ, 0 ≤ κ → 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
        ((Jm (G.n - k) k τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M k) (G.factorialBound k o))) →
    conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
             (boxSum Finset.univ fun τ' => (Jm G.n 0 τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)) ≤
      1 / (2 * sc.T) := by
  obtain ⟨c₁, hbig⟩ := towerConstantsLeMul_2 hR
  obtain ⟨c₂, hsh⟩ := towerConstantsLeMul hR
  refine ⟨max (max c₁ c₂) 4, ?_⟩
  intro w sc sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF hT' hN1 hN2 hβ heImpl hn0Impl hM0Impl submoduleSubmoduleZMod Jm hJImpl N₀ _ hN₀ scHT hA κ hκ hMulLeOne_3 hpos
  obtain ⟨A, hA0Impl, hNormIdentity_9, phiInProof_4⟩ := hA
  have hF₁ : G.SignIdentityWittVectorCondition w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.coefficientNormPowLePowRight (by omega)
  have hF₂ : G.SignIdentityWittVectorCondition w c₂ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.coefficientNormPowLePowRight (by omega)
  have arithmeticCondition_175 : G.SignIdentityWittVectorCondition w 4 sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.coefficientNormPowLePowRight (by omega)
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hPowEqLeTrans_22 : (100 : ℝ) ≤ sc'.T := sc'.tEqLeSelfPowLe
  have filterInProof_54 : 0 ≤ g.β := le_trans (by positivity) hβ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have hd1Impl : (1 : ℝ) ≤ d := by
    rw [hd, w.cardEqFinrank]
    exact_mod_cast Module.finrank_pos
  have hCardEqFinrankPos : d ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hAlgebraMapEqLogBound : w.algebraMapInProof ^ 10 ≤ sc'.T := hF.logBound.2.2.2
  have hOneLeC_2 : (1 : ℝ) ≤ w.algebraMapInProof := le_trans hd1Impl hCardEqFinrankPos
  have hcTImpl : w.algebraMapInProof ≤ sc.T ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, show 2 * 10 = 20 by norm_num, ← hT']
    exact hAlgebraMapEqLogBound
  have hCardIdentity_63 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d := by
    rw [hd, w.cardEqFinrank]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
  have hPowIdentity_10 : sc'.T ^ 4 ≤ (G.u : ℝ) := arithmeticCondition_175.hCardBound_2
  have hValuationEqZeroLtIff_2 : (0 : ℝ) < G.u := lt_of_lt_of_le (by positivity) hPowIdentity_10
  have hScEqBy_11 : (G.n : ℝ) ≤ sc'.T := by
    have := hF.card_le
    nlinarith
  have hnuImpl : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hValuationEqZeroLtIff_2]
    have hOrderBound : (sc.T ^ 40)⁻¹ * sc'.T ^ 4 = sc'.T ^ 2 := by
      rw [hT']; field_simp
    have h2 : sc'.T ≤ sc'.T ^ 2 := by nlinarith
    calc (G.n : ℝ) ≤ sc'.T ^ 2 := le_trans hScEqBy_11 h2
      _ = (sc.T ^ 40)⁻¹ * sc'.T ^ 4 := hOrderBound.symm
      _ ≤ (sc.T ^ 40)⁻¹ * G.u := mul_le_mul_of_nonneg_left hPowIdentity_10 (by positivity)
  have hPosOfNeZeroIdentity_6 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
  have hAlgebraMapEqBy_26 : (G.N : ℝ) * w.algebraMapInProof ^ 2 * A * N₀ / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hPosOfNeZeroIdentity_6, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact phiInProof_4
  set realInProof_90 : ℝ := (G.n : ℝ) / G.u + G.N * w.algebraMapInProof ^ 2 * A * N₀ / G.M 0 with hCardLeG
  have hScInProof_7 : 0 ≤ realInProof_90 := by positivity
  have hPowIdentity_334 : realInProof_90 ≤ 2 * (sc.T ^ 40)⁻¹ := by linarith
  have hPowEqInvPow : 2 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ sc.T ^ 40 := le_trans (by norm_num) (le_trans hTBound_2 (le_self_pow₀ coefficientNormInProof (by norm_num)))
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hu : realInProof_90 ≤ 1 / 2 := le_trans hPowIdentity_334 hPowEqInvPow
  obtain ⟨gc, Yc, hgcImpl, hYLePow, hLocGt⟩ := G.integralEqSum hN₀ hA0Impl hNormIdentity_9
  have hB := hbig w sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF₁ submoduleSubmoduleZMod Jm
  have hsplit := distLeMul_45 w G C hF hn0Impl Jm
  have hB' : dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • (G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm ⊞₂
        G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm)))
      ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) ≤
      G.n * g.β / sc'.T + 20 * sc'.e * g.β := by
    have h1 : dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • (G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm ⊞₂
        G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm)))
        ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.spanRange_11 w (fun r τ' => (C.S r τ').of_applyInProof) Jm)) ≤ g.β * (20 * sc'.e) := by
      refine (((w.surjectiveIffValuation p₀).integralIdentityIdentity _ _).1.trans (L2Filtration.distBound_2 (w.surjectiveIffValuation p₀).totalRank_eq_one _ _)).trans ?_
      rw [RadialMetricAction.distIdentity, Real.coe_toNNReal _ filterInProof_54, dist_comm]
      exact mul_le_mul_of_nonneg_left hsplit filterInProof_54
    have h2 := dist_triangle ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • (G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm ⊞₂
        G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm)))
      ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.spanRange_11 w (fun r τ' => (C.S r τ').of_applyInProof) Jm))
      ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod))
    linarith
  have hS : ∀ j < G.N, dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • (gc j • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)))
      ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) ≤
      2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β := fun j hj =>
    hsh w sc' g p₀ τ₀ τ₁ (G.lawOneBound j hj) C G₀ e₀ ε₀ (hF₂.lawOneBound j hj) submoduleSubmoduleZMod (gc j) (fun k hk => (hgcImpl j hj).1 k hk)
  have hTT' : sc.T + 1 ≤ sc'.T := by
    rw [hT']
    have h2 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    nlinarith
  have isPreconnectedInProof_12 : d * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc'.T := by
    have : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hcop := matrixLeToNNReal w sc' g p₀ G C submoduleSubmoduleZMod Jm hn0Impl N₀ gc Yc hLocGt (fun j hj => hYLePow.1.comp fun x => x ⟨j, hj⟩)
    hκ hB' hS hpos isPreconnectedInProof_12 hu
  have hvol := ((w.surjectiveIffValuation p₀).integralIdentityIdentity
    (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod) 0).2.1
  have hCardIdentity_32 : Real.log (Fintype.card (expIdentity w.D N₀) : ℝ) ≤ sc.T := by
    show Real.log (Fintype.card (w.D → ZMod N₀) : ℝ) ≤ sc.T
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact scHT
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have hSubMemPow : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hsum := ZeroFreeHalfPlane.Field.QuantitativeImpl.mulLeDist w p₀ _ hvol (fun (j : Fin G.N) => Yc j) hYLePow hT0Impl.le hCardIdentity_32 hε hSubMemPow (fun j => hcop j j.2)
  have hX : radius (G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod) ≤ (G.n * d) * (2 * √sc.T) := by
    unfold BasisPrimesNeZeroData.toAffinePoint_7
    have h0 := ZeroFreeHalfPlane.spanEqZero_9 (X := w.W.M.F) (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    calc radius (boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 => (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y (G.X mulZeroInProof_2.1))
        = dist (boxSum (Finset.range G.n ×ˢ Finset.univ) fun mulZeroInProof_2 => (submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y (G.X mulZeroInProof_2.1))
            (boxSum (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) fun _ => (0 : w.W.M.F)) := by
          rw [h0]; rfl
      _ ≤ ∑ mulZeroInProof_2 ∈ Finset.range G.n ×ˢ Finset.univ, dist ((submoduleSubmoduleZMod (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y (G.X mulZeroInProof_2.1)) 0 :=
          distBound_7 _ _ _
      _ ≤ ∑ rangeUniv_2 ∈ Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 2 * √sc.T :=
          Finset.sum_le_sum fun mulZeroInProof_2 hAevalDistinct_4 => hJImpl _ _ _ _
            (G.leU (Finset.mem_range.1 (Finset.mem_product.1 hAevalDistinct_4).1))
      _ = (G.n * d) * (2 * √sc.T) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          push_cast
          rw [hCardIdentity_63]
  have hD : dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) L2Point.o ≤
      g.β * radius (G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod) := by
    rw [(w.surjectiveIffValuation p₀).distIdentity_5]
    calc radius (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod).shiftByNegFirstMoment
        ≤ radius (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod) :=
          L2Filtration.rBound_2 (w.surjectiveIffValuation p₀).totalRank_eq_one _
      _ = g.β * radius (G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod) := by
          rw [RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ filterInProof_54]
  have key : ∀ a b : ℕ, a + 1 ≤ b → 2 * (sc.T ^ b)⁻¹ ≤ (sc.T ^ a)⁻¹ := by
    intro a b hab
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * sc.T ^ a ≤ sc.T * sc.T ^ a := by nlinarith [pow_pos hT0Impl a]
      _ = sc.T ^ (a + 1) := by ring
      _ ≤ sc.T ^ b := pow_le_pow_right₀ coefficientNormInProof hab
  have hScEqBy_6 : binEntropyBound realInProof_90 sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hx : realInProof_90 ≤ ((sc.T ^ 3)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]; exact le_trans hPowIdentity_334 (key _ _ (by norm_num))
    have hxTImpl : realInProof_90 * sc'.T ≤ ((sc.T ^ 3)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      have h1 : 2 * (sc.T ^ 40)⁻¹ * sc'.T = 2 * (sc.T ^ 20)⁻¹ := by
        rw [hT']; field_simp; try ring
      calc realInProof_90 * sc'.T ≤ 2 * (sc.T ^ 40)⁻¹ * sc'.T := mul_le_mul_of_nonneg_right hPowIdentity_334 (by linarith)
        _ = 2 * (sc.T ^ 20)⁻¹ := h1
        _ ≤ (sc.T ^ (3 * 2))⁻¹ := key _ _ (by norm_num)
    have h2 := NegMulLogDefBinEntropyEqNegMulLogTheory.mulBoundInProof_51 hScInProof_7 hε.le hu hx hxTImpl
    linarith
  have hF0 : 0 ≤ binEntropyBound realInProof_90 sc'.T := Real.sqrt_nonneg _
  have hLogEqBy_47 : (4 : ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have logNumberField_4 : 12 ≤ Real.log (G.u : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hPowIdentity_10
    have h3 : Real.log (sc'.T ^ 4) = 4 * Real.log sc'.T := by rw [Real.log_pow]; norm_num
    have h2 := Real.log_le_log (by norm_num) hPowEqLeTrans_22
    linarith
  have boundedDegree_139 : ((G.u : ℕ) : ℝ) ^ (2 * G.n) ≤ (G.M 0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (G.B₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    simp only [BasisPrimesNeZeroData.M, BasisPrimesNeZeroData.u, Nat.sub_zero]
    push_cast
    rw [← pow_mul, show G.e * (2 * G.n) = 2 * G.e * G.n by ring]
    nlinarith [pow_pos (show (0 : ℝ) < ((G.q₀ : ℕ) : ℝ) by exact_mod_cast G.q₀.2.pos) (2 * G.e * G.n)]
  have hMeasureLeAdd : 2 * (G.n : ℝ) * Real.log (G.u : ℝ) ≤ Real.log (G.M 0 : ℝ) := by
    have h := Real.log_le_log (by positivity) boundedDegree_139
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have hd0Impl : (0 : ℝ) ≤ d := by linarith
  have hCoeffNeMapZero : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have hMulLeT : 24 * ((G.n : ℝ) * d) ≤ sc.T := by
    have e1 : 0 ≤ (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) := mul_nonneg (mul_nonneg hCoeffNeMapZero hd0Impl) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left hMeasureLeAdd hd0Impl
    have e4 : (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) = d * (2 * (G.n : ℝ) * Real.log (G.u : ℝ)) -
      24 * ((G.n : ℝ) * d) := by ring
    linarith
  have hnm : (G.n : ℝ) ≤ G.n * d := le_mul_of_one_le_right hCoeffNeMapZero hd1Impl
  have hLeSelfPowIdentity_7 : 16 * ((G.n : ℝ) * d) * κ * sc.T ≤ 1 := by
    have e : 16 * ((G.n : ℝ) * d) * κ * sc.T = 16 * G.n * d * κ * sc.T := by ring
    rw [e]; exact hMulLeOne_3
  have hClosedBallMembership : 0 ≤ radius (G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod) := dist_nonneg
  exact HeLogSqrtTheory.mulBoundInProof_127 (T := sc.T) (T' := sc'.T) (N := (G.N : ℝ)) (β := g.β)
    (n := (G.n : ℝ)) (m := (G.n : ℝ) * d) (κ := κ) (F := binEntropyBound realInProof_90 sc'.T)
    (X := radius (G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod))
    (D := dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) L2Point.o)
    (hMulBound_35 := G.n * g.β / sc'.T + 20 * sc'.e * g.β) (hIntegralBoundIdentity := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    (e' := sc'.e) (c := w.algebraMapInProof) hTBound_2 hT' hN1 hN2 hβ heImpl hCoeffNeMapZero hnm hMulLeT hκ hLeSelfPowIdentity_7 hF0 hScEqBy_6 hClosedBallMembership hX
    dist_nonneg hD le_rfl le_rfl (by linarith) hcTImpl hsum

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
