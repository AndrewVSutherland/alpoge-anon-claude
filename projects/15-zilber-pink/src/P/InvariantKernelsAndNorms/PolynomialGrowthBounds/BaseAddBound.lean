import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.BasePowBound
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AckAckAckLtAckMaxAddTwo
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.PowBound
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.T.H
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds SiegelModularVarieties.MumfordTateBounds.T IntermediateField
theorem baseAddBound (base : PureShimuraBounds.SizeBounds.SubringBaseCondition) (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (g1 : FromBlocksUCondition) (ht : PureShimuraBounds.SizeBounds.AffineHeightInlIdentityCondition) : AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_18 := fun g => by
  obtain ⟨c, hc, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, prodEqMul, g1⟩ := g1 g
  obtain ⟨C, en⟩ := addBound_425 g hc
  obtain ⟨κ, cs⟩ := powBoundInProof_798 base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', univPiFinset⟩ := PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory.univPiFinset zmultiplesInProof (jSquaredOneApply coefficientNormInProof_2 base (inrLeCard coefficientNormInProof_2)) (ThetaFunctions.pairEqBase ThetaFunctions.finBasisUniv) g M c 𝒯 b hM
  have existsEqNegOfNatSmul : IsIntegral ℚ _ := ((isPrimitiveRoot_2 hM).isIntegral (by positivity)).tower_top
  have subIffAsIdeal := PureShimuraBounds.SizeBounds.RelativeInequalityAt.differentiableOnGtEval (PureShimuraBounds.SizeBounds.AckAckLtAckMaxAddTwoAckTwoTheory.existsEquivPerm (isPrimitiveRoot_2 hM) (by positivity))
  have := adjoin.finiteDimensional existsEqNegOfNatSmul
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁ +
    (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)),
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : matrixSymplecticGroup g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : matrixSymplecticGroup g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : matrixSymplecticGroup g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : PullBindCondition N τ V := ⟨hτ, fun k => ⟨show _ = _ from toRDerivation (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [toRDerivation]
      exact (mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 (hA k).symm).trans (mulIdentity_21 _ _))) _ hs).eq⟩
  have comapIffValuation_3 : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.countImpl (ι := Fin m × idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (C * (N + 1))
    (fun d (σ : Pt g) => PullBindCondition N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.submoduleEqM hp
  obtain ⟨k₁, k1Impl, k2Impl⟩ := univPiFinset τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ prodEqMul dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := fractionRingAlgebraMap τ' mk.tgt
    obtain ⟨u', -, lieLeNorm⟩ := (ThetaGaloisAction.fderivIdentityTgt coefficientNormInProof_2 g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.algebraicIndependentEqZero mk.tgt lieLeNorm (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.integralIdentityIdentity_2 (ThetaGaloisAction.fderivIdentityTgt coefficientNormInProof_2) mk
    obtain ⟨V'', p''⟩ := p'.algebraicIndependentEqZero r.1 (fun n _ => (coreCondition_6 γ n).1) (fun n _ => ⟨1, (coreCondition_6 γ n).2.1⟩) fun φ h =>
      ⟨_, cjImpl γ mk.tgt h, fun n _ => (coreCondition_6 γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := fractionRingAlgebraMap τ hτ
  obtain ⟨N', n1, n2Impl⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨cjImpl γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [traceIdentity_10, traceIdentity_10, aEqB_17 fun n _ => traceIdentity_12 (coreCondition_6 γ n).2.1 (coreCondition_6 γ n).1 ((coreCondition_6 γ n).2.2 _) ((coreCondition_6 γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.mulInvRoot γ * V l - V l * T.mulInvRoot γ * V k + comapIffValuation_3 k l) * γ⁻¹.1) (by
      rw [T.toRIdentity zmultiplesInProof γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (matrixInProof_33 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_33 γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (mulIdentity_21 _ _).trans (congrArg (· * _) (mulIdentity_21 _ _))⟩)
  replace n1 := (subgroupInProof_2 zmultiplesInProof isUnitDet_5 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, l2Impl, expLeNorm, logLeMul⟩ := zmultiplesInProof g
  rw [l1, l1, ← ((logLeMul _ (l2Impl γ).1).2 τ hτ).2.2 _ (l2Impl γ⁻¹).1, ← T.mulIdentity_12, T.mulInvRoot, oneIdentity_5, (expLeNorm τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, x2Impl, -⟩ := ht τ k₁ N' k1Impl n1
  · refine ⟨Function.ne_iff.2 (valueNeZero_55 b hτ), s, s0, fun i => ?_⟩
    have inlInr_2 : (0 : ℝ) ≤ N := N.cast_nonneg
    have x2Impl : (2 : ℝ) ≤ N + 2 := by linarith
    have logLeNatAbs : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    have x1 := one_le_two.trans x2Impl
    suffices h : (Module.finrank ℚ k₁ : ℝ) * (3 * (N + 2) ^ κ) ≤ (N + 2) ^ (Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ)) from
      AevalIdentityDenseConditionCondition.P.asIdealEqP (i := k1Impl.2.1) (W.ConsInjectiveIffLinearIndependentTheory.mono (hs i).2 ((T.up x2Impl (by positivity) ((mul_le_mul_of_nonneg_left y2 (Nat.cast_nonneg _)).trans h) _).trans
        (pow_le_pow_right₀ x1 le_self_add))) (hs i).1 (((le_mul_of_one_le_right (Nat.cast_nonneg _) (by
          linarith [one_le_pow₀ (n := κ) x1])).trans h).trans ((pow_le_pow_right₀ x1 le_add_self).trans
            ((AevalIdentityDenseConditionCondition.valueNeZero_15 _).trans (sub_le_self _ zero_le_one))))
    refine le_trans ?_ (starRingEndEqPadicAlgCl _ _ x2Impl)
    have y1Impl : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (starRingEndEqPadicAlgCl (2 * C + 1) 1 x2Impl) _)
    refine (mul_le_mul (Nat.cast_le.2 k2Impl) le_rfl (by positivity) (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y1Impl C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel comapIffValuation_3 hs
    have le := x2Impl.trans (((submoduleIdentityLie g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)
end PureShimura.InvariantKernel.T.H
