import P.FaltingsHeightBounds.SiegelReductionConstants.SubalgebraIffLie
import P.SiegelModularVarieties.ThetaCharacteristicMaps.DvdTransHL
import P.FaltingsHeightBounds.SiegelReductionConstants.TsumLeOfSumLe
import P.FaltingsHeightBounds.SiegelReductionConstants.EvalLeCard
import P.FaltingsHeightBounds.SiegelReductionConstants.HprimeHclosed
import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition3
import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights
import P.FaltingsHeightBounds.SiegelReductionConstants.ExpTsumNonneg2
import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition2
import P.FaltingsHeightBounds.SiegelReductionConstants.ExpTsumNonneg
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.DsimpHcong

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.N
open SiegelModularVarieties.SchemeSettingImpl Arithmetic.AbelianHeights Matrix Complex MvPolynomial

theorem polynomialIdentityGt_2 : ThetaEmbeddingBounds.MatrixSiegelCondition_143 fun g => 2 * tsumLeOfSumLe_2 g (polynomialIdentity g) := by
  have h := maxCondition_4 _
    (fun g c => max (ThetaEmbeddingBounds.cardExp g c) (tsumLeOfSumLe_2 g (polynomialIdentity g))) castToBlocks_2 addBoundZModGt
    (fun g c hc M hM => expTsumNonneg_2 g c hc M ((le_max_left _ _).trans hM))
    (eqZeroOrPosSubsingleton castToBlocks_2 arithmeticAbelianHeights_17
      sumBoundCard_2)
  convert h using 3 with g
  rw [max_eq_right (show _ ≤ tsumLeOfSumLe_2 g (polynomialIdentity g) from IntRecTsumLeOfSumLeTheory.cardExpBound g (polynomialIdentityPos g)), max_eq_left (Nat.succ_pos _)]

theorem maxConditionMax : ThetaEmbeddingBounds.ZeroLocusEvalCondition_5 polynomialIdentityFactorial_2 := by
  have h := maxCondition_12 _ (fun g c => max (ThetaEmbeddingBounds.expInProof_28 g c) (tsumLeOfSumLe g (polynomialIdentity g)))
    castToBlocks_2 addBoundZModGt arithmeticAbelianHeights_17 sumBoundCard_2
    fun g c hc M hM => expTsumNonneg_3 g c hc M ((le_max_left _ _).trans hM)
  have h' : ThetaEmbeddingBounds.ClosureMatrixSiegelCondition fun g => 2 * tsumLeOfSumLe g (polynomialIdentity g) := by
    convert h using 3 with g
    rw [max_eq_right (show _ ≤ tsumLeOfSumLe g (polynomialIdentity g) from IntRecTsumLeOfSumLeTheory.expBound_102 g (polynomialIdentityPos g)), max_eq_left (Nat.succ_pos _)]
  exact hprimeHclosed _ _ (mvPolynomialSubmodule_3 sumBoundCard_2)
    (keyRename castToBlocks_2 arithmeticAbelianHeights_112) polynomialIdentityGt_2 sumBoundCard_2 h'
    isPrimeGinj hliftZeroLocus
    (hconnReplace evalMvPolynomial_2 hdiffHbound)
    hpresHdisc

theorem haveINeZero_9 (g M n : ℕ) (hn : 0 < n) (hM : tsumLeOfSumLe g n ≤ M) : SpanBoundUnivFilterCondition g M n := by
  haveI : NeZero M := ⟨by unfold tsumLeOfSumLe at hM; omega⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h6Impl : (1 : ℝ) ≤ (6 * (n : ℝ) ^ 2) ^ g := one_le_pow₀ (by nlinarith)
  rintro τ ⟨hτ, r1, r2, addBound, zMod_4⟩
  obtain ⟨⟨c', k1Impl⟩, k2Impl, k3⟩ := evalLeCard_3 g (1 / n) (by positivity) M ((IntRecTsumLeOfSumLeTheory.expBound_102 g hn).trans hM) _ h6Impl
    (fun c => tsum_le_of_sum_le' (by positivity) (IntRecTsumLeOfSumLeTheory.expLePow_4 hn
      (by have : 0 ≤ Real.pi * (1 / (n : ℝ)) ^ 2 := by positivity
          linarith)
      (fun i => by positivity) fun i => (div_le_one hM').2 (Nat.cast_le.2 (c.1 i).2.le))) τ
    ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), addBound, zMod_4⟩
  have e : (mulEqSubring g n : ℝ) = ((6 * (n : ℝ) ^ 2) ^ g) ^ 4 ^ g + 32 * n := by rw [mulEqSubring, ← pow_mul]; push_cast; rfl
  have h7 := le_self_pow₀ h6Impl (by positivity : 4 ^ g ≠ 0)
  have hδ : 1 / (mulEqSubring g n : ℝ) ≤ min (1 / 2) (Real.pi * (1 / n) / 32) := by
    refine (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 32 * n) (by linarith)).trans
      (le_min (one_div_le_one_div_of_le two_pos (by linarith)) ?_)
    rw [show Real.pi * (1 / (n : ℝ)) / 32 = Real.pi / (32 * n) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  refine ⟨⟨subMemSubmodule.symm c', hδ.trans ?_⟩, fun i => ?_, fun T hT => ?_⟩
  · rwa [spanBoundIdentity_2, norm_mul, subringIdentityEqOne_3, one_mul, Equiv.apply_symm_apply]
  · rw [spanBoundIdentity_2, norm_mul, subringIdentityEqOne_3, one_mul]; linarith [k2Impl (subMemSubmodule i)]
  · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => subringIdentityEqOne_3 i, one_mul, spanBoundIdentity_4]
    refine (k3 _ ((toEmbeddingIff T).1 (univFilterIff.1 hT))).trans ?_
    rw [Finset.card_map, cardEqPow_5 (univFilterIff.1 hT)]
    have htrImpl : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => le_trans (by positivity) (r1 i)
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ htrImpl)))
      (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem haveINeZero_4 : BaseUnivFilterCondition := by
  intro g n M hn hM hd
  haveI : NeZero M := ⟨hM.ne'⟩
  have derivationAddSubmonoid : polynomialIdentityFactorial_2 g ∣ M := ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans hd
  have mulLePow : 4 ∣ M := dvd_trans ⟨tsumLeOfSumLe_2 g (polynomialIdentity g) * tsumLeOfSumLe g (polynomialIdentity g), by rw [polynomialIdentityFactorial_2]; ring⟩ derivationAddSubmonoid
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ mulLePow
  have h₁ := haveINeZero_9 g M n hn (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd))
  have h₂ := (maxConditionMax g).2 M hM derivationAddSubmonoid
  have h₃ := subalgebraIffLie g M hM (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hd)
  have h₄ := (dsimpHcong g 2 le_rfl).2 M hM mulLePow d2
  have h₅ := (polynomialIdentityGt_2 g).2 M hM ((dvd_mul_right _ _).trans derivationAddSubmonoid)
  refine ⟨mulLePow, ⟨spanBoundGt_3, fun T hT => cardEqPow_5 (univFilterIff.1 hT), univFilterEqDen d2, spanBoundNeZero mulLePow,
    ⟨_, _, one_div_pos.2 (Nat.cast_pos.2 (by unfold mulEqSubring; positivity)), h₁⟩, ?_, ?_, ?_, valueEqZero_500 h₅⟩, h₁⟩
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toHasDerivAtCondition x) (fun P hSubringGtMvPolynomial => by
        show eval (toHasDerivAtCondition x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, eQImpl⟩ := ValuationSubringIntComputablePred.isFormGtEval (homogeneousComponent_isHomogeneous k P) (toHasDerivAtCondition (g := g) (M := M))
        refine (eQImpl x).trans (hP k Q hQ fun τ hτ => (eQImpl _).symm.trans ?_)
        show eval (toHasDerivAtCondition (spanBound M τ)) _ = 0
        rw [spanBoundIdentity_4]
        exact evalEqAlgebraMap_2 P _ (fun s => hSubringGtMvPolynomial _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (toEmbeddingIff T).1 (univFilterIff.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • spanBound M τ := injectiveInProof_60 (by rw [map_smul, spanBoundIdentity_4]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [cardEqPow_5 (univFilterIff.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, hCardEquiv⟩ := (aevalIff_7 τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, hCardEquiv⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (aevalIff_7 _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', h0Impl, e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (h0Impl 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := posOfNeZeroNeIff HomBindEvenIffTwoDvdTheory.zIdentityNeIff g M τ c hM d2 hτ
    have k1Impl := e1 0 c'
    have k2Impl := e2 0 c
    rw [mulVec_zero] at k1Impl k2Impl
    have k3 : κ * expInProof M τ c' = h 0 * ε c' * expInProof M τ c' := by
      rw [← e] at k1Impl
      exact (congrFun hCardEquiv c').symm.trans k1Impl
    have k4 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn k3, mul_div_cancel_left₀ _ (h0 0)]
    rw [k4] at k2Impl
    exact k2Impl
  · intro γ hγ
    obtain ⟨τ, hτ, transcendentalAlgebraMap_9⟩ := siegelEqZeroOrPos g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (arithmeticActionImpl γ.1 τ) hτ (castToBlocks_3 g _ _ γ.2 hτ).2
      ((aevalIff_7 _ _).1 (spanBoundArithmeticAction_2 hγ τ hτ))
    let d : submoduleAddSubmonoid g := ⟨δ, hδ⟩
    have hM' := mulIdentity_145 g
    have hfix : matrixInProof_64 (d⁻¹ * γ).1 τ = τ := by
      rw [show matrixInProof_64 (d⁻¹ * γ).1 τ = matrixInProof_64 d⁻¹.1 (arithmeticActionImpl γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show matrixInProof_64 (d⁻¹ * d).1 τ = matrixInProof_64 d⁻¹.1 (matrixInProof_64 δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact matrixToBlocksFromBlocks g τ
    have hNumberFieldEqBy : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases transcendentalAlgebraMap_9 _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [hNumberFieldEqBy, h1, mul_one]; exact hcg
    · right; rw [hNumberFieldEqBy, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem dvdTransPolynomialIdentity : FromBlocksCondition_2 := by
  intro g L hL hd σ k hk τ hτ
  have mulLePow : 4 ∣ L := dvd_trans ⟨tsumLeOfSumLe_2 g (polynomialIdentity g) * tsumLeOfSumLe g (polynomialIdentity g), by rw [polynomialIdentityFactorial_2]; ring⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, algebraMapIdentity_6⟩ := yEqAdd (L := 2 * L ^ 2) (by positivity) k
  have hPowIdentity_341 : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast algebraMapIdentity_6
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, powEqMul_4, map_zpow₀, hk, ← powEqMul_4, mul_div_assoc]
  have hlev : σ (expInProof_17 L 1) = expInProof_17 L k' := by
    have e1 : expInProof_17 L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [expInProof_17, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, expInProof_17, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [hPowIdentity_341]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (expInProof_17 L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [expInProof_17] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : expInProof_17 L k' = expInProof_17 L 1 ^ k' := by
      rw [expInProof_17, expInProof_17, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [hlev, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := equivOfBijective_4 g L hL k' hcop
  have hε : ∀ c : CharZeroDerivationRankGermData g L, expInProof_14 L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := selUniv g L hL mulLePow τ hτ
  have hχ' : ∀ c ∈ T, expInProof L τ c ≠ 0 := by
    rw [mvPolynomialInProof_24, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [expInProof_4] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := (maxConditionMax g).2 L hL hd
    (fun c => σ (expInProof L τ (w.symm c)) / expInProof_14 L k' (w.symm c))
    (fun P hP => by
      have := hdescHtwist g L hL σ k' hcop hlev w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, oneIdentityKey g L hL k' mulLePow hcop w hw T hT, by
      rw [mvPolynomialInProof_24, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (expInProof L τ c) = expInProof_14 L k' c * (s * expInProof L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, expInProof_4] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => yEqAdd hL (-y (.inr j))
    choose b q hq using fun j => yEqAdd hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have hOneIdentity_25 : ∀ j, ((fromBlocks (k • 1) 0 0 1 : matrixSymplecticGroup g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : matrixSymplecticGroup g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [inrIdentity_2 τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      inrIdentity_2 τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, hOneIdentity_25]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * hPowIdentity_341),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [expInProof_14, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [hOneIdentity_25, yr, hw, modLt]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end SiegelModularVarieties.N
