module
public import P.VojtaSharpForm.SizedDerivations.AddLeMul
public import P.VojtaSharpForm.SizedDerivations.FinsetSumDerivationApply
public import P.VojtaSharpForm.SizedDerivations.HcardCardCongr

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives MatrixConditionCondition_5 SizedCommutatorApplyTheory
open Fintype (card)

theorem uniformPointsHlength : MatrixConditionCondition_5 := by
  intro hPL hAlgebraMapIdentity_8 uniformPoints_4 logMax_19 encodeInProof_10 hFH coeEvalRingHom injectiveAlgebraMap_25 hlength liminfInProof depthInProof_20 germInProof_20 hDF schemeInProof_24 hCB inclInProof_2 hAddOrderOfEqN 𝒢 a a' k A X L r J G Λ ι β _ _ _ f v u hk hka hupImpl hA hTypeInProof_9 hDerivationEqBy hG hMvPolynomialIdentity_14 hΛ hCompInProof_8
  obtain ⟨primeCharP, hGerm_5, hHfv_12, hInv⟩ := hDerivationEqBy
  obtain ⟨θ, hValuePos_26, hθ⟩ := hCompInProof_8
  have hX : 2 ≤ X := hTypeInProof_9.2.2.2.1
  have hHbasis : 𝒢.s ≤ a' := hTypeInProof_9.1
  have hHbasis_2 : a' ≤ L := hTypeInProof_9.2.1
  have hL0Impl : 0 < L := hTypeInProof_9.2.2.1
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (funext fun i => i.elim0) hValuePos_26
    · exact h
  have hCardEqFintypeCardLeFinrank : 𝒢.s ≤ card ι := by simpa using hGerm_5.fintype_card_le_finrank
  have hAlgebraMapEqPowerSeries : card ι ≤ a := primeCharP.1.1
  have hrs : r + card β = 𝒢.s := by simpa using hHfv_12.2
  have hra : r ≤ a := by omega
  have hNormIdentity := (powBoundInProof_797 hra hka).trans hupImpl
  obtain ⟨h4, h2aImpl, hbig⟩ : 4 ^ r ≤ a' ∧ 2 * a ≤ a' ∧
      (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) ≤ a' := by
    generalize 4 ^ r = P at hNormIdentity ⊢
    generalize (2 * a + 5) * (a + r * (a * (2 * (2 * r * a * k) + 1)) ^ r) = Q at hNormIdentity ⊢
    omega
  have ha0 : 0 < a := by omega
  have hA1 : 1 ≤ A := (oneLeLog_3 a' 10).trans hA
  have hIntegrableGtMul_2 : dimInProof a' 10 ≤ A ^ (2 * r + 3) := hA.trans (Nat.le_self_pow (by omega) A)
  have hC1Nonneg : ∀ N, N ≤ dimInProof a' 10 → N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    (hN.trans hIntegrableGtMul_2).trans (Nat.le_mul_of_pos_right _ hL0Impl)
  have hPowIdentity_851 : ∀ N, N ≤ dimInProof a' 10 → N * L ≤ A ^ (2 * r + 3) * L := fun N hN =>
    Nat.mul_le_mul_right _ (hN.trans hIntegrableGtMul_2)
  have hPowEqRpowNonneg_2 : 1 + dimInProof a' 9 ≤ dimInProof a' 10 := by simpa [dimEqOne] using dimBound_12 a' 0 9
  have hAlgebraMapLeT : ∀ N, N ≤ dimInProof a' 9 → L + N ≤ A ^ (2 * r + 3) * L := fun N hN =>
    calc L + N ≤ L + N * L := Nat.add_le_add_left (Nat.le_mul_of_pos_right N hL0Impl) L
      _ = (1 + N) * L := by ring
      _ ≤ A ^ (2 * r + 3) * L := Nat.mul_le_mul_right _ ((Nat.add_le_add_left hN 1).trans (hPowEqRpowNonneg_2.trans hIntegrableGtMul_2))
  have hsq : ∀ N, N ≤ a' → N ^ 2 ≤ dimInProof a' 10 := fun N hN =>
    have h1 : a' ≤ dimInProof a' 1 := aLeDim le_rfl
    calc N ^ 2 = N * N := sq N
      _ ≤ dimInProof a' 1 * dimInProof a' 1 := Nat.mul_le_mul (hN.trans h1) (hN.trans h1)
      _ = dimInProof a' 2 := (dimIdentity_6 a' 1 1).symm
      _ ≤ dimInProof a' 10 := dimBound_2 a' (by norm_num)
  have hJImpl : ∀ N, N ≤ dimInProof a' 10 → (N : ℝ) ≤ J := fun N hN => jBound hTypeInProof_9 (hC1Nonneg N hN)
  have primeCondition_24 := ((injectiveAlgebraMap_25 ℚ 𝒢 a' X L).2.2.2.2.2.2 _ _ hTypeInProof_9).2
  have hx : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (primeCharP.1.2 l).2
  have hfR : ∀ l, 𝒢.CoeffEvalCondition X L (f l) := fun l => (primeCharP.1.2 l).1
  have hDimBoundIdentity_5 : 𝒢.IntermediateFieldValMaskMaskData a' X L 4 := (primeCondition_24 a' L 0 hHbasis hHbasis_2 hL0Impl).2.1 4 (hAlgebraMapLeT _ (dimBound_2 a' (by norm_num)))
  have hSubmoduleIdentity_111 : ∀ (germInProof_17 : Germ ℚ) (d : Derivation ℚ germInProof_17.K germInProof_17.K), d ∈ Submodule.span germInProof_17.K (Set.range germInProof_17.D) :=
    fun germInProof_17 d => by
      rw [(injectiveAlgebraMap_25 ℚ germInProof_17 0 0 0).2.2.1 d]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hLinearIndependentIdentity_16 : LinearIndependent ℚ (𝒢.mvPolynomialIffEval (Sum.elim v u) f).row :=
    linearIndependentGtRow injectiveAlgebraMap_25 hlength hDimBoundIdentity_5 (by simpa using hHbasis) hHfv_12.1 (lawsInProof injectiveAlgebraMap_25 𝒢 hX) hfR
      (fun _ => hSubmoduleIdentity_111 𝒢 _) hGerm_5
  have hLinearIndependentEqBy_5 : LinearIndependent ℚ (𝒢.mvPolynomialIffEval v f).row := by
    rw [elimEqMatrix_3] at hLinearIndependentIdentity_16
    exact hLinearIndependentIdentity_16.comp Sum.inl Sum.inl_injective
  have hng : ¬ ComputableFactorialCondition (𝒢.z.val ∘ f) (matrixEmpty ι) (𝒢.mvPolynomialIffEval v f) (2 * J) :=
    notCardDim germInProof_20 encodeInProof_10 logMax_19 injectiveAlgebraMap_25 hlength ha0
      ((primeCondition_24 a L _ (hCardEqFintypeCardLeFinrank.trans hAlgebraMapEqPowerSeries) (by omega) hL0Impl).1
        (hPowIdentity_851 _ ((dimBound_10 9 (by omega)).trans (dimBound_2 a' (by norm_num)))))
      ⟨primeCharP, hGerm_5, hHfv_12, hInv⟩ hG hMvPolynomialIdentity_14
  have hFinrankIdentity := logHeightLeAdd hFH _ _ θ hx primeCharP.2 (hJImpl _ (hsq r (by omega))) hΛ hθ hng
  obtain ⟨I₀, hI₀, -⟩ := matrixDistinct_6 hPL hAlgebraMapIdentity_8 uniformPoints_4 _ _ θ _ hx hLinearIndependentEqBy_5 hθ none
  set M₀ := matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I₀ with hOneBound_23
  set γ₀ := M₀⁻¹ *ᵥ θ with linkInProof_2
  have hHfv_3 : M₀ *ᵥ γ₀ = θ := by
    rw [linkInProof_2, mulVec_mulVec, Matrix.mul_nonsing_inv M₀ (isUnit_iff_ne_zero.2 hI₀), one_mulVec]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 (show γ₀ ≠ 0 from fun h => hValuePos_26 (by rw [← hHfv_3, h, mulVec_zero]))
  
  have hτ : card {i : Fin r // i ≠ i₀} ≤ r - 1 := by
    have := Fintype.card_subtype_lt (p := fun i : Fin r => i ≠ i₀) (x := i₀) (by simp)
    rw [Fintype.card_fin] at this
    omega
  have frameInProof_14 : 0 < dimInProof a' 6 * L := Nat.mul_pos (dimPos a' 6) hL0Impl
  obtain ⟨𝒢', ε, c, X', L', hMulEqBy_13, hCardinalIdentity_2, -, hs', hc, hT, hFHr⟩ :=
    depthInProof_20 𝒢 a' X (dimInProof a' 6 * L) (2 * A) J {i : Fin r // i ≠ i₀} (fun i => γ₀ i / γ₀ i₀) (by omega)
      (by have := dimBound_2 a' (show 3 ≤ 10 by norm_num); omega)
      ((primeCondition_24 a' _ _ hHbasis (hHbasis_2.trans (Nat.le_mul_of_pos_left L (dimPos a' 6))) frameInProof_14).1
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))).trans (dimLePow hr h4 hA)))
  have hX' : 2 ≤ X' := hFHr.2.2.2.1
  have hHfv_7 : 𝒢'.s ≤ a' := hFHr.1
  have hLatticeIdentity_2 : L ≤ L' := (Nat.le_mul_of_pos_left L (dimPos a' 6)).trans hCardinalIdentity_2
  have hDimEqLeMulOfPosRight : dimInProof a' 6 ≤ L' := (Nat.le_mul_of_pos_right _ hL0Impl).trans hCardinalIdentity_2
  have hHfv_10 : a' ≤ L' := hHbasis_2.trans hLatticeIdentity_2
  have hHLNonneg : 0 < L' := hL0Impl.trans_le hLatticeIdentity_2
  have hHfv := ((injectiveAlgebraMap_25 ℚ 𝒢' a' X' L').2.2.2.2.2.2 _ _ hFHr).2
  have hDimIdentity_18 : L' + dimInProof a' 6 ≤ 2 * A * L' :=
    calc L' + dimInProof a' 6 ≤ L' + L' := Nat.add_le_add_left hDimEqLeMulOfPosRight _
      _ = 2 * 1 * L' := by ring
      _ ≤ 2 * A * L' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA1)
  have hDim_12 : ∀ L₁ k₁, L₁ + dimInProof a' k₁ ≤ L' + dimInProof a' 6 → L' ≤ L₁ → 𝒢'.IntermediateFieldValMaskMaskData a' X' L₁ k₁ := fun L₁ k₁ h h' =>
    (hHfv a' L₁ 0 hHfv_7 (hHfv_10.trans h') (hHLNonneg.trans_le h')).2.1 k₁ (h.trans hDimIdentity_18)
  have hc3 : ∀ j, j ≤ 5 → L' + dimInProof a' j + dimInProof a' 1 ≤ L' + dimInProof a' 6 := fun j hj => by
    have h1 := dimBound_12 a' j 1
    have h2 : dimInProof a' (max j 1 + 1) ≤ dimInProof a' 6 := dimBound_2 a' (by omega)
    omega
  have hDimEqHj : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + dimInProof a' j + dimInProof a' j' ≤ L' + dimInProof a' 5 := fun j j' hj hj' => by
    have h1 := dimBound_12 a' j j'
    have h2 : dimInProof a' (max j j' + 1) ≤ dimInProof a' 5 := dimBound_2 a' (by omega)
    omega
  have hDimIdentity_12 : ∀ j, j ≤ 5 → L' + dimInProof a' 5 + dimInProof a' j ≤ L' + dimInProof a' 6 := fun j hj => by
    have h1 := dimBound_12 a' 5 j
    have h2 : dimInProof a' (max 5 j + 1) ≤ dimInProof a' 6 := dimBound_2 a' (by omega)
    omega
  have hDetDistinct : ∀ germInProof_17 : Germ ℚ, germInProof_17.z.val 0 = 0 := fun germInProof_17 => by
    simp only [Arithmetic.V.PointImpl.val, germInProof_17.z.A.zero_mem, ↓reduceDIte]
    exact map_zero germInProof_17.z.φ
  have hValuationBound : ∀ germInProof_17 : Germ ℚ, germInProof_17.z.val 1 = 1 := fun germInProof_17 => by
    simp only [Arithmetic.V.PointImpl.val, germInProof_17.z.A.one_mem, ↓reduceDIte]
    exact map_one germInProof_17.z.φ
  obtain ⟨n₁, v', u', hB', hlift, hHBHlift⟩ :=
    schemeInProof_24 𝒢 𝒢' ε X' L' (Fin r) β v u hX' ⟨sizedInProof_5 (by omega) hMulEqBy_13 hLatticeIdentity_2 hHfv_12.1, hHfv_12.2⟩
  have hInlEqHlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y) := fun y i => (hlift y).1 i
  have hnew : ∀ y i, v' (.inr i) (ε.j y) = 0 := fun y i => (hlift y).2.1 i
  have hDimBoundIdentity_4 : 𝒢.IntermediateFieldValMaskMaskData a' X L 2 := (primeCondition_24 a' L 0 hHbasis hHbasis_2 hL0Impl).2.1 2 (hAlgebraMapLeT _ (dimBound_2 a' (by norm_num)))
  have hFInProof_2 : 𝒢.LeadInlCarrier X L v := arithmeticInProof_89 hHfv_12.1 Sum.inl Sum.inl_injective
  have hfU : 𝒢.FieldIdentitySubmatrixCondition a' X L f := lenInProof_2 (by omega) (by omega) le_rfl le_rfl primeCharP.1
  have hHfv_5 : ∀ i l, v i (f l) ∈ 𝒢.z.A := fun i l =>
    ((injectiveAlgebraMap_25 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (v i) hDimBoundIdentity_4 (hfR l) (fun m => hFInProof_2.2 i m)).1
  have hInjEqIdentity : ∀ l, 𝒢'.CoeffEvalCondition X' L' (ε.j (f l)) := fun l =>
    liminfInProof.1 ℚ ℚ 𝒢 𝒢' ε X' L' _ (sizedInProof_2 (by omega) hMulEqBy_13 hLatticeIdentity_2 (hfR l))
  have hfv' : ∀ l, 𝒢'.z.val (ε.j (f l)) = 𝒢.z.val (f l) := fun l => (arithmeticMem_4 ε (hfR l).1).2
  have hHfvIdentity : 𝒢'.FieldIdentitySubmatrixCondition a' X' L' (ε.j ∘ f) := ⟨by omega, fun l => ⟨hInjEqIdentity l, by simp [hfv', hx]⟩⟩
  have hfne : ∀ l, ε.j (f l) ≠ 0 := fun l h0 => (hHfvIdentity.2 l).2 (by simp [h0, hDetDistinct])
  set g₀ : Fin r → 𝒢'.K := fun i => if h : i = i₀ then 1 else c ⟨i, h⟩ with hg₀
  have hHfv_2 : ∀ i, 𝒢'.CoeffEvalCondition X' L' (g₀ i) := fun i => by
    by_cases h : i = i₀
    · simpa [hg₀, h] using matrixEqOne_12 (𝒢 := 𝒢') (L := L') hX'
    · simpa [hg₀, h] using (hc ⟨i, h⟩).1
  have hHfv_4 : 𝒢'.z.val ∘ g₀ = (γ₀ i₀)⁻¹ • γ₀ := funext fun i => by
    by_cases h : i = i₀
    · subst h
      simp [hg₀, inv_mul_cancel₀ hi₀, hValuationBound]
    · simp [hg₀, h, (hc ⟨i, h⟩).2, div_eq_inv_mul]
  have hHBIdentity_2 : 𝒢'.LeadInlCarrier X' L' v' := arithmeticInProof_89 hB'.1 Sum.inl Sum.inl_injective
  
  obtain ⟨normLeC, cbImpl, b, hbF, hbspanImpl, htargetInProof_3⟩ := hCB 𝒢' a' X' L' (Fin r) (Fin r ⊕ Fin n₁) (ε.j ∘ f ∘ I₀) g₀ v'
    (hDim_12 L' 4 (by have := dimBound_2 a' (show 4 ≤ 6 by norm_num); omega) le_rfl)
    ⟨by simp; omega, fun i => hHfvIdentity.2 (I₀ i)⟩ hHfv_2 hHBIdentity_2 (hHBHlift hInv) ⟨i₀, by simp [hg₀]⟩
    (fun y => existsSubmoduleSpan_4 ε f I₀ v v' injectiveAlgebraMap_25 hDimBoundIdentity_4 hFInProof_2 hfU hInlEqHlift hI₀ y)
    (fun d hd h => dEqZero_14 ε f I₀ v v' injectiveAlgebraMap_25 hDimBoundIdentity_4 hFInProof_2 hfU hInlEqHlift hnew hI₀ c hT d hd
      (fun i => by
        have := (h i).1
        rw [div_eq_zero_iff] at this
        exact this.resolve_right (hfne (I₀ i)))
      (fun i => by simpa [hg₀, i.2] using (h i.1).2))
  set R := 2 * r * a * k with hSubmoduleConditionEqMaxSubmodule
  have hR0Impl : 0 < R := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hr) ha0) hk
  set Y := a + r * (a * (2 * R + 1)) ^ r with hY
  have hLeadingCoeffEqHcoef : a * (2 * R + 1) ≤ Y :=
    ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_left _ _)
  have hLeMulOfPosLeftIdentity_5 : Y ≤ a' := (Nat.le_mul_of_pos_left Y (by omega)).trans hbig
  have hLeSuccOfLeIdentity : R ≤ a' := ((Nat.le_succ_of_le (Nat.le_mul_of_pos_left R two_pos)).trans (Nat.le_mul_of_pos_left _ ha0)).trans (hLeadingCoeffEqHcoef.trans hLeMulOfPosLeftIdentity_5)
  have hLogEqMulLeMulOfNonnegLeft_2 : 3 * card (Fin r) ≤ 2 ^ a' := by
    rw [Fintype.card_fin]
    have : 3 * r ≤ (2 * a + 5) * Y :=
      calc 3 * r ≤ 5 * a := by omega
        _ ≤ (2 * a + 5) * a := Nat.mul_le_mul_right a (by omega)
        _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (Nat.le_add_right a _)
    exact (this.trans hbig).trans (Nat.lt_two_pow_self).le
  set g : Fin r → 𝒢'.K := fun i => aevalInProof_2 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl i)) with hg
  have hgA := fun i => aevalEqMatrix_4 ε f I₀ v v' injectiveAlgebraMap_25 hDimBoundIdentity_4 hFInProof_2 hfU hInlEqHlift g₀ (fun i => (hHfv_2 i).1) i
  have hgvImpl : 𝒢'.z.val ∘ g = (γ₀ i₀)⁻¹ • θ := funext fun i => by
    rw [Function.comp_apply, (hgA i).2, hHfv_4, mulVec_smul, ← hOneBound_23, hHfv_3]
  have hXEqDivMulCancel : 𝒢'.z.val ∘ (ε.j ∘ f) = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have hVeqImpl : 𝒢'.mvPolynomialIffEval (v' ∘ Sum.inl) (ε.j ∘ f) = 𝒢.mvPolynomialIffEval v f := by
    ext i l
    simp only [Germ.mvPolynomialIffEval, Matrix.of_apply, Function.comp_apply, hInlEqHlift]
    exact (arithmeticMem_4 ε (hHfv_5 i l)).2
  obtain ⟨n, f', hDim_20, hDim_22, hγ⟩ := hAddOrderOfEqN 𝒢' a' X' (L' + dimInProof a' 3) R ((2 * a + 4) * J) ι (Fin r) (ε.j ∘ f)
    (v' ∘ Sum.inl) g (hDim_12 _ 4 (by have := hDimEqHj 3 4 (by norm_num) (by norm_num); have := dimBound_2 a' (show 5 ≤ 6 by norm_num); omega) (by omega))
    hLeSuccOfLeIdentity (lenInProof_2 (by omega) le_rfl le_rfl (by omega) hHfvIdentity)
    (sizedInProof_5 (by omega) le_rfl (by omega) (arithmeticInProof_89 hHBIdentity_2 Sum.inl Sum.inl_injective))
    (fun i => dimAeval injectiveAlgebraMap_25 _ _ _ (hDim_12 L' 2 (by have := dimBound_2 a' (show 2 ≤ 6 by norm_num); omega) le_rfl)
      hLogEqMulLeMulOfNonnegLeft_2 (fun i => hInjEqIdentity _) hHfv_2 (fun m => hHBIdentity_2.2 _ m))
    (fun I hI => by
      rw [hXEqDivMulCancel, hVeqImpl] at hI ⊢
      rw [hgvImpl, mulVec_smul, logHeight_smul_eq_logHeight _ (inv_ne_zero hi₀)]
      exact hFinrankIdentity I hI)
  
  have frameInProof_10 : L' + dimInProof a' 3 + dimInProof a' 4 ≤ L' + dimInProof a' 5 := hDimEqHj 3 4 (by norm_num) (by norm_num)
  have hcc : ∀ j j', j ≤ 4 → j' ≤ 4 → L' + dimInProof a' j + dimInProof a' j' ≤ L' + dimInProof a' 6 := fun j j' hj hj' => by
    have := hDimEqHj j j' hj hj'
    have := dimBound_2 a' (show 5 ≤ 6 by norm_num)
    omega
  set L₂ := L' + dimInProof a' 5 with hL₂
  have hLeAddRightIdentity_4 : L' ≤ L₂ := Nat.le_add_right _ _
  set F : ι ⊕ Fin n → 𝒢'.K := Sum.elim (ε.j ∘ f) f' with hF
  have hγ' : ∀ I, (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I).det ≠ 0 → ∃ γ : Fin r → 𝒢'.K,
      (∀ i, 𝒢'.CoeffEvalCondition X' L₂ (γ i)) ∧
      𝒢'.z.val ∘ γ = (γ₀ i₀)⁻¹ • ((matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I)⁻¹ *ᵥ θ) ∧
      (∀ i, aevalInProof_2 (ε.j ∘ f ∘ I) γ (v' (.inl i)) = g i) ∧ RangeCondition_8 R F γ := fun I hI => by
    obtain ⟨γ, hCardIdentity_18, hDetIdentityEqNormIdentity, hPowEqAdd, hγt⟩ := hγ I (by rwa [hXEqDivMulCancel, hVeqImpl])
    refine ⟨γ, fun i => sizedInProof_2 (by omega) le_rfl frameInProof_10 (hCardIdentity_18 i), ?_, hPowEqAdd, ?_⟩
    · rw [hDetIdentityEqNormIdentity, hXEqDivMulCancel, hVeqImpl, hgvImpl, mulVec_smul]
    · intro l e he
      rcases hγt l e he with h | ⟨m, hm⟩
      · exact Or.inl h
      · exact Or.inr ⟨.inr m, hm⟩
  have hcF : ∀ i, c i ∈ Set.range F ∨ c i + 1 ∈ Set.range F := by
    obtain ⟨γ, -, -, hPowEqAdd, hγt⟩ := hγ' I₀ hI₀
    have hCardLeG_3 : γ = g₀ := gIdentity_26 ε f I₀ v v' injectiveAlgebraMap_25 hDimBoundIdentity_4 hFInProof_2 hfU hInlEqHlift hI₀ γ g₀ hPowEqAdd
    rw [hCardLeG_3] at hγt
    intro i
    simpa [hg₀, i.2] using rangeMembership_18 hR0Impl F g₀ i₀ (by simp [hg₀]) hγt i.1 i.2
  obtain ⟨S, hSo, hValuationIdentity_2⟩ := coeEvalRingHom ι (𝒢.z.val ∘ f) R
  have hHfv_6 : 𝒢'.IntermediateFieldValMaskMaskData a' X' L₂ 4 := hDim_12 L₂ 4 (hDimIdentity_12 4 (by norm_num)) hLeAddRightIdentity_4
  have hn : n ≤ r * (a * (2 * R + 1)) ^ r := by
    have := hDim_20.1
    simp only [Fintype.card_fin] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hAlgebraMapEqPowerSeries) _))
  have hSubMemIdeal : ∀ l, 𝒢'.CoeffEvalCondition X' L₂ (F l) ∧ 𝒢'.z.val (F l) ≠ 0 := by
    rintro (l | l)
    · exact ⟨sizedInProof_2 (by omega) le_rfl hLeAddRightIdentity_4 (hInjEqIdentity l), (hHfvIdentity.2 l).2⟩
    · exact ⟨sizedInProof_2 (by omega) le_rfl frameInProof_10 (hDim_20.2 l).1, (hDim_20.2 l).2⟩
  have hFUImpl : 𝒢'.FieldIdentitySubmatrixCondition a' X' L₂ F := ⟨by simp; omega, hSubMemIdeal⟩
  have hHfv_11 : 𝒢'.LeadInlCarrier X' L₂ b :=
    sizedInProof_5 (by omega) le_rfl (by have := dimBound_2 a' (show 4 ≤ 5 by norm_num); omega) hbF
  have hDimEqSized : 𝒢'.LeadInlCarrier X' (L' + dimInProof a' 4) v' := sizedInProof_5 (by omega) le_rfl (Nat.le_add_right _ _) hHBIdentity_2
  have hSubmoduleIdentity_41 : ∀ y, b y ∈ Submodule.span 𝒢'.K (Set.range v') := fun y => by
    rw [← hbspanImpl]
    exact Submodule.subset_span ⟨y, rfl⟩
  obtain ⟨N, realInProof_33, hMulIdentityEqSqrt⟩ := mvPolynomialNeRange hlength (hDim_12 _ 2 (hcc 4 2 (by norm_num) (by norm_num)) (Nat.le_add_right _ _))
    hDimEqSized hbF.2 hSubmoduleIdentity_41
  have hCardEqBy_118 : card ((Fin r ⊕ Fin n₁) ⊕ β) ≤ a' := by
    rw [Fintype.card_sum, hB'.2]
    exact hHfv_7
  have hElimEqSized : 𝒢'.LeadInlCarrier X' L₂ (Sum.elim v' u') := sizedInProof_5 (by omega) le_rfl hLeAddRightIdentity_4 hB'.1
  have hLinearIndependentIdentity_17 : LinearIndependent ℚ (𝒢'.mvPolynomialIffEval (Sum.elim v' u') F).row :=
    linearIndependentElim_2 injectiveAlgebraMap_25 hlength ε f F Sum.inl (fun l => rfl) v u v' u' hlift c hT hcF hDimBoundIdentity_4 hHfv_6
      (by omega) hfR hHfv_12 ⟨hElimEqSized, hB'.2⟩ (fun i => sizedInProof_2 (by omega) le_rfl hLeAddRightIdentity_4 (hc i).1) hLinearIndependentIdentity_16
  have hspan' := dMemSubmodule_2 injectiveAlgebraMap_25 (⟨hElimEqSized, hB'.2⟩ : 𝒢'.AevalIdentityCondition_2 X' L₂ v' u')
  have hLinearIndependentIdentity_23 : LinearIndependent ℚ (𝒢'.mvPolynomialIffEval b F).row :=
    linearIndependentGtRow injectiveAlgebraMap_25 hlength hHfv_6 hCardEqBy_118 hHfv_11 hElimEqSized (fun l => (hSubMemIdeal l).1) (fun i => hspan' _) hLinearIndependentIdentity_17
  
  have hHfv_9 : 𝒢'.IntermediateFieldValMaskMaskData a' X' L₂ 2 := hDim_12 L₂ 2 (hDimIdentity_12 2 (by norm_num)) hLeAddRightIdentity_4
  have germInProof_15 : ∀ m l, v' m (F l) ∈ 𝒢'.z.A := fun m l =>
    ((injectiveAlgebraMap_25 ℚ 𝒢' a' X' L₂).2.2.2.2.2.1 (F l) (v' m) hHfv_9 (hSubMemIdeal l).1 (fun i => hElimEqSized.2 (.inl m) i)).1
  have hvl : ∀ i l, 𝒢'.z.val (ε.j (v i (f l))) = 𝒢.z.val (v i (f l)) := fun i l => (arithmeticMem_4 ε (hHfv_5 i l)).2
  have huF : 𝒢.LeadInlCarrier X L u := arithmeticInProof_89 hHfv_12.1 Sum.inr Sum.inr_injective
  have hul : ∀ i l, 𝒢'.z.val (ε.j (u i (f l))) = 𝒢.z.val (u i (f l)) := fun i l =>
    (arithmeticMem_4 ε ((injectiveAlgebraMap_25 ℚ 𝒢 a' X L).2.2.2.2.2.1 (f l) (u i) hDimBoundIdentity_4 (hfR l) (fun m => huF.2 i m)).1).2
  set P : Matrix (Fin r ⊕ Fin n₁) (Fin r) ℚ := Matrix.of fun m a => if m = Sum.inl a then 1 else 0 with hPdef
  have hP : (𝒢'.mvPolynomialIffEval v' F).submatrix id Sum.inl = P * 𝒢.mvPolynomialIffEval v f := by
    ext (m | m) l
    · simp [hPdef, Matrix.mul_apply, Germ.mvPolynomialIffEval, hF, hInlEqHlift, hvl]
    · simp [hPdef, Matrix.mul_apply, Germ.mvPolynomialIffEval, hF, hnew, hDetDistinct]
  have hAsIdealIff : (𝒢'.mvPolynomialIffEval u' F).submatrix id Sum.inl =
      (0 : Matrix β (Fin r) ℚ) * 𝒢.mvPolynomialIffEval v f + (1 : Matrix β β ℚ) * (𝒢.mvPolynomialIffEval u f).submatrix (Equiv.refl β) id := by
    ext m l
    simp [Germ.mvPolynomialIffEval, hF, (hlift _).2.2, hul]
  have hω : ∀ m, aevalInProof_2 (ε.j ∘ f ∘ I₀) g₀ (v' m) ∈ 𝒢'.z.A ∧
      γ₀ i₀ * 𝒢'.z.val (aevalInProof_2 (ε.j ∘ f ∘ I₀) g₀ (v' m)) = (P *ᵥ θ) m := by
    rintro (m | m)
    · refine ⟨(hgA m).1, ?_⟩
      have hgm : 𝒢'.z.val (aevalInProof_2 (ε.j ∘ f ∘ I₀) g₀ (v' (.inl m))) = (γ₀ i₀)⁻¹ * θ m := congrFun hgvImpl m
      rw [hgm, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      simp [hPdef, mulVec, dotProduct]
    · have h0 : aevalInProof_2 (ε.j ∘ f ∘ I₀) g₀ (v' (.inr m)) = 0 := by simp [aevalInProof_2, hnew]
      rw [h0, hDetDistinct]
      exact ⟨𝒢'.z.A.zero_mem, by simp [hPdef, mulVec, dotProduct]⟩
  have hMulGtIdentity_2 := mulGt_35 F Sum.inl (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) θ (Real.exp (-Λ)) hθ (fun l => (hfv' l).symm)
    v' P hP germInProof_15 (ε.j ∘ f ∘ I₀) g₀ (γ₀ i₀) hω b N (fun y m => (realInProof_33 y m).1) hMulIdentityEqSqrt
  have hper : ∀ w, ∃ (I : Fin r → ι ⊕ Fin n) (γ : Fin r → 𝒢'.K),
      (∀ y, aevalInProof_2 (F ∘ I) γ (b y) = aevalInProof_2 (ε.j ∘ f ∘ I₀) g₀ (b y)) ∧ RangeCondition_8 R F γ ∧
      ∀ i, 𝒢'.CoeffEvalCondition X' L₂ (γ i) ∧ (elimPadicNorm w (γ₀ i₀ * 𝒢'.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
        ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢'.z.val (F (I i)))| ≤ R := fun w => by
    obtain ⟨I, hI, hIEqIdeal⟩ := matrixDistinct_6 hPL hAlgebraMapIdentity_8 uniformPoints_4 _ _ θ _ hx hLinearIndependentEqBy_5 hθ w
    obtain ⟨γ, hCardIdentity_18, hDetIdentityEqNormIdentity, hPowEqAdd, hγt⟩ := hγ' I hI
    refine ⟨Sum.inl ∘ I, γ, fun y => aevalIdentity_146 _ _ _ _ v' (fun m => ?_) (hSubmoduleIdentity_41 y), hγt,
      fun i => ⟨hCardIdentity_18 i, ?_, fun q hq => ?_⟩⟩
    · rcases m with m | m
      · exact hPowEqAdd m
      · simp [aevalInProof_2, hnew, hF]
    · have hIsLtIdentity : 𝒢'.z.val (γ i) = (γ₀ i₀)⁻¹ * ((matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I)⁻¹ *ᵥ θ) i :=
        congrFun hDetIdentityEqNormIdentity i
      rw [hIsLtIdentity, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      exact hIEqIdeal i
    · simpa [hF, hfv'] using hSo q hq (I i)
  have hHfv_8 := inclInProof_2 𝒢' a' X' L₂ R normLeC cbImpl (ι ⊕ Fin n) (Fin r) F (ε.j ∘ f ∘ I₀) g₀ b (γ₀ i₀) Λ S hHfv_6 hFUImpl
    ⟨by simp; omega, fun i => ⟨sizedInProof_2 (by omega) le_rfl hLeAddRightIdentity_4 (hInjEqIdentity _), (hHfvIdentity.2 _).2⟩⟩
    (fun i => sizedInProof_2 (by omega) le_rfl hLeAddRightIdentity_4 (hHfv_2 i)) hHfv_11 hLinearIndependentIdentity_23 htargetInProof_3 hi₀ hR0Impl hMulGtIdentity_2 hper
  
  have hxF : (𝒢'.z.val ∘ F) ∘ Sum.inl = 𝒢.z.val ∘ f := funext fun l => hfv' l
  have hG1Impl : ComputableFactorialCondition (𝒢'.z.val ∘ F) (𝒢'.mvPolynomialIffEval v' F) (𝒢'.mvPolynomialIffEval u' F) G :=
    logMax_19.1 ι (ι ⊕ Fin n) (Fin r) (Fin r ⊕ Fin n₁) β β (𝒢'.z.val ∘ F) Sum.inl (𝒢.mvPolynomialIffEval v f) (𝒢.mvPolynomialIffEval u f)
      (𝒢'.mvPolynomialIffEval v' F) (𝒢'.mvPolynomialIffEval u' F) P 0 1 (Equiv.refl β) G G le_rfl hP hAsIdealIff (by simp) (by rw [hxF]; exact hMvPolynomialIdentity_14)
  have hMulIdentityIdentity_10 := mulIdentity_466 𝒢' b v' N F hMulIdentityEqSqrt (fun y m => (realInProof_33 y m).1) germInProof_15
  have hG2Impl : ComputableFactorialCondition (𝒢'.z.val ∘ F) (𝒢'.mvPolynomialIffEval b F) (𝒢'.mvPolynomialIffEval u' F) G :=
    logMax_19.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.mvPolynomialIffEval v' F) (𝒢'.mvPolynomialIffEval u' F) (𝒢'.mvPolynomialIffEval b F) (𝒢'.mvPolynomialIffEval u' F)
      (N.map 𝒢'.z.val) 0 1 (Equiv.refl β) G G le_rfl (by simpa using hMulIdentityIdentity_10) (by simp) (by simp) hG1Impl
  have hσ : Matrix.fromRows (𝒢'.mvPolynomialIffEval (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.mvPolynomialIffEval (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F) =
      (𝒢'.mvPolynomialIffEval b F).submatrix (Equiv.sumAssoc _ _ _).symm id := by
    ext (i | i | i) l <;> rfl
  have hG3 := logMax_19.1 _ _ _ _ β β (𝒢'.z.val ∘ F) id (𝒢'.mvPolynomialIffEval b F) (𝒢'.mvPolynomialIffEval u' F)
    (Matrix.fromRows (𝒢'.mvPolynomialIffEval (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.mvPolynomialIffEval (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.mvPolynomialIffEval u' F)
    (Matrix.of fun y m => if m = (Equiv.sumAssoc _ _ _).symm y then (1 : ℚ) else 0) 0 1
    (Equiv.refl β) G G le_rfl (by rw [Matrix.submatrix_id_id, hσ]; exact submatrixEqMatrix_2 _ _) (by simp) (by simp) hG2Impl
  have hΨ : LinearIndependent 𝒢'.K (Sum.elim b u') :=
    linearIndependentElim hbF.1 hbspanImpl hB'.1.1
  set Φ : (Fin normLeC ⊕ (Fin cbImpl ⊕ Unit)) ⊕ β → Derivation ℚ 𝒢'.K 𝒢'.K :=
    Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inl) (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr))) u' with hΦ
  set e₁ := Equiv.sumCongr (Equiv.sumAssoc (Fin normLeC) (Fin cbImpl) Unit).symm (Equiv.refl β) with he₁
  have hMatrixIdentity_33 : Φ = Sum.elim b u' ∘ e₁ := by
    funext z
    rcases z with (i | i | i) | i <;> rfl
  have hAlgebraMapIdentity_53 : 𝒢'.LeadInlCarrier X' L₂ Φ := by
    refine ⟨hMatrixIdentity_33 ▸ hΨ.comp e₁ e₁.injective, ?_⟩
    rintro ((i | i | i) | i) m
    exacts [hHfv_11.2 _ m, hHfv_11.2 _ m, hHfv_11.2 _ m, hElimEqSized.2 (.inr i) m]
  have hMatrixIdentity_132 : 𝒢'.mvPolynomialIffEval Φ F = Matrix.fromRows (Matrix.fromRows (𝒢'.mvPolynomialIffEval (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.mvPolynomialIffEval (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)) (𝒢'.mvPolynomialIffEval u' F) := by
    ext ((i | i | i) | i) l <;> rfl
  have hLinearIndependentIdentity_13 : LinearIndependent ℚ (𝒢'.mvPolynomialIffEval Φ F).row :=
    linearIndependentGtRow injectiveAlgebraMap_25 hlength hHfv_6 hCardEqBy_118 hAlgebraMapIdentity_53 hElimEqSized (fun l => (hSubMemIdeal l).1) (fun i => hspan' _) hLinearIndependentIdentity_17
  rw [hMatrixIdentity_132] at hLinearIndependentIdentity_13
  have subgroupInProof_13 := encodeInProof_10 (ι ⊕ Fin n) (Fin normLeC) (Fin cbImpl ⊕ Unit) β (𝒢'.z.val ∘ F) _ _ (𝒢'.mvPolynomialIffEval u' F) G _
    (fun l => (hSubMemIdeal l).2) hLinearIndependentIdentity_13 hG3 hHfv_8
  set evalIdentity := (Fintype.equivFin ((Fin cbImpl ⊕ Unit) ⊕ β)).symm with getDInProof_2
  set u'' : Fin (card ((Fin cbImpl ⊕ Unit) ⊕ β)) → Derivation ℚ 𝒢'.K 𝒢'.K :=
    fun i => Sum.elim (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) u' (evalIdentity i) with hu''
  have hUEqMatrix : 𝒢'.mvPolynomialIffEval u'' F = (Matrix.fromRows (𝒢'.mvPolynomialIffEval (Sum.elim (b ∘ Sum.inl ∘ Sum.inr) (b ∘ Sum.inr)) F)
      (𝒢'.mvPolynomialIffEval u' F)).submatrix evalIdentity id := by
    ext i l
    simp only [Matrix.submatrix_apply, id, hu'', Germ.mvPolynomialIffEval, Matrix.of_apply]
    generalize evalIdentity i = z
    rcases z with (z | z) | z <;> rfl
  have hcards : card (Fin normLeC) + card (Fin cbImpl ⊕ Unit) + card β = 𝒢'.s := by
    have h1 := cardIdentity_122 hbF.1 hHBIdentity_2.1 hbspanImpl
    have h2 := hB'.2
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1 h2 ⊢
    omega
  have integerInProof_15 : k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin normLeC) + card (Fin cbImpl ⊕ Unit) + card β + 1) ^ 2) ≤ dimInProof a' 10 := by
    have h1 : card (Fin normLeC) + card (Fin cbImpl ⊕ Unit) + card β + 1 ≤ a' + 1 := by omega
    have h2 : k ≤ a' + 1 := by omega
    calc k * (9 * (a' + 1) ^ 2 + 4 * (card (Fin normLeC) + card (Fin cbImpl ⊕ Unit) + card β + 1) ^ 2)
        ≤ (a' + 1) * (9 * (a' + 1) ^ 2 + 4 * (a' + 1) ^ 2) :=
          Nat.mul_le_mul h2 (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)) _)
      _ = 13 * (a' + 1) ^ 3 := by ring
      _ ≤ 1000 ^ 3 * (a' + 1) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ = dimInProof a' 3 := by rw [dimInProof]; ring
      _ ≤ dimInProof a' 10 := dimBound_2 a' (by norm_num)
  have evalRingHomInProof_6 : ComputableFactorialCondition (𝒢'.z.val ∘ F) (𝒢'.mvPolynomialIffEval (b ∘ Sum.inl ∘ Sum.inl) F) (𝒢'.mvPolynomialIffEval u'' F)
      (G + min Λ (r * Λ) - 2 * J / k) := by
    refine germInProof_3 (logMax_19.1 _ _ _ _ _ _ (𝒢'.z.val ∘ F) id _ _ (𝒢'.mvPolynomialIffEval (b ∘ Sum.inl ∘ Sum.inl) F)
      (𝒢'.mvPolynomialIffEval u'' F) 1 0 1 evalIdentity _ _ le_rfl (by simp) (by simp [hUEqMatrix]) (by simp) subgroupInProof_13) ?_
    have hc : cbImpl + 2 ≤ 2 * r := by simpa using htargetInProof_3.rank.2
    have hSm' : ((2 * r * a * k : ℕ) : ℝ) * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * (a * J) :=
      hValuationIdentity_2.trans (by simpa using mul_le_mul_of_nonneg_left primeCharP.2 (by norm_num : (0 : ℝ) ≤ 2))
    have hJLeLog := hJImpl _ integerInProof_15
    have := minLeAdd_2 (G := G) (Λ := Λ) hr hc ha0 hk hSm' (C₁ := 9 * ((a' : ℝ) + 1) ^ 2)
      (C₂ := 4 * (((card (Fin normLeC) + card (Fin cbImpl ⊕ Unit) + card β + 1 : ℕ) : ℝ)) ^ 2) (by positivity) (by positivity)
      (by push_cast at hJLeLog ⊢; linarith)
    push_cast at this ⊢
    linarith
  
  have hMulIdentity_285 : 𝒢'.DisjointSubgroupEquivCondition a' X' L₂ (A * L₂) J :=
    (hHfv a' L₂ (A * L₂) hHfv_7 (hHfv_10.trans hLeAddRightIdentity_4) (hHLNonneg.trans_le hLeAddRightIdentity_4)).1
      (calc A * L₂ ≤ A * (L' + L') :=
            Nat.mul_le_mul_left A (Nat.add_le_add_left ((dimBound_2 a' (by norm_num)).trans hDimEqLeMulOfPosRight) L')
        _ = 2 * A * L' := by ring)
  have hrR : ((r * R : ℕ) : ℝ) ≤ J := by
    have h1 : a' ≤ dimInProof a' 1 := aLeDim le_rfl
    have h2 : r * R ≤ dimInProof a' 1 * dimInProof a' 1 := Nat.mul_le_mul (by omega) (by omega)
    exact hJImpl _ (h2.trans ((dimIdentity_6 a' 1 1).symm.le.trans (dimBound_2 a' (by norm_num))))
  have hn' : a + (2 * a + 5) * n ≤ a' :=
    calc a + (2 * a + 5) * n ≤ (2 * a + 5) * (a + n) := by
          rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a (by omega)) _
      _ ≤ (2 * a + 5) * Y := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a' := hbig
  have hJ0Impl : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans (hJImpl 0 (Nat.zero_le _))
  have hDimEqBy_2 : 𝒢'.GenElimCondition a' X' L₂ J F := by
    refine ⟨hFUImpl, ?_⟩
    rw [Fintype.sum_sum_type]
    refine addLeMul_27 hJ0Impl ?_ ?_ hrR hn'
    · simpa [hF, hfv'] using primeCharP.2
    · refine (Finset.sum_le_sum (g := fun _ => (2 * (a : ℝ) + 4) * J + r * R) fun m _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      simpa [hF] using hDim_22 m
  have hDF : LinearIndependent ℚ (𝒢'.mvPolynomialIffEval 𝒢'.D F).row :=
    linearIndependentGtRow injectiveAlgebraMap_25 hlength hHfv_6 hCardEqBy_118 (lawsInProof injectiveAlgebraMap_25 𝒢' hX') hElimEqSized (fun l => (hSubMemIdeal l).1)
      (fun i => hspan' _) hLinearIndependentIdentity_17
  set e₂ := (Equiv.sumCongr (Equiv.refl (Fin normLeC)) evalIdentity).trans (Equiv.sumAssoc _ _ _).symm with he₂
  have hΦ₂ : Sum.elim (b ∘ Sum.inl ∘ Sum.inl) u'' = Φ ∘ e₂ := by
    funext z
    rcases z with z | z
    · rfl
    · simp only [Function.comp_apply, he₂, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, hu'', Sum.elim_inr]
      generalize evalIdentity z = w
      rcases w with w | w <;> rfl
  have hInlEqBy_4 : 𝒢'.LinearIndependentRowCondition a' X' L₂ J F (b ∘ Sum.inl ∘ Sum.inl) u'' := by
    refine ⟨hDimEqBy_2, hDF, ⟨hΦ₂ ▸ arithmeticInProof_89 hAlgebraMapIdentity_53 e₂ e₂.injective, ?_⟩, htargetInProof_3.hSubmoduleGtInl⟩
    simp only [Fintype.card_fin, Fintype.card_sum] at hcards ⊢
    omega
  set iooCarrier := (Fintype.equivFin (ι ⊕ Fin n)).symm with heF
  refine ⟨𝒢', X', L₂, card (ι ⊕ Fin n), normLeC, card ((Fin cbImpl ⊕ Unit) ⊕ β), F ∘ iooCarrier, b ∘ Sum.inl ∘ Sum.inl, u'',
    by simpa using htargetInProof_3.rank.1, hMulIdentity_285, hcardCardCongr iooCarrier hInlEqBy_4, ?_⟩
  have h1 : 𝒢'.mvPolynomialIffEval (b ∘ Sum.inl ∘ Sum.inl) (F ∘ iooCarrier) = (𝒢'.mvPolynomialIffEval (b ∘ Sum.inl ∘ Sum.inl) F).submatrix id iooCarrier := rfl
  have h2 : 𝒢'.mvPolynomialIffEval u'' (F ∘ iooCarrier) = (𝒢'.mvPolynomialIffEval u'' F).submatrix id iooCarrier := rfl
  unfold Germ.GermCondition_3
  rw [h1, h2]
  exact submatrixInProof_7 logMax_19 iooCarrier evalRingHomInProof_6

end Arithmetic.V.SharpForm
