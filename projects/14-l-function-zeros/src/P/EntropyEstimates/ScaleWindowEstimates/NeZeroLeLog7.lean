module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.MeasureRealIUnionFintypeLeRpowAddTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem sumBound_169 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  unfold eventProbability
  have e : {o : MixedSampleSpace | ∃ i, A i o} = ⋃ i, {o | A i o} := by ext; simp
  rw [e]
  exact measureReal_iUnion_fintype_le _

theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem univLeK (N N₁ : ℕ) [NeZero N] :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card ≤ N₁ := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card
      ≤ (Finset.Ico (N - N₁) N).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
        · intro a ha
          have ha' : N ≤ a.val + N₁ := by simpa using ha
          have hl := ZMod.val_lt a
          simp only [Finset.mem_coe, Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico]
          omega
        · intro a _ b _ h
          exact ZMod.val_injective N h
    _ = N - (N - N₁) := Nat.card_Ico _ _
    _ ≤ N₁ := by omega

theorem addBound_548 {N N₁ : ℕ} [NeZero N] {ξ : MixedSampleSpace → ZMod N} (hξ : IsUniformLocal ξ) :
    eventProbability (fun o => N ≤ (ξ o).val + N₁) ≤ (N₁ : ℝ) / N := by
  rw [filterIdentityUnivGt hξ (fun a : ZMod N => N ≤ a.val + N₁)]
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h' : ((Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card : ℝ) ≤ N₁ := by
    exact_mod_cast univLeK N N₁
  convert div_le_div_of_nonneg_right h' hN.le using 3
  congr 1
  ext a
  simp

theorem powBoundInProof_459 {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : 1 / 1000 ≤ a) : 16 ≤ T ^ a := by
  have h0 : (16 : ℝ) ^ (1000 : ℕ) ≤ (10 : ℝ) ^ 5000 := by
    calc (16 : ℝ) ^ (1000 : ℕ) ≤ ((10 : ℝ) ^ 5) ^ (1000 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) 1000
      _ = (10 : ℝ) ^ 5000 := by rw [← pow_mul]
  have h1 : (16 : ℝ) ^ (1000 : ℕ) ≤ T := le_trans h0 hT
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) h1
  calc (16 : ℝ) = ((16 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast (16 : ℝ) 1000, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof ha

theorem cardLePow_32 {Θ T : ℝ} {κ m r : ℕ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : m ≤ r)
    (hr : (r : ℝ) ≤ Θ) (hPowBound_3 : Θ ^ 3000 ≤ T) : ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hPowEqLeTrans : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast (Θ ^ 3) 1000, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact hPowBound_3) (by norm_num)
  have hm' : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hm) hr
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h2 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
  have h3 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * Θ ^ 2 :=
    mul_le_mul hκ h2 (by positivity) hFrameIdentity_4
  have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  push_cast
  linarith

theorem subalgebraBound {T k τ S : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hk : k ≤ T ^ (1 / 1000 : ℝ))
    (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ T ^ (-2 : ℝ)) (hS0 : 0 ≤ S) (hST : S ≤ T) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) * √k + 8 * toFunToLex τ S ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have expInProof_148 : 16 ≤ T ^ (1 / 4 : ℝ) := powBoundInProof_459 hT (by norm_num)
  have h2' : 2 ≤ T ^ (5 / 36 : ℝ) := le_trans (by norm_num) (powBoundInProof_459 hT (by norm_num))
  clear hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hsk : √k ≤ T ^ (1 / 2000 : ℝ) := by
    calc √k ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hk
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]; norm_num
  have ha : T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-(1 / 4 : ℝ)) := by
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsk (by positivity)
      _ = T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by rw [Real.rpow_add hT0Impl]
      _ ≤ T ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow inlInProof_57 hτ (by norm_num)
      _ = T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul hT0Impl.le]; norm_num
  have h2 : τ * S ≤ T ^ (-2 : ℝ) * T := mul_le_mul hτ hST hS0 (by positivity)
  have h3 : T ^ (-2 : ℝ) * T = T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one hT0Impl.ne']; norm_num
  have h4 : T ^ (-(3 : ℝ) / 2) ≤ T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h5 : 3 * τ ^ ((3 : ℝ) / 4) + τ * S ≤ 4 * T ^ (-1 : ℝ) := by linarith
  have h6Impl : toFunToLex τ S ≤ 2 * T ^ (-(1 / 2 : ℝ)) := by
    unfold toFunToLex
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √(4 * T ^ (-1 : ℝ)) := Real.sqrt_le_sqrt h5
      _ = 2 * T ^ (-(1 / 2 : ℝ)) := by
        have e4 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [Real.sqrt_mul (by norm_num), e4, Real.sqrt_eq_rpow (T ^ (-1 : ℝ)), ← Real.rpow_mul hT0Impl.le]
        norm_num
  have h7 : 16 * T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) := by
    have e : T ^ (-(1 / 4 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right expInProof_148 (by positivity)
  have h8Impl : 2 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (5 / 36 : ℝ) * T ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h2' (by positivity)
  linarith

theorem zModMatrix_14 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} (x : CoeffEvalCondition 𝓔 N) (d : matrixInProof_2 κ m → ZMod N₁) (b : AffineHeightSubfieldCondition (κ := κ) Q)
    (h : ∀ α, (x.2 α).val + N₁ < N) :
    zMod_19 1 b (zMod_15 x d) = zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 b x) d := by
  funext α
  have hlt := h α
  have hd : (d α).val < N₁ := ZMod.val_lt _
  have hvImpl : (((d α).val : ℕ) : ZMod N).val = (d α).val := ZMod.val_natCast_of_lt (by omega)
  have hsum : (x.2 α + (((d α).val : ℕ) : ZMod N)).val = (x.2 α).val + (d α).val := by
    rw [ZMod.val_add, hvImpl, Nat.mod_eq_of_lt (by omega)]
  simp only [zMod_19, zMod_15, zMod_2, matrixInProof_47, hsum]
  push_cast
  ring

theorem neZeroLeLog_16 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (D : MixedSampleSpace → (matrixInProof_2 κ m → ZMod N₁)) (B' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q),
      IsUniformLocal (fun o => (X₀ o, D o, B' o)) →
      dist ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B' o) (zMod_15 (X₀ o) (D o))) ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
        ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
            (fun o => zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤ ResidueFamilyEstimates.oneInProof sc 2 := by
  refine ⟨1, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 _ qInProof _ _ Q _ _ hLogLePow_11 J N₁ _ hN₁ _ X₀ D B' hU
  have hT := hE.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hc : Fintype.card (matrixInProof_2 κ m) = κ * (m + 1) := by simp [matrixInProof_2]
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hc]; exact cardLePow_32 hS.leTransLe hS.realInProof_6 hS.hMLeR hS.r_le hS.hPowBound_7
  have ht0Impl : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  set S : ℝ := ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α.2)))
  have hST : S ≤ sc.T := by
    have h1 : S ≤ (Fintype.card (matrixInProof_2 κ m) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
      calc S ≤ ∑ _α : matrixInProof_2 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 := Finset.sum_le_sum fun α _ => hLogLePow_11 α.2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add hT0Impl]; norm_num
    have hPowEqBy_109 : sc.T ^ (1 / 500 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 500 : ℝ) ≤ 1 by norm_num)
    nlinarith
  set τ : ℝ := (Fintype.card (matrixInProof_2 κ m) : ℝ) * ((N₁ : ℝ) / N) with matrixInProof_982
  have inlInr : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hValuationIdentity : (N₁ : ℝ) / N ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ inlInr, inv_mul_eq_div, le_div_iff₀ (pow_pos hT0Impl 10)]
    exact hN₁
  have inlInProof_57 : 0 ≤ τ := by positivity
  have hτ2 : τ ≤ sc.T ^ (-2 : ℝ) := by
    have hle : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have intermediateFieldIndepConditionMap : sc.T * (sc.T ^ 10)⁻¹ = (sc.T ^ 9)⁻¹ := by field_simp
    have e2 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by rw [Real.rpow_neg hT0Impl.le, Real.rpow_two]
    calc τ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ 10)⁻¹ := mul_le_mul hcard hValuationIdentity (by positivity) ht0Impl
      _ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (sc.T ^ 9)⁻¹ := intermediateFieldIndepConditionMap
      _ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (pow_pos hT0Impl 2) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
      _ = sc.T ^ (-2 : ℝ) := e2.symm
  have hτ1 : τ ≤ 1 := hτ2.trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num))
  have hmodImpl := ResidueFamilyEstimates.famGtCard hT hcard (Q := fun α : matrixInProof_2 κ m => Q α.2)
    (fun α => by linarith [hLogLePow_11 α.2]) J (S := S) le_rfl
  have hξ : ∀ α : matrixInProof_2 κ m, IsUniformLocal (fun o => (X₀ o).2 α) := by
    intro α
    have h1 := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap_2 _ hU
    have h2 := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap _ h1
    have h3 := FamilyOperations.comapGt
      (FamilyOperations.uniqueApplySymmApply (Equiv.piSplitAt α fun _ : matrixInProof_2 κ m => ZMod N)) _ h2
    exact FamilyOperations.comapGt FamilyOperations.toFunInvFunMap_2 _ h3
  have hInjectiveIdentity_14 : Function.Injective fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) × AffineHeightSubfieldCondition (κ := κ) Q =>
      (p.1, p.2.1, zMod_19 1 p.2.2 (zMod_15 p.1 p.2.1)) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [zMod_19] using congrFun h3 α
    rw [hb]
  have hinj2 : Function.Injective fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) × AffineHeightSubfieldCondition (κ := κ) Q =>
      (p.1, p.2.1, zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 p.2.2 p.1) p.2.1) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [zMod_2, zMod_19] using congrFun h3 α
    rw [hb]
  have extInProof : IsUniformLocal (fun o => zMod_19 1 (B' o) (zMod_15 (X₀ o) (D o))) := by
    have h1 := FamilyOperations.comapGt
      (cardOfBijectiveCardCongrGt (Finite.injective_iff_bijective.mp hInjectiveIdentity_14)) _ hU
    have h2 := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap _ h1
    exact FamilyOperations.comapGt FamilyOperations.toFunInvFunMap _ h2
  have hU2Impl : IsUniformLocal (fun o =>
      zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o)) := by
    have h1 := FamilyOperations.comapGt
      (cardOfBijectiveCardCongrGt (Finite.injective_iff_bijective.mp hinj2)) _ hU
    have h2 := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap _ h1
    exact FamilyOperations.comapGt FamilyOperations.toFunInvFunMap _ h2
  have himp : ∀ o, zMod_19 1 (B' o) (zMod_15 (X₀ o) (D o)) ≠
      zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o) →
      ∃ α : matrixInProof_2 κ m, N ≤ ((X₀ o).2 α).val + N₁ := by
    intro o ho
    by_contra hc
    push_neg at hc
    exact ho (zModMatrix_14 (X₀ o) (D o) (B' o) hc)
  have hpr : eventProbability (fun o => zMod_19 1 (B' o) (zMod_15 (X₀ o) (D o)) ≠
      zMod_2 (Q := fun α : matrixInProof_2 κ m => Q α.2) (q := fun _ => N₁) (zMod_19 1 (B' o) (X₀ o)) (D o)) ≤ τ := by
    calc _ ≤ eventProbability (fun o => ∃ α : matrixInProof_2 κ m, N ≤ ((X₀ o).2 α).val + N₁) := unfoldMeasureRealMonoLe_3 himp
      _ ≤ ∑ α : matrixInProof_2 κ m, eventProbability (fun o => N ≤ ((X₀ o).2 α).val + N₁) := sumBound_169 _
      _ ≤ ∑ _α : matrixInProof_2 κ m, (N₁ : ℝ) / N := Finset.sum_le_sum fun α _ => addBound_548 (hξ α)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd := hmodImpl _ _ extInProof hU2Impl τ inlInProof_57 hτ1 hpr
  refine (distBound _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact hd.trans (subalgebraBound hT.1 hcard inlInProof_57 hτ2 hS0 hST)

end ArtinLSeries.Filter.MeasureRealIUnionFintypeLeRpowAddTheory
