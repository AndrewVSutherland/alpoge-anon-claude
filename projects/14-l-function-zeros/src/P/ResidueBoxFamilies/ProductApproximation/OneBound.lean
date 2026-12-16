module
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.ProductApproximation.ExistsMatrixNeZero
public import P.ResidueBoxFamilies.ProductApproximation.DBound
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.ProductApproximation.FamIdentity
public import P.ResidueBoxFamilies.ProductApproximation.CardCardProdGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PermCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem castIdentity_9 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ : Type} {P : σ → MatrixInProof} {SubgroupSubgroupOfCarrier : ℕ} [NeZero SubgroupSubgroupOfCarrier]
    {t t' : σ} (ht : t = t') (j : w.AtTopMeasureCondition sc SubgroupSubgroupOfCarrier ((P t).of_applyInProof h η)) :
    (cast (congrArg (fun u => w.AtTopMeasureCondition sc SubgroupSubgroupOfCarrier ((P u).of_applyInProof h η)) ht) j).toNeZeroSubmoduleZModDigitsData.toFamImpl = j.toNeZeroSubmoduleZModDigitsData.toFamImpl := by
  subst ht
  rfl

theorem ofApplyGt {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (d : σ' ≃ σ)
    (s : mvPolynomialInProof_2 w sc h η P q D R o ε) :
    ∃ s' : mvPolynomialInProof_2 w sc h η (fun a => P (d a)) (fun a => q (d a)) D R o ε,
      ∀ lo U δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η fun a => P (d a)) s'.y lo U δ := by
  have hcard : Fintype.card σ' = Fintype.card σ := Fintype.card_congr d
  let g : Box (fun a => q (d a)) ≃ Box q := Equiv.piCongrLeft (fun α => ZMod (q α)) d
  have hgd : ∀ X : Box (fun a => q (d a)), (fun a => g X (d a)) = X := fun X =>
    funext fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have hIoiIdentity : ∀ (X : Box fun a => q (d a)) (α : σ), (g X α).val = (X (d.symm α)).val := by
    intro X α
    obtain ⟨a, rfl⟩ := d.surjective α
    have h1 : g X (d a) = X a := Equiv.piCongrLeft_apply_apply _ _ _ _
    rw [h1]
    have key : ∀ a' (ha : a' = a), (X a').val = (X a).val := by rintro _ rfl; rfl
    exact (key _ (d.symm_apply_apply a)).symm
  refine ⟨⟨fun a => s.ζ (d a), fun a => s.good (d a), FamilyOperations.comapSubmodule g (FamilyOperations.uniqueApplySymmApply g) s.y,
    FamilyOperations.rationalPointComapSubmodule (FamilyOperations.uniqueApplySymmApply g) s.rat, ?_⟩, ?_⟩
  · intro X hX
    have hZImpl : IsUniformLocal fun o => g (X o) := FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply g) X hX
    have h1 := s.isOpenMemTarget _ hZImpl
    have h2 := famIdentity d (fun α => (s.ζ α).toFamImpl) _ hZImpl
    have h3 : (fun o a => g (X o) (d a)) = X := funext fun o => hgd (X o)
    rw [h3] at h2
    show dist (s.y.Y fun o => g (X o)) ((FamImpl.productSubmodules fun a => (s.ζ (d a)).toFamImpl).Y X) ≤ _
    rw [← h2, hcard]
    exact h1
  · intro lo U δ hA Q' _ hQ' hQInProof_7 J'
    let J : ∀ α, w.AtTopMeasureCondition sc (Q' (d.symm α)) ((P α).of_applyInProof h η) := fun α =>
      cast (congrArg (fun t => w.AtTopMeasureCondition sc (Q' (d.symm α)) ((P t).of_applyInProof h η)) (d.apply_symm_apply α))
        (J' (d.symm α))
    have hJImpl : ∀ α, (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl = (J' (d.symm α)).toNeZeroSubmoduleZModDigitsData.toFamImpl := fun α =>
      castIdentity_9 (d.apply_symm_apply α) _
    have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' (d.symm α) := fun α => by
      have h1 := hQ' (d.symm α)
      simp only [Equiv.apply_symm_apply] at h1
      exact h1
    have hA' := hA (fun α => Q' (d.symm α)) hQ (fun α => hQInProof_7 (d.symm α)) J
    have h1 := actGt hA' (FamilyOperations.uniqueApplySymmApply g)
    let eQImpl : (∀ a, ZMod (Q' a)) ≃ ∀ α, ZMod (Q' (d.symm α)) :=
      (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm).symm
    have h2 := actGt_3 h1 eQImpl
    have valuationAlgebraMap_5 : CondSuccCondition (FamilyOperations.comapSubmodule eQImpl (FamilyOperations.uniqueApplySymmApply eQImpl) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (FamImpl.productSubmodules fun a => (J' a).toNeZeroSubmoduleZModDigitsData.toFamImpl) 0 := by
      intro A hYMembership
      have h4 := famIdentity d.symm (fun a => (J' a).toNeZeroSubmoduleZModDigitsData.toFamImpl) A hYMembership
      have hpi : (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) = FamImpl.productSubmodules fun α => (J' (d.symm α)).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
        congr 1
        funext α
        exact hJImpl α
      show dist ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => eQImpl (A o)) _ ≤ 0
      rw [hpi, h4]
      exact le_of_eq (dist_eq_zero.mpr rfl)
    have h3 := actInProof_3 h2 valuationAlgebraMap_5
    rw [mul_zero, add_zero, ← hcard] at h3
    convert h3 using 1
    funext A X a
    obtain ⟨α, rfl⟩ := d.symm.surjective a
    show _ = (Equiv.piCongrLeft (fun a => ZMod (Q' a)) d.symm) (zMod_2 (eQImpl A) (g X)) (d.symm α)
    rw [Equiv.piCongrLeft_apply_apply]
    show A (d.symm α) + ((X (d.symm α)).val : ZMod (Q' (d.symm α))) =
      eQImpl A α + ((g X α).val : ZMod (Q' (d.symm α)))
    rw [hIoiIdentity]
    rfl

theorem matrixNonneg_49 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) :
    0 ≤ ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * e α.2 * Real.log 2 := by
  apply Finset.sum_nonneg
  intro α _
  refine mul_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))
  unfold MatrixInProof.wt
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k hk
  obtain ⟨hk0Impl, hk1Impl⟩ := Finset.mem_Ico.mp hk
  rcases le_or_gt η 0 with hη | hη
  · exfalso
    have hw : logInProof_3 η ≤ 0 := by
      unfold logInProof_3
      apply Int.ceil_le.mpr
      push_cast
      exact div_nonpos_iff.mpr (Or.inl ⟨Real.log_nonneg (by norm_num), hη⟩)
    omega
  · apply mul_nonneg (NNReal.coe_nonneg _)
    rw [sub_nonneg]
    apply Real.exp_le_exp.mpr
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith

theorem oneBound_137 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {qs : ℕ} [NeZero qs]
    {D R o ε S S₁ realInProof_39 ν : ℝ} (e : ℕ → ℕ) (N : ℕ) {E ρ o' ε' : ℝ},
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (matrixInProof_106 m f α).SubringLamCondition m k₀ k₁) → 0 < h →
    zc ≤ Real.log qs → Real.log qs ≤ z → 1 ≤ z → zc ≤ lo →
    (∀ s ≤ m, zc ≤ e s * Real.log 2) → (∀ s ≤ m, (2 : ℝ) ^ e s * sc.T ^ 4 ≤ qs) →
    FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → 1 ≤ N →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁ → (N : ℝ) ≤ S₁ →
    R ≤ S₁ / 2 → R ^ 2 ≤ N → 10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ ≤ S₁ / 2 →
    N * D + S₁ ^ 5 * Real.log S ≤ S / 10 ^ 10 → 1 ≤ ν + o →
    Real.log qs + 40 * Real.log sc.T ≤ U → lo + (c + 60) * Real.log sc.T ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    N * D + 3 * S₁ ^ 6 * Real.log S ≤ h * (N * Fintype.card (Λ × Fin (m + 1))) * E →
    10 * Real.sqrt N * (ν + o + 1) * Real.log S₁ +
        100 * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁ ≤
      ρ * Real.sqrt (N * Fintype.card (Λ × Fin (m + 1))) →
    Real.sqrt N * o + 1 / S₁ + 5 * realInProof_39 ≤ o' → ε + 2 * o₁ sc ≤ ε' →
    ∀ s : mvPolynomialInProof_2 w sc h η (matrixInProof_106 m f) (fun _ => qs) D R o ε, submoduleInProof_46 s.y ≤ ν →
      ∃ S' : MvPolynomialMatrixCarrier_2 w sc h η m (Λ := Fin N × Λ) (fun α => f α.2) e E ρ o' ε',
        ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (matrixOfApply_3 h η m f) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (matrixOfApply_3 h η m (Λ := Fin N × Λ) fun α => f α.2) S'.y lo (U - 20 * Real.log sc.T)
            (δ + 2 * o₁ sc) := by
  obtain ⟨c₁, hc₁⟩ := existsMatrixNeZero
  obtain ⟨c₂, hc₂⟩ := dBound_3
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Λ _ _ _ f qs _ D R o ε S S₁ realInProof_39 ν e N E ρ o' ε' hByIdentity he hSup epInProof_3 hh hzcImpl
    hqz hz1Impl hLogBound_56 hSubringMemDep hqe hAddLeFoldl hN1 hcTImpl hcSImpl hNS hRS commuteInProof_56 hR1 hDS onePoint_30 hLogLeU hLogEqBy_15 hUT hDE hρ ho' hε' s zMod_271
  have hT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hByIdentity.1
  have hT0Impl : 0 < sc.T := by linarith
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg hT
  have ho₁ : 0 ≤ o₁ sc := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    exact Real.rpow_nonneg hT0Impl.le _
  have hPowEqOneLePow_9 : (1 : ℝ) ≤ S₁ := by linarith [hAddLeFoldl.hPowBound_6]
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hAddLeFoldl.hPowLeS])
  have hS0 : 0 ≤ S := by linarith [hAddLeFoldl.hPowLeS]
  have frameInProof_12 : 0 ≤ S₁ ^ 5 * Real.log S := by positivity
  have hLeTransIdentity_12 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hM0Impl : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have hMaxEqLeTrans_2 : sc.e ≤ (sc.T ^ c₁)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ hT (le_max_left _ _)))
  have memAppendLeft : sc.e ≤ (sc.T ^ c₂)⁻¹ :=
    he.trans (inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ hT (le_max_right _ _)))
  have cardInProof_128 : 0 ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := mul_nonneg hM0Impl (by linarith)
  have hcz : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) * z := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hLeTransIdentity_12) cardInProof_128]
  have transcendentalZMod : (N : ℝ) * D ≤ S / 10 ^ 10 := by linarith
  have hD : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith [mul_le_mul_of_nonneg_right hLeTransIdentity_12 hD0]
    · have : 0 ≤ S / 10 ^ 10 := by positivity
      linarith
  have hMaxEqLeMaxLeft_2 : (c₁ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hMaxEqLeMaxRight_10 : (c₂ : ℝ) ≤ ((max c₁ c₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have hLogEqBy_335 : lo + (c₁ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₁ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) hLogBound_37
    linarith
  have hLogBound_83 : lo + (c₂ + 30) * Real.log sc.T ≤ U := by
    have := mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + 30 ≤ (max c₁ c₂ : ℕ) + 60 by linarith) hLogBound_37
    linarith
  have hLogIdentity_130 : Real.log qs + 30 * Real.log sc.T ≤ U := by linarith
  obtain ⟨s1, hMatrix_47, -⟩ := hc₁ (P := matrixInProof_106 m f) (q := fun _ => qs) N hByIdentity hMaxEqLeTrans_2 hSup epInProof_3 (fun _ => hzcImpl)
    (fun _ => hqz) hz1Impl (hcz.trans hcTImpl) hAddLeFoldl hRS (hcz.trans hcSImpl) hD (fun _ => hLogIdentity_130) hLogEqBy_335 hLogBound_56 hUT hN1 hNS transcendentalZMod
    commuteInProof_56 onePoint_30 Fintype.card_pos s zMod_271
  have hcard2 : (Fintype.card (Fin N × (Λ × Fin (m + 1))) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hArtinLSeriesIdentity_19 : ∀ p : Fin N × (Λ × Fin (m + 1)), (artinLSeries_13 m e p.2 : ℝ) * sc.T ^ 4 ≤ ((fun _ => qs) p : ℕ) :=
    fun p => by
      simp only [artinLSeries_13]
      push_cast
      exact hqe _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have hLogIdentity_315 : ∀ p : Fin N × (Λ × Fin (m + 1)), zc ≤ Real.log (artinLSeries_13 m e p.2) := fun p => by
    simp only [artinLSeries_13]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact hSubringMemDep _ (Nat.lt_succ_iff.mp p.2.2.isLt)
  have hpos : 0 < Fintype.card (Fin N × (Λ × Fin (m + 1))) :=
    Fintype.card_pos_iff.mpr ⟨(⟨0, hN1⟩, Classical.arbitrary Λ, 0)⟩
  obtain ⟨s2, -, hMulSmulIdentity⟩ := hc₂ (q' := fun p : Fin N × (Λ × Fin (m + 1)) => artinLSeries_13 m e p.2) hByIdentity memAppendLeft hSup
    (fun p => epInProof_3 p.2) (fun _ => hzcImpl) (fun _ => hqz) hz1Impl (by rw [hcard2]; exact hcTImpl) hAddLeFoldl hR1
    (by rw [hcard2]; exact hcSImpl) hDS (fun _ => hLogIdentity_130) hLogBound_83 hLogBound_56 hUT hArtinLSeriesIdentity_19 hLogIdentity_315 hpos s1
  obtain ⟨s3Impl, hEquivProdAssoc⟩ := ofApplyGt (Equiv.prodAssoc (Fin N) Λ (Fin (m + 1))) s2
  have hcard3 : (Fintype.card ((Fin N × Λ) × Fin (m + 1)) : ℝ) = (N * Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hPowEqLeTrans_6 : S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hPowEqOneLePow_9 (by norm_num)) hLogBound_40
  have hsum := matrixNonneg_49 η m (fun α : Fin N × Λ => f α.2) e
  obtain ⟨s4Impl, hSBound_4⟩ := mvPolynomialInProof_2.mono (D' := matrixMatrix_3 h η m (fun α : Fin N × Λ => f α.2) e E)
    (R' := ρ * Real.sqrt (Fintype.card ((Fin N × Λ) × Fin (m + 1)))) (o' := o') (ε' := ε')
    (by
      unfold matrixMatrix_3
      rw [hcard3]
      have := mul_nonneg hh.le hsum
      linarith)
    (by
      rw [hcard3, hcard2]
      exact hρ)
    ho' (by linarith) (show mvPolynomialInProof_2 w sc h η (matrixInProof_106 m fun α : Fin N × Λ => f α.2) (artinLSeries_13 m e) _ _ _ _ from s3Impl)
  refine ⟨s4Impl, fun δ hA => ?_⟩
  have h1 : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η fun p : Fin N × (Λ × Fin (m + 1)) => matrixInProof_106 m f p.2) s1.y lo U δ := by
    rw [hMatrix_47]
    exact cardCardProdGt hN1 hA
  have h3 := hEquivProdAssoc lo (U - 10 * Real.log sc.T) (δ + o₁ sc) (hMulSmulIdentity δ h1)
  have h4 : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (matrixOfApply_3 h η m fun α : Fin N × Λ => f α.2) s3Impl.y lo (U - 10 * Real.log sc.T)
      (δ + o₁ sc) := h3
  rw [hSBound_4]
  exact artinLSeriesAct (by linarith) (by linarith) h4

end ArtinLSeries.CutOutInWeightImpl.PermCondition
