module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.RestrictGtCard
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.ProdEqMulProdComplEqSelfIffTrueTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem actInProof_14 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y y' : FamImpl w Δ}
    {δ : ℝ} (h : Le act ξ y δ) (hy : y.Y = y'.Y) : Le act ξ y' δ :=
  ⟨h.1, fun A X modInProof => by rw [← hy]; exact h.2 A X modInProof⟩

theorem zModIdentity_358 {σ : Type} {P q Q : ℕ} [NeZero q] [NeZero Q] (a : σ → ZMod P) (X : σ → ZMod q)
    (B : σ → ZMod Q) (hqQ : q ≤ Q) (h : ∀ α, (B α).val + (X α).val < Q) :
    (fun α => zMod_2 a (zMod_2 B X) α - (((B α).val : ℕ) : ZMod P)) = zMod_2 a X := by
  funext α
  have hX : (X α).val < Q := lt_of_lt_of_le (ZMod.val_lt (X α)) hqQ
  have hvImpl : ((((X α).val : ℕ) : ZMod Q)).val = (X α).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hX]
  have hsum : (B α + (((X α).val : ℕ) : ZMod Q)).val = (B α).val + (X α).val := by
    rw [ZMod.val_add_of_lt (by rw [hvImpl]; exact h α), hvImpl]
  simp only [zMod_2]
  rw [hsum]
  push_cast
  ring

theorem zModGt_22 {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] :
    SubmoduleCondition_3 (fun V : (σ → ZMod q) × (σ → ZMod Q) => (zMod_2 V.2 V.1 : σ → ZMod Q)) := by
  intro c
  let e : {V : (σ → ZMod q) × (σ → ZMod Q) // zMod_2 V.2 V.1 = c} ≃ (σ → ZMod q) :=
    { toFun := fun V => V.1.1
      invFun := fun X => ⟨(X, fun α => c α - (((X α).val : ℕ) : ZMod Q)), by
        funext α
        simp [zMod_2]⟩
      left_inv := by
        rintro ⟨⟨X, B⟩, hV⟩
        subst hV
        exact Subtype.ext (Prod.ext rfl (funext fun α => by simp [zMod_2]))
      right_inv := fun X => rfl }
  have hc : Nat.card {V : (σ → ZMod q) × (σ → ZMod Q) // zMod_2 V.2 V.1 = c} = Fintype.card (σ → ZMod q) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  rw [hc, Fintype.card_prod]

theorem univFilter_56 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : ℕ} [NeZero Q] (α : σ)
    (T : Finset (ZMod Q)) :
    (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q = T.card * Fintype.card (σ → ZMod Q) := by
  have hsetImpl : (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) =
      Fintype.piFinset (fun β => if β = α then T else Finset.univ) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hB β
      split_ifs with hβ
      · subst hβ
        exact hB
      · exact Finset.mem_univ _
    · intro hB
      simpa using hB α
  rw [hsetImpl, Fintype.card_piFinset, Fintype.card_pi,
    Fintype.prod_eq_mul_prod_compl α, Fintype.prod_eq_mul_prod_compl α]
  have h1 : ∏ x ∈ ({α}ᶜ : Finset σ), (if x = α then T else Finset.univ).card =
      ∏ x ∈ ({α}ᶜ : Finset σ), Fintype.card (ZMod Q) := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    have hβα : β ≠ α := by simpa using hβ
    simp [hβα]
  rw [h1]
  simp only [ZMod.card, eq_self_iff_true, ↓reduceIte]
  ring

theorem univLeM {Q q : ℕ} [NeZero Q] (hqQ : q ≤ Q) :
    (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card ≤ q := by
  calc (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card
      = ((Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).image ZMod.val).card :=
        (Finset.card_image_of_injective _ (ZMod.val_injective Q)).symm
    _ ≤ (Finset.Ico (Q - q) Q).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨hb, ZMod.val_lt b⟩
    _ = q := by
        rw [Nat.card_Ico]
        omega

theorem univFilter_3 {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] (hqQ : q ≤ Q) :
    (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card * Q ≤
      Fintype.card σ * q * Fintype.card ((σ → ZMod q) × (σ → ZMod Q)) := by
  set T : Finset (ZMod Q) := Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val with hT
  have hsub : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val) ⊆
      Finset.univ.biUnion fun α => (Finset.univ : Finset (σ → ZMod q)) ×ˢ
        (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
    obtain ⟨α, hα⟩ := hV
    have hlt := ZMod.val_lt (V.1 α)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, hT]
    exact ⟨α, by omega⟩
  have hcard : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card ≤
      ∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.card_product, Finset.card_univ]
  have key : ∀ α, (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q ≤ q * Fintype.card (σ → ZMod Q) := by
    intro α
    rw [univFilter_56]
    exact Nat.mul_le_mul_right _ (univLeM hqQ)
  calc _ ≤ (∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card) * Q :=
        Nat.mul_le_mul_right _ hcard
    _ = ∑ α : σ, Fintype.card (σ → ZMod q) * ((Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ ≤ ∑ _α : σ, Fintype.card (σ → ZMod q) * (q * Fintype.card (σ → ZMod Q)) :=
        Finset.sum_le_sum fun α _ => Nat.mul_le_mul_left _ (key α)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
        ring

open Classical in
theorem univLeCard_28 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act act' : Γ → Δ → Γ) (supportLeLog : Finset Δ)
    (h : ∀ a d, d ∉ supportLeLog → act' a d = act a d) :
    (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card ≤ Fintype.card Γ * supportLeLog.card := by
  calc (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card
      ≤ ((Finset.univ : Finset Γ) ×ˢ supportLeLog).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and]
        by_contra hd
        exact hp (h p.1 p.2 hd)
    _ = Fintype.card Γ * supportLeLog.card := by rw [Finset.card_product, Finset.card_univ]

theorem mulBoundInProof_339 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) : 2 * ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hsplit : ResidueFamilyEstimates.oneInProof sc 5 = sc.T ^ ((80 : ℝ) / 243) * ResidueFamilyEstimates.oneInProof sc 1 := by
    simp only [ResidueFamilyEstimates.oneInProof]
    rw [← Real.rpow_add hT0Impl]
    congr 1
    norm_num
  have h2 : (2 : ℝ) ≤ sc.T ^ ((80 : ℝ) / 243) := by
    have hpowImpl : (sc.T ^ ((80 : ℝ) / 243)) ^ (243 : ℕ) = sc.T ^ (80 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le, ← Real.rpow_natCast]
      norm_num
    have hbig : (2 : ℝ) ^ (243 : ℕ) ≤ sc.T ^ (80 : ℕ) :=
      le_trans (le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 243)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 243 ≤ 5000))) hT.1) (le_self_pow₀ coefficientNormInProof (by norm_num))
    rw [← hpowImpl] at hbig
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hbig
  have he : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by
    simp only [ResidueFamilyEstimates.oneInProof]
    positivity
  rw [hsplit]
  nlinarith

end ArtinLSeries.CutOutInWeightImpl.ProdEqMulProdComplEqSelfIffTrueTheory

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def NeZeroMatrixCondition_7 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η Θ : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ} {σ : Type}
    [Fintype σ] [DecidableEq σ] {Q Q₂ q₂ : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q₂] {g : σ → MatrixInProof}
    {ξ : FamImpl w (BoxShearEstimates.Box fun _ : σ => Q)} {δ δ' S Λ e : ℝ},
    BoxShearEstimates.padicAlgCl c Θ sc h η (Fintype.card σ) → BoxShearEstimates.NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo U zc → (∀ α, (g α).SubringLamCondition m k₀ k₁) →
    zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ → lo ≤ Real.log Q₂ → Real.log Q₂ ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ e → 0 ≤ Λ →
    (∀ J : ∀ α, w.AtTopMeasureCondition sc Q₂ ((g α).of_applyInProof h η), Le zMod_2 ξ (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) δ) →
    Le (fun a d => zMod_2 a (-d)) ξ (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : σ => Q₂)) δ' → distLeAdd ξ S Λ e →
    ∀ ζ : ∀ α, NeZeroFamZModCellData w sc q₂ ((g α).of_applyInProof h η), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 ξ (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
        (δ + δ' + C * (e + Λ * ZeroFreeHalfPlane.toFunToLex (Fintype.card σ * sc.T ^ (-10 : ℝ)) S) +
          C * ResidueFamilyEstimates.oneInProof sc 5 * Real.sqrt (Fintype.card σ))

theorem subfieldIdentityCoefficientNorm : NeZeroMatrixCondition_7 := by
  refine ⟨0, 1, ?_⟩
  intro w sc h η Θ m k₀ k₁ lo U zc σ _ _ Q Q₂ q₂ _ _ _ g ξ δ δ' S Λ e hMaxEqBy_2 hSup hg _ hqQ hlo hLU hUT _ _ hJImpl hP
    hM ζ hζ
  have hT := hMaxEqBy_2.subfieldIdentity_2
  have hσ := hMaxEqBy_2.hCardLePow
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hPowIdentity_719 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le]
    norm_cast
  have hq2Impl : q₂ ≤ Q₂ := by
    have hle : (q₂ : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) hqQ
    exact_mod_cast hle
  have hLogLePow_11 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLU.trans hUT
  let J : ∀ α, w.AtTopMeasureCondition sc Q₂ ((g α).of_applyInProof h η) := fun α =>
    Classical.choice ((hSup (g α) (hg α)).1 Q₂ hlo hLU)
  let R := famZMod_5 1 (fun _ : σ => q₂) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
  have hf : SubmoduleCondition_3 (fun V : (BoxShearEstimates.Box fun _ : σ => q₂) × (BoxShearEstimates.Box fun _ : σ => Q₂) =>
      (zMod_2 V.2 V.1 : BoxShearEstimates.Box fun _ : σ => Q₂)) := ProdEqMulProdComplEqSelfIffTrueTheory.zModGt_22
  have h1 := ProdEqMulProdComplEqSelfIffTrueTheory.actInProof_14 (y' := R)
    (actInProof_6 (actGt (hJImpl J) hf)
      (FamilyOperations.comapSubmodule Prod.snd FamilyOperations.toFunInvFunMap (FamImpl.filterLocal 1 : FamImpl w (BoxShearEstimates.Box fun _ : σ => Q₂)))) rfl
  have logHeightInProof_10 : ∀ Z : MixedSampleSpace → BoxShearEstimates.Box (fun _ : σ => Q₂),
      entropyFiltration w.A.toGaussianGeometry (fun o => (Equiv.neg (BoxShearEstimates.Box fun _ : σ => Q₂)) (Z o)) = entropyFiltration w.A.toGaussianGeometry Z := by
    intro Z
    refine leAntisymmSetoidBoundEq (fun o o' hIsOpenIdentity => ?_) (fun o o' hIsOpenIdentity => ?_)
    · rw [hIsOpenIdentity]
    · exact (Equiv.neg (BoxShearEstimates.Box fun _ : σ => Q₂)).injective hIsOpenIdentity
  have h2 := ProdEqMulProdComplEqSelfIffTrueTheory.actInProof_14 (y' := R)
    (actInProof_6 (actGt (actGt hP (FamilyOperations.uniqueApplySymmApply (Equiv.neg (BoxShearEstimates.Box fun _ : σ => Q₂))))
      (FamilyOperations.toFunInvFunMap (Φ := BoxShearEstimates.Box fun _ : σ => q₂)))
      (FamilyOperations.comapSubmodule _ hf (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl))) (by
        funext V
        simp only [R, FamilyOperations.add, FamImpl.famInProof_4, FamilyOperations.comapSubmodule, FamImpl.comapSubmodule, FamImpl.filterLocal, famZMod_5, logHeightInProof_10]
        exact RadialMetricAction.boxMidIdentityEq _ _)
  let back : (BoxShearEstimates.Box fun _ : σ => Q) → (BoxShearEstimates.Box fun _ : σ => q₂) × (BoxShearEstimates.Box fun _ : σ => Q₂) →
      BoxShearEstimates.Box fun _ : σ => Q := fun a V α => a α - (((V.2 α).val : ℕ) : ZMod Q)
  have h2' := actInProof_13 (act' := back) h2
    (fun a V => by funext α; simp [back, zMod_2])
    (fun a V => by funext α; simp [back, zMod_2])
  have h3 := actGt_4 h1 h2'
  set supportLeLog : Finset ((σ → ZMod q₂) × (σ → ZMod Q₂)) :=
    Finset.univ.filter fun V => ∃ α, Q₂ ≤ (V.2 α).val + (V.1 α).val with hUnivGtGood
  have hcountImpl := ProdEqMulProdComplEqSelfIffTrueTheory.univLeCard_28 (Γ := BoxShearEstimates.Box fun _ : σ => Q)
    (fun a V => back (zMod_2 a (zMod_2 V.2 V.1)) V) (fun a V => zMod_2 a V.1) supportLeLog
    (fun a V hV => by
      simp only [hUnivGtGood, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hV
      exact (ProdEqMulProdComplEqSelfIffTrueTheory.zModIdentity_358 a V.1 V.2 hq2Impl hV).symm)
  have hM' : (Fintype.card σ : ℝ) ≤ sc.T ^ 10 := by
    calc (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hσ
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 10 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hτ1 : (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    rw [hPowIdentity_719, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hM'
  have hInrGt_2 := ProdEqMulProdComplEqSelfIffTrueTheory.univFilter_3 (σ := σ) hq2Impl
  have hAevalGtElim : (0 : ℝ) < Q₂ := by exact_mod_cast NeZero.pos Q₂
  have hExpEqBy_2 : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * Q₂ := by
    rw [hPowIdentity_719, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hqQ
  have hLeOfDvdIdentity_4 : (supportLeLog.card : ℝ) ≤
      Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
    have hw : (supportLeLog.card : ℝ) * Q₂ ≤ Fintype.card σ * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
      exact_mod_cast hInrGt_2
    refine le_of_mul_le_mul_right (hw.trans ?_) hAevalGtElim
    calc (Fintype.card σ : ℝ) * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))
        ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) * Q₂) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
          gcongr
      _ = _ := by ring
  have h4 := actInProof_9 h3 (act' := fun (a : BoxShearEstimates.Box fun _ : σ => Q)
      (V : (BoxShearEstimates.Box fun _ : σ => q₂) × (BoxShearEstimates.Box fun _ : σ => Q₂)) => zMod_2 a V.1)
    (τ := (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ))
    (fun V => ⟨fun a b hab => funext fun α => by simpa [zMod_2] using congrFun hab α,
      fun b => ⟨fun α => b α - (((V.1 α).val : ℕ) : ZMod Q), funext fun α => by simp [zMod_2]⟩⟩)
    (by positivity) hτ1 (by
      refine le_trans (Nat.cast_le.2 hcountImpl) ?_
      rw [Nat.cast_mul]
      calc (Fintype.card (BoxShearEstimates.Box fun _ : σ => Q) : ℝ) * supportLeLog.card
          ≤ Fintype.card (BoxShearEstimates.Box fun _ : σ => Q) *
              (Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))) := by
            gcongr
        _ = _ := by ring) hM
  have h5 := pushInProof_2 (hMap_290 := zMod_2) (fun a p => rfl) h4
  have h6Impl := actInProof_2 h5 (ResidueFamilyEstimates.restrictGtCard (qs := fun _ : σ => q₂) (Qs := fun _ : σ => Q₂)
    (as := fun α => (g α).of_applyInProof h η) (fun _ => hqQ) (fun _ => hLogLePow_11) hT hσ J hζ)
  refine actInProof h6Impl ?_
  have hErrBound := mul_le_mul_of_nonneg_right (ProdEqMulProdComplEqSelfIffTrueTheory.mulBoundInProof_339 hT)
    (Real.sqrt_nonneg (Fintype.card σ : ℝ))
  linarith

end ArtinLSeries.CutOutInWeightImpl
