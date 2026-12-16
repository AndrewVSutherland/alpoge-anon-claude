module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.HXApprox
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EquivAddRight
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.UniformVariables.ActAct
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.ValAddOfLtRpowAddOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

private theorem actInProof_34 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : FamImpl w Γ}
    {y : FamImpl w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X modInProof => (h.2 A X modInProof).trans hδ⟩

private theorem logInProof_102 (hT : TendstoNhdsCondition sc) {Q : ℕ} [NeZero Q] (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc Q a) : FamilyOperations.distLeAdd J.toNeZeroSubmoduleZModDigitsData.toFamImpl (Real.log Q) 8 (oneInProof sc 1) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by linarith [sc.tEqLeSelfPowLe]) (by norm_num)
  have hpi := famGtCard (σ := Unit) hT (by simpa using coefficientNormInProof) (Q := fun _ => Q) (fun _ => hLogLePow_11)
    (a := fun _ => a) (fun _ => J) (S := Real.log Q) (by simp)
  intro X X' hX hX' τ h0 h1 hpr
  let f := (Equiv.funUnique Unit (ZMod Q)).symm
  have hu : ∀ Z : MixedSampleSpace → ZMod Q, IsUniformLocal Z → IsUniformLocal (f ∘ Z) := fun Z hZImpl => hZImpl.comp (uniqueApplySymmApply f)
  have hpr' : eventProbability (fun o => (f ∘ X) o ≠ (f ∘ X') o) ≤ τ := by
    have he : (fun o => (f ∘ X) o ≠ (f ∘ X') o) = fun o => X o ≠ X' o := by
      funext o; simp only [Function.comp, ne_eq, f.injective.eq_iff]
    rw [he]; exact hpr
  have h := hpi (f ∘ X) (f ∘ X') (hu X hX) (hu X' hX') τ h0 h1 hpr'
  have hY : ∀ Z : MixedSampleSpace → ZMod Q,
      (FamImpl.productSubmodules fun _ : Unit => J.toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (f ∘ Z) = J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y Z := by
    intro Z
    show boxSum Finset.univ (fun α : Unit => J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y fun o => (f ∘ Z) o α) = _
    rw [LevelLift.spanIdentity_9 (Finset.mem_univ ()) (fun i _ hi => absurd (Subsingleton.elim i ()) hi)]
    congr 1
  rw [hY, hY] at h
  simpa using h

private theorem zModGt_22 (Q q : ℕ) [NeZero Q] [NeZero q] :
    SubmoduleCondition_3 (fun p : ZMod Q × ZMod q => zMod_29 Q q p.1 p.2) := by
  intro c
  let e : {p : ZMod Q × ZMod q // zMod_29 Q q p.1 p.2 = c} ≃ ZMod q :=
    { toFun := fun p => p.1.2
      invFun := fun A => ⟨(c - ((A.val : ℕ) : ZMod Q), A), by simp [zMod_29]⟩
      left_inv := by
        rintro ⟨⟨B, A⟩, h⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]; simp [zMod_29]
      right_inv := fun A => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private theorem univLeCard_3 {Q q q' : ℕ} [NeZero Q] [NeZero q] [NeZero q'] (hqqImpl : q' ≤ q) :
    ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zMod_29 Q q' (zMod_29 Q q p.1 p.2.1) p.2.2 ≠ zMod_29 Q q p.1 (zMod_29 q q' p.2.1 p.2.2)).card : ℝ) ≤
      ((q' : ℝ) / q) * (Fintype.card (ZMod Q) * Fintype.card (ZMod q) * Fintype.card (ZMod q')) := by
  have hsub : (Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zMod_29 Q q' (zMod_29 Q q p.1 p.2.1) p.2.2 ≠ zMod_29 Q q p.1 (zMod_29 q q' p.2.1 p.2.2)) ⊆
      (Finset.univ : Finset (ZMod Q)) ×ˢ ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q') ×ˢ
        (Finset.univ : Finset (ZMod q'))) := by
    rintro ⟨B, A, d⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, and_true]
    by_contra hlt
    apply hp
    have hd : d.val < q' := ZMod.val_lt d
    have hDLtQ : (((d.val : ℕ) : ZMod q)).val = d.val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have hsum : (A + ((d.val : ℕ) : ZMod q)).val = A.val + d.val := by
      rw [ZMod.val_add_of_lt (by rw [hDLtQ]; omega), hDLtQ]
    simp only [zMod_29, hsum]
    push_cast; ring
  have hA : (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ q' := by
    calc (Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card ≤ (Finset.Ico (q - q') q).card := by
          refine Finset.card_le_card_of_injOn (fun A => A.val) ?_ ?_
          · intro A hA
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
            simp only [Finset.mem_coe, Finset.mem_Ico]
            have := ZMod.val_lt A
            omega
          · intro A _ A' _ h; exact ZMod.val_injective q h
      _ = q' := by simp only [Nat.card_Ico]; omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at hc
  simp only [ZMod.card] at hc ⊢
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc' : ((Finset.univ.filter fun p : ZMod Q × ZMod q × ZMod q' =>
        zMod_29 Q q' (zMod_29 Q q p.1 p.2.1) p.2.2 ≠ zMod_29 Q q p.1 (zMod_29 q q' p.2.1 p.2.2)).card : ℝ) ≤
      (Q : ℝ) * (q' * q') := by
    have h2 : Q * ((Finset.univ.filter fun A : ZMod q => q ≤ A.val + q').card * q') ≤ Q * (q' * q') :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA)
    exact_mod_cast hc.trans h2
  calc _ ≤ (Q : ℝ) * (q' * q') := hc'
    _ = (q' : ℝ) / q * (Q * q * q') := by field_simp

private theorem disjointUnionBound (hT : TendstoNhdsCondition sc) {τ S : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-20 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    oneInProof sc 1 + 2 * (1 / sc.T) + oneInProof sc 1 + 8 * toFunToLex τ S ≤ oneInProof sc 2 := by
  have h9Impl : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) h9Impl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h9Impl
  have ltTransPolynomialIdentityLt : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-3 : ℝ) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-20 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ (by norm_num)
      _ = sc.T ^ (-15 : ℝ) := by rw [← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hSMembership_3 : τ * S ≤ sc.T ^ (-3 : ℝ) := by
    calc τ * S ≤ sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul hτ hS hS0 (Real.rpow_nonneg hLtOfLtOfLeIdentity.le _)
      _ = sc.T ^ (-19 : ℝ) := by rw [← Real.rpow_add_one hLtOfLtOfLeIdentity.ne']; norm_num
      _ ≤ sc.T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have e3Impl : sc.T ^ (-3 : ℝ) = 1 / sc.T ^ 3 := by
    rw [Real.rpow_neg hLtOfLtOfLeIdentity.le, one_div]; norm_num
  have hk : toFunToLex τ S ≤ 1 / sc.T := by
    unfold toFunToLex
    rw [show 1 / sc.T = √((1 / sc.T) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [e3Impl] at ltTransPolynomialIdentityLt hSMembership_3
    have h4 : 4 * (1 / sc.T ^ 3) ≤ (1 / sc.T) ^ 2 := by
      have hT2Impl : 0 < sc.T ^ 2 := by positivity
      have coefficientNormMvPolynomial : sc.T ^ 3 = sc.T * sc.T ^ 2 := by ring
      rw [div_pow, one_pow, coefficientNormMvPolynomial, mul_one_div, div_le_div_iff₀ (by positivity) hT2Impl]
      nlinarith
    linarith
  have h32 := AddLeftHconeTheory.leTransPowLePowRightLe hT
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 9 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hLtOfLtOfLeIdentity _
  have hTuImpl : sc.T = u ^ 9 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
  have hLogEqBy_7 : oneInProof sc 1 = (u ^ 3)⁻¹ := by
    unfold oneInProof
    rw [pow_one, Real.rpow_neg hLtOfLtOfLeIdentity.le, hu, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
  have hLogEqBy_17 : oneInProof sc 2 = u⁻¹ := by
    unfold oneInProof
    rw [Real.rpow_neg hLtOfLtOfLeIdentity.le, hu]; norm_num
  have hCoeffIdentity_3 : 10 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 9 < 10 ^ 9 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [hTuImpl] at h9Impl
    exact (not_le.2 hlt) h9Impl
  have h3 : 3 * oneInProof sc 1 ≤ oneInProof sc 2 := by
    have hu2 : (3 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu3 : 3 * u ≤ u ^ 3 := by nlinarith
    rw [hLogEqBy_7, hLogEqBy_17, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ hu0]
    linarith
  have hUnfoldIdentity_2 : 0 ≤ oneInProof sc 1 := by rw [hLogEqBy_7]; positivity
  have h10Impl : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ oneInProof sc 1 := by
    have : 2 * (1 / sc.T) + 8 * (1 / sc.T) ≤ 32 / sc.T := by
      rw [div_eq_mul_one_div 32]; nlinarith [one_div_pos.2 hLtOfLtOfLeIdentity]
    linarith
  nlinarith

theorem existsNeZeroLog_6 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a b : ℕ → ℝ → ℝ≥0},
    (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.AtTopMeasureCondition sc Q a)
    (_J' : w.AtTopMeasureCondition sc Q b) {Q₂ : ℕ} [NeZero Q₂] (indepInProof_51 : w.AtTopMeasureCondition sc Q₂ a) {ζ : NeZeroFamZModCellData w sc q a} {ζ' : NeZeroFamZModCellData w sc q' b}, NeZeroSubmoduleZModData ζ → NeZeroSubmoduleZModData ζ' →
    (q' : ℝ) * sc.T ^ c ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → TendstoNhdsCondition sc →
    Le (zMod_29 q q') ζ.toFamImpl ζ'.toFamImpl (oneInProof sc 2) := by
  refine ⟨20, ?_⟩
  intro w sc a b hab q q' Q _ _ _ J J' Q₂ _ J₂ ζ ζ' hζ hζ' hqqImpl hqQ hLeTransIdentity_31 hLogLePow_18 hLogLePow_11 hT
  have h9Impl : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h9Impl
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hCastPosIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hPowEqLeTrans_4 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ coefficientNormInProof
  have hExpBound_10 : sc.T ^ 10 ≤ sc.T ^ 20 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hLeTransIdentity_167 : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right hCastPosIdentity_2.le hPowEqLeTrans_4) hqqImpl
  have hRpowNeg_2 : q' ≤ q := by exact_mod_cast hLeTransIdentity_167
  have realInProof_98 : (q' : ℝ) * sc.T ^ 10 ≤ Q := by
    have h1 : (q' : ℝ) * sc.T ^ 10 ≤ q' * sc.T ^ 20 := mul_le_mul_of_nonneg_left hExpBound_10 hCastPosIdentity_2.le
    have h2 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right hq0Impl.le (one_le_pow₀ coefficientNormInProof)
    linarith
  have hPowEqLam := HinnerInvEqOneDivTheory.powBoundInProof_133 hT
  have hr0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hLogIdentity_174 : Real.log Q ≤ sc.T / 2 := by linarith
  have hle : Le (zMod_29 Q q') J.toNeZeroSubmoduleZModDigitsData.toFamImpl ζ'.toFamImpl (oneInProof sc 1) :=
    FxSubRightTheory.equivAddRight hab J J' hLeTransIdentity_31 hLogLePow_18 J₂ hζ' realInProof_98 hLogLePow_11 hT
  have hBijectiveGtAct : ∀ d : ZMod q', Function.Bijective fun A : ZMod q => zMod_29 q q' A d :=
    fun d => (Equiv.addRight (((d.val : ℕ) : ZMod q))).bijective
  have valuationAlgebraMap_5 : FamilyOperations.CondSuccCondition (FamilyOperations.distDistBound 1 Prod.fst
      (FamilyOperations.comapSubmodule (fun p : ZMod Q × ZMod q => zMod_29 Q q p.1 p.2) (zModGt_22 Q q) J.toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (FamilyOperations.distDistBound 1 Prod.fst (FamilyOperations.comapSubmodule Prod.snd FamilyOperations.toFunInvFunMap ζ.toFamImpl)) (1 / sc.T) := by
    intro P hP
    have hP' : IsUniformLocal fun o => ((P o).1, (P o).2) := hP
    have h := ζ.cell Q hqQ hLogIdentity_174 J (fun o => (P o).1) (fun o => (P o).2) hP'
    have hsh : mvPolynomialPolynomial_2 (fun o => (P o).1) (lieLeNorm fun o => (P o).2) = fun o => zMod_29 Q q (P o).1 (P o).2 := by
      funext o; simp [zMod_29, mvPolynomialPolynomial_2, lieLeNorm]
    rw [hsh] at h
    show dist (J.toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (fun o => zMod_29 Q q (P o).1 (P o).2) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (P o).1))
      (ζ.toFamImpl.Y (fun o => (P o).2) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => (P o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have hmodImpl := logInProof_102 hT hLogLePow_11 J
  have hcountImpl := univLeCard_3 (Q := Q) hRpowNeg_2
  have hτ1 : (q' : ℝ) / q ≤ 1 := by rw [div_le_one hq0Impl]; exact hLeTransIdentity_167
  have hd := FamilyOperations.actInProof_5 hBijectiveGtAct (zModGt_22 Q q) 1 valuationAlgebraMap_5 hmodImpl (div_nonneg hCastPosIdentity_2.le hq0Impl.le) hτ1
    (by convert hcountImpl using 3; ext p; simp) hle
  refine actInProof_34 hd (disjointUnionBound hT (div_nonneg hCastPosIdentity_2.le hq0Impl.le) ?_ ?_ ?_)
  · rw [show sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ by rw [Real.rpow_neg hLtOfLtOfLeIdentity.le]; norm_cast]
    rw [div_le_iff₀ hq0Impl, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q))
  · linarith

end ArtinLSeries.ResidueFamilyEstimates.ValAddOfLtRpowAddOneTheory
