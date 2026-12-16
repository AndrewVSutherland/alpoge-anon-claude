module
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.RationalPointProperty.AddRightEmbeddingValRev
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.RestrictGtCard
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.HQQFinOneEqZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section ClsPrimesCondition

def zMod_251 (σ : Type) (Q : ℕ) : (σ → ZMod Q) ≃ (σ × Fin 1 → ZMod Q) where
  toFun B p := B p.1
  invFun C α := C (α, 0)
  left_inv _ := rfl
  right_inv C := funext fun p => by
    obtain ⟨α, l⟩ := p
    rw [Fin.fin_one_eq_zero l]

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem actInProof_21 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : FamImpl w Γ}
    {y y' : FamImpl w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X modInProof => ?_⟩
  rw [← hy X]
  exact (h2 A X modInProof).trans hδ

theorem unfoldSetoidGt_2 {Γ Δ Δ' : Type} (X : MixedSampleSpace → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    entropyFiltration w.A.toGaussianGeometry (fun o => f (X o)) = entropyFiltration w.A.toGaussianGeometry (fun o => f' (X o)) := by
  unfold entropyFiltration
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem eqIffGt {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : MixedSampleSpace → Γ) :
    entropyFiltration w.A.toGaussianGeometry (fun o => f (X o)) = entropyFiltration w.A.toGaussianGeometry X :=
  unfoldSetoidGt_2 X f id fun _ _ => hf.eq_iff

theorem unfoldMemSetOfEqGt {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : MixedSampleSpace → Γ)
    (u : w.A.M.F) : projFixedByStabilizer (fun o => f (X o)) u = projFixedByStabilizer X u := by
  unfold projFixedByStabilizer
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer]
  refine forall_congr' fun g => imp_congr_left ⟨fun h => funext fun o => hf ?_, fun h => funext fun o => ?_⟩
  · have := congrFun h o
    simpa [moveVar] using this
  · have := congrFun h o
    simp only [moveVar, Function.comp_apply] at this ⊢
    rw [this]

theorem spanEqZero_22 (u : ℕ → w.A.M.F) : boxSum (Finset.range 0) u = 0 := by
  simp [boxSum]

theorem comapSubmoduleZMod {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q' : ℕ} [NeZero Q] [NeZero Q']
    (y : FamImpl w (σ → ZMod Q')) (X : MixedSampleSpace → (σ → ZMod Q)) :
    (FamilyOperations.comapSubmodule (zMod_251 σ Q) (FamilyOperations.uniqueApplySymmApply (zMod_251 σ Q))
        (ShiftedCoefficientFamilies.evalIdentity_2 (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (FamilyOperations.comapSubmodule (zMod_251 σ Q').symm (FamilyOperations.uniqueApplySymmApply (zMod_251 σ Q').symm) y))).Y X =
      (FamilyOperations.restrictImpl 1 (fun _ : σ => Q) y).Y X := by
  dsimp only [FamilyOperations.comapSubmodule, FamImpl.comapSubmodule, ShiftedCoefficientFamilies.evalIdentity_2, FamilyOperations.restrictImpl]
  by_cases hU : ∃ U' : MixedSampleSpace → (σ → ZMod Q'), IsUniformLocal (pairVariables X U')
  · obtain ⟨U', hU'⟩ := hU
    have hU2Impl : IsUniformLocal (pairVariables (fun o => zMod_251 σ Q (X o)) (fun o => zMod_251 σ Q' (U' o))) :=
      FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply ((zMod_251 σ Q).prodCongr (zMod_251 σ Q'))) _ hU'
    rw [FamilyOperations.pushIdentity _ _ _ hU2Impl, FamilyOperations.pushIdentity _ _ _ hU', unfoldMemSetOfEqGt (zMod_251 σ Q).injective]
    congr 1
    dsimp only [ShiftedCoefficientFamilies.famZMod_10, ShiftedCoefficientFamilies.zModLift, FamilyOperations.famZMod_5, FamilyOperations.comapSubmodule, FamImpl.comapSubmodule, pairVariables]
    rw [spanEqZero_22, xIdentity, eqIffGt (zMod_251 σ Q').injective U']
    congr 2
    funext o α
    simp [zMod_251, ShiftedCoefficientFamilies.zMod_23, ShiftedCoefficientFamilies.polynomialIdentityGt_2, ArtinLSeries.Filter.revAevalIdentity, ShiftedCoefficientFamilies.lift, zMod_2]
  · have hU2Impl : ¬ ∃ U : MixedSampleSpace → (σ × Fin 1 → ZMod Q'), IsUniformLocal (pairVariables (fun o => zMod_251 σ Q (X o)) U) := by
      rintro ⟨U, hNormLeExp⟩
      exact hU ⟨fun o => (zMod_251 σ Q').symm (U o),
        FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply ((zMod_251 σ Q).prodCongr (zMod_251 σ Q')).symm) _ hNormLeExp⟩
    change FamilyOperations.submoduleInProof_145 _ (fun o => zMod_251 σ Q (X o)) = FamilyOperations.submoduleInProof_145 _ X
    unfold FamilyOperations.submoduleInProof_145
    rw [dif_neg hU2Impl, dif_neg hU]

theorem powBoundInProof_1606 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {x : ℝ} (hx : 1 ≤ 5000 * x) : (10 : ℝ) ≤ sc.T ^ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : (10 : ℝ) ^ (5000 * x) = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := by
    rw [Real.rpow_mul (by norm_num)]
    norm_cast
  calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
    _ ≤ (10 : ℝ) ^ (5000 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := h1
    _ ≤ sc.T ^ x := Real.rpow_le_rpow (by positivity) hT.1 hx0

theorem addBound_740 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ResidueFamilyEstimates.oneInProof sc 5 + 2 * (ResidueFamilyEstimates.oneInProof sc 1 * √s) ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) (powBoundInProof_1606 hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have e5 : ResidueFamilyEstimates.oneInProof sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold ResidueFamilyEstimates.oneInProof; norm_num
  have e6 : ResidueFamilyEstimates.oneInProof sc 6 = sc.T ^ (2 / 729 : ℝ) * sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold ResidueFamilyEstimates.oneInProof; rw [← Real.rpow_add hLtOfLtOfLeIdentity]; norm_num
  have e1 : ResidueFamilyEstimates.oneInProof sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold ResidueFamilyEstimates.oneInProof; norm_num
  have hsq : √s ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc √s ≤ √(sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hs
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
  have h13 : sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 243 : ℝ)) := by
    calc sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = sc.T ^ (-(1 / 3 : ℝ) + 1 / 2000) := (Real.rpow_add hLtOfLtOfLeIdentity _ _).symm
      _ ≤ sc.T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h3 : (3 : ℝ) ≤ sc.T ^ (2 / 729 : ℝ) := le_trans (by norm_num) (powBoundInProof_1606 hT (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(1 / 243 : ℝ)) := by positivity
  rw [e5, e6, e1]
  nlinarith


theorem zModGt_79 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q Q' : ℕ) [NeZero Q]
    [NeZero Q'] (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2) (hAddBound_19 : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (hLogLePow_22 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (J' : ∀ α, w.AtTopMeasureCondition sc Q' (p α))
    (J : ∀ α, w.AtTopMeasureCondition sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (ShiftedCoefficientFamilies.famInProof_14 (w := w) ρ t) (ResidueFamilyEstimates.oneInProof sc 6) := by
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) (powBoundInProof_1606 hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have ha0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have hLogEqLogNonneg_8 : 0 ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hLogEqLogNatCastNonneg_14 : 0 ≤ Real.log (Q' : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q'))
  have hleInProof : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcell := fun α => ResidueFamilyEstimates.existsOneDivInvAnti hT hleInProof (J α)
  choose ζ hClosureIdentity hcellInProof using hcell
  have hFamIdentity_10 : (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) = FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
    congr 1
    funext α
    exact hClosureIdentity α
  have hN1 := ResidueFamilyEstimates.restrictGtCard (w := w) (sc := sc) (qs := fun _ : σ => Q) (Qs := fun _ : σ => Q')
    (fun _ => hAddBound_19) (fun _ => hLogLePow_22) hT hσ J' hcellInProof
  rw [hFamIdentity_10] at hN1
  have hq : Real.log (∏ _α : σ × Fin (0 + 1), (Q' : ℝ)) + Real.log (∏ _α : σ × Fin (0 + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one,
      Real.log_pow]
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add hLtOfLtOfLeIdentity]; norm_num
    have hsplit : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (1 / 125 : ℝ) * sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add hLtOfLtOfLeIdentity]; norm_num
    have h10Impl : (10 : ℝ) ≤ sc.T ^ (1 / 125 : ℝ) := powBoundInProof_1606 hT (by norm_num)
    have hb0Impl : 0 ≤ sc.T ^ (1 / 500 : ℝ) := by positivity
    have algebraMapInProof_146 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have e1 : (Fintype.card σ : ℝ) * Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ hLogLePow_22 hLogEqLogNatCastNonneg_14 ha0
    have e2 : (Fintype.card σ : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ hleInProof hLogEqLogNonneg_8 ha0
    rw [hsplit]
    push_cast
    nlinarith
  have hLe_67 : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hΓ.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have hnm : (Fintype.card (σ × Fin (0 + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa [Fintype.card_prod] using hσ
  have hE := ShiftedCoefficientFamilies.zModGt_26 (w := w) (Φ := σ) (r := 0) (q := fun _ : σ × Fin (0 + 1) => Q')
    (q' := fun _ : σ × Fin (0 + 1) => Q) (Γ := Γ) hT none 1 (by push_cast; linarith)
    (FamilyOperations.comapSubmodule (zMod_251 σ Q').symm (FamilyOperations.uniqueApplySymmApply (zMod_251 σ Q').symm)
      (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
    (fun γ p => t γ p.1) (fun γ p => ht γ p.1) hq hLe_67 hnm
  have hL := FamilyOperations.actGt_3 hE (zMod_251 σ Q)
  have hN2 : FamilyOperations.CondSuccCondition (FamilyOperations.comapSubmodule (zMod_251 σ Q) (FamilyOperations.uniqueApplySymmApply (zMod_251 σ Q))
        (ShiftedCoefficientFamilies.evalIdentity_2 (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (FamilyOperations.comapSubmodule (zMod_251 σ Q').symm (FamilyOperations.uniqueApplySymmApply (zMod_251 σ Q').symm)
            (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl))))
      (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ResidueFamilyEstimates.oneInProof sc 1 * √(Fintype.card σ)) := by
    intro X hX
    rw [comapSubmoduleZMod]
    exact hN1 X hX
  have hL2 := FamilyOperations.actInProof_3 hL hN2
  have hL3 : Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q))
      (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ShiftedCoefficientFamilies.famInProof_14 (w := w) 1 t) (ResidueFamilyEstimates.oneInProof sc 6) := by
    refine actInProof_21 hL2 ?_ ?_ ?_
    · funext B γ
      funext α
      rfl
    · intro X
      show ((((0 : ℕ) : ℝ≥0) + 1) • entropyFiltration w.A.toGaussianGeometry fun o => (fun p : σ × Fin (0 + 1) => t (X o) p.1)) =
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry fun o => t (X o)
      rw [unfoldSetoidGt_2 X (fun γ (p : σ × Fin (0 + 1)) => t γ p.1) t fun a a' =>
        ⟨fun h => funext fun α => congrFun h (α, 0), fun h => by rw [h]⟩]
      simp
    · exact addBound_740 hT (Nat.cast_nonneg _) hσ
  have frameInProof_5 := FamilyOperations.actInProof_6 hL3 (ShiftedCoefficientFamilies.famInProof_14 (w := w) (ρ - 1) t)
  refine actInProof_21 frameInProof_5 rfl (fun X => ?_) le_rfl
  show (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => t (X o)) ⊞₂ (ρ - 1) • entropyFiltration w.A.toGaussianGeometry (fun o => t (X o)) =
    ρ • entropyFiltration w.A.toGaussianGeometry (fun o => t (X o))
  rw [addIdentity_5, add_tsub_cancel_of_le hρ]

end ClsPrimesCondition

theorem zModGt_55 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q : ℕ) [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    (hLogLePow_16 : Real.log Q + 11 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hex : ∀ (Q' : ℕ) [NeZero Q'], Q ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc Q' (p α)))
    (J : ∀ α, w.AtTopMeasureCondition sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (ShiftedCoefficientFamilies.famInProof_14 (w := w) ρ t) (ResidueFamilyEstimates.oneInProof sc 6) := by
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hBind : (1024 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1024 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hNpos : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr hLtOfLtOfLeIdentity
  haveI : NeZero (Q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ hNpos.ne')⟩
  have hAddBound_19 : (Q : ℝ) * sc.T ^ 10 ≤ ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hQQ' : Q ≤ Q * ⌈sc.T⌉₊ ^ 10 := Nat.le_mul_of_pos_right _ (pow_pos hNpos _)
  have differentiableOnEqExp : Real.log ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hQPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
    have hLogBound : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := Nat.cast_pos.mpr hNpos
    have hN2 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) hLtOfLtOfLeIdentity.ne']
      apply Real.log_le_log hLogBound
      have := Nat.ceil_lt_add_one hLtOfLtOfLeIdentity.le
      linarith
    have hl2Impl : 10 * Real.log 2 ≤ Real.log sc.T := by
      have hLogIdentity_42 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
      rw [← hLogIdentity_42]
      exact Real.log_le_log (by norm_num) hBind
    push_cast
    rw [Real.log_mul hQPos.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  exact zModGt_79 hT hσ hΓ Q (Q * ⌈sc.T⌉₊ ^ 10) hQ hAddBound_19 differentiableOnEqExp
    (fun α => Classical.choice (hex _ hQQ' differentiableOnEqExp α)) J t ht ρ hρ

end ArtinLSeries.Base.HQQFinOneEqZeroTheory
