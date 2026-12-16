module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.GaloisReductionEstimates.EquivariantFamilies.FamIdentity
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ActComapSubmodule

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PiCongrLeftActTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.Filter ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.RampProfiles

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def toFunInvFun_12 (σ₀ : Type) (N r : ℕ) : (σ₀ × Fin N) × Fin (r + 1) ≃ (σ₀ × Fin (r + 1)) × Fin N where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def boxInProof_23 {σ σ' : Type} (d : σ' ≃ σ) (q : ℕ) : (Box fun _ : σ' => q) ≃ (Box fun _ : σ => q) :=
  Equiv.piCongrLeft' (fun _ : σ' => ZMod q) d

theorem setoidKerGt {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' ≃ Γ) (X : MixedSampleSpace → Γ') :
    entropyFiltration w.A.toGaussianGeometry (fun o => f (X o)) = entropyFiltration w.A.toGaussianGeometry X := by
  have hk : Setoid.ker (fun o => f (X o)) = Setoid.ker X :=
    Setoid.ext fun a b => by
      show f (X a) = f (X b) ↔ X a = X b
      exact f.injective.eq_iff
  unfold entropyFiltration
  rw [hk]

theorem actComapSubmodule_2 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} (f : Γ' ≃ Γ) (g : Δ' ≃ Δ)
    (hc : ∀ a d, f (act' a d) = act (f a) (g d)) {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ}
    (h : Le act ξ y δ) :
    Le act' (comapSubmodule f (FamilyOperations.uniqueApplySymmApply f) ξ) (comapSubmodule g (FamilyOperations.uniqueApplySymmApply g) y) δ := by
  refine ⟨fun d => ?_, fun A X modInProof => ?_⟩
  · have hb := h.1 (g d)
    have heq : (fun a => act' a d) = f.symm ∘ (fun b => act b (g d)) ∘ f := by
      funext a
      simp only [Function.comp_apply, ← hc, Equiv.symm_apply_apply]
    rw [heq]
    exact f.symm.bijective.comp (hb.comp f.bijective)
  · have hU : IsUniformLocal (fun o => (f (A o), g (X o))) := by
      have := comapGt (FamilyOperations.uniqueApplySymmApply (f.prodCongr g)) _ modInProof
      simpa using this
    have h2 := h.2 (fun o => f (A o)) (fun o => g (X o)) hU
    show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y (fun o => g (X o)))
      (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y (fun o => g (X o))) ≤ δ
    simp only [hc]
    exact h2

theorem actInProof_12 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ finiteIndexInProof : FamImpl w Γ}
    {y : FamImpl w Δ} {δ : ℝ} (hξ : ∀ A : MixedSampleSpace → Γ, IsUniformLocal A → ξ.Y A = finiteIndexInProof.Y A) (h : Le act ξ y δ) :
    Le act finiteIndexInProof y δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have hA : IsUniformLocal A := comapGt toFunInvFunMap_2 _ modInProof
  have hA' : IsUniformLocal (fun o => act (A o) (X o)) := comapGt (ShiftedCoefficientFamilies.NeZeroMeasureTheoryTheory_3.actGt_7 h.1) _ modInProof
  rw [← hξ A hA, ← hξ _ hA']
  exact h.2 A X modInProof

theorem xInProof {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : FamImpl w Γ}
    {y y' : FamImpl w Δ} {δ : ℝ} (hy : ∀ X : MixedSampleSpace → Δ, IsUniformLocal X → y.Y X = y'.Y X) (h : Le act ξ y δ) :
    Le act ξ y' δ := by
  refine ⟨h.1, fun A X modInProof => ?_⟩
  have hX : IsUniformLocal X := comapGt toFunInvFunMap _ modInProof
  rw [← hy X hX]
  exact h.2 A X modInProof

theorem castIdentity_9 {σ : Type} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {a : σ → MatrixInProof} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (J : w.AtTopMeasureCondition sc Q ((a t').of_applyInProof h η)) :
    (cast (congrArg (fun u => w.AtTopMeasureCondition sc Q ((a u).of_applyInProof h η)) ht) J).toNeZeroSubmoduleZModDigitsData.toFamImpl = J.toNeZeroSubmoduleZModDigitsData.toFamImpl := by
  subst ht
  rfl

theorem castIdentity_55 {σ : Type} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {a : σ → MatrixInProof} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : NeZeroFamZModCellData w sc Q ((a t').of_applyInProof h η)) :
    (cast (congrArg (fun u => NeZeroFamZModCellData w sc Q ((a u).of_applyInProof h η)) ht) ζ).toFamImpl = ζ.toFamImpl := by
  subst ht
  rfl

theorem castGtOfApply {σ : Type} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {a : σ → MatrixInProof} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : NeZeroFamZModCellData w sc Q ((a t').of_applyInProof h η)) (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) :
    ResidueFamilyEstimates.NeZeroSubmoduleZModData (cast (congrArg (fun u => NeZeroFamZModCellData w sc Q ((a u).of_applyInProof h η)) ht) ζ) := by
  subst ht
  exact hζ

theorem subringGt_18 {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] {q q₁ : ℕ} [NeZero q] [NeZero q₁] {a b : σ → MatrixInProof} {θ c : ℝ≥0}
    {D R o ν e lo U δ δ₁ subringInProof_5 neZeroSubring em : ℝ} (d : σ' ≃ σ)
    (s : NeZeroMatrixSubringBoxData w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ subringInProof_5 neZeroSubring em) :
    Nonempty (NeZeroMatrixSubringBoxData w sc h η σ' q q₁ (fun α => a (d α)) (fun α => b (d α)) θ c D R o ν e lo U δ δ₁ subringInProof_5 neZeroSubring
      em) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr d]
  have hb : SubmoduleCondition_3 (boxInProof_23 d q) := FamilyOperations.uniqueApplySymmApply _
  refine ⟨⟨comapSubmodule (boxInProof_23 d q) hb s.y, rationalPointComapSubmodule hb s.rat, ?_, ?_, ?_, ?_, comapSubmodule_4 hb s.mod⟩⟩
  · have h0 : 0 ≤ submoduleInProof_46 s.y := by
      unfold submoduleInProof_46
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold submoduleInProof_46
    split_ifs with hx
    · exact (submoduleIdentity_5 s.y _ (comapGt hb _ hx.choose_spec)).symm.le.trans s.filterLeB
    · exact h0.trans s.filterLeB
  · obtain ⟨ζ, hG, hN⟩ := s.isOpenMemTarget
    refine ⟨fun α => ζ (d α), fun α => hG (d α), fun X hX => ?_⟩
    have hfunImpl : (fun k : σ => (ζ (d (d.symm k))).toFamImpl) = fun k => (ζ k).toFamImpl := by
      funext k
      rw [d.apply_symm_apply]
    have h2 : (FamImpl.productSubmodules fun k : σ => (ζ (d (d.symm k))).toFamImpl).Y (fun o => boxInProof_23 d q (X o)) =
        (FamImpl.productSubmodules fun i : σ' => (ζ (d i)).toFamImpl).Y X :=
      PiCongrLeftMapUnivEquivTheory.famIdentity d (fun i => (ζ (d i)).toFamImpl) X hX
    rw [hfunImpl] at h2
    have h1 := hN (fun o => boxInProof_23 d q (X o)) (comapGt hb _ hX)
    rw [hcard]
    calc _ = dist (s.y.Y fun o => boxInProof_23 d q (X o))
          ((FamImpl.productSubmodules fun k : σ => (ζ k).toFamImpl).Y fun o => boxInProof_23 d q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ differentiableOnEqExp J'
    let J : ∀ k : σ, w.AtTopMeasureCondition sc (Q' (d.symm k)) ((a k).of_applyInProof h η) := fun k =>
      cast (congrArg (fun u => w.AtTopMeasureCondition sc (Q' (d.symm k)) ((a u).of_applyInProof h η)) (d.apply_symm_apply k))
        (J' (d.symm k))
    have hL := s.abv (fun k => Q' (d.symm k)) (fun k => hQ (d.symm k)) (fun k => differentiableOnEqExp (d.symm k)) J
    have hL2 := actComapSubmodule_2 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d) (boxInProof_23 d q)
      (act' := zMod_2) (fun _ _ => rfl) hL
    rw [hcard]
    refine actInProof_12 (fun A hA => ?_) hL2
    have hfunImpl : (fun k : σ => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl) = fun k => (J' (d.symm k)).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
      funext k
      exact castIdentity_9 (a := a) (d.apply_symm_apply k) (J' (d.symm k))
    show (FamImpl.productSubmodules fun k : σ => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d (A o)) = _
    rw [hfunImpl]
    exact PiCongrLeftMapUnivEquivTheory.famIdentity d (fun i => (J' i).toNeZeroSubmoduleZModDigitsData.toFamImpl) A hA
  · intro hGInProof hG'
    let ζ₁ : ∀ k : σ, NeZeroFamZModCellData w sc q₁ ((b k).of_applyInProof h η) := fun k =>
      cast (congrArg (fun u => NeZeroFamZModCellData w sc q₁ ((b u).of_applyInProof h η)) (d.apply_symm_apply k)) (hGInProof (d.symm k))
    have hG : ∀ k, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ₁ k) := fun k =>
      castGtOfApply (a := b) (d.apply_symm_apply k) (hGInProof (d.symm k)) (hG' (d.symm k))
    have hU := s.upper ζ₁ hG
    have hU2Impl := actComapSubmodule_2 (boxInProof_23 d q) (boxInProof_23 d q₁) (act' := zMod_2) (fun _ _ => rfl) hU
    rw [hcard]
    refine xInProof (fun X hX => ?_) hU2Impl
    have hfunImpl : (fun k : σ => (ζ₁ k).toFamImpl) = fun k => (hGInProof (d.symm k)).toFamImpl := by
      funext k
      exact castIdentity_55 (a := b) (d.apply_symm_apply k) (hGInProof (d.symm k))
    have h2 : (FamImpl.productSubmodules fun k : σ => (hGInProof (d.symm k)).toFamImpl).Y (fun o => boxInProof_23 d q₁ (X o)) =
        (FamImpl.productSubmodules fun i : σ' => (hGInProof i).toFamImpl).Y X :=
      PiCongrLeftMapUnivEquivTheory.famIdentity d (fun i => (hGInProof i).toFamImpl) X hX
    show θ • entropyFiltration w.A.toGaussianGeometry (fun o => boxInProof_23 d q₁ (X o)) ⊞₂
        c • (FamImpl.productSubmodules fun k : σ => (ζ₁ k).toFamImpl).Y (fun o => boxInProof_23 d q₁ (X o)) =
      θ • entropyFiltration w.A.toGaussianGeometry X ⊞₂ c • (FamImpl.productSubmodules fun α : σ' => (hGInProof α).toFamImpl).Y X
    rw [hfunImpl, h2, setoidKerGt]

end ArtinLSeries.RampProfiles.PiCongrLeftActTheory
