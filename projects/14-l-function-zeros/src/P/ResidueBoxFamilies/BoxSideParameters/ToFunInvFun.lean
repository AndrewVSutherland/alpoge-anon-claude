module
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ActPiCongrLeft

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NSideTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem hcardSqrtGt {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ' ≃ σ) {g : σ → ℤ → ℕ} {q : ℕ} [NeZero q] {D R o ε lo U δ : ℝ}
    (S : NeZeroMvPolynomialMatrixBoxData w sc h η σ g q D R o ε lo U δ) :
    Nonempty (NeZeroMvPolynomialMatrixBoxData w sc h η σ' (fun α => g (e α)) q D R o ε lo U δ) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr e]
  have hb : SubmoduleCondition_3 (PiCongrLeftActTheory.boxInProof_23 e q) := FamilyOperations.uniqueApplySymmApply _
  refine ⟨⟨⟨fun α => S.st.ζ (e α), fun α => S.st.good (e α), comapSubmodule (PiCongrLeftActTheory.boxInProof_23 e q) hb S.st.y,
    rationalPointComapSubmodule hb S.st.rat, ?_⟩, ?_⟩⟩
  · intro X hX
    have h2 : (FamImpl.productSubmodules fun k : σ => (S.st.ζ (e (e.symm k))).toFamImpl).Y (fun o => PiCongrLeftActTheory.boxInProof_23 e q (X o)) =
        (FamImpl.productSubmodules fun i : σ' => (S.st.ζ (e i)).toFamImpl).Y X :=
      PiCongrLeftMapUnivEquivTheory.famIdentity e (fun i => (S.st.ζ (e i)).toFamImpl) X hX
    have hfunImpl : (fun k : σ => (S.st.ζ (e (e.symm k))).toFamImpl) = fun k => (S.st.ζ k).toFamImpl := by
      funext k
      rw [e.apply_symm_apply]
    rw [hfunImpl] at h2
    have h1 := S.st.isOpenMemTarget (fun o => PiCongrLeftActTheory.boxInProof_23 e q (X o)) (comapGt hb _ hX)
    rw [hcard]
    calc _ = dist (S.st.y.Y fun o => PiCongrLeftActTheory.boxInProof_23 e q (X o))
          ((FamImpl.productSubmodules fun k : σ => (S.st.ζ k).toFamImpl).Y fun o => PiCongrLeftActTheory.boxInProof_23 e q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ differentiableOnEqExp J'
    let J : ∀ k : σ, w.AtTopMeasureCondition sc (Q' (e.symm k)) ((MatrixInProof.matrixInProof_42 (g k)).of_applyInProof h η) := fun k =>
      cast (congrArg (fun u => w.AtTopMeasureCondition sc (Q' (e.symm k)) ((MatrixInProof.matrixInProof_42 (g u)).of_applyInProof h η)) (e.apply_symm_apply k))
        (J' (e.symm k))
    have hL := S.abv (fun k => Q' (e.symm k)) (fun k => hQ (e.symm k)) (fun k => differentiableOnEqExp (e.symm k)) J
    have hL2 := PiCongrLeftActTheory.actComapSubmodule_2 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e) (PiCongrLeftActTheory.boxInProof_23 e q)
      (act' := zMod_2) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine PiCongrLeftActTheory.actInProof_12 (fun A hA => ?_) hL2
    have hfunImpl : (fun k : σ => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl) = fun k => (J' (e.symm k)).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
      funext k
      exact PiCongrLeftActTheory.castIdentity_9 (a := fun u => MatrixInProof.matrixInProof_42 (g u)) (e.apply_symm_apply k) (J' (e.symm k))
    show (FamImpl.productSubmodules fun k : σ => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e (A o)) = _
    rw [hfunImpl]
    exact PiCongrLeftMapUnivEquivTheory.famIdentity e (fun i => (J' i).toNeZeroSubmoduleZModDigitsData.toFamImpl) A hA

def toFunInvFun_26 {Φ Φ' : Type} (e : Φ' ≃ Φ) (r : ℕ) : Φ' × Fin (r + 1) ≃ Φ × Fin (r + 1) where
  toFun α := (e α.1, α.2)
  invFun α := (e.symm α.1, α.2)
  left_inv α := by simp
  right_inv α := by simp

theorem ofApplyGtFam {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ Φ' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype Φ']
    [DecidableEq Φ'] (e : Φ' ≃ Φ) {q q₁ : ℕ} [NeZero q] [NeZero q₁] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ em : ℝ} (I : NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ em) :
    ∃ I' : NeZeroMatrixToNNRealData w sc h η β r Φ' q q₁ (fun α => finiteIndexInProof_18 (e α.1, α.2)) k₀ D R o ν lo U δ δ₁ S Λ em,
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), NeZeroFamZModCellData w sc q ((finiteIndexInProof_18 α).of_applyInProof h η)) (e' : ℝ),
        CondSuccCondition I.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) e' →
          CondSuccCondition I'.y (FamImpl.productSubmodules fun α : Φ' × Fin (r + 1) => (ζ (e α.1, α.2)).toFamImpl) e' := by
  have hcard : Real.sqrt (Fintype.card (Φ' × Fin (r + 1))) = Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Fintype.card_congr (toFunInvFun_26 e r)]
  have hb : SubmoduleCondition_3 (PiCongrLeftActTheory.boxInProof_23 (toFunInvFun_26 e r) q) := FamilyOperations.uniqueApplySymmApply _
  refine ⟨⟨fun α j k => I.hAddBound_3 (e α.1, α.2) j k, fun α j k => I.hLe_24 (e α.1, α.2) j k,
    fun α j k hk => I.hValueEqZero_3 (e α.1, α.2) j k hk, fun α j k hk => I.hSubringIdentityIdentity (e α.1, α.2) j k hk,
    comapSubmodule (PiCongrLeftActTheory.boxInProof_23 (toFunInvFun_26 e r) q) hb I.y, rationalPointComapSubmodule hb I.rat, ?_, ?_, ?_, comapSubmodule_4 hb I.mod,
    I.hPowLeQ⟩, ?_⟩
  · have h0 : 0 ≤ submoduleInProof_46 I.y := by
      unfold submoduleInProof_46
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold submoduleInProof_46
    split_ifs with hx
    · exact (submoduleIdentity_5 I.y _ (comapGt hb _ hx.choose_spec)).symm.le.trans I.filterLeB
    · exact h0.trans I.filterLeB
  · intro Q' _ hQ differentiableOnEqExp J'
    let J : ∀ k : Φ × Fin (r + 1), w.AtTopMeasureCondition sc (Q' ((toFunInvFun_26 e r).symm k)) ((finiteIndexInProof_18 k).of_applyInProof h η) := fun k =>
      cast (congrArg (fun u => w.AtTopMeasureCondition sc (Q' ((toFunInvFun_26 e r).symm k)) ((finiteIndexInProof_18 u).of_applyInProof h η))
        ((toFunInvFun_26 e r).apply_symm_apply k)) (J' ((toFunInvFun_26 e r).symm k))
    have hL := I.abv (fun k => Q' ((toFunInvFun_26 e r).symm k)) (fun k => hQ ((toFunInvFun_26 e r).symm k))
      (fun k => differentiableOnEqExp ((toFunInvFun_26 e r).symm k)) J
    have hL2 := PiCongrLeftActTheory.actComapSubmodule_2 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (toFunInvFun_26 e r))
      (PiCongrLeftActTheory.boxInProof_23 (toFunInvFun_26 e r) q) (act' := zMod_2) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine PiCongrLeftActTheory.actInProof_12 (fun A hA => ?_) hL2
    have hfunImpl : (fun k : Φ × Fin (r + 1) => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl) =
        fun k => (J' ((toFunInvFun_26 e r).symm k)).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
      funext k
      exact PiCongrLeftActTheory.castIdentity_9 (a := finiteIndexInProof_18) ((toFunInvFun_26 e r).apply_symm_apply k) (J' ((toFunInvFun_26 e r).symm k))
    show (FamImpl.productSubmodules fun k : Φ × Fin (r + 1) => (J k).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (toFunInvFun_26 e r) (A o)) = _
    rw [hfunImpl]
    exact PiCongrLeftMapUnivEquivTheory.famIdentity (toFunInvFun_26 e r) (fun i => (J' i).toNeZeroSubmoduleZModDigitsData.toFamImpl) A hA
  · intro hGInProof hG'
    have hU := I.upper (fun k => hGInProof ((toFunInvFun_26 e r).symm k)) (fun k => hG' ((toFunInvFun_26 e r).symm k))
    have hU2Impl := PiCongrLeftActTheory.actComapSubmodule_2 (PiCongrLeftActTheory.boxInProof_23 (toFunInvFun_26 e r) q) (PiCongrLeftActTheory.boxInProof_23 (toFunInvFun_26 e r) q₁)
      (act' := zMod_2) (fun _ _ => rfl) hU
    rw [← hcard] at hU2Impl
    refine PiCongrLeftActTheory.xInProof (fun X hX => ?_) hU2Impl
    exact PiCongrLeftMapUnivEquivTheory.famIdentity (toFunInvFun_26 e r) (fun i => (hGInProof i).toFamImpl) X hX
  · intro ζ e' hN X hX
    have h2 : (FamImpl.productSubmodules fun k => (ζ ((toFunInvFun_26 e r) ((toFunInvFun_26 e r).symm k))).toFamImpl).Y
        (fun o => PiCongrLeftActTheory.boxInProof_23 (toFunInvFun_26 e r) q (X o)) =
        (FamImpl.productSubmodules fun i => (ζ (toFunInvFun_26 e r i)).toFamImpl).Y X :=
      PiCongrLeftMapUnivEquivTheory.famIdentity (toFunInvFun_26 e r) (fun i => (ζ (toFunInvFun_26 e r i)).toFamImpl) X hX
    have hfunImpl : (fun k => (ζ ((toFunInvFun_26 e r) ((toFunInvFun_26 e r).symm k))).toFamImpl) =
        fun k => (ζ k).toFamImpl := by
      funext k
      rw [(toFunInvFun_26 e r).apply_symm_apply]
    rw [hfunImpl] at h2
    have h1 := hN (fun o => PiCongrLeftActTheory.boxInProof_23 (toFunInvFun_26 e r) q (X o)) (comapGt hb _ hX)
    calc _ = dist (I.y.Y fun o => PiCongrLeftActTheory.boxInProof_23 (toFunInvFun_26 e r) q (X o))
          ((FamImpl.productSubmodules fun k => (ζ k).toFamImpl).Y fun o => PiCongrLeftActTheory.boxInProof_23 (toFunInvFun_26 e r) q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1

end ArtinLSeries.RampProfiles.NSideTheory

