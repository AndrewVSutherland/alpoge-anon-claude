module
public import P.GaloisPrimeEstimates.ResidueCoordinates.Quantitative
public import P.GaloisReductionEstimates.RationalBoxSums.AddBound
public import P.GaloisPrimeEstimates.ResidueCoordinates.PowLeCard
public import P.GaloisPrimeEstimates.ResidueCoordinates.CardLeMatrix2
public import P.GaloisPrimeEstimates.ResidueCoordinates.SpanUnivLeCard
public import P.GaloisPrimeEstimates.ResidueCoordinates.LocBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field MulAddModSelfRightAddMulModSelfTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {lab : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → DepTauCardDepData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc lab (q α) (S α).of_applyInProof}
  {p : valuationSubringInProof L} {s : σ → ℝ} {cS : ℕ}

theorem zModEqX (ST : LabNeZeroOfApplyScData w sc g lab S hi q J p s cS)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (hW : w.algebraMapInProof ^ 10 ≤ sc.T)
    (π : 𝓞 L) (hValueEqZero_34 : p.1.ι π = 0) (hValueNeZero : π ≠ 0) (numberFieldHouse_2 : NumberField.house (π : L) ≤ sc.T)
    (numberFieldHouse_6 : NumberField.house ((π : L)⁻¹) ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, MixedSampleSpace → expIdentity w.D (ST.hLogBound_2 α)) (Yv : ∀ α, MixedSampleSpace → expIdentity w.D (ST.D α * ST.h ^ 2)),
      IsUniformLocal (fun ω α => (U α ω, Yv α ω)) →
      dist ((w.surjectiveIffValuation p).isUnitIffEval (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal) U ⊞₂
          w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv))
        ((w.surjectiveIffValuation p).isUnitIffEval (w.spanUniv_6 ST.lab_2 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - expIdentity_2 (w.linearIndependentMemSubmodule lab) (ST.hLogBound_2 α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv α ω))) ⊞₂
          w.spanUniv_6 ST.MatrixSuccCondition (fun α => (s α).toNNReal) Yv)) ≤ η)
    {carrierInProof_19 : σ → Type} [∀ α, Fintype (carrierInProof_19 α)] [∀ α, Nonempty (carrierInProof_19 α)]
    (X : MixedSampleSpace → ∀ α, expIdentity w.D (q α)) (Rx : MixedSampleSpace → ∀ α, carrierInProof_19 α) (G : MixedSampleSpace → ST.RedData) (hU : IsUniformLocal (pairVariables (pairVariables X Rx) G)) :
    ∃ (Y₀ : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α)) (X'' : MixedSampleSpace → ∀ α, expIdentity w.D (q α)),
      IsUniformLocal (pairVariables (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Y₀ ω α))) ∧
      ∑ α, s α * (rangeIoi sc.n (S α).of_applyInProof (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
            rangeIoi_2 sc.n (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.scInProof.e + quantitativeInProof_6 ST) +
            400 * ST.scInProof.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.scInProof.e + 20 * quantitativeInProof_6 ST)) -
          Fintype.card σ * (70 * ST.scInProof.e + 40 * quantitativeInProof_6 ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.surjectiveIffValuation p).b (w.spanUniv_2 J fun α ω => X ω α)
          ((w.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            spanUnivLab ST s₀ G)) := by
  classical
  have hI : ValuationSubringDistCondition w.toSubmoduleMaskElimMaskData := hxDistIdentity w.toSubmoduleMaskElimMaskData
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hcTImpl : w.algebraMapInProof ≤ sc.T := by
    rcases le_total w.algebraMapInProof 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num : (10 : ℕ) ≠ 0)).trans hW
  have hcImpl : w.algebraMapInProof ≤ ST.scInProof.T := by rw [ST.hMulIdentity.2.2.2.2]; linarith
  have hLogLePow_13 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
  let U : MixedSampleSpace → ∀ α, expIdentity w.D (ST.hLogBound_2 α) := fun ω => (G ω).1
  let V₀ : MixedSampleSpace → ∀ _ : σ, expIdentity w.D (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : MixedSampleSpace → ∀ _ : σ, expIdentity w.D ST.h := fun ω => (G ω).2.2.1
  let Lt : MixedSampleSpace → ∀ α, expIdentity w.D (ST.D α) := fun ω => (G ω).2.2.2
  have hG : pairVariables U (pairVariables V₀ (pairVariables H Lt)) = G := rfl
  have hU' : IsUniformLocal (pairVariables (pairVariables X Rx) (pairVariables U (pairVariables V₀ (pairVariables H Lt)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, hv2Impl, hOneIdentity_14, hPowEqAlgebraMap, hPowEqInvMulCancel_2, hValuationEqOne_2, hMvPolynomialIdentity_29, hPowEqOneLePow_6, hPowEqOneLePow_12, valLt_2, hLocEqZ, hLocEqU, hLocGt_2, hYBound_2⟩ :=
    existsSubmoduleExpIdentity_3 (w.linearIndependentMemSubmodule lab) q ST.hLogBound_2 (fun _ => ST.h) ST.D (fun _ => π) X Rx U V₀ H Lt hU'
  refine ⟨Y₀, submoduleZMod_65 (w.linearIndependentMemSubmodule lab) q ST.hLogBound_2 (fun _ => ST.h) ST.D (fun _ => π)
    (submoduleZMod_42 (w.linearIndependentMemSubmodule lab) q ST.hLogBound_2 (fun _ => ST.h) ST.D (fun _ => π) X U (submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀))
      U V₀, ?_, hPowEqOneLePow_6, ?_⟩
  · rw [← hG]; exact hPowEqOneLePow_12
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let Yv := submoduleZMod_37 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := submoduleZMod_42 (w.linearIndependentMemSubmodule lab) q ST.hLogBound_2 (fun _ => ST.h) ST.D (fun _ => π) X U Yv
    let W := submoduleZMod_46 (fun _ => ST.h) ST.D H Lt Y₀
    let U0Impl : ∀ α, MixedSampleSpace → expIdentity w.D (ST.hLogBound_2 α) := fun α ω =>
      U ω α - expIdentity_2 (w.linearIndependentMemSubmodule lab) (ST.hLogBound_2 α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (Yv ω α))
    let toFunFinsupp := w.spanUniv_6 ST.lab_2 s' (fun α ω => U ω α)
    let e₀ := w.spanUniv_6 ST.lab_2 s' U0Impl
    let spanUniv_34 := w.spanUniv_6 ST.MatrixSuccCondition s' (fun α ω => Yv ω α)
    let spanUnivSubmoduleZMod_2 := w.spanUniv_6 ST.MatrixSuccCondition s' (fun α ω => submoduleZMod_49 (fun _ => ST.h) ST.D Yv W ω α)
    let spanUnivSubmoduleZMod := w.spanUniv_6 ST.MatrixSuccCondition s' (fun α ω => submoduleZMod_43 ST V₀ H Lt ω α)
    let κ : (∀ α, expIdentity w.D (ST.hLogBound_2 α)) × (∀ α, expIdentity w.D (ST.D α * ST.h ^ 2)) → (∀ α, expIdentity w.D (q α)) :=
      fun uy α => expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (lieLeNorm (w.linearIndependentMemSubmodule lab) (uy.1 α)) -
        expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (π * lieLeNorm (w.linearIndependentMemSubmodule lab) (uy.2 α))
    let κ' : ST.RedData → (∀ α, expIdentity w.D (q α)) :=
      fun gg α => expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (lieLeNorm (w.linearIndependentMemSubmodule lab) (gg.1 α)) -
        expIdentity_2 (w.linearIndependentMemSubmodule lab) (q α) (π * (ST.D α • lieLeNorm (w.linearIndependentMemSubmodule lab) (gg.2.1 α)))
    let m : (MixedSampleSpace → ∀ α, expIdentity w.D (q α)) → w.W.M.F := fun E => normLeBoundedContinuousFunction w.W (fun α ω => E ω α) s'
    let castAddInProof : (MixedSampleSpace → ∀ α, expIdentity w.D (q α)) → w.W.M.F := fun E => w.spanUniv_2 J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, Yv ω)) = X := by
      funext ω α
      have := hMvPolynomialIdentity_29 ω α
      simp only [Pi.add_apply, κ]
      rw [this]; abel
    have hAevalEqPow : ∀ X' : ∀ α, MixedSampleSpace → expIdentity w.D (q α), w.spanUniv_2 J X' = w.spanUniv_6 J (fun _ => 1) X' := fun X' => by
      simp only [PairMemDomUpperData.spanUniv_2, PairMemDomUpperData.spanUniv_6, one_smul]
    have hBj : Eqv castAddInProof := by
      intro g E hE
      simp only [castAddInProof, hAevalEqPow]
      exact w.zModGtSpanUniv J _ g E hE
    have castAddInProof_8 : ∀ E, IsUniformLocal E → IsPolarToInvariants (castAddInProof E) := fun E hE => by
      simp only [castAddInProof, hAevalEqPow]
      exact w.spanUnivEqZero J _ hE
    have hXInProof_15 : IsUniformLocal G := ExportDependsOnTheory.submoduleHASubmodule hU
    have hX : IsUniformLocal X := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleSubmoduleHA hU)
    have hByIdentity_149 : IsUniformLocal U := by
      have h' : IsUniformLocal (pairVariables U (pairVariables V₀ (pairVariables H Lt))) := by rw [hG]; exact hXInProof_15
      exact ExportDependsOnTheory.submoduleSubmoduleHA h'
    have hXInProof_16 : IsUniformLocal Yv := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule (ExportDependsOnTheory.submoduleHASubmodule hOneIdentity_14))
    have hSubmoduleZModEqBy : IsUniformLocal (submoduleZMod_49 (fun _ => ST.h) ST.D Yv W) := by
      rw [← hYBound_2]; exact hXInProof_16.locInProof valLt_2
    obtain ⟨hn1, hn2, hn3, hLeTransIdentity, hPowEqLeTrans_12⟩ := powLeCard_3 ST hLogLePow_13 numberFieldHouse_2 hW
    obtain ⟨hSubmoduleZMod_12, hSubmoduleZMod_14, hSubmoduleZMod_10, hSubmoduleZMod_13, hSubmoduleZMod_11⟩ := submoduleZMod_68 ST hLogLePow_13 numberFieldHouse_2 hW X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨hCardBound_28, hPeriodicIdentity_3⟩ := cardBound_55 ST X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨hLocBound, hLocBound_2⟩ := locBound ST (π := π) X Rx U V₀ H Lt Y₀ hv1 valLt_2 hLocEqZ hLocEqU hLocGt_2 hYBound_2
    have hXInProof_13 : IsUniformLocal (fun ω α => U0Impl α ω) := hSubmoduleZMod_14
    have hSubmoduleZModIdentity_6 : IsUniformLocal (submoduleZMod_43 ST V₀ H Lt) := hCardBound_28
    have topInProof_68 : IsUniformLocal (pairVariables Z (pairVariables G Y₀)) := by rw [← hG]; exact hv2Impl
    have hZU : IsUniformLocal (pairVariables Z (pairVariables U (pairVariables Yv W))) := hOneIdentity_14
    have topInProof_66 : IsDeterminedBy U G := by rw [← hG]; exact hPowEqAlgebraMap
    have topInProof_64 : IsDeterminedBy Yv (pairVariables G Y₀) := by rw [← hG]; exact hPowEqInvMulCancel_2
    have hWfImpl : IsDeterminedBy W (pairVariables G Y₀) := by rw [← hG]; exact hValuationEqOne_2
    have heU : IsFixedByStabilizer U toFunFinsupp := w.submoduleMatrixGtSpanUniv ST.lab_2 s' hByIdentity_149
    have he₀ : IsFixedByStabilizer (pairVariables U Yv) e₀ := by
      refine (w.submoduleMatrixGtSpanUniv ST.lab_2 s' hXInProof_13).mono ?_
      intro ω ω' h
      have h1 : U ω = U ω' := (Prod.ext_iff.1 h).1
      have h2 : Yv ω = Yv ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [U0Impl, h1, h2]
    have submoduleMatrix_221 : IsFixedByStabilizer Yv spanUniv_34 := w.submoduleMatrixGtSpanUniv ST.MatrixSuccCondition s' hXInProof_16
    have submoduleMatrix_220 : IsFixedByStabilizer (pairVariables Yv W) spanUnivSubmoduleZMod_2 := by
      refine (w.submoduleMatrixGtSpanUniv ST.MatrixSuccCondition s' hSubmoduleZModEqBy).mono ?_
      intro ω ω' h
      have h1 : Yv ω = Yv ω' := congrArg Prod.fst h
      have h2 : W ω = W ω' := congrArg Prod.snd h
      funext α j
      change Yv ω α j + (((W ω α j).val : ℕ) : ZMod _) = Yv ω' α j + (((W ω' α j).val : ℕ) : ZMod _)
      rw [h1, h2]
    have submoduleMatrix_222 : IsFixedByStabilizer G spanUnivSubmoduleZMod := by
      refine (w.submoduleMatrixGtSpanUniv ST.MatrixSuccCondition s' hSubmoduleZModIdentity_6).mono ?_
      intro ω ω' h
      funext α
      show submoduleZMod_43 ST V₀ H Lt ω α = submoduleZMod_43 ST V₀ H Lt ω' α
      have e : ∀ o, submoduleZMod_43 ST V₀ H Lt o =
          submoduleZMod_43 ST (fun _ => (G o).2.1) (fun _ => (G o).2.2.1) (fun _ => (G o).2.2.2) ω := fun o => rfl
      rw [e ω, e ω', h]
    have hValueEqZero_39 : IsPolarToInvariants toFunFinsupp := w.spanUnivEqZero ST.lab_2 s' hByIdentity_149
    have hValueNonneg_51 : IsPolarToInvariants e₀ := w.spanUnivEqZero ST.lab_2 s' hXInProof_13
    have hValueEqZero_45 : IsPolarToInvariants spanUniv_34 := w.spanUnivEqZero ST.MatrixSuccCondition s' hXInProof_16
    have hValueEqZero_40 : IsPolarToInvariants spanUnivSubmoduleZMod_2 := w.spanUnivEqZero ST.MatrixSuccCondition s' hSubmoduleZModEqBy
    have hValueEqZero_41 : IsPolarToInvariants spanUnivSubmoduleZMod := w.spanUnivEqZero ST.MatrixSuccCondition s' hSubmoduleZModIdentity_6
    have valuationCondition_93 : valLt_2 • spanUniv_34 = spanUnivSubmoduleZMod_2 := by
      have := w.zModGtSpanUniv ST.MatrixSuccCondition s' valLt_2 Yv hXInProof_16
      exact this.trans (by rw [hYBound_2])
    have existsCongr : dist ((w.surjectiveIffValuation p).isUnitIffEval (toFunFinsupp ⊞₂ spanUniv_34)) ((w.surjectiveIffValuation p).isUnitIffEval (e₀ ⊞₂ spanUniv_34)) ≤ η := by
      have hXInProof_7 : IsUniformLocal (pairVariables U (pairVariables Yv W)) := ExportDependsOnTheory.submoduleHASubmodule hOneIdentity_14
      obtain ⟨extInProof, hYW, hIndepIff_3⟩ := indepIff.1 hXInProof_7
      obtain ⟨hHahnSeriesIdentity, -, -⟩ := indepIff.1 hYW
      have hUY : IsUniformLocal (pairVariables U Yv) :=
        indepIff.2 ⟨extInProof, hHahnSeriesIdentity, hIndepIff_3.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule U) (ExportDependsOnTheory.submoduleInjective Yv W)⟩
      let e : (∀ α, expIdentity w.D (ST.hLogBound_2 α)) × (∀ α, expIdentity w.D (ST.D α * ST.h ^ 2)) ≃
          ∀ α, expIdentity w.D (ST.hLogBound_2 α) × expIdentity w.D (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => Yv ω α) (ExportDependsOnTheory.submoduleIndep hUY e)
    have hT : ST.scInProof.T = 2 * sc.T := ST.hMulIdentity.2.2.2.2
    have hSymplecticGroupMembership : (∑ α, s α * rangeIoi sc.n (S α).of_applyInProof (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.scInProof.e + quantitativeInProof_6 ST))) ≤
        conePairing (castAddInProof fun ω => Z ω + κ (U ω, Yv ω)) ((e₀ ⊞₂ spanUniv_34) ⊞₂ m Z) := by
      have hpg := w.cardLeMatrix_4 ST.labOfApply hcImpl ST.lab_2 ST.MatrixSuccCondition hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) U0Impl
        (fun α ω => Yv ω α) hSubmoduleZMod_12 hSubmoduleZMod_10 hSubmoduleZMod_13 hn1 hSubmoduleZMod_11
      have e2 : castAddInProof (fun ω => Z ω + κ (U ω, Yv ω)) = w.spanUniv_2 ST.labOfApply (fun α ω => X ω α) := by
        rw [hXκ]; simp only [castAddInProof, PairMemDomUpperData.spanUniv_2, ST.sumIdentity_23]
      rw [e2]
      have hn : ST.scInProof.n = sc.n := ST.hMulIdentity.2.1
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.hValuePos.le (by linarith)).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * rangeIoi ST.scInProof.n (S α).of_applyInProof
            (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) =
          ∑ α, s α * rangeIoi sc.n (S α).of_applyInProof (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [quantitativeInProof_6]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (castAddInProof (moveVar valLt_2 fun ω => Z ω + κ (U ω, Yv ω)) ⊞₂ entropyFiltration w.W W)
        (castAddInProof (fun ω => Z ω + κ (U ω, Yv ω)) ⊞₂ entropyFiltration w.W W) ≤
        Fintype.card σ * (70 * ST.scInProof.e + 40 * quantitativeInProof_6 ST) := by
      have hIndepIffIdentity : ∀ α, IsUniformLocal (fun ω => moveVar valLt_2 X ω α) := (iffCardSubmoduleIndep.1 (hX.locInProof valLt_2)).1
      have hps := w.distLeCard_5 ST.labOfApply hcImpl (fun α ω => X ω α) (fun α ω => moveVar valLt_2 X ω α) (fun α ω => W ω α) hLeTransIdentity
        hLocBound hIndepIffIdentity (fun α d => -(π * lieLeNorm (w.linearIndependentMemSubmodule lab) d)) hn1 hPowEqLeTrans_12 (fun α => (hLocBound_2 α).trans hn2)
      have e1 : castAddInProof (moveVar valLt_2 fun ω => Z ω + κ (U ω, Yv ω)) = w.spanUniv_2 ST.labOfApply (fun α ω => moveVar valLt_2 X ω α) := by
        rw [hXκ]; simp only [castAddInProof, PairMemDomUpperData.spanUniv_2, ST.sumIdentity_23]
      have e2 : castAddInProof (fun ω => Z ω + κ (U ω, Yv ω)) = w.spanUniv_2 ST.labOfApply (fun α ω => X ω α) := by
        rw [hXκ]; simp only [castAddInProof, PairMemDomUpperData.spanUniv_2, ST.sumIdentity_23]
      rw [e1, e2]
      exact hps
    have ho' : dist spanUnivSubmoduleZMod_2 spanUnivSubmoduleZMod ≤ Fintype.card σ * s₀ * (20 * ST.scInProof.e + 20 * quantitativeInProof_6 ST) :=
      w.distLeCard_6 ST.MatrixSuccCondition hcImpl hs'₀ (fun α ω => submoduleZMod_49 (fun _ => ST.h) ST.D Yv W ω α)
        (fun α ω => submoduleZMod_43 ST V₀ H Lt ω α) (iffCardSubmoduleIndep.1 hSubmoduleZModEqBy).1 (iffCardSubmoduleIndep.1 hSubmoduleZModIdentity_6).1 hn1
        (fun α => (hPeriodicIdentity_3 α).trans hn3)
    have hMatrixBound_11 : ∀ B : FamElimInrDepNilData, B.Is W → -(∑ α, s α * rangeIoi_2 sc.n
        (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.scInProof.e * sc.T ^ 2)) ≤ conePairing spanUnivSubmoduleZMod_2 (B.existsCharZeroIsAlgClosed w.W) :=
      fun B hB => cardLeMatrix_6 ST hσ hs hs₀ hq hz _ (iffCardSubmoduleIndep.1 hSubmoduleZModEqBy).1 W B hB
    have hLamBound_3 : radius ((toFunFinsupp ⊞₂ spanUnivSubmoduleZMod_2) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      spanUnivLeCard_2 ST xInProof_13 hf hP hσ hs hs₀ realInProof_68 hq hz (fun α ω => U ω α) hByIdentity_149
        (fun α ω => submoduleZMod_49 (fun _ => ST.h) ST.D Yv W ω α) hSubmoduleZModEqBy Z (ExportDependsOnTheory.submoduleSubmoduleHA hZU)
    have key := addBound_95 hI p m (zModGt_2 s') (zModGt_5 hs'₀) (fun E hE => cardZModLocGt s' hE) castAddInProof hBj castAddInProof_8
      Z G Y₀ U Yv W topInProof_68 hZU topInProof_66 topInProof_64 hWfImpl heU he₀ submoduleMatrix_221 submoduleMatrix_220 submoduleMatrix_222 hValueEqZero_39 hValueNonneg_51 hValueEqZero_45 hValueEqZero_40 hValueEqZero_41 κ κ' valLt_2 hLocEqZ hLocEqU
      hLocGt_2 valuationCondition_93 existsCongr hSymplecticGroupMembership ho ho' hMatrixBound_11 hLamBound_3
    have hB : castAddInProof (fun ω => Z ω + κ (U ω, Yv ω)) = w.spanUniv_2 J fun α ω => X ω α := by
      simp only [castAddInProof]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = normLeBoundedContinuousFunction w.W (fun α ω => submoduleZMod_65 (w.linearIndependentMemSubmodule lab) q ST.hLogBound_2 (fun _ => ST.h)
        ST.D (fun _ => π) Z U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', submoduleZMod_65]; abel
    have hR : (toFunFinsupp ⊞₂ spanUnivSubmoduleZMod) ⊞₂ s₀ • entropyFiltration w.W G = spanUnivLab ST s₀ G := rfl
    rw [hB, hM, hR] at key
    have hN : radius (w.spanUniv_2 J fun α ω => X ω α) ≤ 3 * sc.T :=
      spanUnivLeMul ST xInProof_13 hf hP hσ hs hs₀ realInProof_68 hq hz (fun α ω => X ω α) hX
    have hValueNonneg_21 : 0 ≤ η := dist_nonneg.trans existsCongr
    have hΦ : 0 ≤ quantitativeInProof_6 ST := Real.sqrt_nonneg _
    have he'' : 0 < ST.scInProof.e := ST.scInProof.valuePos
    have hCardIdentity_61 : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (20 * ST.scInProof.e + 20 * quantitativeInProof_6 ST) := by positivity
    have hCardBound_15 : radius (w.spanUniv_2 J fun α ω => X ω α) * (η + Fintype.card σ * s₀ * (20 * ST.scInProof.e + 20 * quantitativeInProof_6 ST)) ≤
        3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.scInProof.e + 20 * quantitativeInProof_6 ST)) :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    have hsum : ∑ α, s α * (rangeIoi sc.n (S α).of_applyInProof (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          rangeIoi_2 sc.n (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) =
        ∑ α, s α * rangeIoi sc.n (S α).of_applyInProof (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          ∑ α, s α * rangeIoi_2 sc.n (rangeFinDet g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, hCardBound_15]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
