module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
import P.LogMeasureWeights.LatticeResidueCounting.DistLeMul
import P.GaloisReductionEstimates.EquivariantFamilies.DistLeLog
import P.GaloisReductionEstimates.UniformModularVariables.LastHlast
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.HCValAddOfLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem submoduleMatrix_153 {Θ Λ : Type} {Y : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Λ} (h : IsDeterminedBy Y Z) {u : w.A.M.F}
    (hu : IsFixedByStabilizer Y u) : IsFixedByStabilizer Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

private theorem univLeQ {A : MixedSampleSpace → ∀ α, ZMod (q' α)} {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {D : MixedSampleSpace → ∀ α, ZMod (q'' α)} (hA : IsUniformLocal A) (hI : Indep A D) :
    (eventProbability fun ω => ∃ α ∈ (Finset.univ : Finset σ), q' α ≤ (A ω α).val + (D ω α).val) ≤
      ∑ α, (q'' α : ℝ) / q' α := by
  refine (ZeroFreeHalfPlane.sumBound_3 Finset.univ
    (fun α ω => q' α ≤ (A ω α).val + (D ω α).val)).trans (Finset.sum_le_sum fun α _ => ?_)
  have hPowEqDrop : IsUniformLocal fun ω => A ω α := ((iffCardSubmoduleIndep (E := fun α ω => A ω α)).1 hA).1 α
  have hIndepEqMono_2 : Indep (fun ω => A ω α) (fun ω => ((D ω α).val : ℤ)) :=
    hI.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by rw [h])
  have hV : ∀ ω, |((((D ω α).val : ℤ)) : ℝ)| ≤ (q'' α : ℝ) := by
    intro ω
    have := ZMod.val_lt (D ω α)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hω => ?_) (submoduleZModLePow hPowEqDrop hIndepEqMono_2 hV)
  intro heq
  simp only [lieLeNorm, mvPolynomialPolynomial_2] at heq
  have h1 := ZMod.val_lt (A ω α + (((D ω α).val : ℤ) : ZMod (q' α)))
  omega

private theorem distLeMul_92 {Γ Δ : Type} [Fintype Γ] {D : MixedSampleSpace → Δ} {C₁ C₂ : MixedSampleSpace → Γ} (hD : Loc D)
    (h₁ : Loc C₁) (h₂ : Loc C₂) {τ h : ℝ} (hτ : 0 ≤ τ) (hpr : (eventProbability fun o => C₁ o ≠ C₂ o) ≤ τ)
    (hh : Real.log (Fintype.card Γ) ≤ h) :
    dist (entropyFiltration w.A.toGaussianGeometry (pairVariables D C₁)) (entropyFiltration w.A.toGaussianGeometry (pairVariables D C₂)) ≤ 2 * toFunToLex τ h := by
  have dependsOnInProof_15 : Loc (pairVariables D C₁) := AbsSubLeExpectEqSumDivCardTheory.locGt hD h₁ Prod.mk
  have hZNotMemLattice : Loc (pairVariables D C₂) := AbsSubLeExpectEqSumDivCardTheory.locGt hD h₂ Prod.mk
  have hP : Loc (pairVariables (pairVariables D C₁) (pairVariables D C₂)) := AbsSubLeExpectEqSumDivCardTheory.locGt dependsOnInProof_15 hZNotMemLattice Prod.mk
  have e1 : H (pairVariables (pairVariables D C₁) (pairVariables D C₂)) = H (pairVariables C₁ (pairVariables D C₂)) :=
    leAntisymmEq_4 hP (AbsSubLeExpectEqSumDivCardTheory.locGt h₁ hZNotMemLattice Prod.mk)
      (fun ω ω' he => by
        simp only [pairVariables, Prod.mk.injEq] at he ⊢
        exact ⟨⟨he.2.1, he.1⟩, he.2⟩)
      (fun ω ω' he => by
        simp only [pairVariables, Prod.mk.injEq] at he ⊢
        exact ⟨he.1.2, he.2⟩)
  have e2 : H (pairVariables (pairVariables D C₁) (pairVariables D C₂)) = H (pairVariables C₂ (pairVariables D C₁)) :=
    leAntisymmEq_4 hP (AbsSubLeExpectEqSumDivCardTheory.locGt h₂ dependsOnInProof_15 Prod.mk)
      (fun ω ω' he => by
        simp only [pairVariables, Prod.mk.injEq] at he ⊢
        exact ⟨he.2, ⟨he.2.1, he.1⟩⟩)
      (fun ω ω' he => by
        simp only [pairVariables, Prod.mk.injEq] at he ⊢
        exact ⟨he.2.2, he.1⟩)
  have differentiableOnEqExp : Real.log ((Finset.univ : Finset Γ).card : ℝ) ≤ h := by rw [Finset.card_univ]; exact hh
  have k1Impl := subLePow h₁ hZNotMemLattice Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ hpr differentiableOnEqExp
  have hpr' : (eventProbability fun o => C₂ o ≠ C₁ o) ≤ τ := by
    simpa only [ne_comm] using hpr
  have k2Impl := subLePow h₂ dependsOnInProof_15 Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ hpr' differentiableOnEqExp
  rw [← e1] at k1Impl
  rw [← e2] at k2Impl
  have hk0Impl : 0 ≤ toFunToLex τ h := Real.sqrt_nonneg _
  have s1 : √(H (pairVariables (pairVariables D C₁) (pairVariables D C₂)) - H (pairVariables D C₂)) ≤ toFunToLex τ h :=
    (Real.sqrt_le_sqrt k1Impl).trans_eq (Real.sqrt_sq hk0Impl)
  have s2 : √(H (pairVariables (pairVariables D C₁) (pairVariables D C₂)) - H (pairVariables D C₁)) ≤ toFunToLex τ h :=
    (Real.sqrt_le_sqrt k2Impl).trans_eq (Real.sqrt_sq hk0Impl)
  have hd := dist_entropyFiltration_le_sqrt_condEntropy_add (W := w.A.toGaussianGeometry) dependsOnInProof_15 hZNotMemLattice
  linarith

theorem zModGtRestrict (ρ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => zMod_2 a d) (restrictImpl ρ q' y)
      (FamImpl.productSubmodules fun α => (FamImpl.filterLocal ρ : FamImpl w (ZMod (q'' α))))
      (2 * ρ * toFunToLex (∑ α, (q'' α : ℝ) / q' α) S) := by
  classical
  refine ⟨fun d => ⟨fun a a' he => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod (q' α)), ?_⟩⟩,
    fun A D qInProof_11 => ?_⟩
  · have := congrFun he α
    simp only [zMod_2] at this
    exact add_right_cancel this
  · funext α
    simp [zMod_2]
  obtain ⟨hYMembership, hValuationEqOne, hIndepIff_67⟩ := indepIff.1 qInProof_11
  obtain ⟨C, hCuImpl, indepInProof_40⟩ := isRatLeSqrt (∀ α, ZMod (q α)) qInProof_11.1
  have hT : IsUniformLocal fun o => (C o, (A o, D o)) := indepIff.2 ⟨hCuImpl, qInProof_11, indepInProof_40⟩
  let e1 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun r => (r.1.2, (r.1.1, r.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have coefficientNormInProof : IsUniformLocal fun o => ((A o, C o), D o) := ExportDependsOnTheory.submoduleIndep hT e1
  obtain ⟨hAC, -, hIndepIffCoefficientNorm⟩ := indepIff.1 coefficientNormInProof
  let e2 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((zMod_2 p.2.1 p.2.2,
        fun α => zMod_2 p.1 p.2.1 α - ((zMod_2 p.2.1 p.2.2 α).val : ZMod (q α))), p.2.2)
      invFun := fun r => (fun α => r.1.2 α + ((r.1.1 α).val : ZMod (q α)) -
          ((r.1.1 α - ((r.2 α).val : ZMod (q' α))).val : ZMod (q α)),
        (fun α => r.1.1 α - ((r.2 α).val : ZMod (q' α)), r.2))
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) (Prod.ext (funext fun α => ?_) rfl) <;>
          simp [zMod_2]
      right_inv := by
        rintro ⟨⟨a, c⟩, d⟩
        refine Prod.ext (Prod.ext (funext fun α => ?_) (funext fun α => ?_)) rfl <;>
          simp [zMod_2] }
  let e3Impl : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) :=
    { toFun := fun p => (zMod_2 p.1 p.2.1, p.2)
      invFun := fun r => (fun α => r.1 α - ((r.2.1 α).val : ZMod (q α)), r.2)
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [zMod_2]
      right_inv := by
        rintro ⟨b, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [zMod_2] }
  set B : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => zMod_2 (C o) (A o) with hB
  set A' : MixedSampleSpace → ∀ α, ZMod (q' α) := fun o => zMod_2 (A o) (D o) with hA'
  set C' : MixedSampleSpace → ∀ α, ZMod (q α) := fun o α => B o α - ((A' o α).val : ZMod (q α)) with hC'
  set C'' : MixedSampleSpace → ∀ α, ZMod (q α) := fun o α => C o α - ((D o α).val : ZMod (q α)) with hC''
  have hT2Impl : IsUniformLocal fun o => ((A' o, C' o), D o) := ExportDependsOnTheory.submoduleIndep hT e2
  obtain ⟨hIndepIff_60, -, hIndepIff_77⟩ := indepIff.1 hT2Impl
  have coefficientNormMvPolynomial : IsUniformLocal fun o => (B o, (A o, D o)) := ExportDependsOnTheory.submoduleIndep hT e3Impl
  have hBuImpl : IsUniformLocal B := (indepIff.1 coefficientNormMvPolynomial).1
  have hIndepIffIdentity_35 : IsUniformLocal C' := (indepIff.1 hIndepIff_60).2.1
  have hIndepIdentity_156 : Indep D (pairVariables A C) := hIndepIffCoefficientNorm.symm
  have hIndepIdentity_115 : Indep D (pairVariables A' C') := hIndepIff_77.symm
  have subalgebraMatrixGt : IsDeterminedBy C (pairVariables A C) := fun ω ω' h => (Prod.mk.inj h).2
  have specInProof : IsDeterminedBy A (pairVariables A C) := fun ω ω' h => (Prod.mk.inj h).1
  have hInjIdentity_2 : IsDeterminedBy C' (pairVariables A' C') := fun ω ω' h => (Prod.mk.inj h).2
  have hFixIdentity : IsDeterminedBy A' (pairVariables A' C') := fun ω ω' h => (Prod.mk.inj h).1
  have nextCoeffInProof : Indep D C := hIndepIdentity_156.mono (fun _ _ h => h) subalgebraMatrixGt
  have hIndepEqMono_33 : Indep D C' := hIndepIdentity_115.mono (fun _ _ h => h) hInjIdentity_2
  have hBeq : (fun o => zMod_2 (C' o) (A' o)) = B := by
    funext o α
    simp [zMod_2, hC']
  have specInProof_3 : IsDeterminedBy B (pairVariables A C) := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show zMod_2 (C ω) (A ω) = zMod_2 (C ω') (A ω')
    rw [h1, h2]
  have hByIdentity_127 : IsDeterminedBy B (pairVariables A' C') := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← congrFun hBeq ω, ← congrFun hBeq ω']
    show zMod_2 (C' ω) (A' ω) = zMod_2 (C' ω') (A' ω')
    rw [h1, h2]
  have hCEqBy : (eventProbability fun o => C'' o ≠ C' o) ≤ ∑ α, (q'' α : ℝ) / q' α := by
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hNeInProof => ?_) (univLeQ hYMembership hIndepIff_67)
    by_contra hcon
    push Not at hcon
    apply hNeInProof
    funext α
    have hlt := hcon α (Finset.mem_univ _)
    have hd : (((D ω α).val : ZMod (q' α))).val = (D ω α).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hvImpl : (A ω α + ((D ω α).val : ZMod (q' α))).val = (A ω α).val + (D ω α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    show C ω α - ((D ω α).val : ZMod (q α)) =
      (C ω α + ((A ω α).val : ZMod (q α))) - (((A ω α + ((D ω α).val : ZMod (q' α))).val : ℕ) : ZMod (q α))
    rw [hvImpl, Nat.cast_add]
    ring
  have hs0 : 0 ≤ ∑ α, (q'' α : ℝ) / q' α := Finset.sum_nonneg fun α _ => by positivity
  have hcard : Real.log (Fintype.card (∀ α, ZMod (q α)) : ℝ) ≤ S := by
    have : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
      simp [Fintype.card_pi, ZMod.card]
    rw [this]; exact hS
  have hLocEqLocGt_2 : Loc C'' := AbsSubLeExpectEqSumDivCardTheory.locGt hCuImpl.1 hValuationEqOne.1 fun c d α => c α - ((d α).val : ZMod (q α))
  have hkeyImpl := distLeMul_92 (w := w) hValuationEqOne.1 hLocEqLocGt_2 hIndepIffIdentity_35.1 hs0 hCEqBy hcard
  have logHeightInProof_10 : entropyFiltration w.A.toGaussianGeometry (pairVariables D C) = entropyFiltration w.A.toGaussianGeometry (pairVariables D C'') := by
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hC''] at this
      rw [h1] at this
      exact sub_left_inj.mp this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      simp only [hC'', h1, h2]
  set P := (FamImpl.productSubmodules fun α => (FamImpl.filterLocal ρ : FamImpl w (ZMod (q'' α)))).Y D with hPdef
  have hSubmoduleMatrixEqFam : IsFixedByStabilizer D P := (FamImpl.productSubmodules fun α => (FamImpl.filterLocal ρ : FamImpl w (ZMod (q'' α)))).fix D hValuationEqOne
  have hFamIdentity_9 : P.firstMoment = 0 := (FamImpl.productSubmodules fun α => (FamImpl.filterLocal ρ : FamImpl w (ZMod (q'' α)))).mean D hValuationEqOne
  have hPeq : P = ρ • entropyFiltration w.A.toGaussianGeometry D := by
    have hpi := (iffCardSubmoduleIndep (E := fun α o => D o α)).1 hValuationEqOne
    show (boxSum Finset.univ fun α => ρ • entropyFiltration w.A.toGaussianGeometry (fun o => D o α)) = ρ • entropyFiltration w.A.toGaussianGeometry D
    rw [← ArithmeticProofFramework.ResidueGeometry.spanIdentity_3, ZeroFreeHalfPlane.spanIdentity_11 (A := w.A) hpi.2 (fun α => (hpi.1 α).1)]
  set R := famZMod_5 ρ q' y with hR
  have hABound_2 : (restrictImpl ρ q' y).Y A = projFixedByStabilizer A (R.Y (pairVariables A C)) := pushIdentity R A C hAC
  have hRestrictEqPushIdentity : (restrictImpl ρ q' y).Y A' = projFixedByStabilizer A' (R.Y (pairVariables A' C')) := pushIdentity R A' C' hIndepIff_60
  have hu : R.Y (pairVariables A C) = y.Y B ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C := rfl
  have hu' : R.Y (pairVariables A' C') = y.Y B ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C' := by
    show y.Y (fun o => zMod_2 (C' o) (A' o)) ⊞₂ _ = _
    rw [hBeq]
  have hSubmoduleMatrixIdentity : IsFixedByStabilizer (pairVariables A C) (ρ • entropyFiltration w.A.toGaussianGeometry C) :=
    submoduleMatrix_153 subalgebraMatrixGt (FamImpl.submoduleMatrix_53 (w := w) ρ C hCuImpl)
  have hSubmoduleMatrixIdentity_69 : IsFixedByStabilizer (pairVariables A' C') (ρ • entropyFiltration w.A.toGaussianGeometry C') :=
    submoduleMatrix_153 hInjIdentity_2 (FamImpl.submoduleMatrix_53 (w := w) ρ C' hIndepIffIdentity_35)
  have hSubmoduleMatrixIdentity_4 : IsFixedByStabilizer (pairVariables A C) (y.Y B) := submoduleMatrix_153 specInProof_3 (y.fix B hBuImpl)
  have hSubmoduleMatrixIdentity_125 : IsFixedByStabilizer (pairVariables A' C') (y.Y B) := submoduleMatrix_153 hByIdentity_127 (y.fix B hBuImpl)
  have e_1 : projFixedByStabilizer (pairVariables D A) (P ⊞₂ R.Y (pairVariables A C)) = P ⊞₂ projFixedByStabilizer A (R.Y (pairVariables A C)) :=
    distBoundUIdentityEq (W := w.A.toGaussianGeometry) hIndepIdentity_156 specInProof (matrixCondition_2 hFamIdentity_9) hSubmoduleMatrixEqFam (R.fix _ hAC)
  have e_2 : projFixedByStabilizer (pairVariables D A') (P ⊞₂ R.Y (pairVariables A' C')) = P ⊞₂ projFixedByStabilizer A' (R.Y (pairVariables A' C')) :=
    distBoundUIdentityEq (W := w.A.toGaussianGeometry) hIndepIdentity_115 hFixIdentity (matrixCondition_2 hFamIdentity_9) hSubmoduleMatrixEqFam (R.fix _ hIndepIff_60)
  have hcongrImpl : ∀ v : w.A.M.F, projFixedByStabilizer (pairVariables D A') v = projFixedByStabilizer (pairVariables D A) v := by
    refine projMonoEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 ?_
      show zMod_2 (A ω) (D ω) = zMod_2 (A ω') (D ω')
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hA', zMod_2, h1] at this
      exact add_right_cancel this
  have hN := (distIdentity_3 (W := w.A.toGaussianGeometry) hIndepIdentity_156 (matrixCondition_2 hFamIdentity_9) hSubmoduleMatrixEqFam hSubmoduleMatrixIdentity hSubmoduleMatrixIdentity_4).2
  have hN' := (distIdentity_3 (W := w.A.toGaussianGeometry) hIndepIdentity_115 (matrixCondition_2 hFamIdentity_9) hSubmoduleMatrixEqFam hSubmoduleMatrixIdentity_69 hSubmoduleMatrixIdentity_125).2
  calc dist ((restrictImpl ρ q' y).Y A ⊞₂ P) ((restrictImpl ρ q' y).Y A' ⊞₂ P)
      = dist (P ⊞₂ (restrictImpl ρ q' y).Y A) (P ⊞₂ (restrictImpl ρ q' y).Y A') := by
        rw [boxMidIdentityEq ((restrictImpl ρ q' y).Y A), boxMidIdentityEq ((restrictImpl ρ q' y).Y A')]
    _ = dist (projFixedByStabilizer (pairVariables D A) (P ⊞₂ R.Y (pairVariables A C))) (projFixedByStabilizer (pairVariables D A) (P ⊞₂ R.Y (pairVariables A' C'))) := by
        rw [hABound_2, hRestrictEqPushIdentity, ← e_1, ← e_2, hcongrImpl]
    _ ≤ dist (P ⊞₂ R.Y (pairVariables A C)) (P ⊞₂ R.Y (pairVariables A' C')) := MatrixTranslateIsSymmPhaseCases.distBound_34 _ _ _
    _ = dist ((P ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C) ⊞₂ y.Y B) ((P ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C') ⊞₂ y.Y B) := by
        rw [hu, hu', boxMidIdentityEq (y.Y B), boxMidIdentityEq (y.Y B), hN, hN']
    _ ≤ dist (P ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C) (P ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C') + dist (y.Y B) (y.Y B) :=
        RadialMetricAction.distBound _ _ _ _
    _ = ρ * dist (entropyFiltration w.A.toGaussianGeometry (pairVariables D C'')) (entropyFiltration w.A.toGaussianGeometry (pairVariables D C')) := by
        rw [dist_self, add_zero, hPeq, ← RadialMetricAction.boxIdentity, ← RadialMetricAction.boxIdentity,
          ← (entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) nextCoeffInProof).1, ← (entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hIndepEqMono_33).1,
          RadialMetricAction.distIdentity, logHeightInProof_10]
    _ ≤ ρ * (2 * toFunToLex (∑ α, (q'' α : ℝ) / q' α) S) := mul_le_mul_of_nonneg_left hkeyImpl ρ.2
    _ = 2 * ρ * toFunToLex (∑ α, (q'' α : ℝ) / q' α) S := by ring

end ArtinLSeries.HCValAddOfLtTheory
