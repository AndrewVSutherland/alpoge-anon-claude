module
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.SubfieldMassSubConeData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r κ : ℕ}


private theorem measurableConditionGtAdd {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (hb : ZeroFreeHalfPlane.MeasurableCondition n b) :
    ZeroFreeHalfPlane.MeasurableCondition n (a + b) := by
  obtain ⟨measureInProof_2, ⟨A, hA⟩, uniformPointsSucc, matrixInProof_62⟩ := ha
  obtain ⟨submoduleInProof_8, ⟨B, hB⟩, dbImpl, subringInProof_19⟩ := hb
  refine ⟨fun m => (measureInProof_2 m).add (submoduleInProof_8 m), ⟨A + B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact add_le_add (hA m μ) (hB m μ)
  · exact add_le_add (uniformPointsSucc m μ) (dbImpl m μ)
  · rw [Pi.add_apply, matrixInProof_62 m hm, subringInProof_19 m hm, add_zero]

private theorem measurableCondition_3 (n : ℕ) : ZeroFreeHalfPlane.MeasurableCondition n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem measurableConditionMembership {n : ℕ} {ι : Type} (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, ZeroFreeHalfPlane.MeasurableCondition n (a i)) : ZeroFreeHalfPlane.MeasurableCondition n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using measurableCondition_3 n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact measurableConditionGtAdd (ha j (Finset.mem_insert_self j s))
      (ih fun i hi => ha i (Finset.mem_insert_of_mem hi))

private theorem valueEqZero_58 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} (G : MixedSampleSpace → σ → ZMod (p ^ n))
    (hG : IsUniformLocal G) : ZeroFreeHalfPlane.Cone.lNeCard S n (0 : σ → ℕ → ℝ → ℝ≥0) G = 0 := by
  have h := ZeroFreeHalfPlane.Cone.coreIdentityConeEq S (A := (0 : σ → ℕ → ℝ → ℝ≥0)) (fun _ => measurableCondition_3 n) 0 hG
  rw [zero_smul, RadialMetricAction.zero_smul'] at h
  exact h

private theorem matrixBound_236 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {ι : Type} (s : Finset ι)
    {A : ι → σ → ℕ → ℝ → ℝ≥0} (hA : ∀ i ∈ s, ∀ q, ZeroFreeHalfPlane.MeasurableCondition n (A i q)) {G : MixedSampleSpace → σ → ZMod (p ^ n)}
    (hG : IsUniformLocal G) (x : W.M.F) :
    ∑ i ∈ s, conePairing x (ZeroFreeHalfPlane.Cone.lNeCard S n (A i) G) ≤ conePairing x (ZeroFreeHalfPlane.Cone.lNeCard S n (∑ i ∈ s, A i) G) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_58 S G hG]
  | insert j s hj ih =>
    have hs : ∀ q, ZeroFreeHalfPlane.MeasurableCondition n ((∑ i ∈ s, A i) q) := fun q => by
      rw [Finset.sum_apply q s A]
      exact measurableConditionMembership s fun i hi => hA i (Finset.mem_insert_of_mem hi) q
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      ZeroFreeHalfPlane.Cone.addIdentity_18 S (hA j (Finset.mem_insert_self j s)) hs hG]
    have h1 := RadialMetricAction.matrixBound x (ZeroFreeHalfPlane.Cone.lNeCard S n (A j) G) (ZeroFreeHalfPlane.Cone.lNeCard S n (∑ i ∈ s, A i) G)
    have h2 := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    linarith

open ZeroFreeHalfPlane.Cone IsCompleteCAT0 in
private theorem matrixBound_231 {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ q, ZeroFreeHalfPlane.MeasurableCondition n (A q)) (hB : ∀ q, ZeroFreeHalfPlane.MeasurableCondition n (B q))
    (hAB : ∀ q m, ∀ μ ∈ windowRange p, A q m μ ≤ B q m μ) {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) {Γ : Type}
    {V : MixedSampleSpace → Γ} (hV : Loc V) {Y : W.M.F} (hY : IsFixedByStabilizer V Y) :
    conePairing (lNeCard S n A E) Y ≤ conePairing (lNeCard S n B E) Y := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, ∀ q, ∀ μ ∈ windowRange p, B q 0 μ ≤ ρ := by
    choose c hc using fun q => (hB q).2.1
    exact ⟨∑ q, c q, fun q μ _ => (hc q 0 μ).trans
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ q))⟩
  have hu := spanIdentityEqv S hA
  have hy := spanIdentityEqv S hB
  have hle : Le (lNeCard S n A) (lNeCard S n B) := towerBoundInProof_3 S hA hB hAB
  have nonnegativeGt : Le (lNeCard S n B) fun F => ρ • entropyFiltration W F := hEAddMonoidHomGt S hB hρ
  have hyyImpl : Le (lNeCard S n B) (lNeCard S n B) := towerBoundInProof_3 S hB hB fun _ _ _ _ => le_rfl
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hEV : DependsOn (pairVariables E V) ((I₁ ∪ I₂ : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof hI₁ hI₂
  obtain ⟨C, J, hDMemJ, hC, hMulEqMulLeMulOfNonnegRight⟩ := finsuppIdentity (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have hDependsOnEqMemUniv : DependsOn C (J : Set MixedAlphabetIndex) := ExportDependsOnTheory.dependsOnInProof_2 hMulEqMulLeMulOfNonnegRight
  have hIndepIdentity_11 : Indep C (pairVariables E V) := indepInProof hDependsOnEqMemUniv hEV hDMemJ.symm
  have hCE : Indep C E :=
    hIndepIdentity_11.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective E V)
  have hCV : Indep C V :=
    hIndepIdentity_11.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule C) (ExportDependsOnTheory.submoduleInjective_2 E V)
  have hIndepIffIdentity_7 : IsUniformLocal (pairVariables C E) := indepIff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A', hAEqAdd⟩ : ∃ A' : MixedSampleSpace → σ → ZMod (p ^ n), A' = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : IsUniformLocal (pairVariables A' C) := by
    have h := IsUniformLocal.addGt hIndepIffIdentity_7.swap (fun c => -c)
    rw [hAEqAdd]
    simpa only [sub_eq_add_neg] using h
  have hA' : IsUniformLocal A' := hAC.computableGt
  have hIndepIdentity_8 : Indep A' C := hAC.pEqZero
  have hIndepIdentity_10 : Indep E C := hCE.symm
  have hAddIdentity_189 : (fun ω => C ω + A' ω) = E := by
    funext ω
    rw [hAEqAdd]
    exact add_sub_cancel (C ω) (E ω)
  have hAddIdentity_28 : (fun ω => A' ω + id (C ω)) = E := by
    funext ω
    rw [hAEqAdd]
    exact sub_add_cancel (E ω) (C ω)
  have hMatrixConditionEqTop_2 : IsPolarToInvariants (lNeCard S n B A') := hy.isCentered A' hA'
  have hSubmoduleMatrixEqEqv : IsFixedByStabilizer A' (lNeCard S n B A') := hy.eqv.aevalEqU hA'
  have hMatrixConditionEqTop : IsPolarToInvariants (lNeCard S n B E) := hy.isCentered E hE
  have hSubmoduleMatrixEqEqv_2 : IsFixedByStabilizer E (lNeCard S n B E) := hy.eqv.aevalEqU hE
  have hNCImpl : IsPolarToInvariants (lNeCard S n A C) := hu.isCentered C hC
  have hfC : IsFixedByStabilizer C (lNeCard S n A C) := hu.eqv.aevalEqU hC
  have hclosureImpl : IsFixedByStabilizer C (ρ • entropyFiltration W C) := ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hC.1) ρ
  have h1 : conePairing (lNeCard S n A E) Y ≤ conePairing (lNeCard S n A E ⊞₂ lNeCard S n B A') Y := by
    have hb := RadialMetricAction.matrixBound Y (lNeCard S n A E) (lNeCard S n B A')
    have hp := matrixNonneg hy hyyImpl hA' (hY.impMono ⟨I₂, hI₂⟩)
    rw [RadialMetricAction.matrixIdentity Y (lNeCard S n A E), RadialMetricAction.matrixIdentity Y (lNeCard S n B A'), RadialMetricAction.matrixIdentity Y] at hb
    linarith
  have h2 : lNeCard S n A E ⊞₂ lNeCard S n B A' = lNeCard S n A C ⊞₂ lNeCard S n B A' := by
    have h := hle C A' hAC.swap
    rw [hAddIdentity_189] at h
    exact h
  have h0 : conePairing (ρ • entropyFiltration W C) Y = 0 :=
    matrixEqZero_3 hCV (IsPolarToInvariants.smul (matrixCondition hC.1) ρ) hclosureImpl hY
  have h3 : conePairing (lNeCard S n A C ⊞₂ lNeCard S n B A') Y ≤
      conePairing ((lNeCard S n A C ⊞₂ lNeCard S n B A') ⊞₂ ρ • entropyFiltration W C) Y := by
    have hb := RadialMetricAction.matrixBound Y (lNeCard S n A C ⊞₂ lNeCard S n B A') (ρ • entropyFiltration W C)
    rw [RadialMetricAction.matrixIdentity Y (lNeCard S n A C ⊞₂ lNeCard S n B A'), RadialMetricAction.matrixIdentity Y (ρ • entropyFiltration W C),
      RadialMetricAction.matrixIdentity Y] at hb
    linarith
  have e1 : (lNeCard S n A C ⊞₂ lNeCard S n B A') ⊞₂ ρ • entropyFiltration W C =
      lNeCard S n A C ⊞₂ (lNeCard S n B A' ⊞₂ ρ • entropyFiltration W C) := by
    rw [RadialMetricAction.boxMidIdentityEq (lNeCard S n A C) (lNeCard S n B A'), ← (distIdentity_3 hIndepIdentity_8 hMatrixConditionEqTop_2 hSubmoduleMatrixEqEqv hfC hclosureImpl).2]
    exact ENNRealIsDenseTheory.indepIndepGtEq hIndepIdentity_8 hMatrixConditionEqTop_2 hSubmoduleMatrixEqEqv hfC hclosureImpl
  have e2 : lNeCard S n B A' ⊞₂ ρ • entropyFiltration W C = lNeCard S n B E ⊞₂ ρ • entropyFiltration W C := by
    have h := addIdentity_10 hy.eqv nonnegativeGt hA' hIndepIdentity_8 id
    rw [hAddIdentity_28] at h
    exact h.symm
  have e3Impl : lNeCard S n A C ⊞₂ (lNeCard S n B E ⊞₂ ρ • entropyFiltration W C) =
      lNeCard S n B E ⊞₂ (lNeCard S n A C ⊞₂ ρ • entropyFiltration W C) :=
    (ENNRealIsDenseTheory.indepIndepGtEq hIndepIdentity_10 hMatrixConditionEqTop hSubmoduleMatrixEqEqv_2 hfC hclosureImpl).symm
  have onePointZMod_41 : entropyFiltration W C = entropyFiltration W (submoduleSize J) :=
    (FamElimInrDepNilData.Is.top hMulEqMulLeMulOfNonnegRight).symm.trans
      (FamElimInrDepNilData.Is.top ((ExportDependsOnTheory.setoidIff).2 (setoidIdentity J)))
  have hX : IsPolarToInvariants (lNeCard S n A C ⊞₂ ρ • entropyFiltration W C) := by
    have hk := RenamingDisjointCondition.comapBound (W := W) (hfC.renamingZIdentity hDependsOnEqMemUniv)
    have hSubmoduleSizeIdentity : SubmoduleMatrixSubmoduleSize_2 (entropyFiltration W (submoduleSize J)) :=
      ⟨J, (submoduleMatrix_3 (ExportDependsOnTheory.locSubmoduleSize J)).renamingZIdentity (ExportDependsOnTheory.dependsOnSubmoduleSize J)⟩
    have h := (matrixCondition_5 (submoduleSize_3 J) ⟨matrixCondition (ExportDependsOnTheory.locSubmoduleSize J), hSubmoduleSizeIdentity⟩
      ⟨UnionSdiffOfSubsetDisjointSdiffTheory.matrixCondition_11 J, ⟨J, UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition J⟩⟩ hNCImpl hk ρ).1
    rw [onePointZMod_41]
    exact h
  have hSubmoduleMatrixEqHclosure : IsFixedByStabilizer C (lNeCard S n A C ⊞₂ ρ • entropyFiltration W C) := ENNRealIsDenseTheory.submoduleMatrixGt hfC hclosureImpl
  have h5 : conePairing (lNeCard S n B E ⊞₂ (lNeCard S n A C ⊞₂ ρ • entropyFiltration W C)) Y = conePairing (lNeCard S n B E) Y := by
    rw [RadialMetricAction.boxMidIdentityEq]
    exact LevelLift.matrixIdentity_27 hIndepIdentity_11 hX hSubmoduleMatrixEqHclosure (hSubmoduleMatrixEqEqv_2.mono (ExportDependsOnTheory.submoduleInjective E V))
      (hY.mono (ExportDependsOnTheory.submoduleInjective_2 E V))
  rw [h2] at h1
  rw [e1, e2, e3Impl, h5] at h3
  linarith

def spanUniv_28 (n : ℕ) (t : FinSignTypeAttributeData r) (Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)) (u : SpecAlgebraicClosureCarrier) : W.M.F :=
  boxSum Finset.univ fun k : Fin κ => coneRev S n t (fun ω => Z ω k) u

def artinLSeriesFilter_6 (r : ℕ) (U : Set ℝ) : FinSignTypeAttributeData r := fun i => ZeroFreeHalfPlane.elimEqMatrix (r - (i : ℕ)) U

def artinLSeriesFilter_8 (r : ℕ) (U : Set ℝ) : FinSignTypeAttributeData r := fun _ => ZeroFreeHalfPlane.elimEqMatrix r U


private def matrixInProof_556 (u : SpecAlgebraicClosureCarrier) (t : FinSignTypeAttributeData r) : Fin κ × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  match u with
  | none => fun q => t (Fin.rev q.2)
  | some _ => fun q => t q.2

private def submoduleZMod_121 {n : ℕ} (u : SpecAlgebraicClosureCarrier) (Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)) :
    MixedSampleSpace → Fin κ × Fin (r + 1) → ZMod (p ^ n) :=
  match u with
  | none => fun ω q => Z ω q.1 q.2
  | some v => fun ω q => aevalIdentity_6 (v : ZMod (p ^ n)) (Z ω q.1) q.2

private def zMod_69 {R : Type} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun := aevalIdentity_6 s
  invFun := aevalIdentity_6 (-s)
  left_inv z := by
    simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, neg_add_cancel, matrixEqOne_7, Matrix.one_mulVec]
  right_inv z := by
    simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, add_neg_cancel, matrixEqOne_7, Matrix.one_mulVec]

private theorem submoduleZMod_117 {n : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (u : SpecAlgebraicClosureCarrier) :
    IsUniformLocal (submoduleZMod_121 u Z) := by
  cases u with
  | none =>
    exact ExportDependsOnTheory.submoduleIndep hZImpl (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  | some v =>
    have h := ExportDependsOnTheory.submoduleIndep hZImpl (Equiv.piCongrRight fun _ : Fin κ => zMod_69 r (v : ZMod (p ^ n)))
    exact ExportDependsOnTheory.submoduleIndep h (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm

private theorem measurableConditionMatrix {n : ℕ} {t : FinSignTypeAttributeData r} (ht : MeasurableConditionCondition n t) (u : SpecAlgebraicClosureCarrier) (q : Fin κ × Fin (r + 1)) :
    ZeroFreeHalfPlane.MeasurableCondition n (matrixInProof_556 u t q) := by
  cases u <;> exact ht _

private theorem spanUnivEqCone {n : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {t : FinSignTypeAttributeData r}
    (ht : MeasurableConditionCondition n t) (u : SpecAlgebraicClosureCarrier) :
    spanUniv_28 S n t Z u = ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_556 u t) (submoduleZMod_121 u Z) := by
  classical
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (E := fun q ω => submoduleZMod_121 u Z ω q) (submoduleZMod_117 hZImpl u)
  unfold ZeroFreeHalfPlane.Cone.lNeCard
  rw [SmulBoxMatrixInfixlData.spanIdentity_15 coneInProof_45 fun q => hmem q _ (ZeroFreeHalfPlane.Cone.coneSpanRange S (measurableConditionMatrix ht u q))]
  cases u <;> rfl

theorem measurableConditionCone {m n : ℕ} (hmn : m ≤ n) {U : Set ℝ} (hU : MeasurableSet U) :
    ZeroFreeHalfPlane.MeasurableCondition n (ZeroFreeHalfPlane.elimEqMatrix m U) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold ZeroFreeHalfPlane.elimEqMatrix
    split_ifs
    · exact measurable_one.indicator hU
    · exact measurable_const
  · unfold ZeroFreeHalfPlane.elimEqMatrix
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    · exact zero_le_one
  · unfold ZeroFreeHalfPlane.elimEqMatrix
    by_cases h : j + 1 < m
    · simp [h, show j < m by omega]
    · simp only [h, ↓reduceIte]
      positivity
  · unfold ZeroFreeHalfPlane.elimEqMatrix
    simp [show ¬ j < m by omega]

theorem oneBound_49 (m : ℕ) (U : Set ℝ) (j : ℕ) (μ : ℝ) : ZeroFreeHalfPlane.elimEqMatrix m U j μ ≤ 1 := by
  unfold ZeroFreeHalfPlane.elimEqMatrix
  split_ifs
  · by_cases hμ : μ ∈ U
    · simp [Set.indicator_of_mem hμ]
    · simp [Set.indicator_of_notMem hμ]
  · exact zero_le_one

theorem sumMembership_51 {n : ℕ} {ι : Type} (s : Finset ι) {t : ι → FinSignTypeAttributeData r} (ht : ∀ i ∈ s, MeasurableConditionCondition n (t i)) :
    MeasurableConditionCondition n (∑ i ∈ s, t i) := by
  intro i
  have h : (∑ j ∈ s, t j) i = ∑ j ∈ s, t j i := Finset.sum_apply i s t
  rw [h]
  exact measurableConditionMembership s fun j hj => ht j hj i

theorem matrixBound_222 {n : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {ι : Type}
    (s : Finset ι) {t : ι → FinSignTypeAttributeData r} (ht : ∀ i ∈ s, MeasurableConditionCondition n (t i)) (u : SpecAlgebraicClosureCarrier) (x : W.M.F) :
    ∑ i ∈ s, conePairing x (spanUniv_28 S n (t i) Z u) ≤ conePairing x (spanUniv_28 S n (∑ i ∈ s, t i) Z u) := by
  have hrows : matrixInProof_556 u (∑ i ∈ s, t i) = ∑ i ∈ s, matrixInProof_556 (κ := κ) u (t i) := by
    funext q
    cases u <;> simp [matrixInProof_556, Finset.sum_apply]
  calc ∑ i ∈ s, conePairing x (spanUniv_28 S n (t i) Z u)
      = ∑ i ∈ s, conePairing x (ZeroFreeHalfPlane.Cone.lNeCard S n (matrixInProof_556 u (t i)) (submoduleZMod_121 u Z)) :=
        Finset.sum_congr rfl fun i hi => by rw [spanUnivEqCone S hZImpl (ht i hi) u]
    _ ≤ conePairing x (ZeroFreeHalfPlane.Cone.lNeCard S n (∑ i ∈ s, matrixInProof_556 u (t i)) (submoduleZMod_121 u Z)) :=
        matrixBound_236 S s (fun i hi q => measurableConditionMatrix (ht i hi) u q) (submoduleZMod_117 hZImpl u) x
    _ = conePairing x (spanUniv_28 S n (∑ i ∈ s, t i) Z u) := by
        rw [spanUnivEqCone S hZImpl (sumMembership_51 s ht) u, hrows]

theorem matrixBound_160 {n : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {a b : FinSignTypeAttributeData r}
    (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b) (hab : ∀ i j, ∀ μ ∈ windowRange p, a i j μ ≤ b i j μ) {Γ : Type} {V : MixedSampleSpace → Γ}
    (hV : Loc V) {Y : W.M.F} (hY : IsFixedByStabilizer V Y) :
    conePairing Y (spanUniv_28 S n a Z (some 0)) ≤ conePairing Y (spanUniv_28 S n b Z (some 0)) := by
  rw [spanUnivEqCone S hZImpl ha, spanUnivEqCone S hZImpl hb, matrixIdentity Y, matrixIdentity Y]
  exact matrixBound_231 S (measurableConditionMatrix ha (some 0)) (measurableConditionMatrix hb (some 0)) (fun q m μ hμ => hab q.2 m μ hμ)
    (submoduleZMod_117 hZImpl _) hV hY

theorem matrixBound_127 {n : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {t : FinSignTypeAttributeData r}
    (ht : MeasurableConditionCondition n t) {η : ℕ → ℝ → ℝ≥0} (hη : ZeroFreeHalfPlane.MeasurableCondition n η) (hle : ∀ i j μ, t i j μ ≤ η j μ) (u : SpecAlgebraicClosureCarrier)
    {Γ : Type} {V : MixedSampleSpace → Γ} (hV : Loc V) {Y : W.M.F} (hY : IsFixedByStabilizer V Y) :
    conePairing Y (spanUniv_28 S n t Z u) ≤ conePairing Y (spanUniv_28 S n (fun _ => η) Z (some 0)) := by
  have hc : MeasurableConditionCondition n (fun _ : Fin (r + 1) => η) := fun _ => hη
  have hPowEqPowAdd : ∀ k, IsUniformLocal fun ω => Z ω k := fun k =>
    hZImpl.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have elimNode : spanUniv_28 S n (fun _ => η) Z u = spanUniv_28 S n (fun _ => η) Z (some 0) := by
    unfold spanUniv_28
    congr 1
    funext k
    rw [coneIdentity_7 S hc (fun _ => rfl) (hPowEqPowAdd k) u, coneIdentity_7 S hc (fun _ => rfl) (hPowEqPowAdd k) (some 0)]
  rw [← elimNode, spanUnivEqCone S hZImpl ht, spanUnivEqCone S hZImpl hc, matrixIdentity Y, matrixIdentity Y]
  refine matrixBound_231 S (measurableConditionMatrix ht _) (measurableConditionMatrix hc _) (fun q m μ _ => ?_) (submoduleZMod_117 hZImpl _) hV hY
  cases u <;> exact hle _ _ _

end ArtinLSeries.Filter.SubfieldMassSubConeData
