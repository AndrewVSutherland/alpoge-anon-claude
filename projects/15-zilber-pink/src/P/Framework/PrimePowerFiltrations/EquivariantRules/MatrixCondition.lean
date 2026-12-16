module

public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist

import P.Framework.PrimePowerFiltrations.EquivariantRules.NatAbs

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ : Type}

theorem IsPolarToInvariants.eNNRealLeBall {x : W.M.F} (h : IsPolarToInvariants x) : x.firstMoment = 0 := valueEqZero_92 h

theorem matrixCondition_6 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : IsPolarToInvariants (W.F x) := matrixCondition_32 h

theorem matrixCondition {Z : MixedSampleSpace → Γ} (h : Loc Z) : IsPolarToInvariants (entropyFiltration W Z) := matrixCondition_32 (setoidKer h)

theorem FamElimInrDepNilData.topInProof_2 (B : FamElimInrDepNilData) : IsPolarToInvariants (B.top W) ∧ IsPolarToInvariants (B.existsCharZeroIsAlgClosed W) := by
  have hloc := ExportDependsOnTheory.locSubmoduleSize B.I
  have hMatrixNonneg_4 : (PartitionPath.negativeStep ⊤ B.I).IsFinitelySupportedFiltration := ⟨B.I, PartitionPath.submoduleCondition_2 le_top⟩
  refine ⟨?_, show IsPolarToInvariants (B.g • negCoordinateFiltration _ B.I) from ?_⟩
  · rw [FamElimInrDepNilData.topEqSubmoduleSize, locIdentity _ hloc]; exact matrixCondition (Loc.locInProof hloc _)
  · rw [negCoordinateFiltration, moveIdentity_2 _ hMatrixNonneg_4]
    exact matrixCondition_6 (aevalIffImpMap.move hMatrixNonneg_4 B.g.property)


set_option linter.unusedVariables false in
theorem isClosedMatrixCondition {x x' : W.M.F} (h : IsPolarToInvariants x) (h' : IsPolarToInvariants x') (h'' : IsPolarToInvariants (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, IsRenamingInvariant p → conePairing x p = 0 ∧ conePairing x' p = 0) (a b : ℝ≥0) :
    IsPolarToInvariants (a • x ⊞₂ b • x') := fun p hp => by
  rw [RadialMetricAction.matrixIdentity]
  refine (matrixEqZero_58 ?_ ?_ ?_ a b).le <;> rw [RadialMetricAction.matrixIdentity]
  exacts [(h0 p hp).1, (h0 p hp).2, h'' p hp]

private theorem matrixIdentity_1208 {n n' x z : W.M.F} (h : L2Filtration.IsOpposite n n') (hx : L2Filtration.PairingsCancelOnSteps n n' x)
    (hz : L2Filtration.PairingsCancelOnSteps n n' z)
    (t : ℝ≥0) : conePairing z (x ⊞₂ t • n) = conePairing z x + t * conePairing z n := by
  have ht : L2Filtration.IsOpposite (t • n) (t • n') := by
    show t • n ⊞₂ t • n' = 0
    rw [← RadialMetricAction.boxIdentity, show n ⊞₂ n' = 0 from h, RadialMetricAction.valueEqZero_10]
  have k : ∀ y, L2Filtration.PairingsCancelOnSteps n n' y → L2Filtration.PairingsCancelOnSteps (t • n) (t • n') y := fun y hy => by
    rw [L2Filtration.IsOpposite.sEqStep ht, RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity_2, ← mul_add,
      (L2Filtration.IsOpposite.sEqStep h y).1 hy, mul_zero]
  rw [L2Filtration.IsOpposite.matrixBound ht (k x hx) (k z hz), RadialMetricAction.matrixIdentity_2]

theorem IsAsymptotic.topInProof_2 {Ξ hyInProof_2 x y : W.M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) (h : IsAsymptotic Ξ x y)
    (hN : IsPolarToInvariants y) (hk : ∀ p : W.M.F, IsRenamingInvariant p → L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 p ∧ conePairing Ξ p = 0) (t : ℝ≥0) :
    IsPolarToInvariants (x ⊞₂ t • Ξ) := fun p hp => by
  have hlim := tendstoGeDist_2 Ξ (RadialMetricAction.box x (t • Ξ)) (RadialMetricAction.box y (t • Ξ))
  simp only [addIdentity_28] at hlim
  have hle := matrixBound_28 powerSeriesCoeff_13 (x := RadialMetricAction.box x (t • Ξ))
    ((L2Filtration.IsOpposite.stepInProof powerSeriesCoeff_13) hy ((L2Filtration.IsOpposite.smulStep powerSeriesCoeff_13) (L2Filtration.IsOpposite.constSmul powerSeriesCoeff_13) t)) (hk p hp).1
  rw [tendsto_nhds_unique hlim (h ▸ (tendstoGeDist_2 Ξ x y).comp
      (Filter.tendsto_atTop_mono (fun _ => le_add_self) Filter.tendsto_id)), zero_mul, add_zero,
    RadialMetricAction.matrixIdentity (RadialMetricAction.box y _), matrixIdentity_1208 powerSeriesCoeff_13 hy (hk p hp).1 t, RadialMetricAction.matrixIdentity p Ξ,
    (hk p hp).2, mul_zero, add_zero] at hle
  linarith [hN p hp, RadialMetricAction.matrixIdentity p y]


variable [W.IsDense]

theorem adjoinEqTop {I : Finset MixedAlphabetIndex} {U : W.M.Sub Unit} (hU : U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) {ι : Type}
    [Fintype ι] {S : W.M.Sub ι} (hS : StepIntegrableCondition_2 W I S) :
    FiniteMassSubmoduleSystem.rank (M := W.M) (S ⊓ SubmoduleSystem.Sub.pow ι U) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank U :=
  stepWord hU hS

theorem matrixEqZero_8 {B : FamElimInrDepNilData} {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) : conePairing x y = 0 :=
  matrixIdentity_11 B.g⁻¹ x y ▸ matrixEqZero_36 (IsPolarToInvariants.g hN _) hx hy

theorem matrixEqZero_6 {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {x y : W.M.F} (hN : IsPolarToInvariants x)
    (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I' y) : conePairing x y = 0 :=
  matrixEqZero_36 hN hx (RenamingDisjointCondition.existsMvPolynomialAeval hy hd)

private theorem subringInProof_441 {Γ : Type} {Z : MixedSampleSpace → Γ} {x : W.M.F} (hx : IsFixedByStabilizer Z x) {B : FamElimInrDepNilData}
    (hB : B.SetoidKerCondition Z) : B.subringInProof_3 x := by
  have hvar := ExportDependsOnTheory.moveLoc_2 hB B.g⁻¹
  rw [ExportDependsOnTheory.moveIdentity_10] at hvar
  have hDepPos_3 : DependsOn (moveVar B.g⁻¹ Z) ↑B.I := dependsOnIffElimInr.2 (by
    simpa [FamElimInrDepNilData.SetoidKerCondition, FamElimInrDepNilData.existsArithmeticAbelianHeights, FamElimInrDepNilData.cardLeMul, SamplePartition.tagIdentity_3, SamplePartition.IsSupportedOn] using hvar)
  have hc := isClosedIdentity_2 (X := W.M.F) {g | moveVar g (moveVar B.g⁻¹ Z) = moveVar B.g⁻¹ Z}
  have h : projFixedByStabilizer (moveVar B.g⁻¹ Z) (B.g⁻¹ • x) = B.g⁻¹ • x := IsCompleteCAT0.projEqX
    (SmulBoxSpanDisjointUnionRightData.projIdentitySmul hc.1 hc.2) (fun g hg => IsFixedByStabilizer.smul hx B.g⁻¹ g hg)
  exact (h ▸ projIdentityRenamingZIdentity hDepPos_3 (B.g⁻¹ • x) : RenamingDisjointCondition B.I (B.g⁻¹ • x))

theorem matrixEqZero_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    (hy : IsFixedByStabilizer Z' y) : conePairing x y = 0 :=
  let ⟨_, hdiscInProof_2, onePointInfty_2⟩ := Indep.rangeIdentity h
  matrixEqZero_8 hN (subringInProof_441 hx hdiscInProof_2) (IsFixedByStabilizer.existsMvPolynomialAeval hy onePointInfty_2)

private theorem disjointEmptyRight_2 {p : W.M.F} (hp : IsRenamingInvariant p) (I : Finset MixedAlphabetIndex) : StepIntegrableCondition W I p :=
  RenamingDisjointCondition.existsMvPolynomialAeval (I := ∅) (fun g _ _ _ => hp g) (Finset.disjoint_empty_right I)

theorem IsPolarToInvariants.matrixEqZero_10 {x p : W.M.F} (hN : IsPolarToInvariants x) (hx : SubmoduleMatrixSubmoduleSize_2 x) (hp : IsRenamingInvariant p) : conePairing x p = 0 :=
  matrixEqZero_36 hN hx.choose_spec (disjointEmptyRight_2 hp _)

private theorem distIdentity_157 {B : FamElimInrDepNilData} {x x' y y' : W.M.F} (hx : IsPolarToInvariants x) (hxB : B.subringInProof_3 x)
    (hx' : x' = x ∨ x' = 0) (hy : FamElimInrDepNilData.subalgebraMvPolynomial W B y) (hy' : FamElimInrDepNilData.subalgebraMvPolynomial W B y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
      conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hcone : SmulBoxSpanDisjointUnionRightData {z : W.M.F | ∃ a : NNReal, z = a • x} :=
    { zero := ⟨0, (RadialMetricAction.zero_smul' x).symm⟩
      smul := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, mul_smul]⟩
      box := fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ => ⟨a + b, by
        simpa only [ha, hb, xIdentity] using addIdentity_28 0 x a b⟩ }
  refine distIdentity_39 hcone (FamElimInrDepNilData.isClosedInProof_4 B).1 ?_ ⟨1, (one_smul _ x).symm⟩
    (by rcases hx' with rfl | rfl; exacts [⟨1, (one_smul _ _).symm⟩, hcone.zero]) hy hy'
  rintro _ ⟨a, rfl⟩ z hz
  rw [matrixIdentity_4, matrixEqZero_8 hx hxB hz, mul_zero]

theorem distIdentity_21 {B : FamElimInrDepNilData} {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y)
    (hy' : B.subalgebraMvPolynomial W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' := by
  refine ⟨(pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_, ?_⟩
  · simpa using (distIdentity_157 hN hx (Or.inl rfl) hy hy').1
  · simpa only [xIdentity, boxEqTop] using (distIdentity_157 hN hx (Or.inr rfl) hy hy').2.2.symm

theorem distIdentity_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : IsPolarToInvariants x)
    (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hdiscInProof_2, onePointInfty_2⟩ := Indep.rangeIdentity h
  distIdentity_21 hN (subringInProof_441 hx hdiscInProof_2) (IsFixedByStabilizer.existsMvPolynomialAeval hy onePointInfty_2) (IsFixedByStabilizer.existsMvPolynomialAeval hy' onePointInfty_2)

theorem matrixCondition_30 {B : FamElimInrDepNilData} {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hN' : IsPolarToInvariants y) :
    IsPolarToInvariants (x ⊞₂ y) := fun p hp => by
  have e := (distIdentity_157 hN hx (Or.inr rfl) hy (y' := p) <| by
    show StepIntegrableCondition W B.I (B.g⁻¹ • p); rw [hp]; exact disjointEmptyRight_2 hp _).2.1
  rw [xIdentity, matrixEqZero, zero_add] at e
  exact e ▸ hN' p hp

theorem distIdentity_23 {B : FamElimInrDepNilData} {𝒦 : Set W.M.F} (spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦) (hN : ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ B.subringInProof_3 x)
    {x x' y y' : W.M.F} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.subalgebraMvPolynomial W y) (hy' : B.subalgebraMvPolynomial W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  distIdentity_39 spanInProof_19 (FamElimInrDepNilData.isClosedInProof_4 B).1 (fun u hu _ hvImpl => matrixEqZero_8 (hN u hu).1 (hN u hu).2 hvImpl)
    hx hx' hy hy'

theorem distIdentity_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : IsPolarToInvariants x)
    (hN' : IsPolarToInvariants x') (hNLeM : IsPolarToInvariants (x ⊞₂ x')) (hx : IsFixedByStabilizer Z x) (hx' : IsFixedByStabilizer Z x') (hy : IsFixedByStabilizer Z' y)
    (hy' : IsFixedByStabilizer Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  have hflatImpl := smulBoxIdentityGe x x'
  have prodMulDistribHprod : IsFixedByStabilizer Z (x ⊞₂ x') := (submoduleMatrixIsClosed Z).1.box _ hx _ hx'
  refine distIdentity_39 ⟨hflatImpl.zero, hflatImpl.smul, hflatImpl.box⟩ (submoduleMatrixIsClosed Z').1 ?_
    ⟨1, 0, by rw [one_smul, RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop]⟩
    ⟨0, 1, by rw [one_smul, RadialMetricAction.valueEqZero_3, RadialMetricAction.xIdentity]⟩ hy hy'
  rintro _ ⟨a, b, rfl⟩ u hu
  rw [RadialMetricAction.matrixIdentity]
  refine matrixEqZero_58 ?_ ?_ ?_ a b <;> rw [RadialMetricAction.matrixIdentity]
  exacts [matrixEqZero_3 h hN hx hu, matrixEqZero_3 h hN' hx' hu, (matrixEqZero_3 h hNLeM prodMulDistribHprod hu).le]

theorem polynomialIffMatrixCondition {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : IsPolarToInvariants x)
    (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) : polynomialIff (x ⊞₂ y) = polynomialIff y ∧ (IsPolarToInvariants y → IsPolarToInvariants (x ⊞₂ y)) := by
  have hip : ∀ p, IsRenamingInvariant p → conePairing (x ⊞₂ y) p = conePairing y p := fun p hp => by
    have e := (distIdentity_2 h hN (fun q _ => (RadialMetricAction.matrixEqZero_2 q).le)
      (by rwa [RadialMetricAction.boxEqTop]) hx (submoduleMatrixIsClosed Z).1.zero hy (IsRenamingInvariant.aevalEqU hp Z')).2.1
    rwa [RadialMetricAction.xIdentity, RadialMetricAction.matrixEqZero, zero_add] at e
  have hinv := isClosedIdentity_2 (X := W.M.F) Set.univ
  exact ⟨projectionToBase_congr (𝒦 := {p | IsRenamingInvariant p}) (by simpa [IsRenamingInvariant] using hinv.1)
    (by simpa [IsRenamingInvariant] using hinv.2) hip, fun minpolyInProof_4 p hp => (hip p hp).trans_le (minpolyInProof_4 p hp)⟩

section
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} {Γ : σ → Type}
  {Z : ∀ α, MixedSampleSpace → Γ α}
private noncomputable def foldrBox (l : List σ) (u : σ → X) : X := (l.map u).foldr box 0

private theorem foldrBoxMemK {K : Set X} (hK : SmulBoxSpanDisjointUnionRightData K) {u : σ → X} :
    ∀ {l : List σ}, (∀ i ∈ l, u i ∈ K) → foldrBox l u ∈ K
  | [], _ => hK.zero
  | a :: l, h => hK.box _ (h a (by simp)) _ (foldrBoxMemK hK fun i hi => h i (by simp [hi]))

private theorem submoduleMatrixGtFoldrBox {u : σ → W.M.F} (hu : ∀ α, IsFixedByStabilizer (Z α) (u α)) (l : List σ) :
    IsFixedByStabilizer (fun ω (β : {β // β ∈ l}) => Z β ω) (foldrBox l u) :=
  foldrBoxMemK (isClosedIdentity_2 _).1 fun β hβ =>
    IsFixedByStabilizer.mono (hu β) fun _ _ e => congrFun e ⟨β, hβ⟩

private theorem indepGt_24 [Fintype σ] (h : MutuallyIndependent Z) {a : σ} {l : List σ} (ha : a ∉ l) :
    Indep (Z a) (fun ω (β : {β // β ∈ l}) => Z β ω) := by
  classical
  obtain ⟨g, I, disjointSpan, dep⟩ := MutuallyIndependent.pairwiseGtDisjoint h
  have key : Indep (moveVar g (Z a)) (moveVar g fun ω (β : {β // β ∈ l}) => Z β ω) :=
    indepInProof (dep a) (I' := l.toFinset.biUnion I) (fun x y hxy => funext fun β =>
      dep β fun i hi => hxy i (Finset.mem_biUnion.2 ⟨β, List.mem_toFinset.2 β.2, hi⟩))
      ((Finset.disjoint_biUnion_right _ _ _).2 fun β hβ =>
        disjointSpan fun e => ha (e ▸ List.mem_toFinset.1 hβ))
  simpa [moveVar, Function.comp_def, Equiv.Perm.inv_def] using Indep.locInProof key g⁻¹

private theorem nodupEqDist [W.IsDense] [Fintype σ] (h : MutuallyIndependent Z) {𝒦 : σ → Set W.M.F}
    (cone : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x) {x x' : σ → W.M.F}
    (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    ∀ {l : List σ}, l.Nodup →
      IsPolarToInvariants (foldrBox l x) ∧ IsPolarToInvariants (foldrBox l x') ∧
      dist (foldrBox l x) (foldrBox l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      conePairing (foldrBox l x) (foldrBox l x') = (l.map fun α => conePairing (x α) (x' α)).sum ∧
      box (foldrBox l x) (foldrBox l x') = foldrBox l (fun α => box (x α) (x' α))
  | [], _ => by simp [foldrBox, boxEqTop, IsPolarToInvariants, matrixEqZero_2]
  | a :: l, hl => by
    obtain ⟨n, n', d, i, b⟩ := nodupEqDist h cone hN hx hx' (List.nodup_cons.1 hl).2
    have ind := indepGt_24 h (List.nodup_cons.1 hl).1
    have f := submoduleMatrixGtFoldrBox (fun α => (hN α _ (hx α)).2) l
    have f' := submoduleMatrixGtFoldrBox (fun α => (hN α _ (hx' α)).2) l
    obtain ⟨⟨sumLeMul, ha⟩, ⟨na', ha'⟩⟩ := And.intro (hN a _ (hx a)) (hN a _ (hx' a))
    obtain ⟨d₂, i₂, b₂⟩ := distIdentity_2 ind sumLeMul na'
      (hN a _ ((cone a).box _ (hx a) _ (hx' a))).1 ha ha' f f'
    refine ⟨(polynomialIffMatrixCondition ind sumLeMul ha f).2 n, (polynomialIffMatrixCondition ind na' ha' f').2 n',
      ?_, ?_, ?_⟩ <;> simp only [foldrBox, List.map_cons, List.foldr_cons, List.sum_cons] at * <;>
      simp only [d₂, d, i₂, i, b₂, b]

end

theorem matrixConditionEqDist {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} {Z' : MixedSampleSpace → Δ}
    (h : MutuallyIndependent Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (spanInProof_19 : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α)
    (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    IsPolarToInvariants (boxSum Finset.univ x) ∧
    dist (boxSum Finset.univ x ⊞₂ y) (boxSum Finset.univ x' ⊞₂ y') ^ 2 =
      ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    conePairing (boxSum Finset.univ x ⊞₂ y) (boxSum Finset.univ x' ⊞₂ y') = ∑ α, conePairing (x α) (x' α) + conePairing y y' ∧
    boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun α => x α ⊞₂ x' α := by
  have hl := Finset.nodup_toList (Finset.univ : Finset σ)
  obtain ⟨n, n', d, i, b⟩ := nodupEqDist h spanInProof_19 hN hx hx' hl
  have fix : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → IsFixedByStabilizer (fun ω α => Z α ω) (boxSum .univ u) :=
    fun u hu => IsFixedByStabilizer.mono (submoduleMatrixGtFoldrBox (fun α => (hN α _ (hu α)).2) _)
      fun _ _ e => funext fun β => congrFun e β
  have hb α : box (x α) (x' α) ∈ 𝒦 α := (spanInProof_19 α).box _ (hx α) _ (hx' α)
  obtain ⟨d₂, i₂, -⟩ := distIdentity_2 h' n n' (b ▸ (nodupEqDist h spanInProof_19 hN hb hb hl).1)
    (fix x hx) (fix x' hx') hy hy'
  exact ⟨n, d₂.trans (by rw [d, Finset.sum_map_toList]),
    i₂.trans (by rw [i, Finset.sum_map_toList]), b⟩

section
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type}
private theorem foldrBoxIdentity (c : ℝ≥0) (u : σ → X) :
    ∀ l : List σ, c • foldrBox l u = foldrBox l (fun i => c • u i)
  | [] => RadialMetricAction.valueEqZero_10 c
  | _ :: l => (RadialMetricAction.boxIdentity ..).trans (congrArg _ (foldrBoxIdentity c u l))

private theorem foldrBoxIdentity_2 [DecidableEq σ] {u : σ → X} {a : σ} (hu : ∀ i, i ≠ a → u i = 0) :
    ∀ {l : List σ}, l.Nodup → foldrBox l u = if a ∈ l then u a else 0
  | [], _ => rfl
  | b :: l, hl => by
    rw [foldrBox, List.map_cons, List.foldr_cons, ← foldrBox,
      foldrBoxIdentity_2 hu (List.nodup_cons.1 hl).2]
    by_cases hb : a = b <;> simp_all [boxEqTop, boxMidIdentityEq (0 : X), eq_comm]

end

theorem matrixConditionMembership {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z)
    {x : σ → W.M.F} (hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α)) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolarToInvariants y := by
  classical
  obtain ⟨l, hl, hσ⟩ : ∃ l : List σ, l.Nodup ∧ ∀ α, α ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, by simp⟩
  have P (c d : σ → ℝ≥0) := nodupEqDist h (𝒦 := fun α => {y | ∃ c : ℝ≥0, y = c • x α})
    (fun α => ⟨⟨0, (zero_smul' _).symm⟩, fun c _ ⟨d, e⟩ => ⟨c * d, e ▸ (mul_smul c d _).symm⟩,
      fun _ ⟨a, e⟩ _ ⟨b, e'⟩ => ⟨a + b, e ▸ e' ▸ addIdentity_5 a b _⟩⟩)
    (fun α _ ⟨c, e⟩ => e ▸ ⟨fun p hp => (RadialMetricAction.matrixIdentity_4 ..).trans_le
      (mul_nonpos_of_nonneg_of_nonpos c.2 ((hx α).1 p hp)), fun g hg => by
        rw [smul_comm, (hx α).2 g hg]⟩) (x := fun α => c α • x α) (x' := fun α => d α • x α)
    (fun α => ⟨c α, rfl⟩) (fun α => ⟨d α, rfl⟩) hl
  have prodMulDistribHprod (c d : σ → ℝ≥0) : box (foldrBox l fun α => c α • x α) (foldrBox l fun α => d α • x α) =
      foldrBox l fun α => (c + d) α • x α := by
    simp only [(P c d).2.2.2.2, addIdentity_5, Pi.add_apply]
  refine ⟨{y | ∃ c : σ → ℝ≥0, y = foldrBox l fun α => c α • x α},
    ⟨⟨0, ((foldrBoxIdentity 0 x _).symm.trans (zero_smul' _)).symm⟩, ?_, ?_, ?_⟩, fun α => ?_, ?_⟩
  · exact fun a _ ⟨c, e⟩ => ⟨fun α => a * c α, e ▸ (foldrBoxIdentity a _ _).trans (by simp [mul_smul])⟩
  · exact fun _ ⟨c, e⟩ _ ⟨d, e'⟩ => ⟨c + d, e ▸ e' ▸ prodMulDistribHprod c d⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ _ ⟨e, rfl⟩
    rw [prodMulDistribHprod, (P e (c + d)).2.2.2.1, (P e c).2.2.2.1, (P e d).2.2.2.1, ← List.sum_map_add]
    refine congrArg _ (List.map_congr_left fun α _ => ?_)
    simp only [Pi.add_apply, RadialMetricAction.matrixIdentity_4, RadialMetricAction.matrixIdentity_2, NNReal.coe_add]
    ring
  · refine ⟨fun β => if β = α then 1 else 0, ?_⟩
    rw [foldrBoxIdentity_2 (a := α) (fun i hi => by simp [hi]) hl]
    simp [hσ]
  · exact fun _ ⟨c, e⟩ => e ▸ (P c c).1


private theorem matrixIdentityTop {a a' y : W.M.F} (h : L2Filtration.IsOpposite a a') (hy : conePairing a y = 0)
    (hy' : conePairing a' y = 0) :
    L2Filtration.PairingsCancelOnSteps a a' y ∧ conePairing a y = 0 ∧ conePairing a' y = 0 :=
  ⟨(L2Filtration.IsOpposite.sEqStep h y).2 (by rw [RadialMetricAction.matrixIdentity y a, RadialMetricAction.matrixIdentity y a', hy, hy', add_zero]),
    hy, hy'⟩

theorem matrixIdentity_58 {B : FamElimInrDepNilData} {a a' y : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ B.subringInProof_3 a)
    (ha' : IsPolarToInvariants a' ∧ B.subringInProof_3 a') (hy : B.subalgebraMvPolynomial W y) : L2Filtration.PairingsCancelOnSteps a a' y ∧ conePairing a y = 0 ∧ conePairing a' y = 0 :=
  matrixIdentityTop h (matrixEqZero_8 ha.1 ha.2 hy) (matrixEqZero_8 ha'.1 ha'.2 hy)

theorem matrixIdentity_97 {a a' p : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ SubmoduleMatrixSubmoduleSize_2 a) (ha' : IsPolarToInvariants a' ∧ SubmoduleMatrixSubmoduleSize_2 a')
    (hp : IsRenamingInvariant p) : L2Filtration.PairingsCancelOnSteps a a' p ∧ conePairing a p = 0 ∧ conePairing a' p = 0 :=
  matrixIdentityTop h (IsPolarToInvariants.matrixEqZero_10 ha.1 ha.2 hp) (IsPolarToInvariants.matrixEqZero_10 ha'.1 ha'.2 hp)

private theorem matrixCondition_69 [W.IsDense] {a a' x : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ SubmoduleMatrixSubmoduleSize_2 a)
    (ha' : IsPolarToInvariants a' ∧ SubmoduleMatrixSubmoduleSize_2 a') (hx : IsPolarToInvariants x) (hk : L2Filtration.PairingsCancelOnSteps a a' x) (c : ℝ≥0) :
    IsPolarToInvariants (x ⊞₂ c • a) := fun p hp => by
  obtain ⟨mvPolynomialIff, hap, -⟩ := matrixIdentity_97 h ha ha' hp
  rw [RadialMetricAction.matrixIdentity, matrixIdentity_1208 h hk mvPolynomialIff c, RadialMetricAction.matrixIdentity p x, RadialMetricAction.matrixIdentity p a, hap, mul_zero,
    add_zero]
  exact hx p hp

theorem matrixCondition_5 {a a' x : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ SubmoduleMatrixSubmoduleSize_2 a)
    (ha' : IsPolarToInvariants a' ∧ SubmoduleMatrixSubmoduleSize_2 a')
    (hx : IsPolarToInvariants x) (hk : L2Filtration.PairingsCancelOnSteps a a' x) (c : ℝ≥0) : IsPolarToInvariants (x ⊞₂ c • a) ∧ IsPolarToInvariants (x ⊞₂ c • a') :=
  ⟨matrixCondition_69 h ha ha' hx hk c, matrixCondition_69 (L2Filtration.IsOpposite.symm h) ha' ha hx hk.symm c⟩

theorem aevalIdentity_5 {B : FamElimInrDepNilData} {x pointSubmodule : W.M.F} (hx : IsPolarToInvariants x ∧ B.subringInProof_3 x) (hxc : IsPolarToInvariants pointSubmodule ∧ B.subringInProof_3 pointSubmodule)
    (h : x ⊞₂ pointSubmodule = B.top W) :
    L2Filtration.IsOpposite x (pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) ∧ IsPolarToInvariants (pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) ∧ B.subringInProof_3 (pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) ∧
    ∀ u, B.subringInProof_3 u → (L2Filtration.PairingsCancelOnSteps x (pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) u ↔ conePairing u (B.top W) ≤ conePairing u x + conePairing u pointSubmodule) := by
  have ihInProof_2 := (FamElimInrDepNilData.topInProof (W := W) B).symm
  have toSubringInProof := (FamElimInrDepNilData.topInProof_3 hxc.2).symm
  have topInProof : L2Filtration.IsOpposite x (box pointSubmodule (FamElimInrDepNilData.existsCharZeroIsAlgClosed W B)) := by
    unfold L2Filtration.IsOpposite
    rw [← L2Filtration.IsOpposite.elimShiftEq ihInProof_2 (FamElimInrDepNilData.topInProof_3 hx.2).symm toSubringInProof, h]
    exact FamElimInrDepNilData.topInProof B
  have hSubringTopIdentity := (FamElimInrDepNilData.subringTop (W := W) B).2
  refine ⟨topInProof, fun p hp => ?_, (subringIsClosed (X := W.M.F) B).1.box _ hxc.2 _ hSubringTopIdentity,
    fun u hu => ?_⟩
  · have hoff : FamElimInrDepNilData.subalgebraMvPolynomial W B p := IsFixedByStabilizer.existsMvPolynomialAeval (IsRenamingInvariant.aevalEqU hp fun _ => ())
      ⟨⟨∅, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
    rw [matrixIdentity, L2Filtration.IsOpposite.matrixBound ihInProof_2 toSubringInProof (FamElimInrDepNilData.lamInProof_4 hoff).symm, matrixIdentity p, matrixIdentity p]
    linarith [matrixEqZero_8 hxc.1 hxc.2 hoff, matrixEqZero_8 (FamElimInrDepNilData.topInProof_2 B).2 hSubringTopIdentity hoff]
  · have e := (L2Filtration.IsOpposite.sEqStep (FamElimInrDepNilData.topInProof B) u).1 (FamElimInrDepNilData.topInProof_3 hu)
    have le := L2Filtration.IsOpposite.matrixNonpos topInProof u
    rw [L2Filtration.IsOpposite.sEqStep topInProof]
    rw [L2Filtration.IsOpposite.matrixBound ihInProof_2 toSubringInProof (FamElimInrDepNilData.topInProof_3 hu).symm] at le ⊢
    constructor <;> intro h <;> linarith


theorem matrixCondition_4 (h : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration W.F) {x : W.M.F} (hx : x.firstMoment = 0) : IsPolarToInvariants x := by
  intro p hp
  have dense : ∀ S : W.M.Sub Unit, ∀ ε > 0, ∃ S', W.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε := fun S =>
    (by rw [GaussianGeometry.IsDense.dense]; trivial : S ∈ W.M.genClosure W.stepSubspaces Unit)
  have e : p.shiftByNegFirstMoment.shift p.firstMoment = p := by
    simp only [L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity, neg_add_cancel, L2Filtration.natAbsEqX]
  rw [← e, L2Filtration.matrixIdentity_26, W.valueEqZero_97 h dense p fun g => hp g, matrixEqZero, hx,
    mul_zero, add_zero]


end ArithmeticProofFramework.ResidueGeometry
