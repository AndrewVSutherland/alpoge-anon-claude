module
public import P.PrimeDigitModels.WeightApproximation.CardGam

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory
open ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}


omit [W.IsDense] in
private theorem coneIdentity_52 (g : mixedRenamingGroup) (y : W.M.F) :
    g • y = FiniteMassSubmoduleSystem.mapFiltration (W.act.hom g) (fun A => W.rank_act g Unit A) y := by
  show W.actFiltration g y = _
  apply L2Filtration.ext
  funext a
  rw [FiniteMassSubmoduleSystem.coneEqApp, GaussianGeometry.stepEqAct]

omit [W.IsDense] in
private theorem coneIdentityGt (g : mixedRenamingGroup) (N' : Finset (OnePoint (PrimeFieldClosure p))) (z : OnePoint (PrimeFieldClosure p) → W.M.F)
    (s : OnePoint (PrimeFieldClosure p)) : g • frobeniusLimit p N' z s = frobeniusLimit p N' (fun v => g • z v) s := by
  simp only [coneIdentity_52]
  rw [appRangeCondition]

omit [W.IsDense] in
private theorem hLEq (g : mixedRenamingGroup) (x y : W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y :=
  W.subgroupEquivNatAbsEq_2 g x y

omit [W.IsDense] in
private theorem hLEq_2 (g : mixedRenamingGroup) (c : ℝ≥0) (x : W.M.F) : g • (c • x) = c • (g • x) :=
  W.subgroupEquivNatAbsEq g c x

omit [W.IsDense] in
private theorem matrixCondition_54 (hn : 1 ≤ n) (hE : IsUniformLocal (pairVariables E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v)
    {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') : MatrixCondition_2 E₁ E₂ w (onePointZMod E₁ E₂ w) L := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, -, rfl, -, u, hu⟩ := hF
  obtain ⟨ω₁, h₁⟩ := IsUniformLocal.surjective hE ((1, 0) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  obtain ⟨ω₂, h₂⟩ := IsUniformLocal.surjective hE ((0, 1) : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)))
  have a₁ : E₁ ω₁ = 1 := congrArg Prod.fst h₁
  have b₁ : E₂ ω₁ = 0 := congrArg Prod.snd h₁
  have a₂ : E₁ ω₂ = 0 := congrArg Prod.fst h₂
  have b₂ : E₂ ω₂ = 1 := congrArg Prod.snd h₂
  have e₁ := hu ω₁
  have e₂ := hu ω₂
  have hc : ∀ x : ZMod p, digitAt p 0 ((x.val : ℕ) : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [zModIdentity_12, map_natCast, ZMod.natCast_zmod_val]
  have hc' : ∀ x : ZMod p, digitAt p 0 (x.cast : ZMod (p ^ (n + 1))) = x := by
    intro x
    rw [← ZMod.natCast_val, hc]
  have hd1Impl : digitAt p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by rw [zModIdentity_12, map_one]
  have hd0Impl : digitAt p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by rw [zModIdentity_12, map_zero]
  refine ⟨Matrix.of ![onePointZMod (p := p) (Ω := Fin 2) (fun i => if i = 0 then 1 else 0)
    (fun i => if i = 0 then 0 else 1) w, g 0], ?_, ?_, rfl, 1, fun ω => by simp⟩
  · rw [isUnitIffZMod, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [natDegreeNeEval, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a₁, b₁, a₂, b₂,
      mul_one, mul_zero, add_zero, zero_add] at e₁ e₂
    have hsub : ∀ x y : ZMod (p ^ (n + 1)), digitAt p 0 (x - y) = digitAt p 0 x - digitAt p 0 y := by
      intro x y
      simp only [zModIdentity_12, map_sub]
    rw [hsub, zModIdentity_6, zModIdentity_6, e₁, e₂]
    induction w using OnePoint.rec with
    | infty =>
      induction v using OnePoint.rec with
      | infty => exact absurd rfl hvw
      | coe s =>
        simp [onePointZMod, a₁, b₁, hd1Impl, hd0Impl]
    | coe s' =>
      induction v using OnePoint.rec with
      | infty =>
        simp [onePointZMod, b₁, b₂, hd1Impl, hd0Impl, hc']
      | coe s =>
        have hs : s' ≠ s := fun h => hvw (by rw [h])
        simp [onePointZMod, a₁, b₁, a₂, b₂, hd1Impl, hc']
        intro h
        have h' : (u : ZMod p) * (s - s') = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact u.ne_zero h''
        · exact hs (sub_eq_zero.1 h'').symm
  · funext ω
    induction w using OnePoint.rec with
    | infty => simp [natDegreeNeEval, onePointZMod, Fin.sum_univ_two]
    | coe s' => simp [natDegreeNeEval, onePointZMod, Fin.sum_univ_two]

private theorem matrixConditionMatrixConditionEq_2 (hn : 1 ≤ n) {b e : ℕ → ℝ → ℝ≥0} (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (hint : ∀ m, ∀ μ ∈ windowRange p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (hMem_46 : ∀ μ ∈ windowRange p, b 0 μ ≤ ϱ)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : w ≠ v) {L L' : MixedSampleSpace → ZMod (p ^ n)}
    (hF : MatrixCondition_2 E₁ E₂ v L L') {M : ℕ} {Z : MixedSampleSpace → Fin M → ZMod (p ^ n)} (hT : IsUniformLocal (pairVariables (pairVariables E₁ E₂) Z))
    (σ : mixedRenamingGroup) (hMatrixZModEqAdd : moveVar σ L = L) (hLocEqZ : moveVar σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (locInProof_67 : moveVar σ (onePointZMod E₁ E₂ w) = fun ω => onePointZMod E₁ E₂ w ω + κ (Z ω)) :
    σ • (labSpanRange S n b e E₁ E₂ w ⊞₂ ϱ • entropyFiltration W Z) = labSpanRange S n b e E₁ E₂ w ⊞₂ ϱ • entropyFiltration W Z := by
  have hContinuousIdentity := matrixCondition_54 hn hE hvw hF
  have derivInProof_3 : IsUniformLocal (pairVariables (onePointZMod E₁ E₂ w) L) := MatrixCondition_2.finTwoArrowEquivLinearIndependent hE hContinuousIdentity
  have hX : IsUniformLocal (onePointZMod E₁ E₂ w) := derivInProof_3.computableGt
  have hL : IsUniformLocal L := derivInProof_3.snd
  have hZImpl : IsUniformLocal Z := hT.snd
  have hEZ : Indep (pairVariables E₁ E₂) Z := hT.pEqZero
  have hfX := (injEqSumUnivTwo hContinuousIdentity).1
  have hFLNePolynomial := (injEqSumUnivTwo hContinuousIdentity).2
  have hIndepIdentity_96 : Indep Z (pairVariables L (onePointZMod E₁ E₂ w)) :=
    hEZ.symm.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z) fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      exact ⟨hFLNePolynomial ω ω' (by simp [pairVariables, h.1, h.2]), hfX ω ω' (by simp [pairVariables, h.1, h.2])⟩
  have hIndepEqElim_3 : Indep L (pairVariables Z (onePointZMod E₁ E₂ w)) := (hIndepIdentity_96.elimInProof derivInProof_3.pEqZero.symm).2
  have hXZ : Indep (onePointZMod E₁ E₂ w) Z := hEZ.mono hfX (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
  have hX' : IsUniformLocal (fun ω => onePointZMod E₁ E₂ w ω + κ (Z ω)) :=
    (IsUniformLocal.addGt (indepIff.2 ⟨hX, hZImpl, hXZ⟩) κ).computableGt
  have hSubmoduleMatrixEqMono_2 : IsFixedByStabilizer (pairVariables Z (onePointZMod E₁ E₂ w)) (ϱ • entropyFiltration W Z) :=
    (submoduleMatrix_84 ϱ hZImpl).mono (ExportDependsOnTheory.submoduleInjective Z _)
  have hSubmoduleMatrixIdentity_23 : IsFixedByStabilizer (pairVariables Z (onePointZMod E₁ E₂ w)) (spanRange S n b (onePointZMod E₁ E₂ w)) :=
    ((spanRange_4 S hb).eqv.aevalEqU hX).mono (ExportDependsOnTheory.submoduleInjective_2 _ _)
  have hSubmoduleMatrixIdentity_27 : IsFixedByStabilizer (pairVariables Z (onePointZMod E₁ E₂ w)) (spanRange S n b fun ω => onePointZMod E₁ E₂ w ω + κ (Z ω)) :=
    ((spanRange_4 S hb).eqv.aevalEqU hX').mono fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : IsPolarToInvariants (spanRange S n e L) := (spanRange_4 S he).isCentered L hL
  have hSubmoduleMatrixEqEqv_8 : IsFixedByStabilizer L (spanRange S n e L) := (spanRange_4 S he).eqv.aevalEqU hL
  rw [spanRangeIdentity_6 S hb he hint hE hContinuousIdentity, hLEq, hLEq, hLEq_2,
    (spanRange_4 S hb).eqv σ _ hX, locInProof_67, (spanRange_4 S he).eqv σ L hL, hMatrixZModEqAdd, eqvSubmodule σ Z hZImpl, hLocEqZ,
    boxMidIdentityEq (spanRange S n b _) (spanRange S n e L), ← (distIdentity_3 hIndepEqElim_3 hN hSubmoduleMatrixEqEqv_8 hSubmoduleMatrixIdentity_27 hSubmoduleMatrixEqMono_2).2,
    spanRangeIdentity_3 S κ hb hMem_46 hX hXZ, (distIdentity_3 hIndepEqElim_3 hN hSubmoduleMatrixEqEqv_8 hSubmoduleMatrixIdentity_23 hSubmoduleMatrixEqMono_2).2, boxMidIdentityEq (spanRange S n e L)]

private theorem hlengthMatrixConditionEq {b e : ℕ → ℝ → ℝ≥0} (hb : MeasurableCondition n b) (he : MeasurableCondition n e)
    (hint : ∀ m, ∀ μ ∈ windowRange p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {ϱ : ℝ≥0} (hMem_56 : ∀ μ ∈ windowRange p, e 0 μ ≤ ϱ)
    (hE : IsUniformLocal (pairVariables E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)}
    (hF : MatrixCondition_2 E₁ E₂ v L L') {M : ℕ} {Z : MixedSampleSpace → Fin M → ZMod (p ^ n)} (hT : IsUniformLocal (pairVariables (pairVariables E₁ E₂) Z))
    (σ : mixedRenamingGroup) (hMatrixZModEqAdd : moveVar σ L = L) (hLocEqZ : moveVar σ Z = Z) (κ : (Fin M → ZMod (p ^ n)) → ZMod (p ^ n))
    (hYBound_2 : moveVar σ L' = fun ω => L' ω + κ (Z ω)) :
    σ • (labSpanRange S n b e E₁ E₂ v ⊞₂ ϱ • entropyFiltration W Z) = labSpanRange S n b e E₁ E₂ v ⊞₂ ϱ • entropyFiltration W Z := by
  have hlength : IsUniformLocal (pairVariables L L') := MatrixCondition_2.finTwoArrowEquivLinearIndependent hE hF
  have hL : IsUniformLocal L := hlength.computableGt
  have hL' : IsUniformLocal L' := hlength.snd
  have hZImpl : IsUniformLocal Z := hT.snd
  have hEZ : Indep (pairVariables E₁ E₂) Z := hT.pEqZero
  have hFLNePolynomial := (injEqSumUnivTwo hF).1
  have hLatticeEqBy_3 := (injEqSumUnivTwo hF).2
  have hIndepIdentity_90 : Indep Z (pairVariables L L') :=
    hEZ.symm.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z) fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      exact ⟨hFLNePolynomial ω ω' (by simp [pairVariables, h.1, h.2]), hLatticeEqBy_3 ω ω' (by simp [pairVariables, h.1, h.2])⟩
  have hIndepEqElim_4 : Indep L (pairVariables Z L') := (hIndepIdentity_90.elimInProof hlength.pEqZero).2
  have algebraMapInProof_154 : Indep L' Z := hEZ.mono hLatticeEqBy_3 (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
  have hY' : IsUniformLocal (fun ω => L' ω + κ (Z ω)) := (IsUniformLocal.addGt (indepIff.2 ⟨hL', hZImpl, algebraMapInProof_154⟩) κ).computableGt
  have hSubmoduleMatrixEqMono_2 : IsFixedByStabilizer (pairVariables Z L') (ϱ • entropyFiltration W Z) := (submoduleMatrix_84 ϱ hZImpl).mono (ExportDependsOnTheory.submoduleInjective Z _)
  have hSubmoduleMatrixEqEqv_6 : IsFixedByStabilizer (pairVariables Z L') (spanRange S n e L') := ((spanRange_4 S he).eqv.aevalEqU hL').mono (ExportDependsOnTheory.submoduleInjective_2 _ _)
  have hSubmoduleMatrixIdentity_36 : IsFixedByStabilizer (pairVariables Z L') (spanRange S n e fun ω => L' ω + κ (Z ω)) :=
    ((spanRange_4 S he).eqv.aevalEqU hY').mono fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h
      simp only [h.1, h.2]
  have hN : IsPolarToInvariants (spanRange S n b L) := (spanRange_4 S hb).isCentered L hL
  have hSubmoduleMatrixEqEqv_8 : IsFixedByStabilizer L (spanRange S n b L) := (spanRange_4 S hb).eqv.aevalEqU hL
  rw [spanRangeIdentity_6 S hb he hint hE hF, hLEq, hLEq, hLEq_2,
    (spanRange_4 S hb).eqv σ L hL, hMatrixZModEqAdd, (spanRange_4 S he).eqv σ L' hL', hYBound_2, eqvSubmodule σ Z hZImpl, hLocEqZ,
    ← (distIdentity_3 hIndepEqElim_4 hN hSubmoduleMatrixEqEqv_8 hSubmoduleMatrixIdentity_36 hSubmoduleMatrixEqMono_2).2, spanRangeIdentity_3 S κ he hMem_56 hL' algebraMapInProof_154, (distIdentity_3 hIndepEqElim_4 hN hSubmoduleMatrixEqEqv_8 hSubmoduleMatrixEqEqv_6 hSubmoduleMatrixEqMono_2).2]

theorem submonoidEnd_10 (hW : IooCondition) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {lo hi : ℝ}
    (hlo : 0 < lo) (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {v : OnePoint (ZMod p)} {L L' : MixedSampleSpace → ZMod (p ^ n)} (hF : MatrixCondition_2 E₁ E₂ v L L') (t θ : ℝ≥0)
    {I J : Finset MixedAlphabetIndex} {M : ℕ} (hM : 1 ≤ M) {Z : MixedSampleSpace → Fin M → ZMod (p ^ n)} (hZu : IsUniformLocal Z)
    (dependsOnInProof_16 : (FamElimInrDepNilData.cardLeMul J).Is Z) (hI : DependsOn (pairVariables E₁ E₂) (I : Set MixedAlphabetIndex)) (hIJ : Disjoint I J) :
    submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • spanRange S n (coneInProof_2 n (U.indicator 1)) L ⊞₂
        θ • spanRange S n (gam_4 U m (N.card : ℝ≥0)⁻¹) L') (cardGam_3 S n N U m E₁ E₂ hi.toNNReal Z) -
      hi.toNNReal * conePairing (entropyFiltration W L') (θ • spanRange S n (gam_4 U m (N.card : ℝ≥0)⁻¹) L') -
      radius (θ • spanRange S n (gam_4 U m (N.card : ℝ≥0)⁻¹) L') *
        dist (cardGam_3 S n N U m E₁ E₂ hi.toNNReal Z) (submonoidEnd.coeffEqSupport _ (hi.toNNReal • entropyFiltration W Z)) / √(M : ℝ) ≤
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (t • spanRange S n (coneInProof_2 n (U.indicator 1)) L)
        (cardGam_3 S n N U m E₁ E₂ hi.toNNReal Z) := by
  classical
  have hn : 1 ≤ n := by omega
  have hF₀ := hF
  have hlength : IsUniformLocal (pairVariables L L') := MatrixCondition_2.finTwoArrowEquivLinearIndependent hE hF
  have hL : IsUniformLocal L := hlength.computableGt
  have hL' : IsUniformLocal L' := hlength.snd
  have hEZ : Indep (pairVariables E₁ E₂) Z :=
    indepInProof hI (ExportDependsOnTheory.dependsOnInProof_2 dependsOnInProof_16) hIJ
  have hT : IsUniformLocal (pairVariables (pairVariables E₁ E₂) Z) := indepIff.2 ⟨hE, hZu, hEZ⟩
  obtain ⟨g, hg, hGLeSize, hPowerSeries_3, -⟩ := hF₀
  have hgh : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hg
  have hLtInProof_14 : g 0 0 * g⁻¹ 0 1 + g 0 1 * g⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hgh 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have arithmeticConstantTuple_3 : g 1 0 * g⁻¹ 0 1 + g 1 1 * g⁻¹ 1 1 = 1 := by
    have := congrFun (congrFun hgh 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hDependsOnEqBy : DependsOn (pairVariables (pairVariables E₁ E₂) Z) ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    have h1 := hI.mono (show ((I : Set MixedAlphabetIndex)) ⊆ ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) by simp)
    have h2 := (ExportDependsOnTheory.dependsOnInProof_2 dependsOnInProof_16).mono
      (show ((J : Set MixedAlphabetIndex)) ⊆ ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) by simp)
    intro x y hxy
    exact Prod.ext (h1 hxy) (h2 hxy)
  have hex : ∀ j : Fin M, ∃ σ : mixedRenamingGroup, moveVar σ (pairVariables (pairVariables E₁ E₂) Z) =
      pairVariables (fun ω => pairVariables E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z := by
    intro j
    have hT' := IsUniformLocal.addGt hT fun z => (g⁻¹ 0 1 * z j, g⁻¹ 1 1 * z j)
    have hDependsOnIdentity : DependsOn (pairVariables (fun ω => pairVariables E₁ E₂ ω + (g⁻¹ 0 1 * Z ω j, g⁻¹ 1 1 * Z ω j)) Z)
        ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
      intro x y hxy
      have h := hDependsOnEqBy hxy
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      rw [h.1.1, h.1.2, h.2]
      simp
    obtain ⟨σ, -, hσ⟩ := conj hDependsOnEqBy hDependsOnIdentity (ExportDependsOnTheory.bothInProof hT hT')
    exact ⟨σ, hσ⟩
  choose σ hσ using hex
  have hPowIdentity_12 : ∀ j, moveVar (σ j) E₁ = fun ω => E₁ ω + g⁻¹ 0 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.1) (hσ j)
  have hPowIdentity_13 : ∀ j, moveVar (σ j) E₂ = fun ω => E₂ ω + g⁻¹ 1 1 * Z ω j := fun j =>
    funext fun ω => congrArg (fun f => (f ω).1.2) (hσ j)
  have hLocEqZ : ∀ j, moveVar (σ j) Z = Z := fun j => funext fun ω => congrArg (fun f => (f ω).2) (hσ j)
  have hMatrixZModEqAdd : ∀ j, moveVar (σ j) L = L := by
    intro j
    funext ω
    have e1 := congrFun (hPowIdentity_12 j) ω
    have e2 := congrFun (hPowIdentity_13 j) ω
    simp only [moveVar, Function.comp_apply] at e1 e2 ⊢
    rw [hGLeSize]
    simp only [natDegreeNeEval, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * hLtInProof_14
  have hYBound_2 : ∀ j, moveVar (σ j) L' = fun ω => L' ω + Z ω j := by
    intro j
    funext ω
    have e1 := congrFun (hPowIdentity_12 j) ω
    have e2 := congrFun (hPowIdentity_13 j) ω
    simp only [moveVar, Function.comp_apply] at e1 e2 ⊢
    rw [hPowerSeries_3]
    simp only [natDegreeNeEval, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
    linear_combination Z ω j * arithmeticConstantTuple_3
  have locInProof_67 : ∀ j w, moveVar (σ j) (onePointZMod E₁ E₂ w) = fun ω => onePointZMod E₁ E₂ w ω +
      onePointZMod (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * Z ω j := by
    intro j w
    funext ω
    have e1 := congrFun (hPowIdentity_12 j) ω
    have e2 := congrFun (hPowIdentity_13 j) ω
    simp only [moveVar, Function.comp_apply] at e1 e2
    induction w using OnePoint.rec with
    | infty => simpa [moveVar, onePointZMod] using e2
    | coe s =>
      simp only [moveVar, Function.comp_apply, onePointZMod, e1, e2]
      ring
  have hb := measurableConditionGam (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := measurableConditionGam (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ windowRange p, coneInProof_2 m (gam U) i μ ≤ coneInProof_2 (m + 1) (gam U) i μ ∧
      coneInProof_2 (m + 1) (gam U) (i + 1) μ ≤ coneInProof_2 m (gam U) i μ := by
    intro i μ _
    simp only [coneInProof_2]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hgam : ∀ μ, gam U μ ≤ hi.toNNReal := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [gam, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUSubsetIcc hμ).2
    · simp [gam, Set.indicator_of_notMem hμ]
  have hb0Impl : ∀ μ ∈ windowRange p, coneInProof_2 (m + 1) (gam U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [coneInProof_2, Nat.succ_pos m, ite_true]
    exact hgam μ
  have he0 : ∀ μ ∈ windowRange p, coneInProof_2 m (gam U) 0 μ ≤ hi.toNNReal := fun μ _ => by
    simp only [coneInProof_2]
    split_ifs
    · exact hgam μ
    · exact zero_le
  have hMulIdentity_22 : ∀ j s', σ j • (cardGam_3 S n N U m E₁ E₂ hi.toNNReal Z).ringHomBound s' =
      (cardGam_3 S n N U m E₁ E₂ hi.toNNReal Z).ringHomBound s' := by
    intro j s'
    unfold cardGam_3 subfieldInvFun
    have hlab : ∀ w : OnePoint (ZMod p), σ j • (labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w ⊞₂
        hi.toNNReal • entropyFiltration W Z) = labSpanRange S n (coneInProof_2 (m + 1) (gam U)) (coneInProof_2 m (gam U)) E₁ E₂ w ⊞₂
        hi.toNNReal • entropyFiltration W Z := by
      intro w
      by_cases hwv : w = v
      · rw [hwv]
        exact hlengthMatrixConditionEq S hb he hint he0 hE hF hT (σ j) (hMatrixZModEqAdd j) (hLocEqZ j) (fun z => z j) (hYBound_2 j)
      · exact matrixConditionMatrixConditionEq_2 S hn hb he hint hb0Impl hE hwv hF hT (σ j) (hMatrixZModEqAdd j) (hLocEqZ j)
          (fun z => onePointZMod (p := p) (Ω := Unit) (fun _ => g⁻¹ 0 1) (fun _ => g⁻¹ 1 1) w () * z j) (locInProof_67 j w)
    rw [submonoidEnd.matrixMatrixIdentityEq, submoduleIdentity_2, hLEq_2, coneIdentityGt, rangeConditionOnePointEq p _ _ _ _ fun x _ => hlab _]
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hpe := measurableCondition_8 hW hU hUI hm hε
  have hMeasurableConditionIdentity_11 := measurableCondition_7 θ hpe
  have hMeasurableConstIdentity : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hx := measurableCondition_19 (n := n) hMeasurableConstIdentity h1b
  have hxt := measurableCondition_7 t hx
  have hLatticeEqBy_3 := (injEqSumUnivTwo hF).2
  have hFLNePolynomial := (injEqSumUnivTwo hF).1
  have hIndepEqMono_11 : Indep L' Z := hEZ.mono hLatticeEqBy_3 (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
  have hYW : IsUniformLocal (pairVariables L' Z) := indepIff.2 ⟨hL', hZu, hIndepEqMono_11⟩
  have hIndepIdentity_90 : Indep Z (pairVariables L L') :=
    hEZ.symm.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z) fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      exact ⟨hFLNePolynomial ω ω' (by simp [pairVariables, h.1, h.2]), hLatticeEqBy_3 ω ω' (by simp [pairVariables, h.1, h.2])⟩
  have isIntegralInProof_182 : Indep L (pairVariables L' Z) :=
    ((hIndepIdentity_90.elimInProof hlength.pEqZero).2).mono (ExportDependsOnTheory.submoduleInjectiveSubmodule L) fun ω ω' h => by
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have key := submonoidEndBound_7 (cardGam_3 S n N U m E₁ E₂ hi.toNNReal Z) (onePointEmbedding (K := PrimeFieldClosure p) p v) hM hYW isIntegralInProof_182
    ((spanRange_4 S hxt).isCentered L hL) ((spanRange_4 S hxt).eqv.aevalEqU hL) (spanRange_4 S hMeasurableConditionIdentity_11) hi.toNNReal σ hMatrixZModEqAdd hYBound_2 hMulIdentity_22
  rw [matrixMatrixMembershipMem S hx t hL, matrixMatrixMembershipMem S hpe θ hL'] at key
  exact key

end ZeroFreeHalfPlane.HLIndicatorOfNotMemTheory
