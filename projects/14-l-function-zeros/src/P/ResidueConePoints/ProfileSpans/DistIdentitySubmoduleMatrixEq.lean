module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueConePoints.ProfileSpans.IndepHshift
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.ColIdentityBallData

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem boxInProof_22 {G G' : Set W.M.F} (h : G ⊆ G') {y : W.M.F} (hy : BoxAPosCases G y) : BoxAPosCases G' y := by
  induction hy with
  | pt hx => exact BoxAPosCases.pt (h hx)
  | box _ _ ih₁ ih₂ => exact BoxAPosCases.box ih₁ ih₂

theorem coneRevInclusion {J J' : Set ℝ} (h : J ⊆ J') : coneRev_4 S n Z J ⊆ coneRev_4 S n Z J' := by
  rintro x ⟨t, u, ht, htJ, rfl⟩
  exact ⟨t, u, ht, fun i j μ hμ => htJ i j μ fun hGt_32 => hμ (h hGt_32), rfl⟩

theorem submoduleMatrix_95 (hZImpl : IsUniformLocal Z) {J : Set ℝ} {y : W.M.F} (hy : BoxAPosCases (coneRev_4 S n Z J) y) :
    IsFixedByStabilizer Z y := by
  induction hy with
  | pt hx =>
    obtain ⟨t, u, ht, -, rfl⟩ := hx
    exact submoduleMatrix_22 S ht hZImpl u
  | box _ _ ih₁ ih₂ => exact submoduleMatrix_61 ih₁ ih₂

theorem matrixNonneg_38 (hZImpl : IsUniformLocal Z) {t : FinSignTypeAttributeData r} (ht : MeasurableConditionCondition n t) (u : SpecAlgebraicClosureCarrier) {Y : W.M.F}
    (hY : IsFixedByStabilizer Z Y) : 0 ≤ conePairing (coneRev S n t Z u) Y :=
  matrixNonneg_15 S ht hZImpl u (hY.impMono hZImpl.1)

theorem measurableConditionGt_7 {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ≥0) :
    MeasurableCondition n (coneInProof_2 n (I.indicator fun _ => c)) :=
  measurableConditionGt (measurable_const.indicator hI)
    ⟨c, fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by positivity)⟩ le_rfl

theorem haveINeZeroGt (hW : IooCondition) (hZImpl : IsUniformLocal Z) :
    entropyFiltration W Z = lNeCard S n (fun _ => coneInProof_2 n 1) Z := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hc : ∀ α, IsUniformLocal fun ω => Z ω α := fun α => ((iffCardSubmoduleIndep (E := fun α ω => Z ω α)).1 hZImpl).1 α
  rw [spanIdentity_18 (e := fun α ω => Z ω α) hZImpl Finset.univ fun ω ω' => by simp [funext_iff]]
  simp only [lNeCard]
  refine spanIdentity fun α _ => ?_
  rw [tendstoGtSingle S hW le_rfl (hc α)]
  congr 1
  funext ω
  exact (ZMod.natCast_zmod_val _).symm

theorem indicatorIdentity_19 (I : Set ℝ) :
    (fun _ : Fin (r + 1) => coneInProof_2 n (1 : ℝ → ℝ≥0)) =
      (fun _ => coneInProof_2 n (I.indicator fun _ => 1)) + fun _ => coneInProof_2 n (Iᶜ.indicator fun _ => 1) := by
  funext α m μ
  simp only [Pi.add_apply, coneInProof_2]
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
  · simp

theorem coneIdentity_47 {I : Set ℝ} {t : FinSignTypeAttributeData r} (ht : ArtinLSeriesCondition_9 Iᶜ t) :
    coneInProof_3 p n (fun _ => coneInProof_2 n 1) t = coneInProof_3 p n (fun _ => coneInProof_2 n (Iᶜ.indicator fun _ => 1)) t := by
  unfold coneInProof_3 cardEqT
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < n := Finset.mem_range.1 hm
  unfold weightInner
  congr 1
  funext μ
  simp only [coneInProof_2, if_pos hm', ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply]
  by_cases hμ : μ ∈ I
  · have h0 : t i m μ = 0 := ht i m μ (by simpa using hμ)
    simp [h0]
  · simp only [Set.indicator]
    split_ifs <;> simp_all

theorem matrixNonpos_5 {F a b Y : W.M.F} (hF : F = a ⊞₂ b) (h : conePairing F Y ≤ conePairing b Y) : conePairing a Y ≤ 0 := by
  have h2 := matrixBound Y a b
  rw [← hF, matrixIdentity Y a, matrixIdentity Y b, matrixIdentity Y F] at h2
  linarith

theorem matrixNonpos_12 (hW : IooCondition) (hZImpl : IsUniformLocal Z) {I : Set ℝ} (hI : MeasurableSet I)
    {Y : W.M.F} (hY : BoxAPosCases (coneRev_4 S n Z Iᶜ) Y) :
    conePairing (lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (I.indicator fun _ => 1)) Z) Y ≤ 0 := by
  have hbIImpl := measurableConditionGt_7 (n := n) hI 1
  have hBijOnGt := measurableConditionGt_7 (n := n) hI.compl 1
  have h1 : MeasurableCondition n (coneInProof_2 n (1 : ℝ → ℝ≥0)) :=
    measurableConditionGt measurable_const ⟨1, fun _ => le_rfl⟩ le_rfl
  have hEncardEqLtOfLeOfLt : MeasurableConditionCondition n (fun _ : Fin (r + 1) => coneInProof_2 n (1 : ℝ → ℝ≥0)) := fun _ => h1
  have evalEvalInProof_14 : MeasurableConditionCondition n (fun _ : Fin (r + 1) => coneInProof_2 n (Iᶜ.indicator fun _ => (1 : ℝ≥0))) := fun _ => hBijOnGt
  have hF : entropyFiltration W Z = lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (I.indicator fun _ => 1)) Z ⊞₂
      lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (Iᶜ.indicator fun _ => 1)) Z := by
    rw [haveINeZeroGt S hW hZImpl, indicatorIdentity_19 I]
    exact addIdentity_18 S (fun _ => hbIImpl) (fun _ => hBijOnGt) hZImpl
  have key : ∀ {y : W.M.F}, BoxAPosCases (coneRev_4 S n Z Iᶜ) y → IsFixedByStabilizer Z y ∧
      conePairing (entropyFiltration W Z) y ≤ conePairing (lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      obtain ⟨t, u, ht, indicatorInProof_20, rfl⟩ := hx
      refine ⟨submoduleMatrix_22 S ht hZImpl u, le_of_eq ?_⟩
      rw [haveINeZeroGt S hW hZImpl, ← coneIdentity_7 S hEncardEqLtOfLeOfLt (fun _ => rfl) hZImpl u,
        ← coneIdentity_7 S evalEvalInProof_14 (fun _ => rfl) hZImpl u, matrixIdentity_32 S hEncardEqLtOfLeOfLt ht hZImpl u, matrixIdentity_32 S evalEvalInProof_14 ht hZImpl u]
      exact coneIdentity_47 indicatorInProof_20
    | box _ _ ih₁ ih₂ =>
      refine ⟨submoduleMatrix_61 ih₁.1 ih₂.1, ?_⟩
      rw [matrixIdentity_74 hZImpl ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (matrixBound _ _ _)
  exact matrixNonpos_5 hF (key hY).2

theorem matrixEq_5 {x y z : W.M.F} (h : conePairing x (y ⊞₂ z) ≤ conePairing x y + conePairing x z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hu : radius ((x ⊞₂ y) ⊞₂ z) ^ 2 =
      radius x ^ 2 + radius y ^ 2 + 2 * conePairing x y + radius z ^ 2 + 2 * conePairing (x ⊞₂ y) z := by
    rw [powEqMatrix, powEqMatrix]
  have hvImpl : radius (x ⊞₂ (y ⊞₂ z)) ^ 2 =
      radius x ^ 2 + (radius y ^ 2 + radius z ^ 2 + 2 * conePairing y z) + 2 * conePairing x (y ⊞₂ z) := by
    rw [powEqMatrix, powEqMatrix]
  have hself : ∀ a : W.M.F, conePairing a a = radius a ^ 2 := fun a => by simp only [RadialMetricAction.conePairing, dist_self]; ring
  have h1 := matrixBound ((x ⊞₂ y) ⊞₂ z) x (y ⊞₂ z)
  have h2 := matrixBound ((x ⊞₂ y) ⊞₂ z) y z
  have h3 := matrixBound x (x ⊞₂ y) z
  have h3Impl := matrixBound x x y
  have h4 := matrixBound y (x ⊞₂ y) z
  have h4Impl := matrixBound y y x
  have h5 := matrixBound z (x ⊞₂ y) z
  rw [boxMidIdentityEq y x] at h4Impl
  have hd : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = radius ((x ⊞₂ y) ⊞₂ z) ^ 2 +
      radius (x ⊞₂ (y ⊞₂ z)) ^ 2 - 2 * conePairing ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) := by
    simp only [RadialMetricAction.conePairing]; ring
  have hc1 := matrixIdentity ((x ⊞₂ y) ⊞₂ z) x
  have hc2Impl := matrixIdentity ((x ⊞₂ y) ⊞₂ z) y
  have hc3 := matrixIdentity ((x ⊞₂ y) ⊞₂ z) z
  have hc4Impl := matrixIdentity y x
  have complexInProof_9 := matrixIdentity (x ⊞₂ y) z
  have hxx := hself x
  have hyyImpl := hself y
  have hzzImpl := hself z
  have hle : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 ≤ 0 := by linarith
  have h0 : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

end ArtinLSeries.IndicatorProfiles.ColIdentityBallData

namespace ArtinLSeries.IndicatorProfiles

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem matrixNonpos_11 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) {I : Set ℝ}
    (hI : MeasurableSet I) {t : FinSignTypeAttributeData r} (ht : MeasurableConditionCondition n t) (indicatorInProof_20 : ArtinLSeriesCondition_9 I t) (u : SpecAlgebraicClosureCarrier) {Y : W.M.F}
    (hY : BoxAPosCases (coneRev_4 S n Z Iᶜ) Y) :
    conePairing (coneRev S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := ColIdentityBallData.measurableConditionGt_7 (n := n) hI c
  have hle : ∀ i m μ, t i m μ ≤ coneInProof_2 n (I.indicator fun _ => c) m μ := by
    intro i m μ
    simp only [coneInProof_2]
    split_ifs with hm
    · by_cases hμ : μ ∈ I
      · rw [Set.indicator_of_mem hμ]
        exact (hB i m μ).trans (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i))
      · rw [indicatorInProof_20 i m μ hμ]
        positivity
    · simp [(ht i).2.2.2 m (not_lt.1 hm)]
  have hSubmoduleMatrixIdentity_4 := ColIdentityBallData.submoduleMatrix_95 S hZImpl hY
  have h1 := ColIdentityBallData.matrixBound_119 S hZImpl ht hη hle u hZImpl.1 hSubmoduleMatrixIdentity_4
  have hsmImpl : lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (I.indicator fun _ => c)) Z =
      c • lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (I.indicator fun _ => 1)) Z := by
    rw [← coreIdentityConeEq S (fun _ => ColIdentityBallData.measurableConditionGt_7 hI 1) c hZImpl]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, coneInProof_2]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [hsmImpl, matrixIdentity_4] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (ColIdentityBallData.matrixNonpos_12 S hW hZImpl hI hY))

theorem spanEqConeRev (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) {κ : Type} (s : Finset κ)
    (I : κ → Set ℝ) (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I)
    (t : κ → FinSignTypeAttributeData r) (ht : ∀ k, MeasurableConditionCondition n (t k)) (indicatorInProof_20 : ∀ k, ArtinLSeriesCondition_9 (I k) (t k)) (u : κ → SpecAlgebraicClosureCarrier) :
    radius (boxSum s fun k => coneRev S n (t k) Z (u k)) ^ 2 = ∑ k ∈ s, radius (coneRev S n (t k) Z (u k)) ^ 2 := by
  classical
  have injectiveWord : ∀ (l : List κ) (J : Set ℝ), l ≠ [] → (∀ k ∈ l, ArtinLSeriesCondition_9 J (t k)) →
      BoxAPosCases (coneRev_4 S n Z J) ((l.map fun k => coneRev S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l J
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons k l ih =>
      intro _ hl
      have hk : coneRev S n (t k) Z (u k) ∈ coneRev_4 S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
      by_cases hNeInProof : l = []
      · subst hNeInProof
        simpa using BoxAPosCases.pt hk
      · exact BoxAPosCases.box (BoxAPosCases.pt hk) (ih hNeInProof fun j hj => hl j (by simp [hj]))
  have hmainImpl : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      radius ((l.map fun k => coneRev S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => radius (coneRev S n (t k) Z (u k)) ^ 2).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp [radius]
    | cons k l ih =>
      intro hnd hs
      have hToListEqSublist := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [powEqMatrix, ih hToListEqSublist.2 fun j hj => hs j (by simp [hj])]
      have h0 : conePairing (coneRev S n (t k) Z (u k))
          ((l.map fun k => coneRev S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) = 0 := by
        by_cases hNeInProof : l = []
        · subst hNeInProof
          simp
        · have hon : ∀ j ∈ l, ArtinLSeriesCondition_9 (I k)ᶜ (t j) := by
            intro j hj i m μ hμ
            have hjk : j ≠ k := fun h => hToListEqSublist.1 (h ▸ hj)
            have hd : Disjoint (I j) (I k) :=
              hdis (Finset.mem_coe.2 (hs j (by simp [hj]))) (Finset.mem_coe.2 (hs k (by simp))) hjk
            exact indicatorInProof_20 j i m μ fun hFinsuppIdentity => Set.disjoint_left.1 hd hFinsuppIdentity (by simpa using hμ)
          have hw := injectiveWord l (I k)ᶜ hNeInProof hon
          exact le_antisymm (matrixNonpos_11 S hW hn hZImpl (hI k) (ht k) (indicatorInProof_20 k) (u k) hw)
            (ColIdentityBallData.matrixNonneg_38 S hZImpl (ht k) (u k) (ColIdentityBallData.submoduleMatrix_95 S hZImpl hw))
      rw [h0]
      ring
  rw [boxSum, hmainImpl s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk,
    Finset.sum_map_toList]

theorem boxDisjointRightEq (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) {I J K : Set ℝ}
    (hI : MeasurableSet I) (hJImpl : MeasurableSet J) (hK : MeasurableSet K) (hIJ : Disjoint I J)
    (hIK : Disjoint I K) (hJK : Disjoint J K) {x y z : W.M.F} (hx : x ∈ coneRev_4 S n Z I)
    (hy : BoxAPosCases (coneRev_4 S n Z J) y) (hz : BoxAPosCases (coneRev_4 S n Z K) z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨t, u, ht, indicatorInProof_20, rfl⟩ := hx
  have hyI := ColIdentityBallData.boxInProof_22 (ColIdentityBallData.coneRevInclusion S fun μ hμ => Set.disjoint_right.1 hIJ hμ) hy
  have hzI := ColIdentityBallData.boxInProof_22 (ColIdentityBallData.coneRevInclusion S fun μ hμ => Set.disjoint_right.1 hIK hμ) hz
  refine ColIdentityBallData.matrixEq_5 ?_
  have h1 := matrixNonpos_11 S hW hn hZImpl hI ht indicatorInProof_20 u (BoxAPosCases.box hyI hzI)
  have h2 := ColIdentityBallData.matrixNonneg_38 S hZImpl ht u (ColIdentityBallData.submoduleMatrix_95 S hZImpl hy)
  have h3 := ColIdentityBallData.matrixNonneg_38 S hZImpl ht u (ColIdentityBallData.submoduleMatrix_95 S hZImpl hz)
  linarith

theorem distIdentitySubmoduleMatrixEq (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hZImpl : IsUniformLocal Z) {Δ : Type} {Z' : MixedSampleSpace → Δ}
    (indepInProof_43 : Indep Z Z') {I J : Set ℝ} (hI : MeasurableSet I) (hJImpl : MeasurableSet J) (hIJ : Disjoint I J)
    {x y w : W.M.F} (hx : BoxAPosCases (coneRev_4 S n Z I) x) (hy : BoxAPosCases (coneRev_4 S n Z J) y) (hw : IsFixedByStabilizer Z' w)
    (hNBound_6 : IsPolarToInvariants w) :
    (x ⊞₂ y) ⊞₂ w = x ⊞₂ (y ⊞₂ w) := by
  have e := (distIdentity_3 indepInProof_43.symm hNBound_6 hw (ColIdentityBallData.submoduleMatrix_95 S hZImpl hy) (ColIdentityBallData.submoduleMatrix_95 S hZImpl hx)).2
  calc (x ⊞₂ y) ⊞₂ w = w ⊞₂ (y ⊞₂ x) := by rw [boxMidIdentityEq, boxMidIdentityEq x y]
    _ = (w ⊞₂ y) ⊞₂ x := e
    _ = x ⊞₂ (y ⊞₂ w) := by rw [boxMidIdentityEq, boxMidIdentityEq w y]

end ArtinLSeries.IndicatorProfiles
