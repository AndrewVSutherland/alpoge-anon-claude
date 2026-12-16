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

namespace ArtinLSeries.IndicatorProfiles.FoldrConsFoldrTheory_2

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

theorem submoduleMatrix_190 {Γ : Type} {V : MixedSampleSpace → Γ} {G : Set W.M.F} (hG : ∀ x ∈ G, IsFixedByStabilizer V x) {y : W.M.F}
    (hy : BoxAPosCases G y) : IsFixedByStabilizer V y := by
  induction hy with
  | pt hx => exact hG _ hx
  | box _ _ ih₁ ih₂ => exact submoduleMatrix_61 ih₁ ih₂

theorem submoduleMatrix_95 (hZImpl : IsUniformLocal Z) {J : Set ℝ} {y : W.M.F} (hy : BoxAPosCases (coneRev_4 S n Z J) y) :
    IsFixedByStabilizer Z y :=
  submoduleMatrix_190 (G := coneRev_4 S n Z J) (fun _ ⟨_, u, ht, _, hx⟩ => hx ▸ submoduleMatrix_22 S ht hZImpl u) hy

theorem submoduleMatrix_154 (hZImpl : IsUniformLocal Z) {J : Set ℝ} {q : W.M.F} (hq : IsRenamingInvariant q) {y : W.M.F}
    (hy : BoxAPosCases (coneRev_4 S n Z J ∪ {q}) y) : IsFixedByStabilizer Z y := by
  refine submoduleMatrix_190 (fun x hx => ?_) hy
  rcases hx with ⟨_, u, ht, _, hx⟩ | hx
  · exact hx ▸ submoduleMatrix_22 S ht hZImpl u
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hq.aevalEqU Z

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
    {q : W.M.F} (hq : IsRenamingInvariant q) {Y : W.M.F} (hY : BoxAPosCases (coneRev_4 S n Z Iᶜ ∪ {q}) Y) :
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
  have key : ∀ {y : W.M.F}, BoxAPosCases (coneRev_4 S n Z Iᶜ ∪ {q}) y → IsFixedByStabilizer Z y ∧
      conePairing (entropyFiltration W Z) y ≤ conePairing (lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      rcases hx with ⟨t, u, ht, indicatorInProof_20, rfl⟩ | hx
      · refine ⟨submoduleMatrix_22 S ht hZImpl u, le_of_eq ?_⟩
        rw [haveINeZeroGt S hW hZImpl, ← coneIdentity_7 S hEncardEqLtOfLeOfLt (fun _ => rfl) hZImpl u,
          ← coneIdentity_7 S evalEvalInProof_14 (fun _ => rfl) hZImpl u, matrixIdentity_32 S hEncardEqLtOfLeOfLt ht hZImpl u, matrixIdentity_32 S evalEvalInProof_14 ht hZImpl u]
        exact coneIdentity_47 indicatorInProof_20
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        refine ⟨hq.aevalEqU Z, ?_⟩
        have hN : conePairing (entropyFiltration W Z) q ≤ 0 := by
          rw [haveINeZeroGt S hW hZImpl, ← coneIdentity_7 S hEncardEqLtOfLeOfLt (fun _ => rfl) hZImpl none]
          exact matrixCondition_10 S hEncardEqLtOfLeOfLt hZImpl none q hq
        have hP : 0 ≤ conePairing (lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (Iᶜ.indicator fun _ => 1)) Z) q := by
          rw [← coneIdentity_7 S evalEvalInProof_14 (fun _ => rfl) hZImpl none]
          exact matrixNonneg_38 S hZImpl evalEvalInProof_14 none (hq.aevalEqU Z)
        linarith
    | box _ _ ih₁ ih₂ =>
      refine ⟨submoduleMatrix_61 ih₁.1 ih₂.1, ?_⟩
      rw [matrixIdentity_74 hZImpl ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (matrixBound _ _ _)
  exact matrixNonpos_5 hF (key hY).2

theorem matrixNonpos_14 (hW : IooCondition) (hZImpl : IsUniformLocal Z) {I : Set ℝ} (hI : MeasurableSet I)
    {t : FinSignTypeAttributeData r} (ht : MeasurableConditionCondition n t) (indicatorInProof_20 : ArtinLSeriesCondition_9 I t) (u : SpecAlgebraicClosureCarrier) {q : W.M.F} (hq : IsRenamingInvariant q) {Y : W.M.F}
    (hY : BoxAPosCases (coneRev_4 S n Z Iᶜ ∪ {q}) Y) :
    conePairing (coneRev S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := measurableConditionGt_7 (n := n) hI c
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
  have hSubmoduleMatrixIdentity_4 := submoduleMatrix_154 S hZImpl hq hY
  have h1 := ColIdentityBallData.matrixBound_119 S hZImpl ht hη hle u hZImpl.1 hSubmoduleMatrixIdentity_4
  have hsmImpl : lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (I.indicator fun _ => c)) Z =
      c • lNeCard S n (fun _ : Fin (r + 1) => coneInProof_2 n (I.indicator fun _ => 1)) Z := by
    rw [← coreIdentityConeEq S (fun _ => measurableConditionGt_7 hI 1) c hZImpl]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, coneInProof_2]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [hsmImpl, matrixIdentity_4] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (matrixNonpos_12 S hW hZImpl hI hq hY))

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

theorem matrixCondition_34 (hW : IooCondition) (hZImpl : IsUniformLocal Z) {I : Set ℝ} (hI : MeasurableSet I) {x y : W.M.F}
    (hx : x ∈ coneRev_4 S n Z I) (hy : y = 0 ∨ BoxAPosCases (coneRev_4 S n Z Iᶜ) y) (minpolyInProof_4 : IsPolarToInvariants y) :
    IsPolarToInvariants (x ⊞₂ y) := by
  obtain ⟨t, u, ht, indicatorInProof_20, rfl⟩ := hx
  intro q hq
  have hw : BoxAPosCases (coneRev_4 S n Z Iᶜ ∪ {q}) (y ⊞₂ q) := by
    rcases hy with rfl | hy
    · rw [xIdentity]
      exact BoxAPosCases.pt (Set.mem_union_right _ (Set.mem_singleton q))
    · exact BoxAPosCases.box (boxInProof_22 Set.subset_union_left hy)
        (BoxAPosCases.pt (Set.mem_union_right _ (Set.mem_singleton q)))
  have h1 := matrixNonpos_14 S hW hZImpl hI ht indicatorInProof_20 u hq hw
  have hxq := matrixNonneg_38 S hZImpl ht u (hq.aevalEqU Z)
  have hxy : 0 ≤ conePairing (coneRev S n t Z u) y := by
    rcases hy with rfl | hy
    · simp
    · exact matrixNonneg_38 S hZImpl ht u (submoduleMatrix_95 S hZImpl hy)
  have hyqImpl := minpolyInProof_4 q hq
  have hassoc := matrixEq_5 (x := coneRev S n t Z u) (y := y) (z := q) (by linarith)
  have e1 := powEqMatrix (coneRev S n t Z u ⊞₂ y) q
  have e2 := powEqMatrix (coneRev S n t Z u) (y ⊞₂ q)
  have e3Impl := powEqMatrix (coneRev S n t Z u) y
  have e4 := powEqMatrix y q
  rw [hassoc] at e1
  linarith

theorem measurableSetInProof_7 (a : ℝ) : MeasurableSet (artinLSeries_5 a) := measurableSet_Ici

theorem measurableSetDep (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (depInProof_20 a B e) :=
  (hB.diff (measurableSetInProof_7 a)).inter
    (measurableSet_lt (by fun_prop : Continuous fun μ : ℝ => |a - e * μ|).measurable
      (by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable)

theorem measurableSetInProof_6 (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (rangeFilterDep a lo B) :=
  ((measurableSetInProof_7 a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurableSetDep a hB e)).compl

theorem disjointDep (a : ℝ) (B : Set ℝ) {e e' : ℕ} (h : e ≠ e') :
    Disjoint (depInProof_20 a B e) (depInProof_20 a B e') := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨-, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨h2aImpl, h2b⟩ := abs_lt.1 h2
  have hμ : 0 < μ := by linarith
  rcases lt_or_gt_of_ne h with h' | h'
  · have h'' : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]
  · have h'' : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]

theorem artinLSeries_41 {I I' : Set ℝ} (h : I ⊆ I') {t : FinSignTypeAttributeData r} (ht : ArtinLSeriesCondition_9 I t) : ArtinLSeriesCondition_9 I' t :=
  fun i j μ hμ => ht i j μ fun hMvPolynomialIdentity_16 => hμ (h hMvPolynomialIdentity_16)

theorem indicatorInProof_11 (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : ArtinLSeriesCondition_9 (artinLSeries_5 a) (indicatorMatrixZMod r a b c) := by
  intro i j μ hμ
  simp [indicatorMatrixZMod, Set.indicator, hμ]

theorem depDepIndicator (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (polynomialInProof_4 : ℕ) (B : Set ℝ) (e : ℕ) :
    ArtinLSeriesCondition_9 (depInProof_20 a B e) (depIndicator r a c polynomialInProof_4 B e) := by
  intro i j μ hμ
  simp [depIndicator, Set.indicator, hμ]

theorem indicatorInProof_17 (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : ArtinLSeriesCondition_9 (rangeFilterDep a lo B) (indicatorToNNReal_2 r a lo b c B) := by
  intro i j μ hμ
  simp [indicatorToNNReal_2, Set.indicator, hμ]

theorem coneRevIdentity {ι : Type} (t : ι → FinSignTypeAttributeData r) (ht : ∀ k, MeasurableConditionCondition n (t k)) (u : ι → SpecAlgebraicClosureCarrier) (J : Set ℝ)
    (l : List ι) (hl : ∀ k ∈ l, ArtinLSeriesCondition_9 J (t k)) :
    (l.map fun k => coneRev S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 = 0 ∨
      BoxAPosCases (coneRev_4 S n Z J) ((l.map fun k => coneRev S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons k l ih =>
    have hk : coneRev S n (t k) Z (u k) ∈ coneRev_4 S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
    right
    simp only [List.map_cons, List.foldr_cons]
    rcases ih fun j hj => hl j (by simp [hj]) with h | h
    · rw [h, boxEqTop]
      exact BoxAPosCases.pt hk
    · exact BoxAPosCases.box (BoxAPosCases.pt hk) h

end ArtinLSeries.IndicatorProfiles.FoldrConsFoldrTheory_2
