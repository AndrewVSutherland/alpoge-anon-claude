module

public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix
public import P.ResidueConePoints.ProfileSpans.ExistsSubmoduleIndep
public import P.LogMeasureWeights.WeightFamilyBounds.RangeToNNReal

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SumIteMemSumUnionTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ZeroFreeHalfPlane

def mulEqDiagonal {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) : ℕ → ℝ → ℝ≥0 := ∑ l ∈ C, a (l, τ)

theorem sumIdentity_763 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) (m : ℕ) (μ : ℝ) :
    mulEqDiagonal a C τ m μ = ∑ l ∈ C, a (l, τ) m μ := by
  simp [mulEqDiagonal, Finset.sum_apply]

theorem sumIdentitySumLeSumOfSubsetLe {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : C ⊆ C') (τ : T) (m : ℕ)
    (μ : ℝ) : mulEqDiagonal a C τ m μ ≤ mulEqDiagonal a C' τ m μ := by
  rw [sumIdentity_763, sumIdentity_763]
  exact Finset.sum_le_sum_of_subset h

theorem unionEqAdd_5 {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : Disjoint C C')
    (τ : T) : mulEqDiagonal a (C ∪ C') τ = mulEqDiagonal a C τ + mulEqDiagonal a C' τ := by
  simp only [mulEqDiagonal]
  exact Finset.sum_union h

theorem measurableConditionLam_3 {n : ℕ} {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, MeasurableCondition n (a i))
    (C : Finset κ) (τ : T) : MeasurableCondition n (mulEqDiagonal a C τ) := by
  unfold mulEqDiagonal
  induction C using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := ha (k, τ)
    obtain ⟨g1, ⟨B, hB⟩, continuousLinearMapInProof, subgroupInProof_2⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (continuousLinearMapInProof m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, subgroupInProof_2 m hm, add_zero]

theorem coordGt {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {Y : MixedSampleSpace → σ → ZMod m}
    (h : IsUniformLocal Y) (α : σ) : IsUniformLocal fun ω => Y ω α :=
  ((iffCardSubmoduleIndep (E := fun α ω => Y ω α)).1 h).1 α

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

include S in
theorem coneEqZero_8 [NeZero (p ^ n)] {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) {c : ℕ → ℝ → ℝ≥0}
    (hc : MeasurableCondition n c) : ZeroFreeHalfPlane.Cone.cardEqT p n 0 c = 0 := by
  have h0 : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rw [← ZeroFreeHalfPlane.Cone.matrixIdentity_47 S h0 hc hE, ZeroFreeHalfPlane.Cone.valueEqZero_37 S hE, matrixEqZero_2]

include S in
theorem coneIdentity_93 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, MeasurableCondition n (a i)) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (C : Finset κ) (τ : T)
    {c : ℕ → ℝ → ℝ≥0} (hc : MeasurableCondition n c) :
    ZeroFreeHalfPlane.Cone.cardEqT p n (mulEqDiagonal a C τ) c = ∑ l ∈ C, ZeroFreeHalfPlane.Cone.cardEqT p n (a (l, τ)) c := by
  induction C using Finset.induction_on with
  | empty => simpa [mulEqDiagonal] using coneEqZero_8 S hE hc
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have h := ZeroFreeHalfPlane.addIdentity_166 (p := p) (ha (k, τ)) (measurableConditionLam_3 a ha s τ) hc
    have he : mulEqDiagonal a (insert k s) τ = fun i μ => a (k, τ) i μ + mulEqDiagonal a s τ i μ := by
      funext i μ
      simp [mulEqDiagonal, Finset.sum_insert hk, Finset.sum_apply]
    rw [he]
    exact h

include S in
theorem coneIdentity_95 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, MeasurableCondition n (a i)) (hYIdentity_2 : ∀ k l τ, k ≠ l → ZeroFreeHalfPlane.Cone.cardEqT p n (a (k, τ)) (a (l, τ)) = 0)
    {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (C C' : Finset κ) (τ : T) :
    ZeroFreeHalfPlane.Cone.cardEqT p n (mulEqDiagonal a C τ) (mulEqDiagonal a C' τ) = ∑ l ∈ C ∩ C', ZeroFreeHalfPlane.Cone.cardEqT p n (a (l, τ)) (a (l, τ)) := by
  rw [coneIdentity_93 S a ha hE C τ (measurableConditionLam_3 a ha C' τ), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ZeroFreeHalfPlane.unfoldSumCongrEq_4, coneIdentity_93 S a ha hE C' τ (ha (l, τ))]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem l h fun l' _ hNeInProof => hYIdentity_2 l' l τ hNeInProof
  · exact Finset.sum_eq_zero fun l' hl' => hYIdentity_2 l' l τ fun e => h (e ▸ hl')

theorem matrixEqCone_8 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, MeasurableCondition n (a i))
    (hYIdentity_2 : ∀ k l τ, k ≠ l → ZeroFreeHalfPlane.Cone.cardEqT p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → MixedSampleSpace → ZMod (p ^ n)} (hE : ∀ τ, IsUniformLocal (E τ)) {Y : MixedSampleSpace → κ × T → ZMod (p ^ n)} (hY : IsUniformLocal Y)
    (C C' : κ × T → Finset κ) :
    conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (C α) α.2) Y) (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α => mulEqDiagonal a (C' α) α.2) Y) =
      ∑ α : κ × T, ∑ l ∈ C α ∩ C' α, ZeroFreeHalfPlane.Cone.cardEqT p n (a (l, α.2)) (a (l, α.2)) := by
  rw [ZeroFreeHalfPlane.Cone.matrixEqSum S (fun α => measurableConditionLam_3 a ha _ _) (fun α => measurableConditionLam_3 a ha _ _) hY]
  exact Finset.sum_congr rfl fun α _ => coneIdentity_95 S a ha hYIdentity_2 (hE α.2) _ _ _

include S in
theorem coneIdentity_42 [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, MeasurableCondition n (a i)) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (C : Finset κ) (τ : T) :
    ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (mulEqDiagonal a C τ) = ∑ l ∈ C, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (a (l, τ)) := by
  induction C using Finset.induction_on with
  | empty =>
    have h0 : mulEqDiagonal a (∅ : Finset κ) τ = 0 := by simp [mulEqDiagonal]
    rw [Finset.sum_empty, ← ZeroFreeHalfPlane.Cone.matrixIdentity_119 S (measurableConditionLam_3 a ha ∅ τ) hE, h0, ZeroFreeHalfPlane.Cone.valueEqZero_37 S hE, matrixEqZero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have hx := ZeroFreeHalfPlane.Cone.spanRange_4 S (ha (k, τ))
    have hy := ZeroFreeHalfPlane.Cone.spanRange_4 S (measurableConditionLam_3 a ha s τ)
    have he : mulEqDiagonal a (insert k s) τ = a (k, τ) + mulEqDiagonal a s τ := by simp [mulEqDiagonal, Finset.sum_insert hk]
    rw [← ZeroFreeHalfPlane.Cone.matrixIdentity_119 S (measurableConditionLam_3 a ha _ τ) hE, he, ZeroFreeHalfPlane.Cone.addEqCastAdd S (ha _) (measurableConditionLam_3 a ha s τ) hE,
      ← ZeroFreeHalfPlane.Cone.matrixIdentity_119 S (ha (k, τ)) hE, ← ZeroFreeHalfPlane.Cone.matrixIdentity_119 S (measurableConditionLam_3 a ha s τ) hE]
    have h2 := (ZeroFreeHalfPlane.Cone.submoduleMatrixEqMatrix hE id [spanRange S n (a (k, τ)) E, spanRange S n (mulEqDiagonal a s τ) E] (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      exacts [hx.eqv.aevalEqU hE, hy.eqv.aevalEqU hE])).2
    simpa using h2

theorem matrixEqCone_7 [NeZero (p ^ n)] {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal Z)
    {c : ℕ → ℝ → ℝ≥0} (hc : MeasurableCondition n c) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) (hEZ : IsDeterminedBy E Z) :
    conePairing (entropyFiltration W Z) (spanRange S n c E) = ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n c := by
  obtain ⟨m, Y, hSubmoduleDistinct, h1, h2⟩ := ZeroFreeHalfPlane.Cone.existsSubmoduleIndep hZImpl hE hEZ
  rw [leAntisymmSetoidBoundEq h2 h1]
  exact ZeroFreeHalfPlane.Cone.matrixIdentity_72 S hc hE hSubmoduleDistinct

theorem matrixNonneg_29 [NeZero (p ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, MeasurableCondition n (A α)) (hB : ∀ α, MeasurableCondition n (B α)) {Y Y' : MixedSampleSpace → σ → ZMod (p ^ n)} (hY : IsUniformLocal Y)
    (hY' : IsUniformLocal Y') : 0 ≤ conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n A Y) (ZeroFreeHalfPlane.Cone.lNeCard S n B Y') := by
  have hP : SubmoduleMatrixSubmoduleSize (ZeroFreeHalfPlane.Cone.lNeCard S n A Y) := (ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S hA hY).impMono hY.1
  show 0 ≤ conePairing _ (boxSum Finset.univ fun α => spanRange S n (B α) fun ω => Y' ω α)
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (ArithmeticProofFramework.ResidueGeometry.matrixBound_2 (ZeroFreeHalfPlane.Cone.lNeCard S n A Y) Finset.univ
    fun α => spanRange S n (B α) fun ω => Y' ω α)
  rw [matrixIdentity]
  exact ZeroFreeHalfPlane.Cone.valuePos_11 S (hB α) (coordGt hY' α) hP

theorem onePointEqSum {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] (k : κ) (f : T → ℝ) :
    ∑ α : κ × T, (if α.1 = k then 0 else f α.2) + ∑ τ, f τ = (Fintype.card κ : ℝ) * ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ i : κ, ∑ τ, (if i = k then (0 : ℝ) else f τ) = (∑ τ, f τ) - if i = k then ∑ τ, f τ else 0 := by
    intro i
    split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SumIteMemSumUnionTheory
