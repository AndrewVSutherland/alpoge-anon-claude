module
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat
public import P.PrimeDigitModels.StableGLModPrimePower.MaMc

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.ToNNRealLeIffLeCoeMeasurableRealToTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

theorem measurableGam_2 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (gam U) :=
  measurable_real_toNNReal.indicator hU

omit [Fact p.Prime] in
theorem multiplicativeIff {U : Set ℝ} (hUI : U ⊆ windowRange p) (μ : ℝ) : gam U μ ≤ (p : ℝ≥0) := by
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    simp only [gam, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    push_cast
    linarith
  · simp [gam, hμ]

omit [Fact p.Prime] in
theorem gamIdentity {U : Set ℝ} (hUI : U ⊆ windowRange p) : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by
  funext μ
  by_cases h : μ ∈ windowRange p
  · simp [ZeroFreeHalfPlane.aevalEqRange, h]
  · have hμ : μ ∉ U := fun hμ => h (hUI hμ)
    simp [ZeroFreeHalfPlane.aevalEqRange, h, gam, hμ]

theorem smulApplySmulEqMulLe {c : ℝ≥0} (hc : c ≤ 1) (g : ℝ → ℝ≥0) (μ : ℝ) : (c • g) μ ≤ g μ := by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem measurableCondition_3 : MeasurableCondition n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem measurableCondition_2 {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB i μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd i μ
  · simp [hz i hi]

theorem measurableConditionGtAdd {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) : MeasurableCondition n (a + b) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.add_apply]
    exact add_le_add (hB i μ) (hB' i μ)
  · simp only [Pi.add_apply]
    exact add_le_add (hd i μ) (hd' i μ)
  · simp [hz i hi, hz' i hi]

theorem measurableConditionMembership {κ : Type} (t : Finset κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ t, MeasurableCondition n (a i)) :
    MeasurableCondition n (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (measurableCondition_3 (n := n))
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact measurableConditionGtAdd (ha i (Finset.mem_insert_self i t)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

omit [Fact p.Prime] in
theorem measurableConditionGt {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {j : ℕ} (hj : j ≤ n) :
    MeasurableCondition n (coneInProof_2 j (gam U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold coneInProof_2
    split_ifs
    · exact measurableGam_2 hU
    · exact measurable_const
  · unfold coneInProof_2
    split_ifs
    · exact multiplicativeIff hUI μ
    · simp
  · unfold coneInProof_2
    split_ifs <;> first | omega | simp
  · unfold coneInProof_2
    simp only [show ¬ i < j by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem measurableCondition_16 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} : MeasurableCondition n (gam_5 U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold gam_5
    split_ifs
    · exact measurableGam_2 hU
    · exact (measurableGam_2 hU).const_smul _
    · exact measurable_const
  · unfold gam_5
    split_ifs
    · exact multiplicativeIff hUI μ
    · exact (smulApplySmulEqMulLe tsub_le_self _ μ).trans (multiplicativeIff hUI μ)
    · simp
  · unfold gam_5
    split_ifs <;> first | omega | exact le_rfl | exact smulApplySmulEqMulLe tsub_le_self _ μ | simp
  · unfold gam_5
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

omit [Fact p.Prime] in
theorem measurableCondition_18 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ windowRange p) {m : ℕ} (hm : m < n)
    {ε : ℝ≥0} (hε : ε ≤ 1) : MeasurableCondition n (gam_4 U m ε) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold gam_4
    split_ifs
    · exact measurableGam_2 hU
    · exact (measurableGam_2 hU).const_smul _
    · exact measurable_const
  · unfold gam_4
    split_ifs
    · exact multiplicativeIff hUI μ
    · exact (smulApplySmulEqMulLe hε _ μ).trans (multiplicativeIff hUI μ)
    · simp
  · unfold gam_4
    split_ifs <;> first | omega | exact le_rfl | exact smulApplySmulEqMulLe hε _ μ | simp
  · unfold gam_4
    simp only [show ¬ i < m by omega, show i ≠ m by omega, ↓reduceIte]

theorem unfoldLeRflLe {U : Set ℝ} {m : ℕ} {ε : ℝ≥0} (hε : ε ≤ 1 - ε) (i : ℕ) (μ : ℝ) :
    gam_4 U m ε i μ ≤ gam_5 U m ε i μ := by
  unfold gam_4 gam_5
  split_ifs
  · exact le_rfl
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
  · exact le_rfl

theorem spanMembership {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦)
    (s : Finset σ) (u : σ → X) (hu : ∀ i ∈ s, u i ∈ 𝒦) : boxSum s u ∈ 𝒦 := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => exact fun _ => h.zero
    | cons a l ih =>
      intro hl
      exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem matrixBound_11 {X σ : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (z : X) (s : Finset σ)
    (u : σ → X) : ∑ i ∈ s, conePairing z (u i) ≤ conePairing z (boxSum s u) := by
  unfold boxSum
  have key : ∀ l : List σ, (l.map fun i => conePairing z (u i)).sum ≤ conePairing z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      linarith [matrixBound z (u a) ((l.map u).foldr (· ⊞₂ ·) 0)]
  rw [← Finset.sum_map_toList]
  exact key _

theorem existsMeasurableCondition (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) :
    ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧
      ∀ a c : ℕ → ℝ → ℝ≥0, MeasurableCondition n a → MeasurableCondition n c → labSpanRange S n a c E₁ E₂ s ∈ ℒ := by
  obtain ⟨ℒ, coneInProof_45, hG, -⟩ := IncludeFinTwoArrowEquivTheory.iciBound S (zModInfty (p := p) hE s).1
  have hpf : ∀ a : ℕ → ℝ → ℝ≥0, MeasurableCondition n a → ∀ m, IsWindowRangeWeight p (ZeroFreeHalfPlane.aevalEqRange p (a m - a (m + 1))) := by
    intro a ha m
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
    refine ⟨⟨((hm m).sub (hm (m + 1))).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩, fun μ hμ => ?_⟩
    · rintro _ ⟨μ, -, rfl⟩
      by_cases h : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem h]
        exact tsub_le_self.trans (hB m μ)
      · simp [ZeroFreeHalfPlane.aevalEqRange, h]
    · simp [ZeroFreeHalfPlane.aevalEqRange, hμ]
  refine ⟨ℒ, coneInProof_45, fun a c ha hc => ?_⟩
  simp only [labSpanRange, lab]
  exact coneInProof_45.box _ (spanMembership coneInProof_45 _ _ fun m hm => (hG (hpf a ha m) (Finset.mem_range.1 hm)).1) _
    (spanMembership coneInProof_45 _ _ fun m hm => (hG (hpf c hc m) (Finset.mem_range.1 hm)).2)

theorem labComputableGtEq {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (t : ℝ≥0) (s : OnePoint (ZMod p)) : labSpanRange S n (t • a) (t • c) E₁ E₂ s = t • labSpanRange S n a c E₁ E₂ s := by
  have hl := (zModInfty (p := p) hE s).1
  simp only [labSpanRange, lab]
  rw [matrixMatrixMembershipMem S ha t hl.computableGt, matrixMatrixMembershipMem S hc t hl.snd, boxIdentity]

theorem valueEqZero_230 (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) : labSpanRange S n 0 0 E₁ E₂ s = 0 := by
  have hl := (zModInfty (p := p) hE s).1
  simp only [labSpanRange, lab]
  rw [valueEqZero_37 S hl.computableGt, valueEqZero_37 S hl.snd, boxEqTop]

theorem spanEqSum_3 {κ : Type} (hE : IsUniformLocal (pairVariables E₁ E₂)) (s : OnePoint (ZMod p)) (t : Finset κ)
    (w : κ → ℝ≥0) (a c : κ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ t, MeasurableCondition n (a i)) (hc : ∀ i ∈ t, MeasurableCondition n (c i)) :
    boxSum t (fun i => w i • labSpanRange S n (a i) (c i) E₁ E₂ s) =
      labSpanRange S n (∑ i ∈ t, w i • a i) (∑ i ∈ t, w i • c i) E₁ E₂ s := by
  classical
  obtain ⟨ℒ, coneInProof_45, hmem⟩ := existsMeasurableCondition S hE s
  induction t using Finset.induction_on with
  | empty => simp [valueEqZero_230 S hE s]
  | insert i t hi ih =>
    have ha' : ∀ j ∈ t, MeasurableCondition n (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hc' : ∀ j ∈ t, MeasurableCondition n (c j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i t)
    have hci := hc i (Finset.mem_insert_self i t)
    rw [SupportSingleSubsetIsDenseTheory.FixCondition.insertUpdate ⟨ℒ, coneInProof_45, fun j hj => coneInProof_45.smul _ _ (hmem _ _ (ha j hj) (hc j hj))⟩ hi,
      ih ha' hc', Finset.sum_insert hi, Finset.sum_insert hi,
      addIdentity_69 S (measurableCondition_2 hai _) (measurableConditionMembership t fun j hj => measurableCondition_2 (ha' j hj) _)
        (measurableCondition_2 hci _) (measurableConditionMembership t fun j hj => measurableCondition_2 (hc' j hj) _) hE s,
      labComputableGtEq S hai hci hE]

theorem coneIdentityDistEqEq {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M M' : FiniteMassSubmoduleSystem.{0} K}
    (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (ξ η : submonoidEnd Λ M) :
    submonoidEnd.hom φ hφ (ξ ⊞₂ η) = submonoidEnd.hom φ hφ ξ ⊞₂ submonoidEnd.hom φ hφ η :=
  L2Filtration.rangeStepEq_2 _ _ _ (submonoidEnd_2.monotoneMapInfLeEq φ hφ) ξ η

theorem mvPolynomialIdentity_2 {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M M' : FiniteMassSubmoduleSystem.{0} K}
    (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (t : ℝ≥0)
    (ξ : submonoidEnd Λ M) : submonoidEnd.hom φ hφ (t • ξ) = t • submonoidEnd.hom φ hφ ξ :=
  L2Filtration.lipschitzWithMkOneEq _ _ _ t ξ

theorem appSubmonoidEnd {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M M' : FiniteMassSubmoduleSystem.{0} K}
    (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) {σ : Type}
    (s : Finset σ) (u : σ → submonoidEnd Λ M) : submonoidEnd.hom φ hφ (boxSum s u) = boxSum s fun i => submonoidEnd.hom φ hφ (u i) := by
  unfold boxSum
  have key : ∀ l : List σ,
      submonoidEnd.hom φ hφ ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => submonoidEnd.hom φ hφ (u i)).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil => exact L2Filtration.valueEqZero_47 _ _ _
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [coneIdentityDistEqEq, ih]
  exact key _

omit [Fact p.Prime] in
theorem foldrEq (c : ℝ≥0) (g : ℝ → ℝ≥0) : ZeroFreeHalfPlane.aevalEqRange p (c • g) = c • ZeroFreeHalfPlane.aevalEqRange p g := by
  funext μ
  by_cases h : μ ∈ windowRange p <;> simp [ZeroFreeHalfPlane.aevalEqRange, h]

theorem measurePrimeIdentity_33 (c d : ℝ≥0) (g g' : ℝ → ℝ≥0) : weightInner p (c • g) (d • g') = c * d * weightInner p g g' := by
  simp only [weightInner, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem rangeIdentity_25 (α β : ℕ → ℝ≥0) (g g' : ℝ → ℝ≥0) :
    cardEqT p n (fun k => α k • g) (fun k => β k • g') =
      (∑ k ∈ Finset.range n, (α k : ℝ) * β k) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) (ZeroFreeHalfPlane.aevalEqRange p g') := by
  simp only [cardEqT, foldrEq, measurePrimeIdentity_33, Finset.sum_mul]

theorem rangeIdentity_45 (a : ℕ → ℝ → ℝ≥0) (β : ℕ → ℝ≥0) (g : ℝ → ℝ≥0) :
    cardEqT p n a (fun k => β k • g) = ∑ k ∈ Finset.range n, (β k : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a k)) (ZeroFreeHalfPlane.aevalEqRange p g) := by
  simp only [cardEqT, foldrEq]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := measurePrimeIdentity_33 (p := p) 1 (β k) (ZeroFreeHalfPlane.aevalEqRange p (a k)) (ZeroFreeHalfPlane.aevalEqRange p g)
  simpa using h

theorem measurePrimeEqZero_2 {U U' : Set ℝ} (h : Disjoint U U') : weightInner p (gam U) (gam U') = 0 := by
  have h0 : ∀ μ, (gam U μ : ℝ) * gam U' μ = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · have hμ' : μ ∉ U' := Set.disjoint_left.1 h hμ
      simp [gam, hμ']
    · simp [gam, hμ]
  simp [weightInner, h0]

omit [Fact p.Prime] in
theorem unfoldGe (j : ℕ) (g : ℝ → ℝ≥0) :
    coneInProof_2 j g = fun k => (if k < j then (1 : ℝ≥0) else 0) • g := by
  funext k
  unfold coneInProof_2
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem gamIdentity_19 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    gam_5 U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then 1 - ε else 0) • gam U := by
  funext k
  unfold gam_5
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem gamIdentity_14 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) :
    gam_4 U m ε = fun k => (if k < m then (1 : ℝ≥0) else if k = m then ε else 0) • gam U := by
  funext k
  unfold gam_4
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem sumEqCard_4 {α : Type} (t : Finset α) (f : α → α → ℝ) (A B : ℝ) (hA : ∀ v ∈ t, f v v = A)
    (hB : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → f v w = B) :
    ∑ v ∈ t, ∑ w ∈ t, f v w = t.card * A + t.card * (t.card - 1) * B := by
  classical
  have h : ∀ v ∈ t, ∑ w ∈ t, f v w = A + (t.card - 1) * B := by
    intro v hvImpl
    have h1 : 1 ≤ t.card := Finset.card_pos.2 ⟨v, hvImpl⟩
    rw [← Finset.add_sum_erase t _ hvImpl, hA v hvImpl,
      Finset.sum_congr rfl fun w hw => hB v hvImpl w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm,
      Finset.sum_const, Finset.card_erase_of_mem hvImpl, nsmul_eq_mul]
    push_cast [h1]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  ring

end ZeroFreeHalfPlane.ToNNRealLeIffLeCoeMeasurableRealToTheory
