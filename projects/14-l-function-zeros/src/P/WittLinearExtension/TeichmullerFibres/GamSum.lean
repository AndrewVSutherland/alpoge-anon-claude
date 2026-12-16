module
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.ProjectiveLineCones.FilterRange
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

def gamSum_2 {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) : FinSignTypeAttributeData r :=
  (l.map fun k => gam_2 (c k) (U k)).sum

private theorem measurableCondition_21 : ZeroFreeHalfPlane.MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) := by
  refine ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem measurableCondition_65 {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (hb : ZeroFreeHalfPlane.MeasurableCondition n b) :
    ZeroFreeHalfPlane.MeasurableCondition n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, hCone_17, hHouseEqBy⟩ := ha
  obtain ⟨hbmImpl, ⟨B, hB⟩, hCone_18, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (hbmImpl m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (hCone_17 m μ) (hCone_18 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hHouseEqBy m hm, hbz m hm, add_zero]

private theorem addIdentity_774 (f g : ℝ → ℝ≥0) : ZeroFreeHalfPlane.aevalEqRange p (f + g) = ZeroFreeHalfPlane.aevalEqRange p f + ZeroFreeHalfPlane.aevalEqRange p g :=
  Set.indicator_add' _ _ _

private theorem measurePrimeIdentity_48 {γ γ' δ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') (hδ : IsBoundedWeight p δ) :
    weightInner p (γ + γ') δ = weightInner p γ δ + weightInner p γ' δ := by
  unfold weightInner
  rw [← integral_add (ZeroFreeHalfPlane.Cone.integrableGtMeasure h hδ) (ZeroFreeHalfPlane.Cone.integrableGtMeasure h' hδ)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem measurePrimeIdentity_49 {γ γ' δ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') (hδ : IsBoundedWeight p δ) :
    weightInner p δ (γ + γ') = weightInner p δ γ + weightInner p δ γ' := by
  unfold weightInner
  rw [← integral_add (ZeroFreeHalfPlane.Cone.integrableGtMeasure hδ h) (ZeroFreeHalfPlane.Cone.integrableGtMeasure hδ h')]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem measurePrimeIdentity_51 {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') :
    weightMass p (γ + γ') = weightMass p γ + weightMass p γ' := by
  unfold weightMass
  rw [← integral_add (ZeroFreeHalfPlane.Cone.integrableGtMeasure_3 h) (ZeroFreeHalfPlane.Cone.integrableGtMeasure_3 h')]
  congr 1

private theorem gamSumEqGam_2 {ι : Type} (k : ι) (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    gamSum_2 (k :: l) c U = gam_2 (c k) (U k) + gamSum_2 l c U := by
  simp [gamSum_2]

theorem gam_7 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : AntitoneCondition n c) {U : Set ℝ} (hU : MeasurableSet U)
    (hUI : U ⊆ windowRange p) : MeasurableConditionCondition n (gam_2 c U) := by
  intro i
  have hg : Measurable (ArithmeticProofFramework.PrimePowerModules.gam U) := measurable_real_toNNReal.indicator hU
  have hgb : ∀ μ, ArithmeticProofFramework.PrimePowerModules.gam U μ ≤ (p : ℝ).toNNReal := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [ArithmeticProofFramework.PrimePowerModules.gam, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUI hμ).2.le
    · simp [ArithmeticProofFramework.PrimePowerModules.gam, Set.indicator_of_notMem hμ]
  refine ⟨fun m => hg.const_smul (c i m), ⟨c i 0 * (p : ℝ).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show c i m * ArithmeticProofFramework.PrimePowerModules.gam U μ ≤ _
    exact mul_le_mul' (hc.1 i (Nat.zero_le m)) (hgb μ)
  · show c i (m + 1) * ArithmeticProofFramework.PrimePowerModules.gam U μ ≤ c i m * ArithmeticProofFramework.PrimePowerModules.gam U μ
    exact mul_le_mul_of_nonneg_right (hc.1 i (Nat.le_succ m)) (by positivity)
  · show c i m • ArithmeticProofFramework.PrimePowerModules.gam U = 0
    rw [hc.2 i m hm, _root_.zero_smul]

theorem gamSum {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, AntitoneCondition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p) :
    MeasurableConditionCondition n (gamSum_2 l c U) := by
  induction l with
  | nil =>
    intro i
    have e : gamSum_2 ([] : List ι) c U = 0 := by simp [gamSum_2]
    rw [e]
    exact measurableCondition_21
  | cons k l ih =>
    rw [gamSumEqGam_2]
    intro i
    exact measurableCondition_65 (gam_7 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)) i)
      (ih (fun k' hk' => hc k' (by simp [hk'])) (fun k' hk' => hU k' (by simp [hk']))
        (fun k' hk' => hUI k' (by simp [hk'])) i)

private theorem measurableConstLeRfl_2 : MeasurableConditionCondition n (0 : FinSignTypeAttributeData r) := fun _ => measurableCondition_21

private theorem gamSumEqGam_3 {ι : Type} (F : FinSignTypeAttributeData r → ℝ) (h0 : F 0 = 0)
    (haddImpl : ∀ b b' : FinSignTypeAttributeData r, MeasurableConditionCondition n b → MeasurableConditionCondition n b' → F (b + b') = F b + F b') (l : List ι)
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, AntitoneCondition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p) :
    F (gamSum_2 l c U) = (l.map fun k => F (gam_2 (c k) (U k))).sum := by
  induction l with
  | nil => simp [gamSum_2, h0]
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, AntitoneCondition n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have hSubset : ∀ k' ∈ l, U k' ⊆ windowRange p := fun k' hk' => hUI k' (by simp [hk'])
    rw [gamSumEqGam_2, haddImpl _ _ (gam_7 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (gamSum l hc' hU' hSubset), ih hc' hU' hSubset]
    simp

private theorem coneIdentity_65 {a b b' : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b) (hb' : MeasurableConditionCondition n b') :
    coneInProof_3 p n a (b + b') = coneInProof_3 p n a b + coneInProof_3 p n a b' := by
  unfold coneInProof_3 ZeroFreeHalfPlane.Cone.cardEqT
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, addIdentity_774]
  exact measurePrimeIdentity_49 (ZeroFreeHalfPlane.Cone.filterInProof_9 (hb i) j).1 (ZeroFreeHalfPlane.Cone.filterInProof_9 (hb' i) j).1
    (ZeroFreeHalfPlane.Cone.filterInProof_9 (ha i) j).1

private theorem coneIdentity_84 {a b b' : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (hb : MeasurableConditionCondition n b) (hb' : MeasurableConditionCondition n b') :
    coneInProof_3 p n (b + b') a = coneInProof_3 p n b a + coneInProof_3 p n b' a := by
  unfold coneInProof_3 ZeroFreeHalfPlane.Cone.cardEqT
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, addIdentity_774]
  exact measurePrimeIdentity_48 (ZeroFreeHalfPlane.Cone.filterInProof_9 (hb i) j).1 (ZeroFreeHalfPlane.Cone.filterInProof_9 (hb' i) j).1
    (ZeroFreeHalfPlane.Cone.filterInProof_9 (ha i) j).1

private theorem coneIdentity_79 {b b' : FinSignTypeAttributeData r} (hb : MeasurableConditionCondition n b) (hb' : MeasurableConditionCondition n b') :
    coneInProof_9 p n (b + b') = coneInProof_9 p n b + coneInProof_9 p n b' := by
  unfold coneInProof_9 ZeroFreeHalfPlane.Cone.eNNRealLeMetric
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, addIdentity_774]
  exact measurePrimeIdentity_51 (ZeroFreeHalfPlane.Cone.filterInProof_9 (hb i) j).1 (ZeroFreeHalfPlane.Cone.filterInProof_9 (hb' i) j).1

private theorem toNNRealGt_5 : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p fun μ : ℝ => μ.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator ZeroFreeHalfPlane.Cone.measurableSetInProof, ⟨(p : ℝ).toNNReal, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (Real.toNNReal_le_toNNReal hμ.2.le)

private theorem addIdentity_1168 {b b' : FinSignTypeAttributeData r} (hb : MeasurableConditionCondition n b) (hb' : MeasurableConditionCondition n b') :
    matrixZModRange p n (b + b') = matrixZModRange p n b + matrixZModRange p n b' := by
  have key : ∀ i, ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p ((b + b') i j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal) =
      ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (b i j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal) +
      ∑ j ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (b' i j)) (ZeroFreeHalfPlane.aevalEqRange p fun μ => μ.toNNReal) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (b + b') i j = b i j + b' i j from rfl, addIdentity_774]
    exact measurePrimeIdentity_48 (ZeroFreeHalfPlane.Cone.filterInProof_9 (hb i) j).1 (ZeroFreeHalfPlane.Cone.filterInProof_9 (hb' i) j).1 toNNRealGt_5
  simp only [matrixZModRange, key, mul_add, Finset.sum_add_distrib]

theorem coneRevIdentity_2 (hZImpl : IsUniformLocal Z) {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, AntitoneCondition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p)
    (v : SpecAlgebraicClosureCarrier) :
    coneRev S n (gamSum_2 l c U) Z v = (l.map fun k => coneRev S n (gam_2 (c k) (U k)) Z v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    have h0 := coneRevEq S (measurableConstLeRfl_2 (n := n) (r := r)) 0 hZImpl v
    rw [_root_.smul_zero, RadialMetricAction.valueEqZero_3] at h0
    have e : gamSum_2 ([] : List ι) c U = 0 := by simp [gamSum_2]
    rw [e, h0]
    simp
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, AntitoneCondition n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have hSubset : ∀ k' ∈ l, U k' ⊆ windowRange p := fun k' hk' => hUI k' (by simp [hk'])
    rw [gamSumEqGam_2, addIdentity_40 S (gam_7 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (gamSum l hc' hU' hSubset) hZImpl v, ih hc' hU' hSubset]
    simp

theorem coneEqZero_3 {U U' : Set ℝ} (h : Disjoint U U') (c d : Fin (r + 1) → ℕ → ℝ≥0) :
    coneInProof_3 p n (gam_2 c U) (gam_2 d U') = 0 := by
  unfold coneInProof_3 ZeroFreeHalfPlane.Cone.cardEqT
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hz : ∀ (e : ℝ≥0) (V : Set ℝ) (μ : ℝ), μ ∉ V → ZeroFreeHalfPlane.aevalEqRange p (e • ArithmeticProofFramework.PrimePowerModules.gam V) μ = 0 := by
    intro e V μ hV
    simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_apply, ArithmeticProofFramework.PrimePowerModules.gam, hV]
  unfold weightInner
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [gam_2, Pi.zero_apply]
  by_cases hμ : μ ∈ U
  · rw [hz _ _ μ (Set.disjoint_left.1 h hμ)]
    simp
  · rw [hz _ _ μ hμ]
    simp

theorem coneIdentity_34 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, AntitoneCondition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p)
    {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) :
    coneInProof_3 p n a (gamSum_2 l c U) = (l.map fun k => coneInProof_3 p n a (gam_2 (c k) (U k))).sum := by
  exact gamSumEqGam_3 (fun b => coneInProof_3 p n a b)
    (by simp [coneInProof_3, ZeroFreeHalfPlane.Cone.cardEqT, weightInner, ZeroFreeHalfPlane.aevalEqRange])
    (fun b b' hb hb' => coneIdentity_65 ha hb hb') l hc hU hUI

theorem coneIdentity_32 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, AntitoneCondition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p)
    {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) :
    coneInProof_3 p n (gamSum_2 l c U) a = (l.map fun k => coneInProof_3 p n (gam_2 (c k) (U k)) a).sum := by
  exact gamSumEqGam_3 (fun b => coneInProof_3 p n b a)
    (by simp [coneInProof_3, ZeroFreeHalfPlane.Cone.cardEqT, weightInner, ZeroFreeHalfPlane.aevalEqRange])
    (fun b b' hb hb' => coneIdentity_84 ha hb hb') l hc hU hUI

theorem gamSumIdentity {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    gamSum_2 l c U ∘ Fin.rev = gamSum_2 l (fun k => c k ∘ Fin.rev) U := by
  induction l with
  | nil =>
    funext i
    simp [gamSum_2]
  | cons k l ih =>
    rw [gamSumEqGam_2, gamSumEqGam_2, ← ih]
    rfl

theorem coneIdentity_56 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, AntitoneCondition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p) :
    coneInProof_9 p n (gamSum_2 l c U) = (l.map fun k => coneInProof_9 p n (gam_2 (c k) (U k))).sum := by
  exact gamSumEqGam_3 (fun b => coneInProof_9 p n b) (by simp [coneInProof_9, ZeroFreeHalfPlane.Cone.eNNRealLeMetric, weightMass, ZeroFreeHalfPlane.aevalEqRange])
    (fun b b' hb hb' => coneIdentity_79 hb hb') l hc hU hUI

theorem gamSumEqGam {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, AntitoneCondition n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ windowRange p) :
    matrixZModRange p n (gamSum_2 l c U) = (l.map fun k => matrixZModRange p n (gam_2 (c k) (U k))).sum := by
  exact gamSumEqGam_3 (fun b => matrixZModRange p n b) (by simp [matrixZModRange, weightInner, ZeroFreeHalfPlane.aevalEqRange])
    (fun b b' hb hb' => addIdentity_1168 hb hb') l hc hU hUI

theorem gamFilterRange_3 {a : FinSignTypeAttributeData r} (ha : CastSuccSuccCondition p a) {μ : ℝ} (hμ : μ ∈ windowRange p) (U : Set ℝ) :
    CastSuccSuccCondition p (gam_2 (filterRange a μ) U) := by
  refine ⟨fun i j ν _ => ?_, fun i j ν _ => ?_⟩
  · have h := ha.1 i j μ hμ
    show a i.succ j μ / μ.toNNReal * ArithmeticProofFramework.PrimePowerModules.gam U ν ≤ a i.castSucc j μ / μ.toNNReal * ArithmeticProofFramework.PrimePowerModules.gam U ν
    gcongr
  · have h := ha.2 i j μ hμ
    show a i.castSucc (j + 1) μ / μ.toNNReal * ArithmeticProofFramework.PrimePowerModules.gam U ν ≤ a i.succ j μ / μ.toNNReal * ArithmeticProofFramework.PrimePowerModules.gam U ν
    gcongr

theorem gamFilterRange {a : FinSignTypeAttributeData r} (ha : UnivFilterCondition_2 p a) {μ : ℝ} (hμ : μ ∈ windowRange p) (U : Set ℝ) :
    UnivFilterCondition_2 p (gam_2 (filterRange a μ) U) := by
  intro i j ν _
  have h := ha i j μ hμ
  show a i.succ j μ / μ.toNNReal * ArithmeticProofFramework.PrimePowerModules.gam U ν ≤ a i.castSucc j μ / μ.toNNReal * ArithmeticProofFramework.PrimePowerModules.gam U ν
  gcongr

theorem gamFilterRange_2 {a : FinSignTypeAttributeData r} {μ : ℝ} (hμ : μ ∈ windowRange p)
    (h : ∀ (i : Fin r) (l : ℕ), a i.castSucc l μ ≤ a i.succ l μ + μ.toNNReal) (U : Set ℝ) :
    CastSuccSuccCondition_2 p (gam U) (gam_2 (filterRange a μ) U) := by
  intro i j ν _
  have hμ' : 0 < μ.toNNReal := Real.toNNReal_pos.2 (by linarith [hμ.1])
  have h1 : a i.castSucc j μ / μ.toNNReal ≤ a i.succ j μ / μ.toNNReal + 1 := by
    rw [div_le_iff₀ hμ', add_mul, div_mul_cancel₀ _ hμ'.ne', one_mul]
    exact h i j
  show a i.castSucc j μ / μ.toNNReal * ArithmeticProofFramework.PrimePowerModules.gam U ν ≤
    a i.succ j μ / μ.toNNReal * ArithmeticProofFramework.PrimePowerModules.gam U ν + ArithmeticProofFramework.PrimePowerModules.gam U ν
  calc a i.castSucc j μ / μ.toNNReal * ArithmeticProofFramework.PrimePowerModules.gam U ν
      ≤ (a i.succ j μ / μ.toNNReal + 1) * ArithmeticProofFramework.PrimePowerModules.gam U ν := by gcongr
    _ = _ := by rw [add_mul, one_mul]

end ArtinLSeries.ProjectiveLineCones.MeasureTheoryBigOperatorsTheory
