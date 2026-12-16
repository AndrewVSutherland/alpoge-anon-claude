module
public import P.LogMeasureWeights.InterlacedWeightRecursion.DistLeLog
public import P.GaloisReductionEstimates.UniformModularVariables.MeasurableConditionSpanRange
public import P.LogMeasureWeights.InterlacedWeightRecursion.HuDist
public import P.LogMeasureWeights.InterlacedWeightRecursion.ToNNRealEqLam
public import P.LogMeasureWeights.InterlacedWeightRecursion.MvPolynomial
public import P.LogMeasureWeights.InterlacedWeightRecursion.RangeMeasurePrime
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.LogMeasureWeights.InterlacedWeightRecursion.ConeZMod
public import P.LogMeasureWeights.InterlacedWeightRecursion.MidEqCone

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 CastEqValMeasurableZeroTheory

variable {p : ℕ} [Fact p.Prime]

def zMod_60 (p n : ℕ) (x : ZMod (p ^ (n + 1))) : ZMod p := ((x.val / p ^ n : ℕ) : ZMod p)

structure SubmoduleZModFinLamData (W : ResidueGaussianGeometry p) (n : ℕ) (v : ℤ) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (I₀ : Finset MixedAlphabetIndex)
    (L L' : MixedSampleSpace → ℤ) (η : ℝ) where
  ρ : Type
  [fin : Fintype ρ]
  [dec : DecidableEq ρ]
  E₁ : MixedSampleSpace → ZMod (p ^ (n + 1))
  E₂ : MixedSampleSpace → ZMod (p ^ (n + 1))
  R : MixedSampleSpace → ρ
  R' : MixedSampleSpace → ρ
  valuationIdentity_2 : IsUniformLocal fun o => (E₁ o, E₂ o, R o, R' o)
  hZModIdentity_2 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o
  hZModIdentity : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = submoduleZMod_136 o
  submoduleSize_13 : IsDeterminedBy L (submoduleSize I₀)
  submoduleSize_11 : IsDeterminedBy L' (submoduleSize I₀)
  isOpenMemTarget : dist (entropyFiltration W L) (entropyFiltration W (pairVariables E₁ R)) ≤ η
  valuationIff_2 : dist (entropyFiltration W L') (entropyFiltration W (pairVariables (fun o => E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o) R')) ≤ η
  hDistBound_5 : dist (entropyFiltration W (submoduleSize I₀)) (entropyFiltration W fun o => (E₁ o, submoduleZMod_136 o, R o, R' o)) ≤ η

attribute [instance] SubmoduleZModFinLamData.fin SubmoduleZModFinLamData.dec

namespace SubmoduleZModFinLamData

variable {W : ResidueGaussianGeometry p} {n : ℕ} {v : ℤ} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {I₀ : Finset MixedAlphabetIndex} {L L' : MixedSampleSpace → ℤ} {η : ℝ}
  (M : SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η)

def submoduleZMod_13 : MixedSampleSpace → ZMod p × M.ρ := fun o => (zMod_60 p n (M.E₁ o), M.R o)

def submoduleZMod_44 : MixedSampleSpace → ZMod p × M.ρ :=
  fun o => (zMod_60 p n (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o), M.R' o)

theorem submoduleZModGt_3 : IsUniformLocal (fun o => ((submoduleZMod_135 o, submoduleZMod_136 o), M.submoduleZMod_13 o)) ∧ IsUniformLocal (fun o => ((submoduleZMod_135 o, submoduleZMod_136 o), M.submoduleZMod_44 o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  refine ⟨zModGt_25 (v : ZMod (p ^ n)) M.valuationIdentity_2 M.hZModIdentity_2 M.hZModIdentity, ?_⟩
  let sh : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ ≃ ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × M.ρ × M.ρ :=
    { toFun := fun x => (x.1 + (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      invFun := fun x => (x.1 - (p : ZMod (p ^ (n + 1))) * x.2.1, x.2.1, x.2.2.2, x.2.2.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have hu := M.valuationIdentity_2.comp (uniqueApplySymmApply sh)
  refine zModGt_25 ((v : ZMod (p ^ n)) + (p : ZMod (p ^ n))) (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o)
    (B := M.E₂) (R := M.R') (R' := M.R) hu (fun o => ?_) M.hZModIdentity
  rw [zModIdentity_84, M.hZModIdentity_2, M.hZModIdentity]
  ring

variable [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)

open ToNNRealZeroKPosTheory AeOfAllMinLtIffTheory in
theorem spanRangeIdentity_12 (hW : IooCondition) {ω : ℕ → ℝ → ℝ≥0} (hω : MeasurableCondition n ω) (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) :
    (spanRange S n ω (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange S n ω submoduleZMod_136) ⊞₂ entropyFiltration W (pairVariables M.E₁ M.R) =
        (spanRange S n (towerConstants ω n) (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange S n ω submoduleZMod_136) ⊞₂
          entropyFiltration W M.submoduleZMod_13 ∧
      (spanRange S n ω (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange S n ω submoduleZMod_136) ⊞₂
          entropyFiltration W (pairVariables (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R') =
        (spanRange S n (towerConstants ω n) (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange S n ω submoduleZMod_136) ⊞₂
          entropyFiltration W M.submoduleZMod_44 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h1, h2⟩ := M.submoduleZModGt_3
  have i1Impl : Indep (pairVariables submoduleZMod_135 submoduleZMod_136) M.submoduleZMod_13 := IsUniformLocal.pEqZero h1
  have i2Impl : Indep (pairVariables submoduleZMod_135 submoduleZMod_136) M.submoduleZMod_44 := IsUniformLocal.pEqZero h2
  refine ⟨?_, ?_⟩
  · refine spanRangeIdentity_17 S hW hω (fun o => M.hZModIdentity_2 o) (updateGt toNNRealInProof_27 _) ?_
    refine i1Impl.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) = (submoduleZMod_135 o' + (v : ZMod (p ^ n)) * submoduleZMod_136 o', submoduleZMod_136 o')
    rw [a, b]
  · have hred : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o := by
      intro o
      rw [zModIdentity_79, map_add, map_mul, map_natCast, ← zModIdentity_79, ← zModIdentity_79, M.hZModIdentity_2, M.hZModIdentity]
      push_cast
      ring
    refine spanRangeIdentity_17 S hW hω hred (updateGt toNNRealInProof_27 _) ?_
    refine i2Impl.symm.mono (fun _ _ h => h) ?_
    intro o o' h
    obtain ⟨a, b⟩ := Prod.mk.inj h
    show (submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) = (submoduleZMod_135 o' + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o', submoduleZMod_136 o')
    rw [a, b]

def famBox_2 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (spanRange S (n + 1) (ToNNRealZeroKPosTheory.mvPolynomialInlIdentityMem t lam e om n) M.E₁ ⊞₂ spanRange S (n + 1) (ToNNRealZeroKPosTheory.subringMvPowerSeries_2 t lam e om n) M.E₂) ⊞₂
    entropyFiltration W M.R

def spanRangeLam (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : W.M.F :=
  (spanRange S (n + 1) (ToNNRealZeroKPosTheory.mvPolynomialInlIdentityMem t lam e om n) (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) ⊞₂
      spanRange S (n + 1) (ToNNRealZeroKPosTheory.subringMvPowerSeries_2 t lam e om n) M.E₂) ⊞₂ entropyFiltration W M.R'

open ToNNRealZeroKPosTheory in
theorem midEqCone_2 (hW : IooCondition) {t lam e CoeffConstantZeroCondition : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om) (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) :
    mid (M.famBox_2 S t lam e om) (M.spanRangeLam S t lam e om) =
      Cone.labSpanRange S n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
        (1 / 2 : ℝ≥0) • entropyFiltration W (fun o => (M.E₁ o, submoduleZMod_136 o, M.R o, M.R' o)) := by
  exact ZeroFreeHalfPlane.CastEqValMeasurableZeroTheory.midEqCone S hW h toNNRealInProof_27 M.valuationIdentity_2 M.hZModIdentity_2 M.hZModIdentity

open ToNNRealZeroKPosTheory in
theorem spanRangeGtZMod {specCommRingCat_9 ϱ : ℝ} (hH : MeasurableConditionSpanRange S n I₀ ![submoduleZMod_135, submoduleZMod_136] specCommRingCat_9 ϱ) (hW : IooCondition) {t lam e CoeffConstantZeroCondition : ℝ}
    {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om) (hLamBound_3 : CoeffConstantZeroCondition + n ≤ ϱ) (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) :
    DistSubmoduleSizeCondition I₀ (specCommRingCat_9 + 2 * η)
        ((spanRange S n om (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange S n om submoduleZMod_136) ⊞₂
          entropyFiltration W (pairVariables M.E₁ M.R)) ∧
      DistSubmoduleSizeCondition I₀ (specCommRingCat_9 + 2 * η)
        ((spanRange S n om (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange S n om submoduleZMod_136) ⊞₂
          entropyFiltration W (pairVariables (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.R')) ∧
      DistSubmoduleSizeCondition I₀ (specCommRingCat_9 + 2 * η) (M.famBox_2 S t lam e om) ∧ DistSubmoduleSizeCondition I₀ (specCommRingCat_9 + 2 * η) (M.spanRangeLam S t lam e om) := by
  have hη : 0 ≤ η := le_trans dist_nonneg M.isOpenMemTarget
  have hi₀ : i₀ ≤ n := by
    have := h.hNBound
    have h2 : 0 < 1 / (2 * e) := by have := h.valuePos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hst : MeasurableCondition n om := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.of_applyInProof
    exact ⟨h₁, h₂, h₃, fun m hm => h₄ m (hi₀.trans hm)⟩
  have hb : ∀ i μ, (om i μ : ℝ) ≤ ϱ := fun i μ => (h.subringIdentityLeLam i μ).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hA : DistSubmoduleSizeCondition I₀ specCommRingCat_9 (spanRange S n om (fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange S n om submoduleZMod_136) :=
    hH om om hst hst hb hb v
  have hA' : DistSubmoduleSizeCondition I₀ specCommRingCat_9
      (spanRange S n om (fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) ⊞₂ spanRange S n om submoduleZMod_136) :=
    hH om om hst hst hb hb (v + p)
  have eReal_12 : IsUniformLocal (pairVariables (pairVariables M.E₁ M.E₂) (pairVariables M.R M.R')) :=
    M.valuationIdentity_2.comp (uniqueApplySymmApply (Equiv.prodAssoc _ _ _).symm)
  have hI0 : Indep (pairVariables M.E₁ M.E₂) (pairVariables M.R M.R') := IsUniformLocal.pEqZero eReal_12
  have hU : IsUniformLocal (pairVariables M.E₁ M.E₂) := eReal_12.computableGt
  have hIR : Indep M.R (pairVariables M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)).symm
  have hIndepIdentity_97 : Indep M.R' (pairVariables M.E₁ M.E₂) :=
    (hI0.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)).symm
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hU' : IsUniformLocal (pairVariables (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := updateGt hU _
  have hIndepEqBy_2 : Indep M.R' (pairVariables (fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) M.E₂) := by
    refine hIndepIdentity_97.mono (fun _ _ h => h) (fun o o' h => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show (M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o, M.E₂ o) = (M.E₁ o' + (p : ZMod (p ^ (n + 1))) * M.E₂ o', M.E₂ o')
    rw [h1, h2]
  have primeCondition_25 : ∀ o, (((M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o).val : ℕ) : ZMod (p ^ n)) =
      submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o := by
    intro o
    rw [zModIdentity_84, M.hZModIdentity_2, M.hZModIdentity]
    push_cast
    ring
  obtain ⟨-, -, hcSImpl, haS⟩ := measurableConditionLam_2 h
  have hValueNonneg_43 : 0 ≤ ϱ := by
    have := h.subringIdentityLeLam 0 0
    have := (om 0 0).coe_nonneg
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let a₀ : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then mvPolynomialInlIdentityMem t lam e om n i μ - 1 else 0
  have ha₀ : MeasurableCondition n a₀ := by
    refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
    · by_cases hm : m < n
      · simp only [a₀, hm, ↓reduceIte]
        exact (haS.1 m).sub measurable_const
      · simp only [a₀, hm, ↓reduceIte]
        exact measurable_const
    · obtain ⟨B, hB⟩ := haS.2.1
      refine ⟨B, fun m μ => ?_⟩
      simp only [a₀]
      split_ifs
      · exact tsub_le_self.trans (hB m μ)
      · exact bot_le
    · simp only [a₀]
      split_ifs with h1 h2
      · exact tsub_le_tsub_right (haS.2.2.1 m μ) 1
      · exact absurd (by omega : m < n) h2
      · exact bot_le
      · exact le_rfl
    · funext μ
      simp [a₀, show ¬ m < n by omega]
  have hcongrImpl : ∀ i, ∀ μ ∈ windowRange p, mvPolynomialInlIdentityMem t lam e om n i μ = (a₀ + Cone.coneInProof_2 (n + 1) (1 : ℝ → ℝ≥0)) i μ := by
    intro i μ hμ
    rw [hW.1 p] at hμ
    have hμ0 : 0 < μ := by linarith [hμ.1]
    have hy := orderReductionHypothesesCoeffGt h hμ0
    have hca := lamEqCoeffGt h hμ0 i
    simp only [Pi.add_apply, Cone.coneInProof_2, a₀]
    obtain hi | hi | hi := lt_trichotomy i n
    · simp only [hi, show i < n + 1 by omega, ↓reduceIte, Pi.one_apply]
      have hgeImpl : (1 : ℝ≥0) ≤ mvPolynomialInlIdentityMem t lam e om n i μ := by
        rw [← NNReal.coe_le_coe, NNReal.coe_one, hca.2.2.2 hi.le]
        have h0 : (0 : ℝ) ≤ iioIffEval om μ i := (om i μ).coe_nonneg
        have hq := (SpaceIsCompactCondition.addNonneg hy i).1
        unfold SpaceIsCompactCondition.a'
        linarith
      rw [tsub_add_cancel_of_le hgeImpl]
    · subst hi
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add, Pi.one_apply]
      apply NNReal.eq
      rw [hca.2.2.2 le_rfl, NNReal.coe_one]
      have hz : iioIffEval om μ i = 0 := by simp [iioIffEval, h.of_applyInProof.2.2.2 i hi₀]
      have hq : SpaceIsCompactCondition.q e (coeffGt t μ) (primrecGtUnpair_2 lam μ) (iioIffEval om μ) i i = 0 := by
        unfold SpaceIsCompactCondition.q SpaceIsCompactCondition.zilberPinkHeightsIdentity
        rw [Finset.Ioo_self, Finset.sum_empty, (SpaceIsCompactCondition.valueEqZero_114 hy).2 i (by omega)]
        split_ifs <;> simp [hy.hValuePos_14.le]
      unfold SpaceIsCompactCondition.a'
      rw [hq, hz]
      norm_num
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, haS.2.2.2 i (by omega)]
  have hb₀ : ∀ i μ, (a₀ i μ : ℝ) ≤ ϱ := by
    intro i μ
    simp only [a₀]
    split_ifs with hi
    · by_cases hμ : 0 < μ
      · have hy := orderReductionHypothesesCoeffGt h hμ
        have hca := lamEqCoeffGt h hμ i
        have hq := SpaceIsCompactCondition.addNonneg hy i
        rw [NNReal.coe_sub_def, hca.2.2.2 hi.le, NNReal.coe_one]
        refine max_le ?_ hValueNonneg_43
        unfold SpaceIsCompactCondition.a'
        have := h.subringIdentityLeLam i μ
        have : iioIffEval om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [ToNNRealZeroKPosTheory.mvPolynomialInlIdentityMem, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ, hValueNonneg_43]
    · simpa using hValueNonneg_43
  have hbc : ∀ i μ, (subringMvPowerSeries_2 t lam e om n i μ : ℝ) ≤ ϱ := by
    intro i μ
    by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · have hy := orderReductionHypothesesCoeffGt h hμ
        have hca := lamEqCoeffGt h hμ i
        have hq := SpaceIsCompactCondition.addNonneg hy i
        rw [(hca.2.2.1 hi).2.2.2.2]
        unfold SpaceIsCompactCondition.c'
        have := h.subringIdentityLeLam i μ
        have : iioIffEval om μ i = (om i μ : ℝ) := rfl
        linarith
      · simp [ToNNRealZeroKPosTheory.subringMvPowerSeries_2, ToNNRealZeroKPosTheory.mulEqDiagonal, hμ, hValueNonneg_43]
    · rw [hcSImpl.2.2.2 i (not_lt.1 hi)]
      simpa using hValueNonneg_43
  refine ⟨((hA.box (submoduleMatrixMono M.submoduleSize_13 M.isOpenMemTarget)).mono (by linarith)),
    ((hA'.box (submoduleMatrixMono M.submoduleSize_11 M.valuationIff_2)).mono (by linarith)), ?_, ?_⟩
  · have heq := spanRangeIdentity_21 S hW (A := M.E₁) (B := M.E₂) (submoduleInProof_30 := M.R)
      (ConstantCoeffRingHomCondition := fun o => submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (F₂ := submoduleZMod_136) ha₀ hcSImpl hcongrImpl M.hZModIdentity_2 M.hZModIdentity hU hIR
    unfold famBox_2
    rw [heq]
    exact ((hH a₀ (subringMvPowerSeries_2 t lam e om n) ha₀ hcSImpl hb₀ hbc v).box (submoduleMatrixMono M.submoduleSize_13 M.isOpenMemTarget)).mono (by linarith)
  · have heq := spanRangeIdentity_21 S hW (A := fun o => M.E₁ o + (p : ZMod (p ^ (n + 1))) * M.E₂ o) (B := M.E₂)
      (submoduleInProof_30 := M.R') (ConstantCoeffRingHomCondition := fun o => submoduleZMod_135 o + ((v + p : ℤ) : ZMod (p ^ n)) * submoduleZMod_136 o) (F₂ := submoduleZMod_136) ha₀ hcSImpl hcongrImpl
      primeCondition_25 M.hZModIdentity hU' hIndepEqBy_2
    unfold spanRangeLam
    rw [heq]
    exact ((hH a₀ (subringMvPowerSeries_2 t lam e om n) ha₀ hcSImpl hb₀ hbc (v + p)).box (submoduleMatrixMono M.submoduleSize_11 M.valuationIff_2)).mono
      (by linarith)

end SubmoduleZModFinLamData

private theorem submoduleSize_17 (H N' : ℕ) (v : ℤ) : IsDeterminedBy (submoduleInProof_96 H N' v) (submoduleSize (zMod_20 H N')) := by
  intro ω ω' h
  have h₀ : ω (coordIndex H 0) = ω' (coordIndex H 0) := by
    simpa [submoduleSize] using congrFun h ⟨coordIndex H 0, by simp [zMod_20]⟩
  have h₁ : ω (coordIndex N' 1) = ω' (coordIndex N' 1) := by
    simpa [submoduleSize] using congrFun h ⟨coordIndex N' 1, by simp [zMod_20]⟩
  have h₂ : ω (coordIndex N' 2) = ω' (coordIndex N' 2) := by
    simpa [submoduleSize] using congrFun h ⟨coordIndex N' 2, by simp [zMod_20]⟩
  simp only [submoduleInProof_96, submoduleInProof_92, submoduleInProof_95, lieLeNorm, coordVar, h₀, h₁, h₂]

theorem NeZeroSubmoduleZModData_2.logInProof_72 {n H N' H' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (hvImpl : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hHImpl : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) {τ : ℝ} (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : NeZeroSubmoduleZModData_2 p n H N' v submoduleZMod_135 submoduleZMod_136 τ) (W : ResidueGaussianGeometry p) :
    Nonempty (SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 (zMod_20 H N') (submoduleInProof_96 H N' v) (submoduleInProof_96 H N' (v + p))
      (2 * toFunToLex τ (2 * Real.log (H * N') + 2))) := by
  obtain ⟨h₁, h₂, h₃⟩ := L.distLeLog hH hN hHp hvImpl hv' hHImpl hQ toNNRealInProof_27 isSymmInProof_32 hτ₁ W
  exact ⟨{
    ρ := Fin (zMod_70 p n H N')
    E₁ := L.E₁
    E₂ := L.E₂
    R := L.R
    R' := L.R'
    valuationIdentity_2 := L.valuationIdentity_2
    hZModIdentity_2 := L.hZModIdentity_2
    hZModIdentity := L.hZModIdentity
    submoduleSize_13 := submoduleSize_17 H N' v
    submoduleSize_11 := submoduleSize_17 H N' (v + p)
    isOpenMemTarget := h₁
    valuationIff_2 := h₂
    hDistBound_5 := h₃ }⟩

end ZeroFreeHalfPlane
