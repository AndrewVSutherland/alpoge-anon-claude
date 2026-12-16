module
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.LatticeResidueCounting.ExistsSubmoduleZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem atTopLift_2 (IsSymmSubCondition : PrimePowerFiltrationSystem D) (hw : IooCondition) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : LamValuePosKPosLamData t lam e S k i₀ n om) {I₀ : Finset MixedAlphabetIndex} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} (hU : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136))
    {V : Fin 2 → MixedSampleSpace → ℤ} (hV : ∀ i, DependsOn (V i) (I₀ : Set MixedAlphabetIndex)) {τ₀ : ℝ} (expIdentityBound : SubmoduleCondition_2 τ₀ ![submoduleZMod_135, submoduleZMod_136] V)
    {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J] {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ}
    {Lv : Λ → MixedSampleSpace → ℤ} {η δ ζ ρ : ℝ} (hL : AbsoluteValueCastCondition W n submoduleZMod_135 submoduleZMod_136 I₀ N' η ζ ρ S ν a a' sl Lv) (hcard : N'.card = k)
    (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S) (hnp : n * Real.log p ≤ S) (onePointZMod_41 : radius (entropyFiltration W (submoduleSize I₀)) + 1 ≤ S)
    (ht : 1 ≤ t) (hζ : ζ ≤ 1) (hValueNonneg_2 : 0 ≤ ζ) (hk3 : 3 ≤ k) (zeroLeCardDistinct : k * t ≤ p) (hτ : τ₀ ≤ 1 / 8)
    (hValueNonneg_4 : 8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * τ₀) + 4 * τ₀ * (n * Real.log p)) ≤ δ ^ 2 / 4)
    (hη : 0 ≤ η) (hAddLePow : δ ^ 2 / 4 + 2 * η + PowLeNamesEtaSideData.sqrtLeOne S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1) (hValueNonneg : 0 < δ) :
    ∀ᶠ I in atTop, ∀ [Fintype (Lift.subgroupInProof_23 (submoduleSize I₀) I)],
      Nonempty (SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ (Lift.subgroupInProof_23 (submoduleSize I₀) I) N' ν a a' sl Lv
        (PowLeNamesEtaSideData.sqrtLeOne S k) (1 / k) δ S η (δ ^ 2 / 4) ζ ρ) := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hLamBound_3 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have hEdges := sqrtBinEntropy IsSymmSubCondition hV expIdentityBound hτ hLamBound_3
  have hHN : MeasurableConditionSpanRange IsSymmSubCondition n I₀ ![submoduleZMod_135, submoduleZMod_136] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (hEdges a c ha hc ha' hc' v).mono hValueNonneg_4
  have hCardEqCardEqFintypeCard : (ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl.onePointZMod_12 N').card = k := by
    classical
    unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl.onePointZMod_12
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact hcard
  have hcomapInProof_2 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := lamCard (IsSymmSubCondition := IsSymmSubCondition) hw h hU (N' := ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl.onePointZMod_12 N') (by omega) hcomapInProof_2 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl.onePointZMod_12 N').card : ℝ)⁻¹ + 1 / k) = PowLeNamesEtaSideData.sqrtLeOne S k := by
    rw [hCardEqCardEqFintypeCard]
    simp [PowLeNamesEtaSideData.sqrtLeOne, one_div]
  rw [eT] at T
  have hLe_2 : 1 / (k : ℝ) ≤ PowLeNamesEtaSideData.sqrtLeOne S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 hk0Impl.le
    simp only [PowLeNamesEtaSideData.sqrtLeOne, one_div]
    nlinarith
  have logHeightLeFinrank : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.projInProof (Lift.subgroupInProof_23 (submoduleSize I₀) I)
        (projFixedByStabilizer (submoduleSize I₀) (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • negCoordinateFiltration W I₀))
        (projFixedByStabilizer (submoduleSize I₀) (projFixedByStabilizer (submoduleSize I₀) (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n)
          (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136 (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • negCoordinateFiltration W I₀)) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.distBound_27 (ExportDependsOnTheory.locSubmoduleSize _) _ (by positivity)
  filter_upwards [logHeightLeFinrank] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      valuationIdentity_2 := hU
      T := T
      hLe_2 := hLe_2
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      hSubmoduleSizeLeM := onePointZMod_41
      ht := ht
      hH := hHN
      lifts := hL
      hcard := hcard
      hζ := hζ
      hk3 := hk3
      zeroLeCardDistinct := zeroLeCardDistinct
      hG := fun g hg => hg.1
      hpr := hI
      hη := hη
      hValueNonneg_4 := by positivity
      hAddLePow := hAddLePow
      hδ1 := hδ1
      hValueNonneg := hValueNonneg.le
      hValueNonneg_5 := hcomapInProof_2.le
      hValueNonneg_2 := hValueNonneg_2 }

end ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
