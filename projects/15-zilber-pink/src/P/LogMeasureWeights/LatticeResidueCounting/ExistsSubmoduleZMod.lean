module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.LatticeResidueCounting.ZModLeSubmodule
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtLeOne
public import P.ResidueConePoints.ProfileLinks.SpanRangeIdentity
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleSizeLeSqrt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

theorem submoduleSize_16 (Y N' : ℕ) (i : Fin 2) : IsDeterminedBy (submoduleInProof_156 Y N' i) (submoduleSize (zMod_20 Y N')) := by
  intro a b hab
  have h0 : a (coordIndex Y 0) = b (coordIndex Y 0) := congrFun hab ⟨coordIndex Y 0, by simp [zMod_20]⟩
  have h1 : a (coordIndex N' 1) = b (coordIndex N' 1) := congrFun hab ⟨coordIndex N' 1, by simp [zMod_20]⟩
  have h2 : a (coordIndex N' 2) = b (coordIndex N' 2) := congrFun hab ⟨coordIndex N' 2, by simp [zMod_20]⟩
  fin_cases i <;> simp [submoduleInProof_156, submoduleInProof_92, submoduleInProof_95, lieLeNorm, ResidueGeometry.coordVar, h0, h1, h2]

theorem existsSubmoduleZMod_5 (IsSymmSubCondition : PrimePowerFiltrationSystem D) (hw : IooCondition) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : LamValuePosKPosLamData t lam e S k i₀ n om) {Y N' : ℕ} {δ ζ : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (hYLeP : Y ≤ p)
    (hQ : p ^ (n + 1) ≤ Y * N') (coprimeCard : p ^ n ≤ N') (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S)
    (hnp : n * Real.log p ≤ S) (differentiableOnEqExp : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) (ht : 1 ≤ t) (hValuePos_6 : 0 < PowLeNamesEtaSideData.rangeBound Y S) (hRangeBoundLeY : PowLeNamesEtaSideData.rangeBound Y S ≤ Y)
    (hSubLeMul : (p : ℝ) - Y ≤ ζ * PowLeNamesEtaSideData.rangeBound Y S) (hζ : ζ ≤ 1) (hValueNonneg_2 : 0 ≤ ζ)
    (hAddLeP : 4 * PowLeNamesEtaSideData.rangeBound Y S + k ≤ p) (hk3 : 3 ≤ k) (zeroLeCardDistinct : k * t ≤ p)
    (hτ : PowLeNamesEtaSideData.rangeInProof_2 p n N' ≤ 1 / 8) (hCardLeG_2 : PowLeNamesEtaSideData.primesENNReal S p n Y N' ≤ 1) (hValueNonneg_4 : PowLeNamesEtaSideData.injectiveEqCard S p n N' ≤ δ ^ 2 / 4)
    (hAddLePow : δ ^ 2 / 4 + 2 * PowLeNamesEtaSideData.sqrtPrimesENNReal S p n Y N' + PowLeNamesEtaSideData.sqrtLeOne S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1)
    (hValueNonneg : 0 < δ) :
    ∃ submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n), SubmoduleCondition_2 (PowLeNamesEtaSideData.rangeInProof_2 p n N') ![submoduleZMod_135, submoduleZMod_136] (submoduleInProof_156 Y N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I)],
        Nonempty (SubmoduleZModLamOnePointData_2 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om (zMod_20 Y N') (Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I)
          Y N' (PowLeNamesEtaSideData.rangeBound Y S) (PowLeNamesEtaSideData.sqrtLeOne S k) (1 / k) δ S (PowLeNamesEtaSideData.sqrtPrimesENNReal S p n Y N') (δ ^ 2 / 4) ζ) := by
  have hp : p.Prime := Fact.out
  have hm : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  obtain ⟨E₁, E₂, hU, hi, h₁, h₂⟩ := zModLeSubmodule_4 (m := p ^ n) hY hN hm coprimeCard
  have e₀ : 2 * ((p ^ n : ℕ) : ℝ) / N' = PowLeNamesEtaSideData.rangeInProof_2 p n N' := by simp [PowLeNamesEtaSideData.rangeInProof_2]
  rw [e₀] at h₁ h₂
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hUnfoldIdentity_21 : 0 ≤ PowLeNamesEtaSideData.sqrtLeOne S k := by unfold PowLeNamesEtaSideData.sqrtLeOne; positivity
  have expIdentityBound : SubmoduleCondition_2 (PowLeNamesEtaSideData.rangeInProof_2 p n N') ![E₁, E₂] (submoduleInProof_156 Y N') := by
    refine ⟨?_, ?_⟩
    · have e : (fun o (α : Fin 2) => (![E₁, E₂] : Fin 2 → MixedSampleSpace → ZMod (p ^ n)) α o) = fun o => ![E₁ o, E₂ o] := by
        funext o α
        fin_cases α <;> rfl
      rw [e]
      exact MeasurableConstEqvTheory.coordGtFinCasesGt hU
    · intro α
      fin_cases α
      · exact h₁
      · exact h₂
  refine ⟨E₁, E₂, expIdentityBound, ?_⟩
  have hDepPos_3 : ∀ i, DependsOn (submoduleInProof_156 Y N' i) ((zMod_20 Y N' : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun i =>
    ExportDependsOnTheory.dependsOnInProof_3 (ExportDependsOnTheory.dependsOnSubmoduleSize _) (submoduleSize_16 Y N' i)
  have hLamBound_3 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have hEdges := sqrtBinEntropy IsSymmSubCondition hDepPos_3 expIdentityBound hτ hLamBound_3
  have hHN : MeasurableConditionSpanRange IsSymmSubCondition n (zMod_20 Y N') ![E₁, E₂] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (hEdges a c ha hc ha' hc' v).mono hValueNonneg_4
  obtain ⟨hLogBound_39, hltImpl, -⟩ := submoduleSizeLeSqrt W hY hN
  have onePointZMod_41 : radius (entropyFiltration W (submoduleSize (zMod_20 Y N'))) + 1 ≤ S := by linarith
  have hSubmoduleLeM : ∀ v : ℤ, radius (entropyFiltration W (submoduleInProof_96 Y N' v)) ≤ S := fun v => by
    have := hltImpl v
    linarith
  have hPrimesENNRealEqUnfold : 0 ≤ PowLeNamesEtaSideData.primesENNReal S p n Y N' := by unfold PowLeNamesEtaSideData.primesENNReal PowLeNamesEtaSideData.rangeInProof_2; positivity
  have edges : ∀ v : ℤ, |v| ≤ PowLeNamesEtaSideData.rangeBound Y S → |v + p - Y| ≤ 2 * PowLeNamesEtaSideData.rangeBound Y S →
      Nonempty (SubmoduleZModFinLamData W n v E₁ E₂ (zMod_20 Y N') (submoduleInProof_96 Y N' v) (submoduleInProof_96 Y N' (v + p))
        (PowLeNamesEtaSideData.sqrtPrimesENNReal S p n Y N')) := by
    intro v hvImpl hv'
    obtain ⟨L⟩ := primeOut_6 (H' := PowLeNamesEtaSideData.rangeBound Y S) hY hN hYLeP hvImpl hv' hQ hU hi h₁ h₂
    exact NeZeroSubmoduleZModData_2.logInProof_72 hY hN hYLeP hvImpl hv' hRangeBoundLeY hQ hU hPrimesENNRealEqUnfold hCardLeG_2 L W
  have hCardEqCardEqFintypeCard : (onePointZMod_12 p (PowLeNamesEtaSideData.rangeBound Y S) k).card = k := by
    classical
    unfold onePointZMod_12
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact CoprimeCardCondition.cardEqK_2 (by omega)
  have hcomapInProof_2 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := lamCard IsSymmSubCondition hw h hU (N' := onePointZMod_12 p (PowLeNamesEtaSideData.rangeBound Y S) k) (by omega) hcomapInProof_2 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((onePointZMod_12 p (PowLeNamesEtaSideData.rangeBound Y S) k).card : ℝ)⁻¹ + 1 / k) = PowLeNamesEtaSideData.sqrtLeOne S k := by
    rw [hCardEqCardEqFintypeCard]
    simp [PowLeNamesEtaSideData.sqrtLeOne, one_div]
  rw [eT] at T
  have hLe_2 : 1 / (k : ℝ) ≤ PowLeNamesEtaSideData.sqrtLeOne S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 hk0Impl.le
    simp only [PowLeNamesEtaSideData.sqrtLeOne, one_div]
    nlinarith
  have logHeightLeFinrank : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.projInProof (Lift.subgroupInProof_23 (submoduleSize (zMod_20 Y N')) I)
        (projFixedByStabilizer (submoduleSize (zMod_20 Y N')) (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) E₁ E₂
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • negCoordinateFiltration W (zMod_20 Y N')))
        (projFixedByStabilizer (submoduleSize (zMod_20 Y N')) (projFixedByStabilizer (submoduleSize (zMod_20 Y N')) (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n)
          (lamInProof_11 t lam e om n) E₁ E₂ (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • negCoordinateFiltration W (zMod_20 Y N'))) ≤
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
      hSubmoduleLeM := hSubmoduleLeM
      ht := ht
      hH := hHN
      edges := edges
      hYLeP := hYLeP
      hSubLeMul := hSubLeMul
      hζ := hζ
      hAddLeP := hAddLeP
      hk3 := hk3
      zeroLeCardDistinct := zeroLeCardDistinct
      hG := fun g hg => hg.1
      hpr := hI
      hη := by unfold PowLeNamesEtaSideData.sqrtPrimesENNReal; positivity
      hValueNonneg_4 := by positivity
      hAddLePow := hAddLePow
      hδ1 := hδ1
      hValueNonneg := hValueNonneg.le
      hValueNonneg_5 := hcomapInProof_2.le
      hValueNonneg_2 := hValueNonneg_2
      hValuePos_6 := hValuePos_6 }

end ZeroFreeHalfPlane
