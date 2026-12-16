module
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.WeightFamilyBounds.SubmonoidEndLeLam2
public import P.LogMeasureWeights.WeightFamilyBounds.ZModBound
public import P.PrimeDigitModels.FibDistanceBounds.SpanRangeIdentity
public import P.LogMeasureWeights.WeightFamilyBounds.SpanRangeLePow
public import P.LogMeasureWeights.WeightFamilyBounds.DistEqFinrankZMod
public import P.PrimeDigitModels.StableGLModPrimePower.SubgroupZModOnePointZModPairAddData
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
public import P.ResidueGeometry.UnipotentAveraging.DistBound
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixEqZero

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {IsSymmSubCondition : PrimePowerFiltrationSystem D} {n : ℕ}
  {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset MixedAlphabetIndex}
  {G : Subgroup mixedRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → MixedSampleSpace → ℤ} {ε₁ δ' δ M η specCommRingCat_9 ζ ρ : ℝ}

namespace ExpectNegDistribExpectProductTheory

theorem bBound_12 {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, f i ≤ B) :
    𝔼 i, f i ≤ B := by
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Finset.univ_nonempty.card_pos)]
  calc ∑ i, f i ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = B * (Finset.univ : Finset ι).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem absLeBBound {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) :
    |𝔼 i, f i| ≤ B := by
  refine abs_le.2 ⟨?_, bBound_12 f B fun i => (abs_le.1 (h i)).2⟩
  have := bBound_12 (fun i => -f i) B fun i => by have := (abs_le.1 (h i)).1; linarith
  rw [Finset.expect_neg_distrib] at this
  linarith

theorem submonoidEndLeMul (s : OnePoint (PrimeFieldClosure p)) (z : W.M.F) (w : MonotoneCharZeroCondition p W.M) : |submonoidEnd.isIntegralToSubring s z w| ≤ radius z * radius w := by
  have a := submonoidEnd.subLeDist w s z 0
  have b := submonoidEnd.subLeDist w s 0 z
  have hz : dist z (0 : W.M.F) = radius z := by
    rw [dist_comm]; simpa using distIdentity_4 (0 : W.M.F) z
  rw [submonoidEnd.valueEqZero_29, sub_zero, hz] at a
  rw [submonoidEnd.valueEqZero_29, zero_sub, dist_comm, hz] at b
  exact abs_le.2 ⟨by linarith, a⟩

variable (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ)
include F

theorem measurableCondition_22 : MeasurableCondition n om :=
  ZeroFreeHalfPlane.Cone.CoeMaxCoeMinTheory.measurableCondition_4 F.hyps.of_applyInProof (by
    have h1 := F.hyps.hNBound
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.valuePos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith))

theorem powBoundInProof_323 {b c : ℕ → ℝ → ℝ≥0} (hb : MeasurableCondition n b) (hc : MeasurableCondition n c)
    (realInProof_35 : ∀ i μ, (b i μ : ℝ) ≤ 4 * M) (hc4Impl : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) (s : OnePoint (ZMod p)) :
    radius (labSpanRange IsSymmSubCondition n b c submoduleZMod_135 submoduleZMod_136 s) ≤ 6 * M ^ 2 :=
  spanRangeLePow IsSymmSubCondition F.hw F.hM F.hn F.hnp hb hc realInProof_35 hc4Impl (zModInfty F.valuationIdentity_2 s).1

theorem lamBound_29 (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (lamInProof_6 t lam e om n i μ : ℝ) ≤ 4 * M ∧
      (lamInProof_8 t lam e om n i μ : ℝ) ≤ 4 * M ∧ (lamInProof_7 t lam e om n i μ : ℝ) ≤ 4 * M := by
  have h := lamBound_9 F.hyps i μ
  have h1 := F.hSM; have h2 := F.hn; have h3 := F.hM
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩

theorem powBoundInProof_310 : radius (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136) ≤ 6 * M ^ 2 := by
  have hb : ∀ i μ, (om i μ : ℝ) ≤ 4 * M := fun i μ => by
    have := F.hyps.subringIdentityLeLam i μ; linarith [F.hSM, F.hM]
  exact spanRangeLePow IsSymmSubCondition F.hw F.hM F.hn F.hnp (measurableCondition_22 F) (measurableCondition_22 F) hb hb F.valuationIdentity_2

theorem submoduleSizeIdentity_6 : radius (negCoordinateFiltration W I₀) = radius (entropyFiltration W (submoduleSize I₀)) := by
  have h1 := (powEqSubmoduleSize (W := W) I₀).2
  have h2 := radius_sq_entropyFiltration_eq_entropy (W := W) (ExportDependsOnTheory.locSubmoduleSize I₀)
  exact (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1 (h1.trans h2.symm)

theorem toNNRealLePow_3 (L : MixedSampleSpace → ℤ) (hL : radius (entropyFiltration W L) ≤ M) (g : mixedRenamingGroup) :
    radius (t.toNNReal • ((spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ entropyFiltration W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • negCoordinateFiltration W I₀))) ≤ 8 * t * M ^ 2 := by
  have ht0Impl : 0 ≤ t := F.hyps.valuePos_5.le
  rw [valuationIdentity_3, Real.coe_toNNReal _ ht0Impl]
  have h1 := ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.spanLeCard (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ entropyFiltration W L)
    ((1 / 2 + e.toNNReal) • (g • negCoordinateFiltration W I₀))
  have h2 := ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.spanLeCard (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136) (entropyFiltration W L)
  rw [valuationIdentity_3, OnePointIcoTheory.distSmulEqvEq, submoduleSizeIdentity_6 F] at h1
  have h3 := powBoundInProof_310 F
  have h5 := F.hSubmoduleSizeLeM
  have hM := F.hM
  have hθ : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) ≤ 3 / 4 := by
    have := F.hyps.addLeLog
    push_cast
    rw [Real.coe_toNNReal']
    have : max e 0 ≤ 1 / 4 := max_le this (by norm_num)
    linarith
  have hValuePos_26 : (0 : ℝ) ≤ ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hT : 0 ≤ radius (entropyFiltration W (submoduleSize I₀)) := valueNonneg _
  have hprodImpl : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) * radius (entropyFiltration W (submoduleSize I₀)) ≤ M := by
    nlinarith
  have hMulEqOne_2 : M ≤ M ^ 2 := by nlinarith
  have : radius ((spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ entropyFiltration W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • negCoordinateFiltration W I₀)) ≤ 8 * M ^ 2 := by linarith
  nlinarith

theorem powBoundInProof_338 : radius F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.hDistBound_2 ((0 : ZMod p) : OnePoint (ZMod p))
  have h1 := submonoidEnd.matrixIdentityMatrixEq F.T.β.η (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))
  have h2 := ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.distBound_15
    (F.T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))))
    (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 ((0 : ZMod p) : OnePoint (ZMod p)))
  have hst := measurableConditionLam F.hyps
  have h3 := powBoundInProof_323 F hst.1 hst.2.1 (fun i μ => (lamBound_29 F i μ).1) (fun i μ => (lamBound_29 F i μ).2.1)
    ((0 : ZMod p) : OnePoint (ZMod p))
  have hε : ε₁ ≤ 1 := by
    have := F.hAddLePow; have := F.hδ1; have := F.hη; have := F.hValueNonneg_4; linarith
  have hM := F.hM
  have hMulEqOne_2 : 1 ≤ M ^ 2 := by nlinarith
  rw [h1] at h2
  linarith

theorem toNNRealLePow_5 (s : OnePoint (ZMod p)) :
    radius (t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136 s) ≤ 6 * t * M ^ 2 := by
  have ht0Impl : 0 ≤ t := F.hyps.valuePos_5.le
  have hst := measurableConditionLam F.hyps
  have h := powBoundInProof_323 F hst.2.2.1 hst.2.2.2 (fun i μ => (lamBound_29 F i μ).2.2.1)
    (fun i μ => (lamBound_29 F i μ).2.2.2) s
  rw [valuationIdentity_3, Real.coe_toNNReal _ ht0Impl]
  nlinarith

theorem lamValuePos (s : OnePoint (PrimeFieldClosure p)) (w : MonotoneCharZeroCondition p W.M) :
    |submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η s w| ≤ 13 * t * M ^ 2 * radius w := by
  have ht0Impl : 0 ≤ t := F.hyps.valuePos_5.le
  unfold submonoidEndToNNReal
  have h1 := submonoidEndLeMul s (t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136
    (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) s)) w
  have h2 := toNNRealLePow_5 F (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) s)
  have h3 := matrixLeMul F.T.β.η w
  have h4 := powBoundInProof_338 F
  have hw := valueNonneg w
  have h5 : radius (t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136
      (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) s)) * radius w ≤ 6 * t * M ^ 2 * radius w :=
    mul_le_mul_of_nonneg_right h2 hw
  have h6Impl : |t * conePairing F.T.β.η w| ≤ 7 * t * M ^ 2 * radius w := by
    rw [abs_mul, abs_of_nonneg ht0Impl]
    calc t * |conePairing F.T.β.η w| ≤ t * (radius F.T.β.η * radius w) := mul_le_mul_of_nonneg_left h3 ht0Impl
      _ ≤ t * (7 * M ^ 2 * radius w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hw) ht0Impl
      _ = 7 * t * M ^ 2 * radius w := by ring
  calc _ ≤ |submonoidEnd.isIntegralToSubring s (t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136
        (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) s)) w| + |t * conePairing F.T.β.η w| := abs_sub _ _
    _ ≤ 13 * t * M ^ 2 * radius w := by linarith

end ExpectNegDistribExpectProductTheory

open ExpectNegDistribExpectProductTheory

theorem powBoundInProof_70 (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ) (θ : Θ × G) : radius (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν) θ) ≤ 8 * t * M ^ 2 := by
  unfold toNNRealInProof_8
  exact toNNRealLePow_3 F _ (F.lifts.hMBound_4 (ν θ.1)) _

theorem lamLeDist_2 (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ) (s : OnePoint (PrimeFieldClosure p)) (w w' : MonotoneCharZeroCondition p W.M) :
    submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η s w - submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold submonoidEndToNNReal
  have ht0Impl : 0 ≤ t := F.hyps.valuePos_5.le
  have h1 := submonoidEnd.subLeDist_5 w w' s (t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136
    (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) s))
  have h2 := toNNRealLePow_5 F (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) s)
  have h3 := matrixLeDist F.T.β.η w' w
  have h4 := powBoundInProof_338 F
  have hd : 0 ≤ dist w w' := dist_nonneg
  rw [dist_comm] at h3
  have h5 := mul_le_mul_of_nonneg_right h2 hd
  have h6Impl : t * (radius F.T.β.η * dist w w') ≤ t * (7 * M ^ 2 * dist w w') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hd) ht0Impl
  have h7 : t * (conePairing F.T.β.η w' - conePairing F.T.β.η w) ≤ t * (radius F.T.β.η * dist w w') :=
    mul_le_mul_of_nonneg_left h3 ht0Impl
  nlinarith

open Classical in
theorem submonoidEndLeLam (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ) (w : MonotoneCharZeroCondition p W.M) (hw : radius w ≤ k * (8 * t * M ^ 2)) (A' : Set (OnePoint (PrimeFieldClosure p)))
    (hA' : A' ⊆ onePointSubfield_4 p N') :
    (𝔼 θ : Θ × G, if onePointSubfield_3 p (sl ∘ ν) G θ ∈ A' then
        submonoidEnd.isIntegralToSubring (onePointSubfield_3 p (sl ∘ ν) G θ) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν) θ) w -
          submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η (onePointSubfield_3 p (sl ∘ ν) G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have ht0Impl : 0 ≤ t := F.hyps.valuePos_5.le
  have hM := F.hM
  have hwn := valueNonneg w
  haveI := F.lifts.zMod_68
  set f : Λ → ℝ := fun l => if onePointEmbedding (K := PrimeFieldClosure p) p ((((sl l : ℤ) : ZMod p)) : OnePoint (ZMod p)) ∈ A' then
      submonoidEndSubfield I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ entropyFiltration W (Lv l)) -
        submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η (onePointEmbedding (K := PrimeFieldClosure p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      else 0 with hf
  have spanUniv_33 : (𝔼 θ : Θ × G, if onePointSubfield_3 p (sl ∘ ν) G θ ∈ A' then
        submonoidEnd.isIntegralToSubring (onePointSubfield_3 p (sl ∘ ν) G θ) (toNNRealInProof_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 t e I₀ G (Lv ∘ ν) θ) w -
          submonoidEndToNNReal IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e om F.T.β.η (onePointSubfield_3 p (sl ∘ ν) G θ) w else 0) =
      𝔼 x : Θ, f (ν x) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [hf, onePointSubfield_3, toNNRealInProof_8, submonoidEndSubfield, Function.comp]
    by_cases h : onePointEmbedding (K := PrimeFieldClosure p) p ((((sl (ν x) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∈ A'
    · simp only [h, ↓reduceIte]
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    · simp [h]
  have hbdImpl : ∀ l, |f l| ≤ 21 * t * M ^ 2 * radius w := by
    intro l
    simp only [hf]
    split_ifs
    · have h1 : |submonoidEndSubfield I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ entropyFiltration W (Lv l))| ≤ 8 * t * M ^ 2 * radius w := by
        unfold submonoidEndSubfield
        refine absLeBBound _ _ fun g => (submonoidEndLeMul _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (toNNRealLePow_3 F _ (F.lifts.hMBound_4 l) _) hwn
      have h2 := lamValuePos F (onePointEmbedding (K := PrimeFieldClosure p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 21 * t * M ^ 2 * radius w := by linarith
    · simp only [abs_zero]; positivity
  have hPowEqMatrix := F.lifts.law f _ hbdImpl
  have hsq : √(specCommRingCat_9 + 2 * η + ε₁) ≤ δ := by
    calc √(specCommRingCat_9 + 2 * η + ε₁) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt F.hAddLePow
      _ = δ := Real.sqrt_sq F.hValueNonneg
  have pairInProof_27 : ∀ j : J, (f (a j) + f (a' j)) / 2 ≤ t * radius w * (100 * M ^ 2 * δ) := by
    intro j
    have hclImpl : ((((sl (a' j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) =
        ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) := by
      rw [F.lifts.statement_eq_proof_type j]
    simp only [hf, hclImpl]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hvc : (((sl (a j) : ℤ)) : ZMod p) = c := by
        have := (onePointEmbedding (K := PrimeFieldClosure p) p).injective hc
        exact_mod_cast this
      have hs : ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∉ onePointZMod_12 N' := by
        intro hm
        simp only [onePointZMod_12, Finset.mem_image] at hm
        obtain ⟨c', hc', he⟩ := hm
        have : c' = (((sl (a j) : ℤ)) : ZMod p) := by exact_mod_cast he
        exact hcb (hvc ▸ this ▸ hc')
      have AlgebraicNumbersMatrixIntermediate := (F.lifts.edge j).some
      have hnl := zModBound_2 IsSymmSubCondition F.hw F.hyps F.valuationIdentity_2 F.T F.hLe_2 F.hM F.hn F.hnp F.hSM F.ht hs AlgebraicNumbersMatrixIntermediate F.hη F.hValueNonneg_4
        (by linarith [F.hAddLePow, F.hδ1]) F.hH le_rfl F.hG w F.hSubmoduleSizeLeM (F.hpr _)
      rw [spanRangeIdentity_11 IsSymmSubCondition F.valuationIdentity_2 (measurableCondition_22 F), spanRangeIdentity_11 IsSymmSubCondition F.valuationIdentity_2 (measurableCondition_22 F)] at hnl
      have hb : t * radius w * (100 * M ^ 2 * √(specCommRingCat_9 + 2 * η + ε₁)) ≤ t * radius w * (100 * M ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      simp only [submonoidEndToNNReal, OnePointMeasurableRealToNNRealTheory.invFunEqU]
      simp only [spanRange_8] at hnl ⊢
      linarith
    · simp only [add_zero, zero_div]
      have := F.hValueNonneg
      positivity
  have hj := bBound_12 _ _ pairInProof_27
  have hX : t * radius w ≤ 8 * t * lam * M ^ 2 := by
    rw [F.hyps.univIdentity]
    calc t * radius w ≤ t * (k * (8 * t * M ^ 2)) := mul_le_mul_of_nonneg_left hw ht0Impl
      _ = 8 * t * (k * t) * M ^ 2 := by ring
  have hlam : 0 ≤ lam := by rw [F.hyps.univIdentity]; positivity
  have hValueNonneg := F.hValueNonneg
  have hValueNonneg_2 := F.hValueNonneg_2
  have hA : 0 ≤ 100 * M ^ 2 * δ := by positivity
  have hB : 0 ≤ 21 * M ^ 2 * ζ := by positivity
  have h1 : t * radius w * (100 * M ^ 2 * δ) ≤ 8 * t * lam * M ^ 2 * (100 * M ^ 2 * δ) :=
    mul_le_mul_of_nonneg_right hX hA
  have h2 : 21 * t * M ^ 2 * radius w * ζ ≤ 8 * t * lam * M ^ 2 * (21 * M ^ 2 * ζ) := by
    calc 21 * t * M ^ 2 * radius w * ζ = t * radius w * (21 * M ^ 2 * ζ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hX hB
  have h3 : 0 ≤ t * lam * M ^ 4 * δ := by positivity
  have h4 : 0 ≤ t * lam * M ^ 4 * ζ := by positivity
  rw [spanUniv_33]
  nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
