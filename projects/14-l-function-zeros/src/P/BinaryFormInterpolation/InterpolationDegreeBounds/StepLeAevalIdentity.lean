module
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.SubStep
import P.BinaryFormInterpolation.InterpolationDegreeBounds.StepIdentity
import P.BinaryFormInterpolation.InterpolationDegreeBounds.MatrixLeStep2
import P.BinaryFormInterpolation.InterpolationDegreeBounds.MatrixLeStep
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Chart
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition.FloorEqIffFloorNatCastTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem iffCastNatCastCastLe (a : ℝ) (m : ℕ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  have h1 : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
  rw [← h1, Int.cast_le, Int.ceil_le]

theorem iffCastLeCeilLe (a : ℝ) (m : ℤ) : a ≤ (m : ℝ) ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ (m : ℝ) := by
  rw [Int.cast_le, Int.ceil_le]

theorem stepEqBot_14 (q : ℕ) (a : ℝ) :
    (subInProof_25 (0 : M.F) q).step a = piSubspace fun j : Fin q => if a ≤ ((j : ℕ) : ℝ) then ⊤ else ⊥ := by
  simp only [subInProof_25, subInProof_42, IsL2Filtration.stepEqApp, L2Filtration.natAbsEqStep, L2Filtration.stepEqBot, sub_nonpos]

theorem stepIdentity_74 (q : ℕ) (a : ℝ) :
    (subInProof_25 (0 : M.F) q).step a = (subInProof_25 (0 : M.F) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [stepEqBot_14, stepEqBot_14]
  simp only [iffCastNatCastCastLe a]

theorem addIdentity_854 (κ : ℝ) (b intermediateFieldFrame : ℕ) (θ x : ℝ) :
    artinLSeriesMatrix_2 κ b intermediateFieldFrame θ x = (((b : ℤ) * ⌊(x / κ + intermediateFieldFrame + θ) / b⌋ : ℤ) : ℝ) := by
  unfold artinLSeriesMatrix_2
  push_cast
  ring

theorem stepIdentity_89 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b intermediateFieldFrame : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (xiImpl c g hg hκ b intermediateFieldFrame θ q).step a = ⨆ t ∈ {t | a ≤ artinLSeriesMatrix_2 κ b intermediateFieldFrame θ t}, (c.step t).supportMemIdeal g q := by
  simp only [xiImpl, L2Filtration.comp_step, SaturatedFiltration.supportMemIdeal, IsL2Filtration.stepEqApp]

theorem stepIdentity_94 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b intermediateFieldFrame : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (xiImpl c g hg hκ b intermediateFieldFrame θ q).step a = (xiImpl c g hg hκ b intermediateFieldFrame θ q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [stepIdentity_89, stepIdentity_89]
  simp only [Set.mem_setOf_eq, addIdentity_854, iffCastLeCeilLe a]

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition.FloorEqIffFloorNatCastTheory

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem aevalIdentityIdentity_60 (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (b intermediateFieldFrame : ℕ) (θ : ℝ) (q : ℕ) (a : ℝ) :
    (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step a = (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step ((⌈a⌉ : ℤ) : ℝ) :=
  CeilAddLeISupMonoTheory.stepIdentity_54 (FloorEqIffFloorNatCastTheory.stepIdentity_74 q) (FloorEqIffFloorNatCastTheory.stepIdentity_94 c hg hκ b intermediateFieldFrame θ q) a

theorem stepLeAevalIdentity (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b intermediateFieldFrame : ℕ} (hb : 1 ≤ b) (finiteIndexInProof_16 : b ∣ 2 * intermediateFieldFrame) {θ : ℝ} (hθ : 0 ≤ θ) (hBStrictBound : θ < b)
    (htop : ∀ x ≤ -κ * ((intermediateFieldFrame : ℝ) - b), c.step x = SaturatedFamily.const ⊤) {q n : ℕ} (hn : 2 * intermediateFieldFrame ≤ n) (hnq : n ≤ q) :
    subInProof_102 q intermediateFieldFrame (n - 2 * intermediateFieldFrame) (subInProof_93 g intermediateFieldFrame b (fun i => c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ)))) ≤
      (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ) := by
  have hValueNonneg_22 : κ ≠ 0 := hκ.ne'
  have hNormEqLtOfLeOfLt_2 : (0 : ℝ) < b := by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos hb
  have hxi : ∀ t x : ℝ, x ≤ artinLSeriesMatrix_2 κ b intermediateFieldFrame θ t → (c.step t).supportMemIdeal g q ≤ (xiImpl c g hg hκ b intermediateFieldFrame θ q).step x := by
    intro t x hx
    rw [FloorEqIffFloorNatCastTheory.stepIdentity_89]
    exact le_iSup₂_of_le t hx le_rfl
  have hMulIdentity_344 : artinLSeriesMatrix_2 κ b intermediateFieldFrame θ (-κ * ((intermediateFieldFrame : ℝ) - b)) = b := by
    unfold artinLSeriesMatrix_2
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hValueNonneg_22]
    have h2 : ⌊(-((intermediateFieldFrame : ℝ) - b) + intermediateFieldFrame + θ) / b⌋ = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [Int.cast_one, le_div_iff₀ hNormEqLtOfLeOfLt_2]; linarith
      · rw [Int.cast_one, div_lt_iff₀ hNormEqLtOfLeOfLt_2]; linarith
    rw [h2]
    push_cast
    ring
  have hStepEqTop_2 : ∀ x : ℝ, x < 0 → (xiImpl c g hg hκ b intermediateFieldFrame θ q).step x = ⊤ := by
    intro x hx
    refine top_unique ?_
    have h := hxi (-κ * ((intermediateFieldFrame : ℝ) - b)) x (by rw [hMulIdentity_344]; linarith)
    rwa [htop _ le_rfl, ComapEqTruncTheory.constIdentity hg, subEqTop] at h
  have hlev : ∀ i ∈ iccImage intermediateFieldFrame b, i ≤ 2 * intermediateFieldFrame ∧ artinLSeriesMatrix_2 κ b intermediateFieldFrame θ (κ * ((i : ℝ) - intermediateFieldFrame - θ)) = i := by
    intro i hi
    simp only [iccImage, Finset.mem_image, Finset.mem_Icc] at hi
    obtain ⟨k, ⟨_, hk2Impl⟩, rfl⟩ := hi
    refine ⟨?_, ?_⟩
    · calc k * b ≤ (2 * intermediateFieldFrame / b) * b := Nat.mul_le_mul_right _ hk2Impl
        _ ≤ 2 * intermediateFieldFrame := Nat.div_mul_le_self _ _
    · unfold artinLSeriesMatrix_2
      rw [mul_div_cancel_left₀ _ hValueNonneg_22]
      have h3 : (((k * b : ℕ) : ℝ) - intermediateFieldFrame - θ + intermediateFieldFrame + θ) / b = (k : ℝ) := by
        rw [div_eq_iff hNormEqLtOfLeOfLt_2.ne']
        push_cast
        ring
      rw [h3, Int.floor_natCast]
      push_cast
      ring
  have hU : (subInProof_25 (0 : M.F) q).step (n : ℝ) ≤ (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ) := by
    show _ ≤ (subInProof_25 (0 : M.F) q ⊞₂ xiImpl c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)
    rw [L2Filtration.stepEqIcc]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (n : ℝ) ?_
    rw [hStepEqTop_2 (c' - n) (by simp only [Set.mem_Iio] at hc'; linarith), inf_top_eq]
  have hV : ∀ i ∈ iccImage intermediateFieldFrame b, ((c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g i).map
      (polyMulMatrix ((X : K[X]) ^ (n - i)) i q) ≤ (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ) := by
    intro i hi
    obtain ⟨hi2Impl, hri⟩ := hlev i hi
    have hinImpl : i ≤ n := hi2Impl.trans hn
    have hJImpl := ValMkNatDegreeXPowTheory.matrixLeStep_2 (c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))) hg hinImpl hnq
    have hC := CoeffXPowPushNegTheory.matrixLeStep_3 ((c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g i) (n - i) q
    have boundInProof_9 : (subInProof_25 (0 : M.F) q).step (n : ℝ) ≤ (subInProof_25 (0 : M.F) q).step ((n - i : ℕ) : ℝ) :=
      (subInProof_25 (0 : M.F) q).anti (by push_cast [hinImpl]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    have hJC : (c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g q ⊓ (subInProof_25 (0 : M.F) q).step ((n - i : ℕ) : ℝ) ≤
        (aevalIdentity_5 c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ) := by
      show _ ≤ (subInProof_25 (0 : M.F) q ⊞₂ xiImpl c g hg hκ b intermediateFieldFrame θ q).step (n : ℝ)
      rw [L2Filtration.stepEqIcc]
      refine le_iInf₂ fun c' hc' => le_iSup_of_le ((n - i : ℕ) : ℝ) ?_
      rw [inf_comm]
      refine inf_le_inf_left _ (hxi _ _ ?_)
      rw [hri]
      simp only [Set.mem_Iio] at hc'
      push_cast [hinImpl]
      linarith
    calc _ ≤ ((subInProof_25 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g q) ⊓
          (subInProof_25 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := le_inf (hJImpl.trans (le_of_eq (sup_comm _ _))) hC
      _ = (subInProof_25 (0 : M.F) q).step (n : ℝ) ⊔ (c.step (κ * ((i : ℝ) - intermediateFieldFrame - θ))).supportMemIdeal g q ⊓
          (subInProof_25 (0 : M.F) q).step ((n - i : ℕ) : ℝ) := sup_inf_assoc_of_le _ boundInProof_9
      _ ≤ _ := sup_le hU hJC
  unfold subInProof_102
  rw [Nat.sub_add_cancel hn]
  refine sup_le ?_ hU
  rw [SubmoduleSystem.Sub.comapSubmoduleIff_3]
  unfold subInProof_93
  refine iSup₂_le fun i hi => ?_
  have hi2Impl := (hlev i hi).1
  rw [← SubmoduleSystem.Sub.comapSubmoduleIff_3, SubmoduleSystem.Sub.hIdentity,
    ComapEqTruncTheory.eIdentity_2 _ (by rw [natDegree_X_pow]; omega), ← pow_add,
    show n - 2 * intermediateFieldFrame + (2 * intermediateFieldFrame - i) = n - i by omega]
  exact hV i hi

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition
