import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.ConjIdentity
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.FderivIdentity
import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.FderivEqConj

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff
open Arithmetic.Hyperbolic.ConjCLEApplyIntegralMulFderivEqNegTheory Arithmetic.Hyperbolic.FderivClmApplyIsSymmSndFDerivAtTheory Arithmetic.Hyperbolic.OfRealCLMApplyIsSymmSndFDerivAtTheory

namespace Arithmetic.Hyperbolic

variable {n : ℕ}

private theorem contDiffGt_4 {g : Space n → ℂ} (hg : ContDiff ℝ ∞ g) (u : Space n) :
    ContDiff ℝ ∞ (fun z => endInProof_2 g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold endInProof_2
  exact ((h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem contDiffGtFderiv {g : Space n → ℂ} (hg : ContDiff ℝ ∞ g) (u : Space n) :
    ContDiff ℝ ∞ (fun z => fderivInProof_2 g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold fderivInProof_2
  exact ((h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem fderivEqZero_19 {g : Space n → ℂ} {y : Space n} (hy : y ∉ tsupport g) :
    fderiv ℝ g y = 0 := by
  by_contra h
  exact hy (support_fderiv_subset ℝ h)

private theorem valueEqZero_425 {g : Space n → ℂ} {y : Space n} (hy : y ∉ tsupport g) (u : Space n) :
    endInProof_2 g y u = 0 := by
  simp [endInProof_2, fderivEqZero_19 hy]

private theorem fderivEqZero_5 {g : Space n → ℂ} {y : Space n} (hy : y ∉ tsupport g) (u : Space n) :
    fderivInProof_2 g y u = 0 := by
  simp [fderivInProof_2, fderivEqZero_19 hy]

private theorem hasCompactSupportGtFderiv {g : Space n → ℂ} (hg : HasCompactSupport g) (u : Space n) :
    HasCompactSupport (fun z => fderivInProof_2 g z u) :=
  HasCompactSupport.intro hg fun _ hy => fderivEqZero_5 hy u

private theorem integrableInProof_9 {f : Space n → ℂ} {K : Set (Space n)} (hK : IsCompact K)
    (hf : Continuous f) (h : ∀ y ∉ K, f y = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)


private theorem integrableEqCexp {φ : Space n → ℝ} {A B : Space n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (hasCompactSupportInProof_5 : HasCompactSupport A) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u v : Space n) :
    ∫ y, (endInProof_2 A y u - endInProof_2 (fun z => (φ z : ℂ)) y u * A y) *
        conj (endInProof_2 B y v - endInProof_2 (fun z => (φ z : ℂ)) y v * B y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, A y * conj (B y) * conj (fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z v) y u) *
          (Real.exp (-φ y) : ℂ)) +
        ∫ y, fderivInProof_2 A y v * conj (fderivInProof_2 B y u) * (Real.exp (-φ y) : ℂ) := by
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hW : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hG : ContDiff ℝ ∞ (fun z => endInProof_2 B z v - endInProof_2 (fun x => (φ x : ℂ)) z v * B z) :=
    (contDiffGt_4 hB v).sub ((contDiffGt_4 hφc v).mul hB)
  have hC := contDiffGtFderiv hB u
  have hA0Impl := hA.continuous
  have hB0 := hB.continuous
  have hC0Impl := hC.continuous
  have hcomapImpl := (contDiffGt_4 hC v).continuous
  have hQ := (contDiffGtFderiv (contDiffGt_4 hφc v) u).continuous
  have hP := (contDiffGt_4 hφc v).continuous
  have hD := (contDiffGtFderiv hA v).continuous
  rw [conjIdentity_8 hφ hA hasCompactSupportInProof_5 hG u]
  have h3 := conjIdentity_8 hφ hC (hasCompactSupportGtFderiv hBc u) hA v
  have key : ∀ y, A y * conj (fderivInProof_2 (fun z => endInProof_2 B z v - endInProof_2 (fun x => (φ x : ℂ)) z v * B z) y u) *
      (Real.exp (-φ y) : ℂ) =
      conj ((endInProof_2 (fun z => fderivInProof_2 B z u) y v - endInProof_2 (fun x => (φ x : ℂ)) y v * fderivInProof_2 B y u) * conj (A y) *
        (Real.exp (-φ y) : ℂ)) -
      A y * conj (B y) * conj (fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [fderivIdentity_35 hφ hB y v u]
    simp only [map_sub, map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [key]
  have i1Impl : Integrable fun y => conj ((endInProof_2 (fun z => fderivInProof_2 B z u) y v - endInProof_2 (fun x => (φ x : ℂ)) y v *
      fderivInProof_2 B y u) * conj (A y) * (Real.exp (-φ y) : ℂ)) :=
    integrableInProof_9 hasCompactSupportInProof_5 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have i2Impl : Integrable fun y => A y * conj (B y) *
      conj (fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) :=
    integrableInProof_9 hasCompactSupportInProof_5 (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_sub i1Impl i2Impl, integral_conj, h3, map_neg, ← integral_conj]
  have e : ∀ y, conj (fderivInProof_2 B y u * conj (fderivInProof_2 A y v) * (Real.exp (-φ y) : ℂ)) =
      fderivInProof_2 A y v * conj (fderivInProof_2 B y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [e]
  ring

private theorem sumIdentity_273 {f : Fin n → Fin n → Space n → ℂ} (hf : ∀ j k, Integrable (f j k)) :
    ∫ y, ∑ j, ∑ k, f j k y = ∑ j, ∑ k, ∫ y, f j k y := by
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf j k]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hf j k

private theorem sumEqConj (p : Fin n → Fin n → ℂ) :
    (((∑ j, ∑ k, ‖p k j - p j k‖ ^ 2) / 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, p j k * conj (p j k) - ∑ j, ∑ k, p j k * conj (p k j) := by
  have e : ∀ j k, ((‖p k j - p j k‖ ^ 2 : ℝ) : ℂ) = p k j * conj (p k j) + p j k * conj (p j k) -
      p k j * conj (p j k) - p j k * conj (p k j) := by
    intro j k
    rw [ofReal_pow, ← mul_conj', map_sub]
    ring
  simp only [ofReal_div, ofReal_sum, e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => p k j * conj (p k j)),
    Finset.sum_comm (f := fun j k => p k j * conj (p j k))]
  push_cast
  ring

private theorem fderivEqConj_2 {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : Space n) :
    (fderivInProof φ y a : ℂ) = ∑ j, ∑ k, a j * conj (a k) *
      conj (fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z (tendstoGtAtTop_3 k)) y (tendstoGtAtTop_3 j)) := by
  have h := congrArg conj (fderivEqConj hφ y a)
  rw [conj_ofReal] at h
  rw [h]
  simp only [map_sum, map_mul, conj_conj]

theorem contDiffHasCompactSupport : SpaceContDiffCondition_3 := by
  intro n φ α hφ hα
  have hs : ∀ j, ContDiff ℝ ∞ (α j) := fun j => (hα j).1
  have hc : ∀ j, HasCompactSupport (α j) := fun j => (hα j).2.1
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hK : IsCompact (⋃ j, tsupport (α j)) := isCompact_iUnion fun j => hc j
  have h0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, y ∉ tsupport (α j) :=
    fun y hy j h => hy (Set.mem_iUnion.2 ⟨j, h⟩)
  have z0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, α j y = 0 :=
    fun y hy j => image_eq_zero_of_notMem_tsupport (h0 y hy j)
  have z1Impl : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, endInProof_2 (α j) y u = 0 := fun y hy j => valueEqZero_425 (h0 y hy j)
  have z2Impl : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, fderivInProof_2 (α j) y u = 0 := fun y hy j => fderivEqZero_5 (h0 y hy j)
  have cα : ∀ j, Continuous (α j) := fun j => (hs j).continuous
  have c1 : ∀ j u, Continuous fun y => endInProof_2 (α j) y u := fun j u => (contDiffGt_4 (hs j) u).continuous
  have c2 : ∀ j u, Continuous fun y => fderivInProof_2 (α j) y u := fun j u => (contDiffGtFderiv (hs j) u).continuous
  have c3Impl : ∀ u, Continuous fun y => endInProof_2 (fun z => (φ z : ℂ)) y u := fun u => (contDiffGt_4 hφc u).continuous
  have ofNatCond : ∀ u v, Continuous fun y => fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z u) y v :=
    fun u v => (contDiffGtFderiv (contDiffGt_4 hφc u) v).continuous
  have cW : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have integrableVolume : ∀ f : Space n → ℂ, Continuous f → (∀ y ∉ ⋃ j, tsupport (α j), f y = 0) → Integrable f :=
    fun f hf h => integrableInProof_9 hK hf h
  have hN : 0 ≤ ∫ y, (∑ j, ∑ k, ‖fderivInProof_2 (α j) y (tendstoGtAtTop_3 k)‖ ^ 2) * Real.exp (-φ y) :=
    integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      sq_nonneg _) (Real.exp_pos _).le
  suffices h : (∫ y, (‖∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖fderivInProof_2 (α k) y (tendstoGtAtTop_3 j) - fderivInProof_2 (α j) y (tendstoGtAtTop_3 k)‖ ^ 2) / 2) * Real.exp (-φ y)) =
      (∫ y, fderivInProof φ y (fun j => α j y) * Real.exp (-φ y)) +
        ∫ y, (∑ j, ∑ k, ‖fderivInProof_2 (α j) y (tendstoGtAtTop_3 k)‖ ^ 2) * Real.exp (-φ y) by
    rw [h]
    linarith

  apply ofReal_injective
  rw [ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_complex_ofReal]
  have pt : ∀ y, (((‖(∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y))‖ ^ 2 +
      (∑ j, ∑ k, ‖fderivInProof_2 (α k) y (tendstoGtAtTop_3 j) - fderivInProof_2 (α j) y (tendstoGtAtTop_3 k)‖ ^ 2) / 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)) * conj (∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)) * (Real.exp (-φ y) : ℂ) +
        (∑ j, ∑ k, fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α j) y (tendstoGtAtTop_3 k))) * (Real.exp (-φ y) : ℂ) -
        (∑ j, ∑ k, fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α k) y (tendstoGtAtTop_3 j))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    have e := sumEqConj (fun j k => fderivInProof_2 (α j) y (tendstoGtAtTop_3 k))
    rw [ofReal_mul, ofReal_add, e, ofReal_pow, ← mul_conj']
    ring
  have filterIdentity : ∀ y, (((∑ j, ∑ k, ‖fderivInProof_2 (α j) y (tendstoGtAtTop_3 k)‖ ^ 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, ∑ k, fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α j) y (tendstoGtAtTop_3 k))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [ofReal_mul, ofReal_sum, ofReal_pow, mul_conj']
  have lieInProof_7 : ∀ y, ((fderivInProof φ y (fun j => α j y) * Real.exp (-φ y) : ℝ) : ℂ) =
      ∑ j, ∑ k, α j y * conj (α k y) *
        conj (fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z (tendstoGtAtTop_3 k)) y (tendstoGtAtTop_3 j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [ofReal_mul, fderivEqConj_2 hφ]
    simp only [Finset.sum_mul]
  simp_rw [pt, filterIdentity, lieInProof_7]
  have hOneMulVecIdentity : Integrable fun y => (∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)) * conj (∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)) * (Real.exp (-φ y) : ℂ) :=
    integrableVolume _ (by fun_prop) fun y hy => by simp [z0 y hy, z1Impl y hy]
  have iN : Integrable fun y => (∑ j, ∑ k, fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α j) y (tendstoGtAtTop_3 k))) * (Real.exp (-φ y) : ℂ) :=
    integrableVolume _ (by fun_prop) fun y hy => by simp [z2Impl y hy]
  have iM : Integrable fun y => (∑ j, ∑ k, fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α k) y (tendstoGtAtTop_3 j))) * (Real.exp (-φ y) : ℂ) :=
    integrableVolume _ (by fun_prop) fun y hy => by simp [z2Impl y hy]
  have hIntegrableGtConj : Integrable fun y => (∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)) * conj (∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)) * (Real.exp (-φ y) : ℂ) +
      (∑ j, ∑ k, fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α j) y (tendstoGtAtTop_3 k))) * (Real.exp (-φ y) : ℂ) := hOneMulVecIdentity.add iN
  rw [integral_sub hIntegrableGtConj iM, integral_add hOneMulVecIdentity iN]
  have frameFrame : ∀ j k, Integrable fun y => (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y) * conj (endInProof_2 (α k) y (tendstoGtAtTop_3 k) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 k) * α k y) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrableVolume _ (by fun_prop) fun y hy => by simp [z0 y hy, z1Impl y hy]
  have i1Impl : ∀ j k, Integrable fun y => α j y * conj (α k y) *
      conj (fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z (tendstoGtAtTop_3 k)) y (tendstoGtAtTop_3 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrableVolume _ (by fun_prop) fun y hy => by simp [z0 y hy]
  have i2Impl : ∀ j k, Integrable fun y => fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α k) y (tendstoGtAtTop_3 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrableVolume _ (by fun_prop) fun y hy => by simp [z2Impl y hy]
  have e1 : ∀ y, (∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)) * conj (∑ j, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y)) * (Real.exp (-φ y) : ℂ) = ∑ j, ∑ k, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y) * conj (endInProof_2 (α k) y (tendstoGtAtTop_3 k) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 k) * α k y) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have e2 : ∀ y, (∑ j, ∑ k, fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α k) y (tendstoGtAtTop_3 j))) * (Real.exp (-φ y) : ℂ) =
      ∑ j, ∑ k, fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α k) y (tendstoGtAtTop_3 j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp_rw [Finset.sum_mul]
  simp_rw [e1, e2]
  rw [sumIdentity_273 frameFrame, sumIdentity_273 i1Impl, sumIdentity_273 i2Impl]
  have hp : ∀ j k, ∫ y, (endInProof_2 (α j) y (tendstoGtAtTop_3 j) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 j) * α j y) * conj (endInProof_2 (α k) y (tendstoGtAtTop_3 k) - endInProof_2 (fun z => (φ z : ℂ)) y (tendstoGtAtTop_3 k) * α k y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, α j y * conj (α k y) *
        conj (fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z (tendstoGtAtTop_3 k)) y (tendstoGtAtTop_3 j)) * (Real.exp (-φ y) : ℂ)) +
      ∫ y, fderivInProof_2 (α j) y (tendstoGtAtTop_3 k) * conj (fderivInProof_2 (α k) y (tendstoGtAtTop_3 j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrableEqCexp hφ (hs j) (hc j) (hs k) (hc k) (tendstoGtAtTop_3 j) (tendstoGtAtTop_3 k)
  simp only [hp, Finset.sum_add_distrib]
  ring

end Arithmetic.Hyperbolic
