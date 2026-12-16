import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section

open Complex ComplexConjugate
open scoped ContDiff

namespace Arithmetic.Hyperbolic.OfRealCLMApplyIsSymmSndFDerivAtTheory

open Arithmetic.Hyperbolic

variable {n : ℕ}

private lemma addIdentity_998 (c : ℂ) (w : Space n) : c • w = c.re • w + c.im • (I • w) := by
  conv_lhs => rw [← re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private lemma addIdentity_1247 (c : ℂ) (w : Space n) : I • (c • w) = (-c.im) • w + c.re • (I • w) := by
  rw [smul_smul, addIdentity_998 (I * c) w]
  simp

private lemma mulIdentity_1182 (ℓ : Space n →L[ℝ] ℂ) (c : ℂ) (w : Space n) :
    (ℓ (c • w) - I * ℓ (I • (c • w))) / 2 = c * ((ℓ w - I * ℓ (I • w)) / 2) := by
  rw [addIdentity_1247, addIdentity_998 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  ring_nf
  rw [I_sq]
  ring

private lemma addEqConj (ℓ : Space n →L[ℝ] ℂ) (c : ℂ) (w : Space n) :
    (ℓ (c • w) + I * ℓ (I • (c • w))) / 2 = conj c * ((ℓ w + I * ℓ (I • w)) / 2) := by
  rw [addIdentity_1247, addIdentity_998 c w]
  simp only [map_add, map_smul, Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← re_add_im c]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

private lemma sumIdentity_630 (ℓ : Space n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → Space n) :
    (ℓ (∑ k, c k • e k) - I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, c k * ((ℓ (e k) - I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => mulIdentity_1182 ℓ (c k) (e k)

private lemma sumEqConj_2 (ℓ : Space n →L[ℝ] ℂ) (c : Fin n → ℂ) (e : Fin n → Space n) :
    (ℓ (∑ k, c k • e k) + I * ℓ (I • ∑ k, c k • e k)) / 2 =
      ∑ k, conj (c k) * ((ℓ (e k) + I * ℓ (I • e k)) / 2) := by
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => addEqConj ℓ (c k) (e k)

private lemma fderivEqConj_3 (f : Space n → ℂ) (y : Space n) (c : Fin n → ℂ) (e : Fin n → Space n) :
    fderivInProof_2 f y (∑ k, c k • e k) = ∑ k, conj (c k) * fderivInProof_2 f y (e k) :=
  sumEqConj_2 (fderiv ℝ f y) c e

private lemma fderivIdentity_93 {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : Space n) :
    fderiv ℝ (fun z => endInProof_2 (fun x => (φ x : ℂ)) z w) y b =
      ((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 := by
  have h1 : ∀ z, fderiv ℝ (fun x => (φ x : ℂ)) z = ofRealCLM.comp (fderiv ℝ φ z) := fun z =>
    (ofRealCLM.hasFDerivAt.comp z ((hφ.differentiable (by simp)) z).hasFDerivAt).fderiv
  have hfunImpl : (fun z => endInProof_2 (fun x => (φ x : ℂ)) z w) =
      fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ)) := by
    funext z; simp [endInProof_2, h1]; ring
  have hD : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) y) y :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
  have hw : ∀ v, HasFDerivAt (fun z => ((fderiv ℝ φ z v : ℝ) : ℂ))
      (ofRealCLM.comp ((fderiv ℝ φ y).comp 0 + (fderiv ℝ (fderiv ℝ φ) y).flip v)) y := fun v =>
    ofRealCLM.hasFDerivAt.comp y (hD.clm_apply (hasFDerivAt_const v y))
  have hh : HasFDerivAt (fun z => (2 : ℂ)⁻¹ * ((fderiv ℝ φ z w : ℂ) - I * (fderiv ℝ φ z (I • w) : ℂ))) _ y :=
    ((hw w).sub ((hw (I • w)).const_mul I)).const_mul (2 : ℂ)⁻¹
  rw [hfunImpl, hh.fderiv]
  simp
  ring

private lemma fderivIdentity_75 {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (w y b : Space n) :
    fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z w) y b =
      (((fderiv ℝ (fderiv ℝ φ) y b w : ℂ) - I * (fderiv ℝ (fderiv ℝ φ) y b (I • w) : ℂ)) / 2 +
        I * (((fderiv ℝ (fderiv ℝ φ) y (I • b) w : ℂ) -
          I * (fderiv ℝ (fderiv ℝ φ) y (I • b) (I • w) : ℂ)) / 2)) / 2 := by
  simp only [fderivInProof_2]
  rw [fderivIdentity_93 hφ, fderivIdentity_93 hφ]

private lemma fderivIdentity_144 {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : Space n) :
    (fderivInProof φ y a : ℂ) = fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z a) y a := by
  rw [fderivIdentity_75 hφ]
  have hs := (hφ.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  rw [hs (I • a) a]
  simp only [fderivInProof]
  push_cast
  ring_nf
  rw [I_sq]
  ring

private lemma fderivIdentity_73 {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y b : Space n) (c : Fin n → ℂ)
    (e : Fin n → Space n) :
    fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z (∑ k, c k • e k)) y b =
      ∑ k, c k * fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z (e k)) y b := by
  simp only [fderivIdentity_75 hφ]
  have h1 := sumIdentity_630 (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y b)) c e
  have h2 := sumIdentity_630 (ofRealCLM.comp (fderiv ℝ (fderiv ℝ φ) y (I • b))) c e
  simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply] at h1 h2
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem fderivEqConj {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : Space n) :
    (fderivInProof φ y a : ℂ) = ∑ j, ∑ k, conj (a j) * a k *
      fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z (tendstoGtAtTop_3 k)) y (tendstoGtAtTop_3 j) := by
  have ha : a = ∑ j, a j • tendstoGtAtTop_3 j := by
    ext i
    simp [tendstoGtAtTop_3, Pi.single_apply]
  rw [fderivIdentity_144 hφ]
  conv_lhs => rw [ha]
  rw [fderivEqConj_3]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderivIdentity_73 hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Arithmetic.Hyperbolic.OfRealCLMApplyIsSymmSndFDerivAtTheory
