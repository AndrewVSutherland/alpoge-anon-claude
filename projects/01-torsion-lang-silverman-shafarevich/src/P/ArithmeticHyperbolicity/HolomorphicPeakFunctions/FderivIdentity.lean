import P.ArithmeticHyperbolicity.HolomorphicPeakFunctions.Space

noncomputable section

open Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.FderivClmApplyIsSymmSndFDerivAtTheory

open Arithmetic.Hyperbolic

variable {n : ℕ}

private lemma differentiableGtFderiv_3 {B : Space n → ℂ} (hB : ContDiff ℝ ∞ B) (w : Space n) :
    Differentiable ℝ (fun z => fderiv ℝ B z w) :=
  ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).clm_apply (differentiable_const w)

private lemma fderivIdentity_68 {B : Space n → ℂ} (hB : ContDiff ℝ ∞ B) (y w a : Space n) :
    fderiv ℝ (fun z => fderiv ℝ B z w) y a = fderiv ℝ (fderiv ℝ B) y a w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ B) y :=
    ((hB.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private lemma fderivIdentity_97 {f g : Space n → ℂ} {y : Space n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : Space n) :
    fderiv ℝ (fun z => (f z + c * g z) / 2) y a = (fderiv ℝ f y a + c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z + c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.add (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma fderivIdentity_76 {f g : Space n → ℂ} {y : Space n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (c : ℂ) (a : Space n) :
    fderiv ℝ (fun z => (f z - c * g z) / 2) y a = (fderiv ℝ f y a - c * fderiv ℝ g y a) / 2 := by
  have h : HasFDerivAt (fun z => (f z - c * g z) * 2⁻¹) _ y :=
    ((hf.hasFDerivAt.sub (hg.hasFDerivAt.const_mul c)).mul_const ((2 : ℂ)⁻¹))
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp
  ring

private lemma differentiableGt_16 {B : Space n → ℂ} (hB : ContDiff ℝ ∞ B) (u : Space n) :
    Differentiable ℝ (fun z => endInProof_2 B z u) := by
  have h1 := differentiableGtFderiv_3 hB u
  have h2 := differentiableGtFderiv_3 hB (I • u)
  unfold endInProof_2
  fun_prop

private lemma differentiableGtFderiv_4 {B : Space n → ℂ} (hB : ContDiff ℝ ∞ B) (v : Space n) :
    Differentiable ℝ (fun z => fderivInProof_2 B z v) := by
  have h1 := differentiableGtFderiv_3 hB v
  have h2 := differentiableGtFderiv_3 hB (I • v)
  unfold fderivInProof_2
  fun_prop

theorem fderivIdentity_30 {B : Space n → ℂ} (hB : ContDiff ℝ ∞ B) (y u v : Space n) :
    fderivInProof_2 (fun z => endInProof_2 B z u) y v = endInProof_2 (fun z => fderivInProof_2 B z v) y u := by
  have hs := (hB.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  have h1 := differentiableGtFderiv_3 hB u y
  have h2 := differentiableGtFderiv_3 hB (I • u) y
  have h3 := differentiableGtFderiv_3 hB v y
  have h4 := differentiableGtFderiv_3 hB (I • v) y
  simp only [fderivInProof_2, endInProof_2]
  rw [fderivIdentity_76 h1 h2, fderivIdentity_76 h1 h2, fderivIdentity_97 h3 h4, fderivIdentity_97 h3 h4]
  simp only [fderivIdentity_68 hB]
  rw [hs v u, hs v (I • u), hs (I • v) u, hs (I • v) (I • u)]
  ring

theorem fderivIdentity_136 {P B : Space n → ℂ} (hP : ContDiff ℝ ∞ P) (hB : ContDiff ℝ ∞ B)
    (y u v : Space n) :
    fderivInProof_2 (fun z => endInProof_2 B z u - endInProof_2 P z u * B z) y v =
      endInProof_2 (fun z => fderivInProof_2 B z v) y u - endInProof_2 P y u * fderivInProof_2 B y v - fderivInProof_2 (fun z => endInProof_2 P z u) y v * B y := by
  have hBuImpl := differentiableGt_16 hB u y
  have hAsIdealIff := differentiableGt_16 hP u y
  have hBd := (hB.differentiable (by simp)) y
  rw [← fderivIdentity_30 hB]
  unfold fderivInProof_2
  have h : HasFDerivAt (fun z => endInProof_2 B z u - endInProof_2 P z u * B z) _ y :=
    hBuImpl.hasFDerivAt.sub (hAsIdealIff.hasFDerivAt.mul hBd.hasFDerivAt)
  rw [h.fderiv]
  simp
  ring

theorem fderivIdentity_35 {φ : Space n → ℝ} {B : Space n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hB : ContDiff ℝ ∞ B)
    (y u v : Space n) :
    fderivInProof_2 (fun z => endInProof_2 B z u - endInProof_2 (fun x => (φ x : ℂ)) z u * B z) y v =
      endInProof_2 (fun z => fderivInProof_2 B z v) y u - endInProof_2 (fun x => (φ x : ℂ)) y u * fderivInProof_2 B y v -
        fderivInProof_2 (fun z => endInProof_2 (fun x => (φ x : ℂ)) z u) y v * B y :=
  fderivIdentity_136 (ofRealCLM.contDiff.comp hφ) hB y u v

end Arithmetic.Hyperbolic.FderivClmApplyIsSymmSndFDerivAtTheory
