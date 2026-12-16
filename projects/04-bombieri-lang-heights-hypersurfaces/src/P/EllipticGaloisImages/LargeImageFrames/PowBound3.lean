module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.LargeImageFrames.RangeNatDegree
public import P.EllipticGaloisImages.LargeImageFrames.MvPolynomialLePow

@[expose] public section

namespace Corollaries.LargeModPImage


open Polynomial
open scoped NNReal

theorem powBoundInProof_423 {K : Type*} [Field K] (v : Valuation K ℝ≥0)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (hQ : Q.Monic) (x₀ a x₁ : K) (w e M : ℕ) (hw : 0 < w)
    (r : ℝ≥0) (hr : 0 < r) (hr1 : r ≤ 1) (ha : v (a - x₀) ≤ r) (hx : v (x₁ - x₀) ≤ r)
    (hint : ∀ i m, v ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m) ≤ 1)
    (hlowImpl : ∀ i m, (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C x₀)
      (Q.coeff i)).coeff m ≠ 0 → (Q.natDegree - i) * M ≤ w * m 0 + w * m 1)
    (hdivImpl : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvPolynomialEval_9 (RingHom.id K) Q a).coeff i)
    (y : K) (hy : (rangeNatDegree_5 (mvPolynomialEval_9 (RingHom.id K) Q a) x₁ e).IsRoot y) :
    v y ≤ r ^ ((M : ℝ) / w - e) := by
  have hS : (mvPolynomialEval_9 (RingHom.id K) Q a).Monic := hQ.map _
  have hdegImpl : (mvPolynomialEval_9 (RingHom.id K) Q a).natDegree = Q.natDegree := hQ.natDegree_map _
  refine powBoundInProof_739 v _ hS x₀ x₁ e ((M : ℝ) / w) r hr hr1 hx
    (fun i => hdegImpl ▸ hdivImpl i) (fun i m => ?_) y hy
  have h := mvPolynomialLePow_9 v (Q.coeff i) x₀ a w ((Q.natDegree - i) * M) hw r hr1
    (hint i) (hlowImpl i) ha m
  have hexpImpl : (((Q.natDegree - i) * M : ℕ) : ℝ) / w = ((Q.natDegree - i : ℕ) : ℝ) * ((M : ℝ) / w) := by
    push_cast; ring
  rw [hdegImpl, ← hexpImpl]
  simpa only [mvPolynomialEval_9, coeff_map] using h

end Corollaries.LargeModPImage
