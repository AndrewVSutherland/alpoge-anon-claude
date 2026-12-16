module
public import P.BombieriLangHeights.IdealSheafHeights.AevalEqMvPolynomial
public import P.BombieriLangHeights.IdealSheafHeights.DerivationEqSum
public import P.BombieriLangHeights.IdealSheafHeights.MatrixMemO

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.PairRegularCondition
open AbcStatement

private theorem matrixDetEqMatrix_7 (P : Pair) (u : Fin P.n → P.K) :
    P.matrixDet u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.aevalEqPolynomial j (u i)).det := by
  rw [Pair.matrixDet, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [div_eq_inv_mul]

private theorem matrixDetEqMatrix_9 (P : Pair) (b : Fin (P.M + 1)) (σ₀ : Fin P.n → Fin (P.M + 1))
    (u : Fin P.n → P.K) (hdu : ∀ i j, P.aevalEqPolynomial j (u i) = P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b)) :
    P.matrixDet u = (∏ i, (u i)⁻¹) * (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b)).det := by
  rw [matrixDetEqMatrix_7]
  simp only [hdu]

theorem matrixDetNeZero_2 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (σ₀ : Fin P.n → Fin (P.M + 1))
    (h₀ : (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.aevalEqPolynomial j (u i) = P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b)) : P.matrixDet u ≠ 0 := by
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu i
  rw [matrixDetEqMatrix_9 P b σ₀ u hdu]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hu0 i)) h₀

theorem matrixDetMemO (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (σ₀ : Fin P.n → Fin (P.M + 1))
    (hValuationGt : ∀ σ : Fin P.n → Fin (P.M + 1),
      O.valuation (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ i) / P.x b)).det ≤
      O.valuation (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b)).det)
    (h₀ : (Matrix.of fun i j => P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b)).det ≠ 0)
    (u : Fin P.n → P.K) (hu : ∀ i, O.valuation (u i) = 1)
    (hdu : ∀ i j, P.aevalEqPolynomial j (u i) = P.aevalEqPolynomial j (P.x (σ₀ i) / P.x b))
    (w : Fin P.n → P.K) (hw : ∀ i, O.valuation (w i) = 1)
    (hws : ∀ i, ∃ s ∈ P.chart b, O.valuation s = 1 ∧ s * w i ∈ P.chart b) :
    P.matrixDet w / P.matrixDet u ∈ O := by
  have hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range fun l => P.x l / P.x b), a ∈ O :=
    fun a ha => aMemO_6 P O b hQ hx ha
  have hc : ∀ i, ∃ c : Fin (P.M + 1) → P.K, (∀ l, c l ∈ O) ∧
      ∀ D : Derivation ℚ P.K P.K, D (w i) / w i = ∑ l, c l * D (P.x l / P.x b) := by
    intro i
    obtain ⟨s, hs, hs₁, hMulMemAdjoin⟩ := hws i
    exact derivationEqSum_8 O (fun l => P.x l / P.x b) hA hs hs₁ hMulMemAdjoin (hw i)
  choose C torsionPoints_3 hC using hc
  have hwJ : P.matrixDet w = (Matrix.of fun i j => ∑ l, C i l * P.aevalEqPolynomial j (P.x l / P.x b)).det := by
    rw [Pair.matrixDet]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hC i (P.aevalEqPolynomial j)
  have hmem :=
    matrixMemO_3 O (fun l j => P.aevalEqPolynomial j (P.x l / P.x b)) σ₀ hValuationGt h₀ C torsionPoints_3
  have hprodImpl : ∏ i, u i ∈ O := prod_mem fun i _ => (O.valuation_le_one_iff _).mp (hu i).le
  have key : ∀ X D p : P.K, X / (p⁻¹ * D) = p * (X / D) := fun X D p => by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [hwJ, matrixDetEqMatrix_9 P b σ₀ u hdu, Finset.prod_inv_distrib, key]
  exact mul_mem hprodImpl hmem

end Arithmetic.ExplicitHeights.PairRegularCondition
