module

public import P.BinaryFormInterpolation.NodePolynomials.Delta

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def artinLSeriesMatrix_2 (κ : ℝ) (b intermediateFieldFrame : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊(x / κ + intermediateFieldFrame + θ) / b⌋

theorem unfoldGcongr_2 {κ : ℝ} (hκ : 0 < κ) (b intermediateFieldFrame : ℕ) (θ : ℝ) : L2Filtration.PrimesPminLogPminData (artinLSeriesMatrix_2 κ b intermediateFieldFrame θ) := by
  refine ⟨fun x y hxy => ?_, ⟨1 / κ + intermediateFieldFrame + |θ| + b, fun x => ?_⟩⟩
  · unfold artinLSeriesMatrix_2
    gcongr
  · unfold artinLSeriesMatrix_2
    set y : ℝ := x / κ + intermediateFieldFrame + θ with hy
    have key : |(b : ℝ) * ⌊y / b⌋| ≤ |y| + b := by
      rcases Nat.eq_zero_or_pos b with h0 | hpos
      · simp [h0]
      · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
        have h1 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
          have := Int.floor_le (y / b)
          calc (b : ℝ) * ⌊y / b⌋ ≤ b * (y / b) := by gcongr
            _ = y := by field_simp
        have h2 : y - b < (b : ℝ) * ⌊y / b⌋ := by
          have := Int.lt_floor_add_one (y / b)
          calc y - b = b * (y / b - 1) := by field_simp
            _ < b * ⌊y / b⌋ := by gcongr; linarith
        rw [abs_le]
        constructor <;> linarith [neg_abs_le y, le_abs_self y]
    have hyb : |y| ≤ |x| / κ + intermediateFieldFrame + |θ| := by
      have h3 : |x / κ| = |x| / κ := by rw [abs_div, abs_of_pos hκ]
      calc |y| ≤ |x / κ + intermediateFieldFrame| + |θ| := abs_add_le _ _
        _ ≤ |x / κ| + |(intermediateFieldFrame : ℝ)| + |θ| := by gcongr; exact abs_add_le _ _
        _ = |x| / κ + intermediateFieldFrame + |θ| := by rw [h3, abs_of_nonneg (by positivity : (0 : ℝ) ≤ intermediateFieldFrame)]
    have h4 : 0 ≤ ((intermediateFieldFrame : ℝ) + |θ| + b) * |x| := by positivity
    have h5 : |x| / κ = 1 / κ * |x| := by ring
    have h6Impl : 0 ≤ 1 / κ := by positivity
    nlinarith [abs_nonneg x]

def xiImpl (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b intermediateFieldFrame : ℕ) (θ : ℝ)
    (q : ℕ) : L2Filtration (M.Sub (Fin q)) :=
  L2Filtration.comp (artinLSeriesMatrix_2 κ b intermediateFieldFrame θ) (unfoldGcongr_2 hκ b intermediateFieldFrame θ) (c.supportMemIdeal g hg q)

def aevalIdentity_5 (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b intermediateFieldFrame : ℕ) (θ : ℝ)
    (q : ℕ) : L2Filtration (M.Sub (Fin q)) :=
  subInProof_25 (0 : M.F) q ⊞₂ xiImpl c g hg hκ b intermediateFieldFrame θ q

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54
