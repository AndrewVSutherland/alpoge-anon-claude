module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.AbsAddLeGcongr

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.InfLeSupMinTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def minMax_5 (κ : ℝ) (b intermediateFieldFrame : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b⌋

theorem minMaxNonneg_2 (κ : ℝ) (b intermediateFieldFrame : ℕ) (θ x : ℝ) : 0 ≤ minMax_5 κ b intermediateFieldFrame θ x := by
  unfold minMax_5
  have hvImpl : 0 ≤ min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) := le_min (le_max_right _ _) (by positivity)
  have hf : (0 : ℤ) ≤ ⌊min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b⌋ :=
    Int.floor_nonneg.2 (div_nonneg hvImpl (Nat.cast_nonneg _))
  have hf' : (0 : ℝ) ≤ (⌊min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b⌋ : ℝ) := by exact_mod_cast hf
  exact mul_nonneg (Nat.cast_nonneg _) hf'

theorem minMaxLeMul (κ : ℝ) (b intermediateFieldFrame : ℕ) (θ x : ℝ) : minMax_5 κ b intermediateFieldFrame θ x ≤ 2 * (intermediateFieldFrame : ℝ) := by
  unfold minMax_5
  have hv1 : min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) ≤ 2 * (intermediateFieldFrame : ℝ) := min_le_right _ _
  rcases Nat.eq_zero_or_pos b with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
    have hfl := Int.floor_le (min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b)
    calc (b : ℝ) * ⌊min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b⌋
        ≤ b * (min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b) := by gcongr
      _ = min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) := by field_simp
      _ ≤ 2 * (intermediateFieldFrame : ℝ) := hv1

theorem minMax_7 {κ : ℝ} (hκ : 0 < κ) (b intermediateFieldFrame : ℕ) (θ : ℝ) : L2Filtration.PrimesPminLogPminData (minMax_5 κ b intermediateFieldFrame θ) := by
  refine ⟨fun x y hxy => ?_, ⟨2 * (intermediateFieldFrame : ℝ), fun x => ?_⟩⟩
  · have h1 : x / κ + intermediateFieldFrame + θ ≤ y / κ + intermediateFieldFrame + θ := by gcongr
    have h2 : min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) ≤ min (max (y / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) :=
      min_le_min_right _ (max_le_max_right _ h1)
    have h3 : min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b ≤
        min (max (y / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b :=
      div_le_div_of_nonneg_right h2 (Nat.cast_nonneg           _)
    have h4 := Int.floor_mono h3
    have h5 : (⌊min (max (x / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b⌋ : ℝ) ≤
        (⌊min (max (y / κ + intermediateFieldFrame + θ) 0) (2 * (intermediateFieldFrame : ℝ)) / b⌋ : ℝ) := by exact_mod_cast h4
    unfold minMax_5
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg        _)
  · rw [abs_of_nonneg (minMaxNonneg_2 κ b intermediateFieldFrame θ x)]
    have h6Impl := minMaxLeMul κ b intermediateFieldFrame θ x
    have h7 : (0 : ℝ) ≤ 2 * (intermediateFieldFrame : ℝ) * |x| := by positivity
    nlinarith

def subgroupMvPolynomial (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b intermediateFieldFrame : ℕ) (θ : ℝ)
    (q : ℕ) : L2Filtration (M.Sub (Fin q)) :=
  L2Filtration.comp (minMax_5 κ b intermediateFieldFrame θ) (minMax_7 hκ b intermediateFieldFrame θ) (c.supportMemIdeal g hg q)

def subInProof_100 (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b intermediateFieldFrame : ℕ) (θ : ℝ)
    (q : ℕ) : L2Filtration (M.Sub (Fin q)) :=
  subInProof_25 (0 : M.F) q ⊞₂ subgroupMvPolynomial c g hg hκ b intermediateFieldFrame θ q

end ArtinLSeries.NodeInterpolation.InfLeSupMinTheory
