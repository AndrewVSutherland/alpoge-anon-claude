module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ValuationBound

@[expose] public section

noncomputable section

namespace ArtinLSeries.IsGaloisBigOperatorsTheory

open ZeroFreeHalfPlane

def artinLSeries_40 (a : ℝ) (cH : ℕ) : ℝ := (a + 12) * cH + 10 * (a + 8)

def artinLSeries_46 (d q₀ : ℕ) (x a : ℝ) : ℝ := (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30))

def artinLSeries_39 (x a : ℝ) : ℕ := ⌈x ^ (2 * (a + 30))⌉₊

def logInProof_78 (x a : ℝ) (P : ℕ) : ℕ := ⌈Real.log P * x ^ (a + 30)⌉₊

def logInProof_84 (x a : ℝ) (q₀ P : ℕ) : ℕ := logInProof_78 x a P + ⌈3 * logInProof_78 x a P * Real.log q₀ / Real.log P⌉₊

def logInProof_113 (x a : ℝ) (P : ℕ) : ℝ := Real.log P / (artinLSeries_39 x a * logInProof_78 x a P)

def infinitePlaceInProof_12 (h x : ℝ) (q₀ : ℕ) : ℝ := h * x / (q₀ : ℝ) ^ 3

def infinitePlaceLog (x a h : ℝ) (q₀ P : ℕ) (hβ : 0 < infinitePlaceInProof_12 h x q₀) (hη : 0 < logInProof_113 x a P)
    (existsCongr : logInProof_113 x a P ≤ 1 / 50) : TendstoFinsetSumCondition :=
  ⟨infinitePlaceInProof_12 h x q₀, logInProof_113 x a P, artinLSeries_39 x a * logInProof_84 x a q₀ P, hβ, hη, existsCongr⟩

def logInProof_93 (lo : ℝ) (P : ℕ) : ℕ := ⌈Real.log (lo ^ 2) / Real.log P⌉₊

def logInProof_83 (x η' : ℝ) (q₀ : ℕ) : ℕ := ⌈Real.log ((q₀ : ℝ) ^ 2 / x) / η'⌉₊

def expLog_5 (x η' h : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h) (hη : 0 < η') (existsCongr : η' ≤ 1 / 50) : TendstoFinsetSumCondition :=
  ⟨h * Real.exp (-(logInProof_83 x η' q₀ * η')), η', logInProof_83 x η' q₀ + K₁, mul_pos hh (Real.exp_pos _), hη, existsCongr⟩

end ArtinLSeries.IsGaloisBigOperatorsTheory
