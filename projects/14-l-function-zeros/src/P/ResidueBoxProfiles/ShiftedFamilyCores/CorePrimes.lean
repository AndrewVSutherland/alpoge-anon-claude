module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

def artinLSeriesMatrix (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : FinSignTypeAttributeData r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def famZMod_11 {sc : UltrafilterTendstoAtTopRepData} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α)) :
    FamImpl w (∀ α, ZMod (Q α)) :=
  FamImpl.productSubmodules fun α => FamImpl.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl

def coreInProof_24 (P : Nat.Primes) (n : ℕ) (a : Φ → FinSignTypeAttributeData r) (E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : SpecAlgebraicClosureCarrier) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then boxSum Finset.univ fun φ => coneRev (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

def coreInProof_27 (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : MixedSampleSpace → ∀ α : Φ × Fin (r + 1), ZMod (Q α)) :
    (w.core P).W'.M.F :=
  boxSum (Finset.range r) (fun i => entropyFiltration (w.core P).W' fun o => zMod_37 i (A o)) ⊞₂
    ρ₀ • entropyFiltration (w.core P).W' A

end ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory
