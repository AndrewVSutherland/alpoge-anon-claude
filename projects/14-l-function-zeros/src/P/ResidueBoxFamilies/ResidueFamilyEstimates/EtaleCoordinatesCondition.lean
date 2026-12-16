module

public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.ResidueBoxFamilies.FamilyOperations.ActZMod
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def rangeIoi_14 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  rangeIoi n a a + rangeIoi n b b - 2 * rangeIoi n a b

def zMod_29 (Q Q' : ℕ) (x : ZMod Q) (d : ZMod Q') : ZMod Q :=
  x + ((d.val : ℕ) : ZMod Q)

def TendstoNhdsCondition (sc : UltrafilterTendstoAtTopRepData) : Prop :=
  (10 : ℝ) ^ 5000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) ∧ sc.e ≤ sc.T ^ (-20 : ℝ)

def oneInProof (sc : UltrafilterTendstoAtTopRepData) (k : ℕ) : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ k))

def artinLSeries_4 (sc : UltrafilterTendstoAtTopRepData) : ℝ := oneInProof sc 3

structure NeZeroSubmoduleZModData {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ζ : NeZeroFamZModCellData w sc q a) : Prop where
  powEqFinrank : ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X → |radius (ζ.Y X) ^ 2 - rangeIoi sc.n a a| ≤ 1 / sc.T
  submoduleZMod_73 : ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X →
    |conePairing (ζ.Y X) (entropyFiltration w.A.toGaussianGeometry X) - rangeIoi_2 sc.n a| ≤ 1 / sc.T
  approx : ∀ X : MixedSampleSpace → ZMod q, IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (ζ.Y X) sc.G sc.G (1 / sc.T)

def EtaleCoordinatesCondition_11 (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (a : ℕ → ℝ → ℝ≥0) (q' : ℕ) [NeZero q'] : Prop :=
  ∀ (Q : ℕ) [NeZero Q], (q' : ℝ) * sc.T ^ 4 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ J : w.AtTopMeasureCondition sc Q a,
    ∀ (B : MixedSampleSpace → ZMod Q) (X : MixedSampleSpace → ZMod q'), IsUniformLocal (fun o => (B o, X o)) →
      conePairing (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B) ≤ (sc.T ^ 3)⁻¹

end ArtinLSeries.ResidueFamilyEstimates
