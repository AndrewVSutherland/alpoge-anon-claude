module
public import P.LogMeasureWeights.LatticeResidueCounting.AbsoluteValueCastCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

open Classical in
def onePointZMod_12 {p : ℕ} (N' : Finset (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  N'.image fun c : ZMod p => (c : OnePoint (ZMod p))

def onePointSubfield_4 (p : ℕ) [Fact p.Prime] (N' : Finset (ZMod p)) : Set (OnePoint (PrimeFieldClosure p)) :=
  {s | ∃ c : ZMod p, s = onePointEmbedding (K := PrimeFieldClosure p) p (c : OnePoint (ZMod p)) ∧ c ∉ N' ∧ c ≠ 0}

def onePointSubfield_3 (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup mixedRenamingGroup) (x : Θ × G) : OnePoint (PrimeFieldClosure p) :=
  onePointEmbedding (K := PrimeFieldClosure p) p (((c x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def toNNRealInProof_8 (IsSymmSubCondition : PrimePowerFiltrationSystem D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (t e : ℝ) (I₀ : Finset MixedAlphabetIndex)
    (G : Subgroup mixedRenamingGroup) {Θ : Type} (lv : Θ → MixedSampleSpace → ℤ) (x : Θ × G) : W.M.F :=
  t.toNNReal • ((spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ entropyFiltration W (lv x.1)) ⊞₂ (1 / 2 + e.toNNReal) • ((x.2 : mixedRenamingGroup) • negCoordinateFiltration W I₀))

structure SubmoduleZModLamOnePointData (IsSymmSubCondition : PrimePowerFiltrationSystem D) (n : ℕ) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset MixedAlphabetIndex) (G : Subgroup mixedRenamingGroup) [Fintype G] (N' : Finset (ZMod p))
    {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ) (sl : Λ → ℤ) (Lv : Λ → MixedSampleSpace → ℤ)
    (ε₁ δ' δ M η specCommRingCat_9 ζ ρ : ℝ) where
  hw : IooCondition
  hyps : LamValuePosKPosLamData t lam e S k i₀ n om
  valuationIdentity_2 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)
  T : SubmoduleZModLamLamData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e k om (onePointZMod_12 N') ε₁ δ'
  hLe_2 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  hSubmoduleSizeLeM : radius (entropyFiltration W (submoduleSize I₀)) + 1 ≤ M
  ht : 1 ≤ t
  hH : MeasurableConditionSpanRange IsSymmSubCondition n I₀ ![submoduleZMod_135, submoduleZMod_136] specCommRingCat_9 (S + n + 2)
  lifts : AbsoluteValueCastCondition W n submoduleZMod_135 submoduleZMod_136 I₀ N' η ζ ρ M ν a a' sl Lv
  hcard : N'.card = k
  hζ : ζ ≤ 1
  hk3 : 3 ≤ k
  zeroLeCardDistinct : k * t ≤ p
  hG : ∀ g ∈ G, moveVar g (submoduleSize I₀) = submoduleSize I₀
  hpr : ∀ s : ZMod p, dist (Lift.projInProof G (projFixedByStabilizer (submoduleSize I₀) (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • negCoordinateFiltration W I₀))
    (projFixedByStabilizer (submoduleSize I₀) (projFixedByStabilizer (submoduleSize I₀) (labSpanRange IsSymmSubCondition n (lamInProof_10 t lam e om n) (lamInProof_11 t lam e om n) submoduleZMod_135 submoduleZMod_136
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • negCoordinateFiltration W I₀)) ≤ specCommRingCat_9
  hη : 0 ≤ η
  hValueNonneg_4 : 0 ≤ specCommRingCat_9
  hAddLePow : specCommRingCat_9 + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  hValueNonneg : 0 ≤ δ
  hValueNonneg_5 : 0 ≤ δ'
  hValueNonneg_2 : 0 ≤ ζ

end ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
