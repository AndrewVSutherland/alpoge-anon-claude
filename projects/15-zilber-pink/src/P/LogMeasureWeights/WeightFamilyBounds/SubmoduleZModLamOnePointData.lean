module
public import P.LogMeasureWeights.WeightFamilyBounds.ZModBound
public import P.WittLinearExtension.RandomPointCertificates.SubmoduleUniv
public import P.PrimeDigitModels.FibDistanceBounds.ElimEqMatrix
public import P.GaloisReductionEstimates.UniformModularVariables.MeasurableConditionSpanRange
public import P.LogMeasureWeights.WeightFamilyBounds.LamCard
public import P.LogMeasureWeights.LatticeResidueCounting.NeZeroSubmoduleZModData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}

open Classical in
def onePointZMod_12 (p H' k : ℕ) : Finset (OnePoint (ZMod p)) :=
  (CoprimeCardCondition.elimEqMatrix p H' k).image fun c : ZMod p => (c : OnePoint (ZMod p))

def onePointSubfield_4 (p H' k : ℕ) [Fact p.Prime] : Set (OnePoint (PrimeFieldClosure p)) :=
  {s | ∃ c : ZMod p, s = onePointEmbedding (K := PrimeFieldClosure p) p (c : OnePoint (ZMod p)) ∧ c ∉ CoprimeCardCondition.elimEqMatrix p H' k ∧ c ≠ 0}

def onePointSubfield_3 (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup mixedRenamingGroup) (x : (Bool × Fin H') × G) : OnePoint (PrimeFieldClosure p) :=
  onePointEmbedding (K := PrimeFieldClosure p) p (((CoprimeCardCondition.existsIdealMvPolynomial Y H' x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def spanRange_8 (IsSymmSubCondition : PrimePowerFiltrationSystem D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) : W.M.F :=
  spanRange IsSymmSubCondition n om submoduleZMod_135 ⊞₂ spanRange IsSymmSubCondition n om submoduleZMod_136

def toNNRealInProof_8 (IsSymmSubCondition : PrimePowerFiltrationSystem D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (t e : ℝ) (Y N' H' : ℕ)
    (I₀ : Finset MixedAlphabetIndex) (G : Subgroup mixedRenamingGroup) (x : (Bool × Fin H') × G) : W.M.F :=
  t.toNNReal • ((spanRange_8 IsSymmSubCondition n om submoduleZMod_135 submoduleZMod_136 ⊞₂ entropyFiltration W (submoduleInProof_96 Y N' (CoprimeCardCondition.existsIdealMvPolynomial Y H' x.1))) ⊞₂
    (1 / 2 + e.toNNReal) • ((x.2 : mixedRenamingGroup) • negCoordinateFiltration W I₀))

def submonoidEndToNNReal (IsSymmSubCondition : PrimePowerFiltrationSystem D) (n : ℕ) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (β : MonotoneCharZeroCondition p W.M)
    (s : OnePoint (PrimeFieldClosure p)) (w : MonotoneCharZeroCondition p W.M) : ℝ :=
  submonoidEnd.isIntegralToSubring s (t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136
    (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) s)) w - t * conePairing β w

structure SubmoduleZModLamOnePointData_2 (IsSymmSubCondition : PrimePowerFiltrationSystem D) (n : ℕ) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset MixedAlphabetIndex) (G : Subgroup mixedRenamingGroup) [Fintype G] (Y N' H' : ℕ)
    (ε₁ δ' δ M η specCommRingCat_9 ζ : ℝ) where
  hw : IooCondition
  hyps : LamValuePosKPosLamData t lam e S k i₀ n om
  valuationIdentity_2 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)
  T : SubmoduleZModLamLamData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e k om (onePointZMod_12 p H' k) ε₁ δ'
  hLe_2 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  hSubmoduleSizeLeM : radius (entropyFiltration W (submoduleSize I₀)) + 1 ≤ M
  hSubmoduleLeM : ∀ v : ℤ, radius (entropyFiltration W (submoduleInProof_96 Y N' v)) ≤ M
  ht : 1 ≤ t
  hH : MeasurableConditionSpanRange IsSymmSubCondition n I₀ ![submoduleZMod_135, submoduleZMod_136] specCommRingCat_9 (S + n + 2)
  edges : ∀ v : ℤ, |v| ≤ H' → |v + p - Y| ≤ 2 * H' →
    Nonempty (SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ (submoduleInProof_96 Y N' v) (submoduleInProof_96 Y N' (v + p)) η)
  hYLeP : Y ≤ p
  hSubLeMul : (p : ℝ) - Y ≤ ζ * H'
  hζ : ζ ≤ 1
  hAddLeP : 4 * H' + k ≤ p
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
  hValuePos_6 : 0 < H'

end ZeroFreeHalfPlane
