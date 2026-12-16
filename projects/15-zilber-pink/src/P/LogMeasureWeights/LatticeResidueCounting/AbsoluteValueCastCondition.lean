module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZModLamOnePointData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

structure AbsoluteValueCastCondition {p : ℕ} [Fact p.Prime] (W : ResidueGaussianGeometry p) (n : ℕ) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (I₀ : Finset MixedAlphabetIndex)
    (N' : Finset (ZMod p)) (η ζ ρ M : ℝ) {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ)
    (sl : Λ → ℤ) (Lv : Λ → MixedSampleSpace → ℤ) : Prop where
  zMod_36 : Nonempty Θ
  zMod_68 : Nonempty J
  statement_eq_proof_type : ∀ j, ((sl (a' j) : ℤ) : ZMod p) = ((sl (a j) : ℤ) : ZMod p)
  edge : ∀ j, Nonempty (SubmoduleZModFinLamData W n (sl (a j)) submoduleZMod_135 submoduleZMod_136 I₀ (Lv (a j)) (Lv (a' j)) η)
  topIdentity : ∀ θ, ∃ (v : ℤ) (L' : MixedSampleSpace → ℤ), ((v : ℤ) : ZMod p) = ((sl (ν θ) : ℤ) : ZMod p) ∧
    (Nonempty (SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ (Lv (ν θ)) L' η) ∨ Nonempty (SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L' (Lv (ν θ)) η))
  law : ∀ (f : Λ → ℝ) (C : ℝ), (∀ l, |f l| ≤ C) →
    𝔼 θ, f (ν θ) ≤ 𝔼 j, (f (a j) + f (a' j)) / 2 + C * ζ
  atom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
    Fintype.card Θ ≤ ρ
  off : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N'
  hMBound_4 : ∀ l, radius (entropyFiltration W (Lv l)) ≤ M
  submoduleInProof_187 : ∀ θ, ∃ (v : ℤ) (L' : MixedSampleSpace → ℤ),
    (((v : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ (Lv (ν θ)) L' η)) ∨
      (((v + p : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L' (Lv (ν θ)) η))

end ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
