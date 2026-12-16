module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

def zMod_88 (p : ℕ) [NeZero p] : ZMod (p ^ 1) ≃ ZMod p where
  toFun := digitAt p 0
  invFun y := (y.val : ZMod (p ^ 1))
  left_inv x := by
    have hx : x.val < p := by simpa using ZMod.val_lt x
    show (((digitAt p 0 x).val : ℕ) : ZMod (p ^ 1)) = x
    rw [show digitAt p 0 x = (x.val : ZMod p) by simp [digitAt], ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
  right_inv y := by
    have hy : y.val < p ^ 1 := by simpa using ZMod.val_lt y
    show digitAt p 0 ((y.val : ZMod (p ^ 1))) = y
    rw [show digitAt p 0 ((y.val : ZMod (p ^ 1))) = (((y.val : ZMod (p ^ 1))).val : ZMod p) by simp [digitAt],
      ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]

variable {p : ℕ} [NeZero p]

theorem zModIdentity_12 (x : ZMod (p ^ 1)) : digitAt p 0 x = (x.cast : ZMod p) := by
  simp [digitAt, ZMod.natCast_val]

theorem zModIdentity_41 (a b : ZMod (p ^ 1)) (c : ℕ) :
    digitAt p 0 (a - (c : ZMod (p ^ 1)) * b) = digitAt p 0 a - (c : ZMod p) * digitAt p 0 b := by
  have hd : p ∣ p ^ 1 := by simp
  rw [zModIdentity_12, zModIdentity_12, zModIdentity_12, ZMod.cast_sub hd, ZMod.cast_mul hd,
    ZMod.cast_natCast hd]

theorem zMod_17 {E : MixedSampleSpace → ZMod (p ^ 1)} (h : IsUniformLocal E) : IsUniformLocal (digitAt p 0 ∘ E) :=
  submoduleIndep h (zMod_88 p)

theorem zMod_31 {E E₀ : MixedSampleSpace → ZMod (p ^ 1)} (h : IsUniformLocal (pairVariables E E₀)) :
    IsUniformLocal (pairVariables (digitAt p 0 ∘ E) (digitAt p 0 ∘ E₀)) :=
  submoduleIndep h ((zMod_88 p).prodCongr (zMod_88 p))

private def zMod_26 (c : ZMod p) : ZMod p × ZMod p ≃ ZMod p × ZMod p where
  toFun x := (x.1 - c * x.2, x.2)
  invFun x := (x.1 + c * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem updateGt {a b : MixedSampleSpace → ZMod p} (h : IsUniformLocal (pairVariables a b)) (c : ZMod p) :
    IsUniformLocal (pairVariables (fun ω => a ω - c * b ω) b) :=
  submoduleIndep h (zMod_26 c)

end ZeroFreeHalfPlane
