module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

variable {q : ℕ} (β : L ≃ₐ[ℚ] L)

theorem reprIdentity_5 (x : expIdentity w.D q) (j : w.D) : (w.linearIndependentMemSubmodule β).repr (lieLeNorm (w.linearIndependentMemSubmodule β) x) j = ((x j).val : ℤ) := by
  rw [lieLeNorm, Module.Basis.repr_sum_self]

theorem locInProof_17 {X : MixedSampleSpace → expIdentity w.D q} (hX : Loc X) : Loc (w.submoduleInProof_5 β X) :=
  hX.comp (lieLeNorm (w.linearIndependentMemSubmodule β))

theorem cardIdentity_3 [NeZero q] : Fintype.card (expIdentity w.D q) = q ^ Fintype.card w.D := by
  rw [Fintype.card_fun, ZMod.card]

theorem injectiveGt_3 [NeZero q] : Function.Injective (fun x : expIdentity w.D q => lieLeNorm (w.linearIndependentMemSubmodule β) x) := by
  intro x y hxy
  funext j
  have h := w.reprIdentity_5 β x j
  rw [show lieLeNorm (w.linearIndependentMemSubmodule β) x = lieLeNorm (w.linearIndependentMemSubmodule β) y from hxy, w.reprIdentity_5 β y j] at h
  exact ZMod.val_injective _ (by exact_mod_cast h.symm)

theorem numberFieldLeAlgebraMap [NeZero q] (x : expIdentity w.D q) :
    NumberField.house ((lieLeNorm (w.linearIndependentMemSubmodule β) x : 𝓞 L) : L) ≤ w.algebraMapInProof * Fintype.card w.D * q := by
  have hc : 0 ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
  have hj : ∀ j, (|(w.linearIndependentMemSubmodule β).repr (lieLeNorm (w.linearIndependentMemSubmodule β) x) j| : ℝ) ≤ q := by
    intro j
    rw [w.reprIdentity_5 β x j, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (ZMod.val_lt (x j)).le
  calc NumberField.house ((lieLeNorm (w.linearIndependentMemSubmodule β) x : 𝓞 L) : L)
      ≤ w.algebraMapInProof * ∑ j, (|(w.linearIndependentMemSubmodule β).repr (lieLeNorm (w.linearIndependentMemSubmodule β) x) j| : ℝ) := (w.algebraMapInProof_5.house β _).2
    _ ≤ w.algebraMapInProof * ∑ _j : w.D, (q : ℝ) := by gcongr with j _; exact hj j
    _ = w.algebraMapInProof * Fintype.card w.D * q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem qBound_4 [NeZero q] (x : expIdentity w.D q) : univSup_2 (w.linearIndependentMemSubmodule β) (lieLeNorm (w.linearIndependentMemSubmodule β) x) ≤ q := by
  refine Finset.sup_le fun j _ => ?_
  rw [w.reprIdentity_5 β x j, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
