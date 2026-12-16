module
public import P.LogMeasureWeights.LatticeResidueCounting.Submodule
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ZeroHomSurjInvEqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

def zModElim {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (hf : Function.Surjective f) :
    H × f.ker ≃ G where
  toFun p := Function.surjInv hf p.1 + p.2
  invFun g := (f g, ⟨g - Function.surjInv hf (f g), by
    rw [AddMonoidHom.mem_ker, map_sub, Function.surjInv_eq hf, sub_self]⟩)
  left_inv p := by
    have hk : f p.2 = 0 := p.2.2
    have h1 : f (Function.surjInv hf p.1 + p.2) = p.1 := by
      rw [map_add, Function.surjInv_eq hf, hk, add_zero]
    ext
    · exact h1
    · simp only [h1, add_sub_cancel_left]
  right_inv g := by simp

theorem aIdentity_112 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (a : H) (r : f.ker) : f (zModElim f hf (a, r)) = a := by
  have hk : f r = 0 := r.2
  change f (Function.surjInv hf a + r) = a
  rw [map_add, Function.surjInv_eq hf, hk, add_zero]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def zMod_39 (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n c₁ : ℕ) :
    expIdentity w.D (c₁ * (P : ℕ) ^ (n + 1)) →+ ZMod ((P : ℕ) ^ (n + 1)) where
  toFun x := ∑ j, ZMod.castHom (dvd_mul_left _ _) (ZMod ((P : ℕ) ^ (n + 1))) (x j) *
    w.primesZMod P hP (n + 1) (w.linearIndependentMemSubmodule β j)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

theorem zModEqAdd_8 (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n c₁ : ℕ) [NeZero c₁]
    (x : expIdentity w.D (c₁ * (P : ℕ) ^ (n + 1))) :
    zMod_39 w β hP n c₁ x = w.fractionRingAlgebraMap P (n + 1) (lieLeNorm (w.linearIndependentMemSubmodule β) x) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  rw [w.spanIdentity_12 hP]
  simp only [zMod_39, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lieLeNorm, map_sum, map_zsmul, zsmul_eq_mul,
    Int.cast_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]

theorem surjectiveZMod (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n c₁ : ℕ)
    [NeZero c₁] : Function.Surjective (zMod_39 w β hP n c₁) := by
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  intro a
  set t : 𝓞 L := ((a.val : ℕ) : 𝓞 L)
  set x := expIdentity_2 (w.linearIndependentMemSubmodule β) (c₁ * (P : ℕ) ^ (n + 1)) t
  refine ⟨x, ?_⟩
  have h0 : expIdentity_2 (w.linearIndependentMemSubmodule β) (c₁ * (P : ℕ) ^ (n + 1)) (t - lieLeNorm (w.linearIndependentMemSubmodule β) x) = 0 := by
    have := map_sub (expIdentity_38 (w.linearIndependentMemSubmodule β) (c₁ * (P : ℕ) ^ (n + 1))) t (lieLeNorm (w.linearIndependentMemSubmodule β) x)
    rw [expIdentityIdentity_2, expIdentityIdentity_2, expIdentityIdentity_2, zModIdentity_2] at this
    rw [this, sub_self]
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 ((idealIff _ _ _).1 h0)
  have hQ : w.fractionRingAlgebraMap P (n + 1) (((c₁ * (P : ℕ) ^ (n + 1) : ℕ)) : 𝓞 L) = 0 := by
    rw [w.zModIdentity_24 hP, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have ht : w.fractionRingAlgebraMap P (n + 1) t = a := by
    rw [w.zModIdentity_24 hP, ZMod.natCast_zmod_val]
  have hd : w.fractionRingAlgebraMap P (n + 1) (t - lieLeNorm (w.linearIndependentMemSubmodule β) x) = 0 := by
    rw [← hs, w.mulIdentity_25 hP, hQ, mul_zero]
  rw [zModEqAdd_8, ← ht]
  rw [map_sub, sub_eq_zero] at hd
  exact hd.symm

theorem fEqCoeff (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n c₁ : ℕ) [NeZero c₁] :
    ∃ (ρ' : Type) (_ : Fintype ρ') (_ : DecidableEq ρ') (_ : Nonempty ρ')
      (bIdentity : ZMod ((P : ℕ) ^ (n + 1)) × ρ' ≃ expIdentity w.D (c₁ * (P : ℕ) ^ (n + 1))),
      ∀ a r, w.fractionRingAlgebraMap P (n + 1) (lieLeNorm (w.linearIndependentMemSubmodule β) (bIdentity (a, r))) = a := by
  classical
  haveI : NeZero (c₁ * (P : ℕ) ^ (n + 1)) := ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero _ P.2.ne_zero)⟩
  refine ⟨(zMod_39 w β hP n c₁).ker, inferInstance, inferInstance, ⟨0⟩,
    zModElim _ (surjectiveZMod w β hP n c₁), fun a r => ?_⟩
  rw [← zModEqAdd_8 w β hP n c₁]
  exact aIdentity_112 _ _ a r

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ZeroHomSurjInvEqTheory
