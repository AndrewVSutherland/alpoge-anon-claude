module
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.GaloisReductionEstimates.LiftingModels.Surjective

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.TsubEqZeroOfLeHYTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def zMod_86 (n : ℕ) (t : ZMod p) (r : ZMod (p ^ n)) : ZMod (p ^ (n + 1)) :=
  (t.val : ZMod (p ^ (n + 1))) + up p n r

theorem zModEqT_2 (t : ZMod p) (r : ZMod (p ^ n)) : digitAt p 0 (zMod_86 n t r) = t := by
  unfold zMod_86
  rw [(addEqZMod n _ r).2]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold digitAt
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]

theorem zModEqR (t : ZMod p) (r : ZMod (p ^ n)) : down p n (zMod_86 n t r) = r := by
  unfold zMod_86
  rw [(addEqZMod n _ r).1]
  have ht : t.val < p ^ (n + 1) :=
    (ZMod.val_lt t).trans_le (Nat.le_self_pow (Nat.succ_ne_zero n) p)
  unfold down
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt (ZMod.val_lt t), Nat.cast_zero, zero_add]

theorem zModEqPolynomialIdentity_2 (y : ZMod (p ^ (n + 1))) : (p : ZMod (p ^ (n + 1))) * y = up p n (lowDigits p n y) :=
  (polynomialIdentityEqMul n y).symm

theorem zModNeZero_13 (β : (ZMod (p ^ (n + 1)))ˣ) : digitAt p 0 (β : ZMod (p ^ (n + 1))) ≠ 0 :=
  (isUnitIffZMod _).1 β.isUnit

theorem algebraMapEqAdd_2 (y : ZMod (p ^ (n + 1))) : y.val = (lowDigits p n y).val + p ^ n * (digitAt p n y).val := by
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hlt : y.val / p ^ n < p := by
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ']
    exact ZMod.val_lt y
  unfold lowDigits digitAt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_add_div]

theorem yIdentity_35 {y y' : ZMod (p ^ (n + 1))} (h : lowDigits p n y = lowDigits p n y') (h' : digitAt p n y = digitAt p n y') :
    y = y' := by
  apply ZMod.val_injective
  rw [algebraMapEqAdd_2 y, algebraMapEqAdd_2 y', h, h']

variable {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (n + 1))}

theorem zModGt_17 (hE : IsUniformLocal (pairVariables E₁ E₂)) :
    IsUniformLocal (pairVariables E₁ fun ω => zMod_86 n (digitAt p n (E₂ ω)) (lowDigits p n (E₂ ω))) := by
  refine IsUniformLocal.surjectiveHasRightInverse hE fun ω ω' => ?_
  simp only [pairVariables, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, yIdentity_35 ?_ ?_⟩
    · simpa [zModEqR] using congrArg (down p n) h2
    · simpa [zModEqT_2] using congrArg (digitAt p 0) h2

theorem topInProof_16 (hE : IsUniformLocal (pairVariables E₁ E₂)) : IsUniformLocal (pairVariables (pairVariables E₁ (lowDigits p n ∘ E₂)) (digitAt p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      ((x.1, lowDigits p n x.2), digitAt p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (yIdentity_35 h.1.2 h.2)
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact ExportDependsOnTheory.submoduleIndep hE (Equiv.ofBijective _ hb)

theorem zModGt_30 (hE : IsUniformLocal (pairVariables E₁ E₂)) (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    IsUniformLocal (pairVariables (pairVariables (fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω +
      (κ : ZMod (p ^ (n + 1))) * zMod_86 n (digitAt p n (E₂ ω)) (lowDigits p n (E₂ ω))) (digitAt p n ∘ E₂)) (lowDigits p n ∘ E₂)) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) =>
      (((β : ZMod (p ^ (n + 1))) * x.1 + (κ : ZMod (p ^ (n + 1))) * zMod_86 n (digitAt p n x.2) (lowDigits p n x.2),
        digitAt p n x.2), lowDigits p n x.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
    · simp only [Prod.mk.injEq] at h
      have h2 : x.2 = y.2 := yIdentity_35 h.2 h.1.2
      rw [h2, add_left_inj] at h
      exact Prod.ext ((Units.mul_right_inj β).1 h.1.1) h2
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  exact ExportDependsOnTheory.submoduleIndep hE (Equiv.ofBijective _ hb)

theorem zModGt_31 (β κ : ZMod (p ^ (n + 1))) :
    IsDeterminedBy (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) (pairVariables E₁ (lowDigits p n ∘ E₂)) := by
  have hk : ∀ y : ZMod (p ^ (n + 1)), (p : ZMod (p ^ (n + 1))) * κ * y = κ * up p n (lowDigits p n y) := fun y => by
    rw [← zModEqPolynomialIdentity_2]
    ring
  intro ω ω' h
  simp only [pairVariables, Prod.mk.injEq, Function.comp_apply] at h
  simp only [hk, h.1, h.2]

end ZeroFreeHalfPlane.TsubEqZeroOfLeHYTheory
