module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem aevalIdentityEqCoeff_7 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    wittVectorAevalIdentity_2 p K ι d n c ((aevalIdentity p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (aevalIdentity p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (aevalIdentity p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [aevalIdentity]
    simp [h0]
  · have hX : (aevalIdentity p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : elimInr fun _ : ι × Fin d => n) := by
      simp [aevalIdentity, hn]
      try rfl
    rw [hX, wittVectorAevalIdentity_2, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]

theorem aevalIdentityCoeff : PrimeCharPCondition_112 := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, grpOver p (fun _ : ι × Fin d => n) K (X m) =
      (aevalIdentity p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [grpOver, aeval_X]
  rw [hb, map_pow, aevalIdentityEqCoeff_7, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, grpOver, aeval_C, algebraMap_eq, map_pow]

end Arithmetic
