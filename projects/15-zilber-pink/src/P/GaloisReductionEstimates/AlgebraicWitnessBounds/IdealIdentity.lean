module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.SurjInvEqSurjInvTheory
open ArithmeticProofFramework ZeroFreeHalfPlane.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem zModIdentity_232 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* AlgebraicClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : expIdentity D N) :
    ι (lieLeNorm b x) = ∑ c, ZMod.castHom hPN (AlgebraicClosureZMod P) (x c) * ι (b c) := by
  simp only [lieLeNorm, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [zsmul_eq_mul, ZMod.castHom_apply, Int.cast_natCast, ZMod.natCast_val]

theorem addIdentity_804 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* AlgebraicClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x y : expIdentity D N) :
    ι (lieLeNorm b (x + y)) = ι (lieLeNorm b x) + ι (lieLeNorm b y) := by
  rw [zModIdentity_232 b ι hPN, zModIdentity_232 b ι hPN, zModIdentity_232 b ι hPN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem addIdentity_1143 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* AlgebraicClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) (x : expIdentity D N) (t : O) :
    ι (lieLeNorm b (expIdentity_3 b x t)) = ι (lieLeNorm b x) + ι t := by
  rw [expIdentity_3, addIdentity_804 b ι hPN]
  congr 1
  rw [zModIdentity_232 b ι hPN]
  conv_rhs => rw [← b.sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [expIdentity_2, map_intCast, map_zsmul, zsmul_eq_mul, map_mul]

theorem surjectiveGtIdeal {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* AlgebraicClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    Function.Surjective fun x : expIdentity D N => Ideal.Quotient.mk (RingHom.ker ι) (lieLeNorm b x) := by
  intro a
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨expIdentity_3 b 0 t, ?_⟩
  show Ideal.Quotient.mk _ (lieLeNorm b (expIdentity_3 b 0 t)) = Ideal.Quotient.mk _ t
  rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, addIdentity_1143 b ι hPN, sub_eq_zero]
  simp [lieLeNorm]

theorem idealIdentity_9 {P : Nat.Primes} (b : Module.Basis D ℤ O) (ι : O →+* AlgebraicClosureZMod P) {N : ℕ} [NeZero N]
    (hPN : (P : ℕ) ∣ N) :
    ∃ (R : Type) (_ : Fintype R) (e : expIdentity D N ≃ (O ⧸ RingHom.ker ι) × R),
      ∀ x, (e x).1 = Ideal.Quotient.mk (RingHom.ker ι) (lieLeNorm b x) := by
  classical
  let f : expIdentity D N →+ O ⧸ RingHom.ker ι :=
    { toFun := fun x => Ideal.Quotient.mk (RingHom.ker ι) (lieLeNorm b x)
      map_zero' := by simp [lieLeNorm]
      map_add' := fun x y => by
        show Ideal.Quotient.mk _ (lieLeNorm b (x + y)) = Ideal.Quotient.mk _ (lieLeNorm b x) + Ideal.Quotient.mk _ (lieLeNorm b y)
        rw [← RingHom.map_add, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_add,
          addIdentity_804 b ι hPN, sub_self] }
  have hf : Function.Surjective f := surjectiveGtIdeal b ι hPN
  have hs : ∀ a, f (Function.surjInv hf a) = a := Function.surjInv_eq hf
  refine ⟨f.ker, Fintype.ofFinite _,
    { toFun := fun x => (f x, ⟨x - Function.surjInv hf (f x), by
          rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩)
      invFun := fun p => Function.surjInv hf p.1 + p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨a, r⟩ := p
        have h1 : f (Function.surjInv hf a + r) = a := by
          rw [map_add, hs, (AddMonoidHom.mem_ker).1 r.2, add_zero]
        refine Prod.ext h1 (Subtype.ext ?_)
        simp [h1] }, fun x => rfl⟩

end ZeroFreeHalfPlane.Field.SurjInvEqSurjInvTheory
