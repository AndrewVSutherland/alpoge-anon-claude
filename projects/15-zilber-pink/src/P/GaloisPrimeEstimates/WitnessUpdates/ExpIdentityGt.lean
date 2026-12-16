module
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.WitnessUpdates.ExpIdentity2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ProdCongrCastCastTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory_4

variable {D : Type} [Fintype D] [DecidableEq D]

private theorem sPos {s M : ℕ} [NeZero M] (hs : s ∣ M) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne M (Nat.eq_zero_of_zero_dvd (h ▸ hs))

private theorem addIdentity_459 {s N N₁ : ℕ} [NeZero N₁] [NeZero (N₁ / s)] (hs₁ : s ∣ N₁) (x : expIdentity D N)
    (r : expIdentity D (N₁ / s)) (j : D) : (expIdentity_37 s x r j).val = (x j).val % s + s * (r j).val := by
  have hs0 : 0 < s := sPos hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by omega)

private theorem bijectiveGt_4 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : expIdentity D N × expIdentity D (N₁ / s) => (expIdentity_37 s p.1 p.2, expIdentity_36 s p.1 p.2) := by
  have hs0 : 0 < s := sPos hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have em : ∀ j, (x j).val % s = (x' j).val % s := by
      intro j
      have e1 := congrArg (fun y => (y j).val % s) h1
      simpa only [addIdentity_459 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using e1
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      simp only [addIdentity_459 hs₁, em j] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have hrrImpl : r = r' := funext hr
    subst hrrImpl
    have hx : ∀ j, x j = x' j := by
      intro j
      have e2 := congrFun h2 j
      simp only [expIdentity_36, sub_left_inj] at e2
      have hb : ∀ y : expIdentity D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have mvPolynomialInProof_20 := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at mvPolynomialInProof_20
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em j, mvPolynomialInProof_20]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [expIdentity, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem bijectiveGtExpIdentity_2 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ)
    [∀ i, NeZero (N i)] [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)]
    (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i) :
    Function.Bijective fun p : (∀ i, expIdentity D (N i)) × (∀ i, expIdentity D (N₁ i / s)) =>
      ((fun i => (expIdentity_37 s (p.1 i) (p.2 i) : expIdentity D (N₁ i))),
        (fun i => (expIdentity_36 s (p.1 i) (p.2 i) : expIdentity D (N i / s)))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨t, r⟩ ⟨t', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hi : ∀ i, (t i, r i) = (t' i, r' i) := fun i =>
      (bijectiveGt_4 (D := D) (hs i).1 (hs i).2).1
        (Prod.ext (congrFun h1 i) (congrFun h2 i))
    exact Prod.ext (funext fun i => (Prod.mk.inj (hi i)).1) (funext fun i => (Prod.mk.inj (hi i)).2)
  · have hc : ∀ i, Fintype.card (expIdentity D (N i)) * Fintype.card (expIdentity D (N₁ i / s)) =
        Fintype.card (expIdentity D (N₁ i)) * Fintype.card (expIdentity D (N i / s)) := fun i => by
      rw [← Fintype.card_prod, ← Fintype.card_prod]
      exact Fintype.card_of_bijective (bijectiveGt_4 (D := D) (hs i).1 (hs i).2)
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
      Fintype.card_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hc i

theorem expIdentityGt_8 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, MixedSampleSpace → expIdentity D (N i)} {R : ∀ i, MixedSampleSpace → expIdentity D (N₁ i / s)}
    (h : IsUniformLocal (pairVariables (fun o i => T i o) (fun o i => R i o))) :
    IsUniformLocal (pairVariables (fun o i => (expIdentity_37 s (T i o) (R i o) : expIdentity D (N₁ i)))
      (fun o i => (expIdentity_36 s (T i o) (R i o) : expIdentity D (N i / s)))) := by
  exact ExportDependsOnTheory.submoduleIndep h (Equiv.ofBijective _ (bijectiveGtExpIdentity_2 (D := D) s N N₁ hs))

theorem expIdentityGt_6 {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (N N₁ : ι → ℕ) [∀ i, NeZero (N i)]
    [∀ i, NeZero (N₁ i)] [∀ i, NeZero (N i / s)] [∀ i, NeZero (N₁ i / s)] (hs : ∀ i, s ∣ N i ∧ s ∣ N₁ i)
    {T : ∀ i, MixedSampleSpace → expIdentity D (N i)} {R : ∀ i, MixedSampleSpace → expIdentity D (N₁ i / s)} {Θ : Type} [Fintype Θ] (V : MixedSampleSpace → Θ)
    (h : IsUniformLocal (pairVariables V (pairVariables (fun o i => T i o) (fun o i => R i o)))) :
    IsUniformLocal (pairVariables V (pairVariables (fun o i => (expIdentity_37 s (T i o) (R i o) : expIdentity D (N₁ i)))
      (fun o i => (expIdentity_36 s (T i o) (R i o) : expIdentity D (N i / s))))) := by
  exact ExportDependsOnTheory.submoduleIndep h
    (Equiv.prodCongr (Equiv.refl Θ) (Equiv.ofBijective _ (bijectiveGtExpIdentity_2 (D := D) s N N₁ hs)))

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ProdCongrCastCastTheory
