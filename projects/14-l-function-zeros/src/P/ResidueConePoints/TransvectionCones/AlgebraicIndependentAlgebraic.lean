module

public import P.ResidueConePoints.TransvectionCones.MatrixLePow

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.MeasureRealBiUnionFinsetLeValNatTheory

def algebraicIndependentAlgebraic (q m : ℕ) (p : ZMod q × ZMod m) : ZMod (q * m) := ((p.1.val + q * p.2.val : ℕ) : ZMod (q * m))

theorem addLtN_2 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) : p.1.val + q * p.2.val < q * m := by
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  have h3 : p.2.val + 1 ≤ m := h2
  nlinarith

theorem addIdentity_297 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    (algebraicIndependentAlgebraic q m p).val = p.1.val + q * p.2.val :=
  ZMod.val_natCast_of_lt (addLtN_2 q m p)

theorem bijectiveInProof_5 (q m : ℕ) [NeZero q] [NeZero m] : Function.Bijective (algebraicIndependentAlgebraic q m) := by
  have hinj : Function.Injective (algebraicIndependentAlgebraic q m) := by
    intro p p' h
    have hvImpl := congrArg ZMod.val h
    rw [addIdentity_297, addIdentity_297] at hvImpl
    have hq : 0 < q := NeZero.pos q
    have h1 : p.1.val = p'.1.val := by
      have := congrArg (· % q) hvImpl
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : p.2.val = p'.2.val := by
      have := congrArg (· / q) hvImpl
      rwa [Nat.add_mul_div_left _ _ hq, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), zero_add, zero_add] at this
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

theorem zModIdentity_176 (q m : ℕ) [NeZero q] [NeZero m] (p : ZMod q × ZMod m) :
    ((((algebraicIndependentAlgebraic q m p).val / q : ℕ)) : ZMod m) = p.2 := by
  rw [addIdentity_297, Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
    ZMod.natCast_zmod_val]

theorem zModIdentity_187 {N : ℕ} {k : Type} [Fintype k] (g z e u Q : k → ℤ) (E : k → ZMod N)
    (hE : ∀ l, ((e l : ℤ) : ZMod N) = E l) (hz : ∀ l, z l = e l + N * Q l) (q t : ℤ) :
    ((∑ l, g l * (z l + q * u l) - t : ℤ) : ZMod N) =
      ∑ l, (g l : ZMod N) * E l + ((∑ l, g l * (q * u l) - t : ℤ) : ZMod N) := by
  simp only [hz, ← hE]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, add_zero, mul_add, Finset.sum_add_distrib]
  ring

open MeasureTheory ArithmeticProofFramework.ResidueGeometry in
theorem unfoldMeasureRealMonoLe_2 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

open MeasureTheory ArithmeticProofFramework.ResidueGeometry in
theorem addBound_71 (A B : MixedSampleSpace → Prop) : eventProbability (fun o => A o ∨ B o) ≤ eventProbability A + eventProbability B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

open MeasureTheory ArithmeticProofFramework.ResidueGeometry in
theorem sumBound_32 {ι : Type} [Fintype ι] (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold eventProbability
  rw [e]
  exact measureReal_biUnion_finset_le _ _

end ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.MeasureRealBiUnionFinsetLeValNatTheory
