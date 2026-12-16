module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ValLtAddMulDivLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework

def algebraicIndependentAlgebraic (n j : ℕ) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) : ZMod (2 ^ j) :=
  ((p.1.val + 2 ^ n * p.2.val : ℕ) : ZMod (2 ^ j))

theorem powIdentity_163 {n j : ℕ} (hnj : n ≤ j) (p : ZMod (2 ^ n) × ZMod (2 ^ (j - n))) :
    (algebraicIndependentAlgebraic n j p).val = p.1.val + 2 ^ n * p.2.val := by
  have h1 : p.1.val < 2 ^ n := ZMod.val_lt _
  have h2 : p.2.val + 1 ≤ 2 ^ (j - n) := ZMod.val_lt _
  have h3 : 2 ^ n * 2 ^ (j - n) = 2 ^ j := by rw [← pow_add, Nat.add_sub_cancel' hnj]
  have hlt : p.1.val + 2 ^ n * p.2.val < 2 ^ j := by
    calc p.1.val + 2 ^ n * p.2.val < 2 ^ n + 2 ^ n * p.2.val := Nat.add_lt_add_right h1 _
      _ = 2 ^ n * (p.2.val + 1) := by ring
      _ ≤ 2 ^ n * 2 ^ (j - n) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ j := h3
  unfold algebraicIndependentAlgebraic
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem injectiveInProof_100 {n j : ℕ} (hnj : n ≤ j) : Function.Injective (algebraicIndependentAlgebraic n j) := by
  intro p q h
  have hvImpl := congrArg ZMod.val h
  rw [powIdentity_163 hnj, powIdentity_163 hnj] at hvImpl
  have hP : 0 < 2 ^ n := by positivity
  have h1 : p.1.val = q.1.val := by
    have := congrArg (· % 2 ^ n) hvImpl
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt p.1),
      Nat.mod_eq_of_lt (ZMod.val_lt q.1)] using this
  have h2 : p.2.val = q.2.val := by
    have := congrArg (· / 2 ^ n) hvImpl
    simpa [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (ZMod.val_lt p.1),
      Nat.div_eq_of_lt (ZMod.val_lt q.1)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

theorem bijectiveInProof_5 {n j : ℕ} (hnj : n ≤ j) : Function.Bijective (algebraicIndependentAlgebraic n j) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨injectiveInProof_100 hnj, ?_⟩
  simp only [Fintype.card_prod, ZMod.card]
  rw [← pow_add, Nat.add_sub_cancel' hnj]

abbrev SubmoduleCondition (κ m n : ℕ) : Type := matrixInProof_2 κ m → ZMod (2 ^ n)

abbrev Top (κ m : ℕ) (k : Fin (m + 1) → ℕ) (n : ℕ) : Type := ∀ α : matrixInProof_2 κ m, ZMod (2 ^ (k α.2 - n))

def topInProof_29 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i) :
    SubmoduleCondition κ m n × Top κ m k n ≃ AffineHeightSubfieldCondition (κ := κ) (fun i => 2 ^ k i) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
    (Equiv.piCongrRight fun α : matrixInProof_2 κ m => Equiv.ofBijective _ (bijectiveInProof_5 (hk α.2)))

theorem topIdentity_50 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (hk : ∀ i, n ≤ k i)
    (p : SubmoduleCondition κ m n × Top κ m k n) (α : matrixInProof_2 κ m) : topInProof_29 hk p α = algebraicIndependentAlgebraic n (k α.2) (p.1 α, p.2 α) := rfl

def topInProof_49 {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ)
    (p : SubmoduleCondition κ m n × Top κ m k n) (x : CoeffEvalCondition 𝓔 N) : SubmoduleCondition κ m n × Top κ m k n :=
  (fun α => p.1 α + ((matrixInProof_47 𝓔 N x α : ℤ) : ZMod (2 ^ n)), p.2)

theorem bijectiveGtTop {κ m : ℕ} {k : Fin (m + 1) → ℕ} {n : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N : ℕ)
    (x : CoeffEvalCondition 𝓔 N) : Function.Bijective fun p : SubmoduleCondition κ m n × Top κ m k n => topInProof_49 𝓔 N p x :=
  (Equiv.prodCongr (Equiv.addRight fun α => ((matrixInProof_47 𝓔 N x α : ℤ) : ZMod (2 ^ n)))
    (Equiv.refl (Top κ m k n))).bijective

end ArtinLSeries.Filter.ValLtAddMulDivLeftTheory
