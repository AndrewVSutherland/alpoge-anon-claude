module

public import P.RationalPointApproximation.PlaceApproximation.ArithmeticAction

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.LeftLePairPairUnpairTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

open Classical in
def imageInvFunOn (D : Finset MixedAlphabetIndex) (c k m : ℕ) : ℕ :=
  if (k, m) ∈ D then Nat.pair c m
  else if (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D then (Nat.unpair m).2 else m

theorem pairNotMemD {D : Finset MixedAlphabetIndex} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k m : ℕ) :
    (k, Nat.pair c m) ∉ D := fun hm =>
  absurd (hc _ hm) (not_lt.2 (Nat.left_le_pair c m))

theorem pairIdentity_6 {D : Finset MixedAlphabetIndex} {c k m : ℕ} (h : (k, m) ∈ D) : imageInvFunOn D c k m = Nat.pair c m := by
  simp [imageInvFunOn, h]

theorem pairEqM {D : Finset MixedAlphabetIndex} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {k m : ℕ} (h : (k, m) ∈ D) :
    imageInvFunOn D c k (Nat.pair c m) = m := by
  simp [imageInvFunOn, pairNotMemD hc k m, h]

theorem mIdentity_61 {D : Finset MixedAlphabetIndex} {c k m : ℕ} (h1 : (k, m) ∉ D)
    (h2 : ¬((Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D)) : imageInvFunOn D c k m = m := by
  unfold imageInvFunOn
  rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2)]

theorem involutiveInProof_4 {D : Finset MixedAlphabetIndex} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) :
    Function.Involutive (imageInvFunOn D c k) := by
  intro m
  by_cases hm : (k, m) ∈ D
  · rw [pairIdentity_6 hm, pairEqM hc hm]
  · by_cases h2 : (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D
    · have hm' : m = Nat.pair c (Nat.unpair m).2 := by rw [← h2.1, Nat.pair_unpair]
      rw [hm', pairEqM hc h2.2, pairIdentity_6 h2.2]
    · rw [mIdentity_61 hm h2, mIdentity_61 hm h2]

def equivPerm_36 {D : Finset MixedAlphabetIndex} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm _ (involutiveInProof_4 hc k)

theorem equivPermEqN {D : Finset MixedAlphabetIndex} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : MixedAlphabetIndex) :
    equivPerm_4 (equivPerm_36 hc) (equivPerm_4 (equivPerm_36 hc) n) = n := by
  simp only [equivPerm_4, equivPerm_36, Function.Involutive.coe_toPerm]
  rw [involutiveInProof_4 hc n.1 n.2]
  rfl

theorem equivPermEqSupIdentity {D : Finset MixedAlphabetIndex} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : MixedAlphabetIndex} (hn : n ∈ D) :
    equivPerm_4 (equivPerm_36 hc) n = MixedAlphabetIndex.supIdentity c n := by
  simp only [equivPerm_4, equivPerm_36, Function.Involutive.coe_toPerm, MixedAlphabetIndex.supIdentity]
  rw [pairIdentity_6 (show (n.1, n.2) ∈ D from hn)]

theorem imageIdentity_15 {D : Finset MixedAlphabetIndex} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    D.image (equivPerm_4 (equivPerm_36 hc)) = D.image (MixedAlphabetIndex.supIdentity c) :=
  Finset.image_congr fun _ hn => equivPermEqSupIdentity hc hn

theorem equivPermEqN_2 {D : Finset MixedAlphabetIndex} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : MixedAlphabetIndex} (hn : n ∉ D)
    (hn' : n ∉ D.image (MixedAlphabetIndex.supIdentity c)) : equivPerm_4 (equivPerm_36 hc) n = n := by
  simp only [equivPerm_4, equivPerm_36, Function.Involutive.coe_toPerm]
  rw [mIdentity_61 (show (n.1, n.2) ∉ D from hn)]
  · rfl
  rintro ⟨h1, h2⟩
  apply hn'
  refine Finset.mem_image.2 ⟨(n.1, (Nat.unpair n.2).2), h2, ?_⟩
  simp only [MixedAlphabetIndex.supIdentity]
  rw [← h1, Nat.pair_unpair]
  rfl

theorem sizeIdentity_18 {D : Finset MixedAlphabetIndex} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : MixedAlphabetIndex) :
    CoordinateAlphabet.size (equivPerm_4 (equivPerm_36 hc) n) = CoordinateAlphabet.size n := rfl

theorem existsSubgroupEquivImage (D : Finset MixedAlphabetIndex) {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    ∃ σ : renamingGroup MixedAlphabetIndex, EquivPermCondition σ D (D.image (MixedAlphabetIndex.supIdentity c)) := by
  let e : Equiv.Perm MixedAlphabetIndex := Function.Involutive.toPerm _ (equivPermEqN hc)
  obtain ⟨g, hgSImpl, hg, -⟩ := renamingEqValuationBound e (fun n => sizeIdentity_18 hc n)
    (D ∪ D.image (MixedAlphabetIndex.supIdentity c)) (fun n hn => by
      simp only [Finset.mem_union, not_or] at hn
      exact equivPermEqN_2 hc hn.1 hn.2)
  have hgeqImpl : g = equivPerm_7 (equivPerm_36 hc) := by
    ext ω n
    have key := hg ω (e n)
    have hee : e (e n) = n := equivPermEqN hc n
    rw [hee] at key
    rw [key]
    simp only [equivPerm_7, Equiv.coe_fn_mk, equivPerm_36]
    rfl
  refine ⟨⟨g, ⟨_, hgSImpl⟩⟩, equivPerm_36 hc, hgeqImpl, equivPermEqN hc, imageIdentity_15 hc, ?_⟩
  intro n hn hn'
  exact equivPermEqN_2 hc hn hn'

end ArtinLSeries.PlaceApproximation.LeftLePairPairUnpairTheory
