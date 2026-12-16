module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Coord
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.LogValueIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r t : ℕ}

namespace GroupMapIdProjData

open Classical in
def indexInsert (r t : ℕ) (c : Fin (cardCardCarrier r t + 1)) : Finset (Fin (cardCardCarrier r t + 1)) :=
  if ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) then ∅ else
    insert (coordImpl r t (index r t c).2.1 (index r t c).2.1 none)
      (Finset.univ.image fun j => coordImpl r t (index r t c).2.1 (index r t c).2.1 (some (j, true)))

theorem indexInsertIffIndex (c : Fin (cardCardCarrier r t + 1)) :
    indexInsert r t c = ∅ ↔ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := by
  unfold indexInsert
  split_ifs with h
  · simp [h]
  · simp [h]

theorem nEqCoord {c n : Fin (cardCardCarrier r t + 1)} (h : n ∈ indexInsert r t c) :
    n = coordImpl r t (index r t c).2.1 (index r t c).2.1 none ∨
      ∃ j, n = coordImpl r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) := by
  unfold indexInsert at h
  split_ifs at h
  · simp at h
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h
    rcases h with h | ⟨j, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, rfl⟩

theorem coordMemIndexInsert_2 {c : Fin (cardCardCarrier r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) :
    coordImpl r t (index r t c).2.1 (index r t c).2.1 none ∈ indexInsert r t c := by
  simp [indexInsert, hc]

theorem coordMemIndexInsert {c : Fin (cardCardCarrier r t + 1)} (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (j : Fin t) :
    coordImpl r t (index r t c).2.1 (index r t c).2.1 (some (j, true)) ∈ indexInsert r t c := by
  simp [indexInsert, hc]

theorem coordEqC {c : Fin (cardCardCarrier r t + 1)} (m : Fin (r + 1))
    (h : coordImpl r t (index r t c).1 m (index r t c).2.2 ∈ indexInsert r t c) :
    coordImpl r t (index r t c).1 m (index r t c).2.2 = c := by
  have hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none) := fun hc => by simp [(indexInsertIffIndex c).2 hc] at h
  rcases nEqCoord h with h' | ⟨j, h'⟩
  · obtain ⟨h1, h2, h3⟩ := coord_injective h'
    exact absurd ⟨by rw [h1], h3⟩ hc
  · obtain ⟨h1, h2, -⟩ := coord_injective h'
    rw [h2]
    exact (index r t).symm_apply_apply c

def mvPolynomialInProof_483 (c : Fin (cardCardCarrier r t + 1)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (cardCardCarrier r t + 1)) k)
    (κ : Fin t → k) : Fin (cardCardCarrier r t + 1) → MvPolynomial (Fin (cardCardCarrier r t + 1)) k :=
  ∑ m, Pi.single (coordImpl r t (index r t c).1 m (index r t c).2.2) (Q m * X c) -
    Pi.single c (∑ m, Q m * X (coordImpl r t (index r t c).1 m (index r t c).2.2)) +
    ∑ j, Pi.single (coordImpl r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) (C (κ j) * X c ^ (d + 1)) -
    Pi.single (coordImpl r t (index r t c).2.1 (index r t c).2.1 none) (C (∑ j, κ j) * X c ^ (d + 1))

theorem mvPolynomialIsHomogeneous_22 (c : Fin (cardCardCarrier r t + 1)) (d : ℕ)
    {Q : Fin (r + 1) → MvPolynomial (Fin (cardCardCarrier r t + 1)) k} (hQ : ∀ m, (Q m).IsHomogeneous d) (κ : Fin t → k)
    (n : Fin (cardCardCarrier r t + 1)) : (mvPolynomialInProof_483 c d Q κ n).IsHomogeneous (d + 1) := by
  classical
  have hs : ∀ (a : Fin (cardCardCarrier r t + 1)) (p : MvPolynomial (Fin (cardCardCarrier r t + 1)) k),
      p.IsHomogeneous (d + 1) → (if n = a then p else 0).IsHomogeneous (d + 1) := fun a p hp => by
    split_ifs
    · exact hp
    · exact isHomogeneous_zero _ _ _
  have hX : ∀ m, (Q m * X c).IsHomogeneous (d + 1) := fun m => (hQ m).mul (isHomogeneous_X k c)
  have hX' : ∀ m, (Q m * X (coordImpl r t (index r t c).1 m (index r t c).2.2)).IsHomogeneous (d + 1) :=
    fun m => (hQ m).mul (isHomogeneous_X k _)
  have hκ : ∀ a : k, (C a * X c ^ (d + 1) : MvPolynomial (Fin (cardCardCarrier r t + 1)) k).IsHomogeneous (d + 1) :=
    fun a => by simpa using (isHomogeneous_C _ a).mul (isHomogeneous_X_pow c (d + 1))
  simp only [mvPolynomialInProof_483, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.single_apply]
  refine (((IsHomogeneous.sum _ _ _ fun m _ => hs _ _ (hX m)).sub
    (hs _ _ (IsHomogeneous.sum _ _ _ fun m _ => hX' m))).add
    (IsHomogeneous.sum _ _ _ fun j _ => hs _ _ (hκ _))).sub (hs _ _ (hκ _))

theorem logValueEqAeval_2 {L : Type} [Field L] [Algebra k L] {c : Fin (cardCardCarrier r t + 1)}
    (hc : ¬ ((index r t c).2.1 = (index r t c).1 ∧ (index r t c).2.2 = none)) (d : ℕ) (Q : Fin (r + 1) → MvPolynomial (Fin (cardCardCarrier r t + 1)) k)
    (κ : Fin t → k) {x : Fin (cardCardCarrier r t + 1) → L} (y : Fin (cardCardCarrier r t + 1) → L) (hxc : x c ≠ 0)
    (h0 : x (coordImpl r t (index r t c).2.1 (index r t c).2.1 none) ≠ 0)
    (hj : ∀ j, x (coordImpl r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) ≠ 0) :
    logValue (d + 1) (mvPolynomialInProof_483 c d Q κ) (indexInsert r t c) c x y =
      ∑ m, aeval x (Q m) * ((x c * y (coordImpl r t (index r t c).1 m (index r t c).2.2) -
          x (coordImpl r t (index r t c).1 m (index r t c).2.2) * y c) / x c ^ (d + 2)) +
        ∑ j, algebraMap k L (κ j) *
          (y (coordImpl r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) /
              x (coordImpl r t (index r t c).2.1 (index r t c).2.1 (some (j, true))) -
            y (coordImpl r t (index r t c).2.1 (index r t c).2.1 none) /
              x (coordImpl r t (index r t c).2.1 (index r t c).2.1 none)) := by
  classical
  have hw : ∀ m, (if coordImpl r t (index r t c).1 m (index r t c).2.2 ∈ indexInsert r t c then
      x c / x (coordImpl r t (index r t c).1 m (index r t c).2.2) else 1) = 1 := fun m => by
    split_ifs with h
    · rw [coordEqC m h, div_self hxc]
    · rfl
  have hcc : (if c ∈ indexInsert r t c then x c / x c else 1) = 1 := by split_ifs <;> simp [hxc]
  simp only [mvPolynomialInProof_483, logValueIdentity_4, logValueIdentity_2, logValueIdentity, logValueEqAeval, hw, hcc,
    if_pos (coordMemIndexInsert_2 hc), if_pos (coordMemIndexInsert hc _), map_mul, map_sum, map_pow,
    aeval_X, aeval_C, mul_one]
  simp only [Finset.sum_mul, Finset.sum_div]
  rw [show ∀ A B C D : L, A - B + C - D = (A - B) + (C - D) by intros; ring, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    have := hj j
    field_simp
    ring

end GroupMapIdProjData
end Corollaries.LogCotangent
