module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.LimTendstoAtTopAntiData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {σ X : Type} [DecidableEq σ] [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

def zMemRange (s : Finset σ) (u : σ → X) (A : Finset σ) : X :=
  boxSum s fun j => if j ∈ A then u j else 0

theorem foldrEqZ (l : List σ) (v : σ → X) (z : X) (hvImpl : ∀ j ∈ l, v j = 0) :
    (l.map v).foldr (· ⊞₂ ·) z = z := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [hvImpl a List.mem_cons_self, ih fun j hj => hvImpl j (List.mem_cons_of_mem a hj), xIdentity]

theorem toListIdentity (s : Finset σ) (u : σ → X) (n : ℕ) :
    zMemRange s u (s.toList.drop n).toFinset = ((s.toList.drop n).map u).foldr (· ⊞₂ ·) 0 := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : List.Disjoint (s.toList.take n) (s.toList.drop n) := List.disjoint_take_drop hnd le_rfl
  unfold zMemRange boxSum
  conv_lhs => rw [← List.take_append_drop n s.toList]
  rw [List.map_append, List.foldr_append, foldrEqZ]
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_toFinset.2 hj]
  · intro j hj
    have : j ∉ s.toList.drop n := fun h => hdis hj h
    simp [List.mem_toFinset, this]

theorem toListNodup (s : Finset σ) (Q : Finset σ → Prop) (h0 : Q ∅)
    (hstepImpl : ∀ (A : Finset σ) (k : σ), A ⊆ s → k ∈ s → k ∉ A →
      (∀ (Y : Type) [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] (u : σ → Y),
        zMemRange s u (insert k A) = u k ⊞₂ zMemRange s u A) →
      Q A → Q (insert k A)) : Q s := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have key : ∀ m n : ℕ, n + m = s.toList.length → Q (s.toList.drop n).toFinset := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [Nat.add_zero] at hn
      subst hn
      rw [List.drop_length, List.toFinset_nil]
      exact h0
    | succ m ih =>
      intro n hn
      have hlt : n < s.toList.length := by omega
      have hd : s.toList.drop n = s.toList[n] :: s.toList.drop (n + 1) := List.drop_eq_getElem_cons hlt
      have hToListEqSublist : (s.toList.drop n).Nodup := hnd.sublist (List.drop_sublist _ _)
      rw [hd] at hToListEqSublist
      have hk : s.toList[n] ∉ (s.toList.drop (n + 1)).toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.1 hToListEqSublist).1
      have hsub : (s.toList.drop (n + 1)).toFinset ⊆ s := by
        intro j hj
        rw [List.mem_toFinset] at hj
        exact Finset.mem_toList.1 (List.mem_of_mem_drop hj)
      have mulIdentity_8 : s.toList[n] ∈ s := Finset.mem_toList.1 (List.getElem_mem hlt)
      have hinsImpl : (s.toList.drop n).toFinset = insert s.toList[n] (s.toList.drop (n + 1)).toFinset := by
        rw [hd, List.toFinset_cons]
      rw [hinsImpl]
      refine hstepImpl _ _ hsub mulIdentity_8 hk (fun Y _ _ _ u => ?_) (ih (n + 1) (by omega))
      rw [← hinsImpl, toListIdentity, toListIdentity, hd, List.map_cons, List.foldr_cons]
  have := key s.toList.length 0 (by omega)
  simpa using this

theorem depEqValuationDistinct (s : Finset σ) (u : σ → X) : zMemRange s u ∅ = 0 := by
  unfold zMemRange boxSum
  exact foldrEqZ _ _ _ fun j _ => by simp

theorem spanIdentity_87 (s : Finset σ) (u : σ → X) : zMemRange s u s = boxSum s u := by
  unfold zMemRange
  exact spanIdentity fun i hi => by simp [hi]

theorem matrixBound_30 (s : Finset σ) (u : σ → X) (z : X) : ∑ j ∈ s, conePairing z (u j) ≤ conePairing z (boxSum s u) := by
  rw [← spanIdentity_87 s u]
  refine toListNodup s (fun A => ∑ j ∈ A, conePairing z (u j) ≤ conePairing z (zMemRange s u A)) ?_ ?_
  · simp [depEqValuationDistinct]
  · intro A k _ _ hkA hidImpl hQ
    show ∑ j ∈ insert k A, conePairing z (u j) ≤ conePairing z (zMemRange s u (insert k A))
    rw [Finset.sum_insert hkA, hidImpl X u]
    linarith [matrixBound z (u k) (zMemRange s u A)]

theorem distBound_44 (s : Finset σ) (u v : σ → X) :
    dist (boxSum s u) (boxSum s v) ≤ ∑ j ∈ s, dist (u j) (v j) := by
  rw [← spanIdentity_87 s u, ← spanIdentity_87 s v]
  refine toListNodup s (fun A => dist (zMemRange s u A) (zMemRange s v A) ≤ ∑ j ∈ A, dist (u j) (v j)) ?_ ?_
  · simp [depEqValuationDistinct]
  · intro A k _ _ hkA hidImpl hQ
    show dist (zMemRange s u (insert k A)) (zMemRange s v (insert k A)) ≤ ∑ j ∈ insert k A, dist (u j) (v j)
    rw [Finset.sum_insert hkA, hidImpl X u, hidImpl X v]
    linarith [distBound (u k) (zMemRange s u A) (v k) (zMemRange s v A)]

end ArtinLSeries.LocalResolutionData.LimTendstoAtTopAntiData

end
