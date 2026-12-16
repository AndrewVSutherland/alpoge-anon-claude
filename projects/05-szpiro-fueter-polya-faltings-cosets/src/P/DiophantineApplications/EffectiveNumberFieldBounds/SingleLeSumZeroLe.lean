module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition5

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

private def corollariesInProof_411 (t : ℚ) : ℚ := (t ^ 2 - 1) / (2 * t)

private def euclideanSpace_7 (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  if i = 2 then !₂[0, 1] else !₂[(corollariesInProof_411 ((i : ℕ) + 1) : ℝ), 0]

private theorem distEqSub_6 (a b : ℚ) :
    dist (!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[(b : ℝ), 0] = ((|a - b| : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq, sq_abs]
  push_cast
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private theorem distEqPow_11 {t : ℚ} (ht : 0 < t) :
    dist (!₂[(corollariesInProof_411 t : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] =
      (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by
  have hpos : (0 : ℝ) ≤ (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by exact_mod_cast by positivity
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq hpos]
  congr 1
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, corollariesInProof_411]
  push_cast
  field_simp
  ring

private theorem sEqT_11 {s t : ℚ} (hs : 0 < s) (ht : 0 < t)
    (h : corollariesInProof_411 s = corollariesInProof_411 t) : s = t := by
  rw [corollariesInProof_411, corollariesInProof_411, div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : (s - t) * (s * t + 1) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.1 h' with h₀ | h₀
  · exact sub_eq_zero.1 h₀
  · nlinarith [mul_pos hs ht]

private theorem distEqQ (i j : Fin 20) :
    ∃ q : ℚ, dist (euclideanSpace_7 i) (euclideanSpace_7 j) = q := by
  have hpos : ∀ k : Fin 20, (0 : ℚ) < (k : ℕ) + 1 := fun k ↦ by positivity
  unfold euclideanSpace_7
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨_, by rw [dist_comm, distEqPow_11 (hpos j)]⟩
  · exact ⟨_, distEqPow_11 (hpos i)⟩
  · exact ⟨_, distEqSub_6 _ _⟩

private theorem injectiveEuclideanSpace : Function.Injective euclideanSpace_7 := by
  intro i j h
  unfold euclideanSpace_7 at h
  split_ifs at h with hi hj hj
  · rw [hi, hj]
  · simpa using congrArg (· 1) h
  · simpa using congrArg (· 1) h
  · have h₀ : corollariesInProof_411 ((i : ℕ) + 1) = corollariesInProof_411 ((j : ℕ) + 1) := by
      exact_mod_cast by simpa using congrArg (· 0) h
    have := sEqT_11 (by positivity) (by positivity) h₀
    exact Fin.ext (by exact_mod_cast add_right_cancel this)

private theorem notCollinearEuclideanSpace :
    ¬ Collinear ℝ {euclideanSpace_7 0, euclideanSpace_7 1, euclideanSpace_7 2} := by
  rw [collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, hvImpl⟩
  obtain ⟨r, hr⟩ := hvImpl _ (by simp : euclideanSpace_7 1 ∈ _)
  obtain ⟨s, hs⟩ := hvImpl _ (by simp : euclideanSpace_7 2 ∈ _)
  have h₀ : r * v 0 = 3 / 4 := by
    have h := congrArg (· 0) hr
    norm_num [euclideanSpace_7, corollariesInProof_411] at h
    linarith
  have h₁ : r * v 1 = 0 := by simpa [euclideanSpace_7] using (congrArg (· 1) hr).symm
  have h₂ : s * v 1 = 1 := by simpa [euclideanSpace_7] using (congrArg (· 1) hs).symm
  rcases mul_eq_zero.1 h₁ with h | h
  · norm_num [h] at h₀
  · norm_num [h] at h₂

theorem singleLeSumZeroLe : CorollariesCondition_293 := by
  choose d hd using distEqQ
  have hle : ∀ (f : Fin 20 → Fin 20 → ℕ) i j, f i j ≤ ∑ i, ∑ j, f i j := fun f i j ↦
    (Finset.single_le_sum (f := f i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
  refine ⟨∑ i, ∑ j, ((d i j).num.natAbs + (d i j).den), Set.range euclideanSpace_7, euclideanSpace_7,
    ?_, ⟨injectiveEuclideanSpace, fun i ↦ ⟨i, rfl⟩, fun i j ↦ ⟨d i j, ?_, hd i j⟩⟩,
    notCollinearEuclideanSpace⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨d i j, hd i j⟩
  · have := hle (fun i j ↦ (d i j).num.natAbs + (d i j).den) i j
    exact ⟨(Nat.le_add_right _ _).trans this, (Nat.le_add_left _ _).trans this⟩

end Corollaries.EffectiveNumberFieldBounds
