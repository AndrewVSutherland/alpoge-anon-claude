import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.MinFactorialAckCondition

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds

private lemma summableEqAdd {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun k : ℤ => x ^ k.natAbs) ((1 - x)⁻¹ + x * (1 - x)⁻¹) := by
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa using hasSum_geometric_of_lt_one h0 h1
  · refine ((hasSum_geometric_of_lt_one h0 h1).mul_left x).congr_fun fun n => ?_
    have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    simp only [hn, pow_succ']

private lemma expBound_43 {a : ℝ} (ha : 0 ≤ a) (k : ℤ) :
    Real.exp (-(a * (k : ℝ) ^ 2)) ≤ Real.exp (-a) ^ k.natAbs := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hk2Impl : |k| ≤ k ^ 2 := by
    simpa [Int.natCast_natAbs] using Int.natAbs_le_self_sq k
  have hk : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs]
    exact_mod_cast hk2Impl
  nlinarith

private lemma expLeAdd_9 {a : ℝ} (ha : 0 < a) (T : Finset ℤ) :
    ∑ k ∈ T, Real.exp (-(a * (k : ℝ) ^ 2)) ≤ 1 + 2 / a := by
  have hx0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hx1 : Real.exp (-a) < 1 := by
    simpa using Real.exp_lt_exp.mpr (show -a < 0 by linarith)
  have hE : a + 1 ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hE0 : 0 < Real.exp a := Real.exp_pos a
  have hE1 : 0 < Real.exp a - 1 := by linarith
  have hExpIdentity_4 : (1 - Real.exp (-a))⁻¹ + Real.exp (-a) * (1 - Real.exp (-a))⁻¹ =
      1 + 2 / (Real.exp a - 1) := by
    rw [Real.exp_neg]
    field_simp
    ring
  calc ∑ k ∈ T, Real.exp (-(a * (k : ℝ) ^ 2))
      ≤ ∑ k ∈ T, Real.exp (-a) ^ k.natAbs :=
        Finset.sum_le_sum fun k _ => expBound_43 ha.le k
    _ ≤ (1 - Real.exp (-a))⁻¹ + Real.exp (-a) * (1 - Real.exp (-a))⁻¹ :=
        sum_le_hasSum T (fun _ _ => by positivity) (summableEqAdd hx0 hx1)
    _ = 1 + 2 / (Real.exp a - 1) := hExpIdentity_4
    _ ≤ 1 + 2 / a := by gcongr; linarith

private lemma powBoundInProof_1363 {c : ℝ} (hc : 0 < c) :
    1 + 2 / (Real.pi * c ^ 2 / 4) ≤ 1 + 4 / c ^ 2 := by
  have hc2Impl : 0 < c ^ 2 := by positivity
  have hpi : 0 < Real.pi * c ^ 2 / 4 := by positivity
  rw [add_le_add_iff_left, div_le_div_iff₀ hpi hc2Impl]
  nlinarith [Real.pi_gt_three]

theorem unfoldExp_2 : ExpCondition_29 := by
  intro g c hc _
  unfold expInProof_51
  set a := Real.pi * c ^ 2 / 4 with mvPowerSeriesSlice
  have ha : 0 < a := by positivity
  have hB : ∀ T : Finset ℤ, ∑ k ∈ T, Real.exp (-(a * (k : ℝ) ^ 2)) ≤ 1 + 4 / c ^ 2 :=
    fun T => (expLeAdd_9 ha T).trans (powBoundInProof_1363 hc)
  refine Real.tsum_le_of_sum_le (fun n => (Real.exp_pos _).le) fun s => ?_
  set T : Finset ℤ := Finset.univ.biUnion fun i : Fin g => s.image fun n => n i
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin g => T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hn⟩
  have hprodImpl : ∀ n : Fin g → ℤ, Real.exp (-(a * ∑ i, (n i : ℝ) ^ 2)) =
      ∏ i, Real.exp (-(a * (n i : ℝ) ^ 2)) := by
    intro n
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  calc ∑ n ∈ s, Real.exp (-(a * ∑ i, (n i : ℝ) ^ 2))
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin g => T), Real.exp (-(a * ∑ i, (n i : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ = (∑ k ∈ T, Real.exp (-(a * (k : ℝ) ^ 2))) ^ g := by
        simp_rw [hprodImpl]
        exact (Finset.sum_prod_piFinset T fun _ k => Real.exp (-(a * (k : ℝ) ^ 2))).trans
          (by simp)
    _ ≤ (1 + 4 / c ^ 2) ^ g :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (hB T) g

end Arithmetic.AbelianHeights


