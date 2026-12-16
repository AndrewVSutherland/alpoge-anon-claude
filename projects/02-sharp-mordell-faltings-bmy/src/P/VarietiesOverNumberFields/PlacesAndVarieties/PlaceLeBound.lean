module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Variety

@[expose] public section

namespace Arithmetic.CompleteVarieties.ArithmeticCondition_147
open NumberField

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma isIntegralInProof_53 (c : ℤ) : IsIntegral ℤ (c : F) := by
  simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := c)

private lemma isIntegralEqFinitePlace (x : F) : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : F) * x) := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (.of_finite ℚ x)
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  rw [zsmul_eq_mul] at hy
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy
    simpa using hy
  · rw [h] at hy
    simpa using hy.neg

private lemma isIntegralPos_8 (x : F) :
    ∃ K : ℕ, 0 < K ∧ IsIntegral ℤ ((K : F) * x) ∧ ∀ v : InfinitePlace F, v x ≤ K := by
  obtain ⟨D, hD, hDx⟩ := isIntegralEqFinitePlace x
  obtain ⟨M, hM⟩ := exists_nat_ge (∑ v : InfinitePlace F, v x)
  refine ⟨D * (M + 1), Nat.mul_pos hD M.succ_pos, ?_, fun v => ?_⟩
  · have h : ((D * (M + 1) : ℕ) : F) * x = (((M + 1 : ℕ) : ℤ) : F) * ((D : F) * x) := by
      push_cast; ring
    rw [h]
    exact (isIntegralInProof_53 _).mul hDx
  · have h1 : v x ≤ M :=
      (Finset.single_le_sum (fun u _ => apply_nonneg u x) (Finset.mem_univ v)).trans hM
    have h2 : (M : ℝ) ≤ ((D * (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ M).trans (Nat.le_mul_of_pos_left _ hD)
    exact h1.trans h2

private lemma normLeBound_13 {x : F} {K : ℕ} (hK : IsIntegral ℤ ((K : F) * x))
    (hvImpl : ∀ v : InfinitePlace F, v x ≤ K) {N : ℕ+} (hN : K ∣ (N : ℕ)) (w : Place F) :
    w.norm x ≤ w.bound N := by
  obtain ⟨c, hc⟩ := hN
  have hKN : K ≤ (N : ℕ) := Nat.le_of_dvd N.pos ⟨c, hc⟩
  rcases w with v | w
  · refine le_trans ?_ (le_max_left _ _)
    have h : v x ≤ v ((N : ℕ) : F) := by
      rw [InfinitePlace.map_natCast]
      exact (hvImpl v).trans (by exact_mod_cast hKN)
    exact pow_le_pow_left₀ (apply_nonneg v x) h _
  · refine le_trans ?_ (le_max_right _ _)
    show w x ≤ (w ((N : ℕ) : F))⁻¹
    have hNpos : 0 < w ((N : ℕ) : F) := FinitePlace.pos_iff.2 (by exact_mod_cast N.ne_zero)
    have hint : IsIntegral ℤ (((N : ℕ) : F) * x) := by
      have h : ((N : ℕ) : F) * x = (((c : ℕ) : ℤ) : F) * ((K : F) * x) := by
        rw [hc]; push_cast; ring
      rw [h]
      exact (isIntegralInProof_53 _).mul hK
    have h1 : w (((N : ℕ) : F) * x) ≤ 1 := by
      have := FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) (⟨_, hint⟩ : 𝓞 F)
      rwa [FinitePlace.norm_embedding_eq] at this
    rw [map_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hNpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul, mul_one] at h2

theorem placeLeBound {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) :
    ∃ N : ℕ+, ∀ (w : Place F) (i : ι), w.norm (x i) ≤ w.bound N := by
  choose K hK0 hIsIntegralEqBy_14 hKEqPeriodPair using fun i => isIntegralPos_8 (x i)
  have := Fintype.ofFinite ι
  refine ⟨⟨∏ i, K i, Finset.prod_pos fun i _ => hK0 i⟩, fun w i => ?_⟩
  exact normLeBound_13 (N := ⟨∏ i, K i, Finset.prod_pos fun i _ => hK0 i⟩) (hIsIntegralEqBy_14 i) (hKEqPeriodPair i)
    (Finset.dvd_prod_of_mem K (Finset.mem_univ i)) w

end Arithmetic.CompleteVarieties.ArithmeticCondition_147
