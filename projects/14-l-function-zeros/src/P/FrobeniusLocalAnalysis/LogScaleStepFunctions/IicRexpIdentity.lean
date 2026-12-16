module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.LoBlock

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinLSeries.IntervalIntegralFloorMonoTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem iicRexpIdentity (sh : G → ℕ → ℝ) (K₀ : ℕ) {η' l U Z : ℝ} {n : ℕ} (hη : 0 < η') (hl : 0 ≤ l)
    (hLLeU : l ≤ U) (hZImpl : Real.exp l ≤ Z) (F : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (intervalIntegrableInProof : ∀ τ, LiftIndicatorBaseCondition η' (F τ)) :
    iicPrime_2 sh K₀ Z U F F = iicRexp sh K₀ l F := by
  classical
  have hint : ∀ (s : ℝ) (τ σ : G),
      ∫ u in (0 : ℝ)..U, F τ (u - s) * F σ u * Real.exp (-u) =
        ∫ u in (0 : ℝ)..l, F τ (u - s) * F σ u * Real.exp (-u) := by
    intro s τ σ
    rw [intervalIntegral.integral_of_le (hl.trans hLLeU), intervalIntegral.integral_of_le hl]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Set.Ioc_subset_Ioc_right hLLeU) ?_
    intro x hx
    have hLogLeLx : l < x := by
      by_contra h
      exact hx.2 ⟨hx.1.1, not_lt.mp h⟩
    rw [hFs σ x (Or.inr hLogLeLx.le)]
    ring
  have hvan : ∀ (s : ℝ) (τ σ : G), l ≤ s →
      ∫ u in (0 : ℝ)..l, F τ (u - s) * F σ u * Real.exp (-u) = 0 := by
    intro s τ σ hs
    have hz : ∀ u : ℝ, F τ (u - s) * F σ u * Real.exp (-u) = 0 := by
      intro u
      rcases lt_or_ge u l with h | h
      · rw [hFs τ (u - s) (Or.inl (by linarith))]
        ring
      · rw [hFs σ u (Or.inr h)]
        ring
    simp [hz]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℝ, ∀ p j : ℕ, T p j = Real.log p * ∑ c : G, sh c p * ∑ τ : G,
      ∫ u in (0 : ℝ)..l, F τ (u - j * Real.log p) * F (c ^ j * τ) u * Real.exp (-u) :=
    ⟨_, fun _ _ => rfl⟩
  have submoduleMatrix_216 : ∀ p j : ℕ, l ≤ j * Real.log p → T p j = 0 := by
    intro p j h
    have hz : ∀ c τ : G, ∫ u in (0 : ℝ)..l,
        F τ (u - j * Real.log p) * F (c ^ j * τ) u * Real.exp (-u) = 0 :=
      fun c τ => hvan _ _ _ h
    rw [hT]
    simp [hz]
  have hL : iicPrime_2 sh K₀ Z U F F = ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z), T p j := by
    unfold iicPrime_2
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
    simp only [hint]
  have hR : iicRexp sh K₀ l F = ∑ p ∈ Finset.Iic ⌊Real.exp l⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j := by
    unfold iicRexp
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
  rw [hL, hR]
  have differentiableOnEqExp : ∀ p : ℕ, p.Prime → 0 < Real.log p := fun p hp =>
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hAsub : (Finset.Iic ⌊Real.exp l⌋₊).filter (fun p => p.Prime ∧ K₀ < p) ⊆
      (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono hZImpl), hp.2⟩
  have mvPolynomialCastRingHom_6 : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      p ∉ (Finset.Iic ⌊Real.exp l⌋₊).filter (fun p => p.Prime ∧ K₀ < p) →
      ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j = 0 := by
    intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp hp'
    have hlt : ⌊Real.exp l⌋₊ < p := by
      by_contra h
      exact hp' ⟨not_lt.mp h, hp.2⟩
    have hexpImpl : Real.exp l < p := (Nat.floor_lt (Real.exp_pos l).le).mp hlt
    have hlpImpl : l < Real.log p := (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos l])).mpr hexpImpl
    refine Finset.sum_eq_zero fun j hj => submoduleMatrix_216 p j ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    nlinarith [differentiableOnEqExp p hp.2.1]
  have hIicFilter : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      Finset.Icc 1 ⌊l / Real.log p⌋₊ ⊆ (Finset.Icc 1 ⌊Z⌋₊).filter (fun j => (p : ℝ) ^ j ≤ Z) := by
    intro p hp j hj
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    have hpr := hp.2.1
    have hlpImpl := differentiableOnEqExp p hpr
    rw [Finset.mem_Icc] at hj
    have hjl : (j : ℝ) ≤ l / Real.log p :=
      (Nat.cast_le.mpr hj.2).trans (Nat.floor_le (div_nonneg hl hlpImpl.le))
    have hjl' : (j : ℝ) * Real.log p ≤ l := (le_div_iff₀ hlpImpl).mp hjl
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hpowImpl : (p : ℝ) ^ j = Real.exp (j * Real.log p) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hp0 j)]
    have realInProof_45 : (p : ℝ) ^ j ≤ Z := by
      rw [hpowImpl]
      exact (Real.exp_le_exp.mpr hjl').trans hZImpl
    have hjpImpl : j ≤ p ^ j := (Nat.lt_pow_self hpr.one_lt).le
    have hColIdentityEqPow : (j : ℝ) ≤ Z := by
      have : (j : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast hjpImpl
      linarith
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj.1, Nat.le_floor hColIdentityEqPow⟩, realInProof_45⟩
  have hunitInProof_5 : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      ∀ j ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun j => (p : ℝ) ^ j ≤ Z),
      j ∉ Finset.Icc 1 ⌊l / Real.log p⌋₊ → T p j = 0 := by
    intro p hp j hj hj'
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    have hlpImpl := differentiableOnEqExp p hp.2.1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj hj'
    have hlt : ⌊l / Real.log p⌋₊ < j := by
      by_contra h
      exact hj' ⟨hj.1.1, not_lt.mp h⟩
    have h1 : l / Real.log p < j := (Nat.floor_lt (div_nonneg hl hlpImpl.le)).mp hlt
    exact submoduleMatrix_216 p j ((div_lt_iff₀ hlpImpl).mp h1).le
  calc _ = ∑ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
        ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j :=
        Finset.sum_congr rfl fun p hp => (Finset.sum_subset (hIicFilter p hp) (hunitInProof_5 p hp)).symm
    _ = _ := (Finset.sum_subset hAsub mvPolynomialCastRingHom_6).symm

end ArtinLSeries.IntervalIntegralFloorMonoTheory
