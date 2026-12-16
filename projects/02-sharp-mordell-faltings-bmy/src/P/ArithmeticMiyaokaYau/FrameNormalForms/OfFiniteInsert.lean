import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

open Filter IntermediateField
open scoped Pointwise Classical

namespace SingletonOnePowMemPowTheory

theorem adjoinIdentity_9 {K : Type} [Field K] [CharZero K] (s : Set K) :
    adjoin ℚ (insert 1 s) = adjoin ℚ s := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro x (rfl | hx)
    · exact one_mem _
    · exact subset_adjoin _ _ hx
  · exact adjoin.mono _ _ _ (Set.subset_insert _ _)

end SingletonOnePowMemPowTheory

theorem ofFiniteInsert : AlgebraicDualCondition := by
  intro _ halg hLogHeightSucc I U K _ _ _ φ κ _ a hφ ha ι _ c
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  obtain ⟨h1, h2, h3⟩ := hLogHeightSucc I U K φ κ a hφ ha
  set H : Finset K := insert 1 (Finset.univ.image a) with hH
  set S : Finset K := insert 1 (Finset.univ.image c) with hS
  have expInProof_149 : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hS1 : (1 : K) ∈ S := Finset.mem_insert_self _ _
  have hE : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    rw [← SingletonOnePowMemPowTheory.adjoinIdentity_9 (Set.range a)]
    congr 1
    simp [H]
  have hAnalyticOnNhdEqIsOpenBall : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := hE ▸ ha
  obtain ⟨f, n, hf, hdom⟩ := halg K H S expInProof_149 hAnalyticOnNhdEqIsOpenBall
  have hnzH : ∃ s ∈ H, s ≠ 0 := ⟨1, expInProof_149, one_ne_zero⟩
  have hSNeOneNeZero : ∃ s ∈ S, s ≠ 0 := ⟨1, hS1, one_ne_zero⟩
  have sigInProof_9 : ∀ k : ℕ, ∃ s ∈ H ^ k, s ≠ 0 := fun k => ⟨1 ^ k, Finset.pow_mem_pow expInProof_149, by simp⟩
  have hSDistinct_4 : ∃ s ∈ {f} * S, s ≠ 0 :=
    ⟨f * 1, Finset.mul_mem_mul (Finset.mem_singleton_self f) hS1, by simpa using hf⟩
  have hpowImpl : ∀ k : ℕ, ∀ᶠ i in U, mvPowerSeriesDvdDiagonal (φ i) (H ^ k) = k * mvPowerSeriesDvdDiagonal (φ i) H := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h2]; simp
    | succ k ih =>
      filter_upwards [(h1 (H ^ k) H (sigInProof_9 k) hnzH).1, ih] with i hi hik
      rw [pow_succ, hi.2, hik]
      push_cast
      ring
  obtain ⟨C, hC⟩ := (h1 ({f} * S) (H ^ n) hSDistinct_4 (sigInProof_9 n)).2 hdom
  refine ⟨n + |C|, ?_⟩
  filter_upwards [hC, hpowImpl n, (h1 {f} S ⟨f, Finset.mem_singleton_self f, hf⟩ hSNeOneNeZero).1,
    (h1 H H hnzH hnzH).1, h3 κ a, h3 ι c] with i indepInProof_40 hni hfSImpl hH0 hHt hSt
  rw [hfSImpl.2, h2, zero_add, hni, hSt, hHt] at indepInProof_40
  rw [hHt] at hH0
  have h0 := hH0.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [abs_nonneg C, le_abs_self C, mul_nonneg (abs_nonneg C) h0, mul_nonneg hn h0]

end Arithmetic.Parshin.SpecialisationHeights
