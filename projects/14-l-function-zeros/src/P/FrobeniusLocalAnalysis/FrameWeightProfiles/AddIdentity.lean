module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : LocalResolutionData L)

private theorem valueNonneg_309 (j : ℕ) : 0 ≤ E.expInProof_12 j := by
  unfold expInProof_12
  have := E.g.hValuePos
  positivity

private theorem unfoldExpLe (j : ℕ) : E.g.β ≤ E.expInProof_12 j := by
  unfold expInProof_12
  have hb := E.g.hValuePos
  have hη := E.g.hValuePos_2
  have h1 : 1 ≤ Real.exp (j * E.N₁ * E.g.η) := Real.one_le_exp (by positivity)
  nlinarith

private theorem unfoldGcongrLe_7 {i j : ℕ} (h : i ≤ j) : E.expInProof_12 i ≤ E.expInProof_12 j := by
  unfold expInProof_12
  have hb := E.g.hValuePos
  have hη := E.g.hValuePos_2
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr

private theorem mBoundLe : (5 : ℝ) ≤ E.P := by
  have := E.mBound
  exact_mod_cast this

private theorem addEqMul_58 (j : ℕ) : E.expInProof_12 (j + E.m₁) = E.P * E.expInProof_12 j := by
  unfold expInProof_12
  have hP : (0 : ℝ) < E.P := by linarith [mBoundLe E]
  push_cast
  rw [show ((j : ℝ) + E.m₁) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + E.N₁ * E.m₁ * E.g.η by ring, Real.exp_add,
    E.cellInProof, Real.exp_log hP]
  ring

private theorem subStrictBound_14 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) :
    V.2 < E.intermediateFieldAlgebraicClosure ∧ E.intermediateFieldAlgebraicClosure - 1 - V.2 < E.m₁ := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
  have hx2 : x.2 < E.intermediateFieldAlgebraicClosure := Finset.mem_range.1 (Finset.mem_product.1 hx).2
  have hm : 0 < E.m₁ := E.hOneBound_2
  have h1 := Nat.div_add_mod (E.intermediateFieldAlgebraicClosure - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.intermediateFieldAlgebraicClosure - 1 - x.2) hm
  simp only [logInProof_8]
  rw [mul_comm] at h1
  generalize (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁ = M at h1 ⊢
  omega

private theorem mulBoundInProof_337 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.artinLSeriesLocalResolutionData_10 V) : k * E.m₁ ≤ V.2 := by
  unfold artinLSeriesLocalResolutionData_10 at hk
  exact (Nat.le_div_iff_mul_le E.hOneBound_2).1 (by omega)

private theorem kIdentity_14 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) {k : ℕ}
    (hk : k < E.artinLSeriesLocalResolutionData_10 V) : E.artinLSeriesLocalResolutionData_6 (E.iteratedPreimageCoord V k).2 = k := by
  obtain ⟨hV2, hVr⟩ := subStrictBound_14 E hV
  have injRingHom := mulBoundInProof_337 E hk
  have hm : 0 < E.m₁ := E.hOneBound_2
  simp only [artinLSeriesLocalResolutionData_6, iteratedPreimageCoord]
  have e : E.intermediateFieldAlgebraicClosure - 1 - (V.2 - k * E.m₁) = (E.intermediateFieldAlgebraicClosure - 1 - V.2) + k * E.m₁ := by
    generalize k * E.m₁ = M at injRingHom ⊢
    omega
  rw [e, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hVr, zero_add]

private theorem localBound_2 (f : ℕ → ℕ) {h j : ℕ} (hj : j < LocalImpl.StarCondition.rangeInProof_59 f h) :
    ∃ i < h, LocalImpl.StarCondition.rangeInProof_59 f i ≤ j ∧ j < LocalImpl.StarCondition.rangeInProof_59 f (i + 1) := by
  induction h with
  | zero => simp [LocalImpl.StarCondition.rangeInProof_59] at hj
  | succ h ih =>
    by_cases hlt : j < LocalImpl.StarCondition.rangeInProof_59 f h
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨h, by omega, by omega, hj⟩

private theorem valueNonnegDivLeSelfLe (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) :
    E.expInProof_12 (E.iteratedPreimageCoord V k).2 / E.P ≤ E.expInProof_68 f V k ∧
      E.expInProof_68 f V k ≤ E.expInProof_12 (E.iteratedPreimageCoord V k).2 := by
  have hP : (1 : ℝ) ≤ E.P := by linarith [mBoundLe E]
  have h0 := valueNonneg_309 E (E.iteratedPreimageCoord V k).2
  have hd : E.expInProof_12 (E.iteratedPreimageCoord V k).2 / E.P ≤ E.expInProof_12 (E.iteratedPreimageCoord V k).2 := div_le_self h0 hP
  unfold expInProof_68
  split_ifs
  · exact ⟨le_rfl, hd⟩
  · exact ⟨hd, le_rfl⟩

theorem logIdentity_97 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) {k : ℕ} (hk : k < E.artinLSeriesLocalResolutionData_10 V) :
    E.logInProof_8 (E.iteratedPreimageCoord V k) = V ∧ (E.iteratedPreimageCoord V k).2 < E.intermediateFieldAlgebraicClosure := by
  obtain ⟨hV2, -⟩ := subStrictBound_14 E hV
  have injRingHom := mulBoundInProof_337 E hk
  have hn := kIdentity_14 E hV hk
  refine ⟨?_, ?_⟩
  · change (E.frameInProof⁻¹ ^ E.artinLSeriesLocalResolutionData_6 (E.iteratedPreimageCoord V k).2 * (E.iteratedPreimageCoord V k).1,
      (E.iteratedPreimageCoord V k).2 + E.artinLSeriesLocalResolutionData_6 (E.iteratedPreimageCoord V k).2 * E.m₁) = V
    rw [hn]
    simp only [iteratedPreimageCoord]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, inv_mul_cancel_left]
    · exact Nat.sub_add_cancel injRingHom
  · simp only [iteratedPreimageCoord]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hV2

theorem logIdentity_59 (x : (L ≃ₐ[ℚ] L) × ℕ) (hx : x.2 < E.intermediateFieldAlgebraicClosure) :
    E.iteratedPreimageCoord (E.logInProof_8 x) (E.artinLSeriesLocalResolutionData_6 x.2) = x ∧ E.artinLSeriesLocalResolutionData_6 x.2 < E.artinLSeriesLocalResolutionData_10 (E.logInProof_8 x) := by
  have hm : 0 < E.m₁ := E.hOneBound_2
  refine ⟨?_, ?_⟩
  · simp only [iteratedPreimageCoord, logInProof_8, artinLSeriesLocalResolutionData_6]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, mul_inv_cancel_left]
    · exact Nat.add_sub_cancel _ _
  · simp only [artinLSeriesLocalResolutionData_10, logInProof_8, artinLSeriesLocalResolutionData_6]
    rw [Nat.add_mul_div_right _ _ hm]
    generalize x.2 / E.m₁ = A
    generalize (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ = B
    omega

theorem localIdentity (f : MvPolynomialSubringCondition L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) :
    LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) (E.artinLSeriesLocalResolutionData_10 V) = E.univRange f V := by
  unfold LocalImpl.StarCondition.rangeInProof_59 univRange
  refine Finset.sum_nbij' (E.iteratedPreimageCoord V) (fun x => E.artinLSeriesLocalResolutionData_6 x.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k < E.artinLSeriesLocalResolutionData_10 V := Finset.mem_range.1 hk
    obtain ⟨h1, h2⟩ := logIdentity_97 E hV hk'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨h2, h1⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (logIdentity_59 E x hx.1).2
    rw [hx.2] at h
    exact Finset.mem_range.2 h
  · intro k hk
    exact kIdentity_14 E hV (Finset.mem_range.1 hk)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (logIdentity_59 E x hx.1).1
    rw [hx.2] at h
    exact h
  · intro k hk
    simp only [artinLSeriesLocalResolutionData_9, if_pos (Finset.mem_range.1 hk)]

theorem valueNonneg_275 (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : 0 ≤ E.expInProof_68 f V k := by
  exact le_trans (div_nonneg (valueNonneg_309 E _) (Nat.cast_nonneg _)) (valueNonnegDivLeSelfLe E f V k).1

theorem hkmMulBoundLe (f : MvPolynomialSubringCondition L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) {k k' : ℕ} (hkkImpl : k ≤ k')
    (hk' : k' < E.artinLSeriesLocalResolutionData_10 V) : E.expInProof_68 f V k' ≤ E.expInProof_68 f V k := by
  have hP : (0 : ℝ) < E.P := by linarith [mBoundLe E]
  have hkm' := mulBoundInProof_337 E hk'
  have hkk' : k * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ hkkImpl
  have hle : E.expInProof_12 (E.iteratedPreimageCoord V k').2 ≤ E.expInProof_12 (E.iteratedPreimageCoord V k).2 :=
    unfoldGcongrLe_7 E (Nat.sub_le_sub_left hkk' _)
  unfold expInProof_68
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right hle hP.le
  · exact absurd (fun k'' hk'' => h1 k'' (lt_of_lt_of_le hk'' hkkImpl)) h2
  · have hlt : k < k' := by
      rcases lt_or_eq_of_le hkkImpl with h | h
      · exact h
      · subst h
        exact absurd h2 h1
    have hk1Impl : (k + 1) * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at hk1Impl
    simp only [iteratedPreimageCoord]
    have e1 : V.2 - k * E.m₁ = (V.2 - k * E.m₁ - E.m₁) + E.m₁ := by
      generalize k * E.m₁ = M at hk1Impl hkk' ⊢
      generalize k' * E.m₁ = M' at hk1Impl hkk' hkm' ⊢
      omega
    have e2 : V.2 - k' * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
      generalize k * E.m₁ = M at hk1Impl hkk' ⊢
      generalize k' * E.m₁ = M' at hk1Impl hkk' hkm' ⊢
      omega
    rw [e1, addEqMul_58, le_div_iff₀ hP]
    have := unfoldGcongrLe_7 E e2
    nlinarith
  · exact hle

theorem valueEqZero_299 (f : MvPolynomialSubringCondition L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) {j : ℕ}
    (hj : E.univRange f V ≤ j) : E.localStarCondition f V j = 0 := by
  unfold localStarCondition
  apply LocalImpl.StarCondition.matrixGtEqZero
  rw [localIdentity E f hV]
  exact hj

theorem antitoneBound (f : MvPolynomialSubringCondition L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) :
    Antitone (E.localStarCondition f V) ∧ ∀ j, 0 ≤ E.localStarCondition f V j := by
  have hμ : ∀ i < E.artinLSeriesLocalResolutionData_10 V, 0 ≤ E.expInProof_68 f V i := fun i _ => valueNonneg_275 E f V i
  exact ⟨LocalImpl.StarCondition.antitoneMatrixGt hμ, fun j => LocalImpl.StarCondition.matrixGtNonneg hμ j⟩

theorem addLeSub_2 (f : MvPolynomialSubringCondition L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.intermediateFieldAlgebraicClosure) (hPdimT : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) (j : ℕ) :
    (E.localStarCondition f V j - E.localStarCondition f V (j + 1) = 0 ∨
        E.g.β / E.sc.T ≤ E.localStarCondition f V j - E.localStarCondition f V (j + 1)) ∧
      E.localStarCondition f V j - E.localStarCondition f V (j + 1) ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) := by
  have ncardInProof_6 := mBoundLe E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.hValuePos
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have hlow0 := valueNonneg_309 E (E.intermediateFieldAlgebraicClosure - E.m₁)
  unfold localStarCondition
  by_cases hj : LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) (E.artinLSeriesLocalResolutionData_10 V) ≤ j
  · rw [LocalImpl.StarCondition.matrixGtEqZero hj, LocalImpl.StarCondition.matrixGtEqZero (le_trans hj (Nat.le_succ j))]
    exact ⟨Or.inl (by ring), by linarith⟩
  · push_neg at hj
    obtain ⟨i, hi, h1, h2⟩ := localBound_2 (E.artinLSeriesLocalResolutionData_9 f V) hj
    rw [LocalImpl.StarCondition.matrixGtIdentity_6 hi h1 h2]
    have hdi : E.artinLSeriesLocalResolutionData_9 f V i ≠ 0 := by
      rw [LocalImpl.StarCondition.rangeIdentity_119] at h2
      omega
    have hfi : f (E.iteratedPreimageCoord V i).1 (E.iteratedPreimageCoord V i).2 ≠ 0 := by
      simpa only [artinLSeriesLocalResolutionData_9, if_pos hi] using hdi
    have hbelow := hf _ _ hfi
    obtain ⟨hs1, hs2Impl⟩ := valueNonnegDivLeSelfLe E f V i
    refine ⟨Or.inr ?_, ?_⟩
    · have hbl := unfoldExpLe E (E.iteratedPreimageCoord V i).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.expInProof_12 (E.iteratedPreimageCoord V i).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    · exact hs2Impl.trans (unfoldGcongrLe_7 E (by omega))

theorem mulBoundInProof_46 {ι : Type} [Fintype ι] {f : ι → MvPolynomialSubringCondition L} {n m F : ℕ} {Λ : ℝ}
    (h : E.NLeMDepthLeDisjointNLeMData f n m F Λ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) (j : ℕ) :
    E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V j ≤ F * Λ / E.P := by
  have ncardInProof_6 := mBoundLe E
  have hP : (0 : ℝ) < E.P := by linarith
  have hΛ := h.hValueNonneg_13
  have hupImpl : ∀ k < E.artinLSeriesLocalResolutionData_10 V, E.artinLSeriesLocalResolutionData_9 (artinLSeriesLocalResolutionData_3 f) V k ≠ 0 →
      E.expInProof_12 ((E.iteratedPreimageCoord V k).2 + 1) ≤ Λ := by
    intro k hk hdk
    have hsum : ∑ a, f a (E.iteratedPreimageCoord V k).1 (E.iteratedPreimageCoord V k).2 ≠ 0 := by
      simpa only [artinLSeriesLocalResolutionData_9, if_pos hk, artinLSeriesLocalResolutionData_3] using hdk
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact h.sqrtLePow_6 a _ _ ha
  have hpiece : ∀ i < E.artinLSeriesLocalResolutionData_10 V, E.artinLSeriesLocalResolutionData_9 (artinLSeriesLocalResolutionData_3 f) V i ≠ 0 → E.expInProof_68 (artinLSeriesLocalResolutionData_3 f) V i ≤ Λ / E.P := by
    intro i hi hdi
    unfold expInProof_68
    split_ifs with hOneBound_24
    · exact div_le_div_of_nonneg_right ((unfoldGcongrLe_7 E (Nat.le_succ _)).trans (hupImpl i hi hdi)) hP.le
    · push_neg at hOneBound_24
      obtain ⟨k, hk, hdk⟩ := hOneBound_24
      have injRingHom := mulBoundInProof_337 E hi
      have hk1Impl : (k + 1) * E.m₁ ≤ i * E.m₁ := Nat.mul_le_mul_right _ hk
      rw [add_mul, one_mul] at hk1Impl
      have hk' := hupImpl k (lt_trans hk hi) hdk
      simp only [iteratedPreimageCoord] at hk' ⊢
      have e1 : E.expInProof_12 (V.2 - k * E.m₁) = E.P * E.expInProof_12 (V.2 - k * E.m₁ - E.m₁) := by
        rw [← addEqMul_58]
        congr 1
        generalize k * E.m₁ = M at hk1Impl ⊢
        generalize i * E.m₁ = M' at hk1Impl injRingHom ⊢
        omega
      have e2 : V.2 - i * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
        generalize k * E.m₁ = M at hk1Impl ⊢
        generalize i * E.m₁ = M' at hk1Impl injRingHom ⊢
        omega
      have h3 := unfoldGcongrLe_7 E e2
      have h4 := unfoldGcongrLe_7 E (Nat.le_succ (V.2 - k * E.m₁))
      rw [le_div_iff₀ hP]
      nlinarith
  calc E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V j ≤ E.localStarCondition (artinLSeriesLocalResolutionData_3 f) V 0 :=
        (antitoneBound E (artinLSeriesLocalResolutionData_3 f) hV).1 (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V), (E.artinLSeriesLocalResolutionData_9 (artinLSeriesLocalResolutionData_3 f) V i : ℝ) * E.expInProof_68 (artinLSeriesLocalResolutionData_3 f) V i := by
        unfold localStarCondition
        exact LocalImpl.StarCondition.matrixGtIdentity_2
    _ ≤ ∑ i ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V), (E.artinLSeriesLocalResolutionData_9 (artinLSeriesLocalResolutionData_3 f) V i : ℝ) * (Λ / E.P) := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hd : E.artinLSeriesLocalResolutionData_9 (artinLSeriesLocalResolutionData_3 f) V i = 0
        · simp [hd]
        · exact mul_le_mul_of_nonneg_left (hpiece i (Finset.mem_range.1 hi) hd) (Nat.cast_nonneg _)
    _ = (E.univRange (artinLSeriesLocalResolutionData_3 f) V : ℝ) * (Λ / E.P) := by
        rw [← Finset.sum_mul, ← localIdentity E (artinLSeriesLocalResolutionData_3 f) hV]
        unfold LocalImpl.StarCondition.rangeInProof_59
        push_cast
        rfl
    _ ≤ F * (Λ / E.P) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.flatLeM V) (div_nonneg hΛ hP.le)
    _ = F * Λ / E.P := by ring

theorem addIdentity_373 (f : MvPolynomialSubringCondition L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.intermediateFieldAlgebraicClosure) (hPdimT : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) {k : ℕ} (hk : k < E.artinLSeriesLocalResolutionData_10 V) (hfkImpl : E.artinLSeriesLocalResolutionData_9 f V k ≠ 0) :
    (∀ j, E.localStarCondition_2 f V k j ≤ E.localStarCondition f V j) ∧ (∀ j, E.univRange f V ≤ j → E.localStarCondition_2 f V k j = 0) ∧
      ∀ j, E.localStarCondition_2 f V k j - E.localStarCondition_2 f V k (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ E.localStarCondition_2 f V k j - E.localStarCondition_2 f V k (j + 1) ∧
          E.localStarCondition_2 f V k j - E.localStarCondition_2 f V k (j + 1) ≤ E.expInProof_12 (E.iteratedPreimageCoord V k).2) := by
  have ncardInProof_6 := mBoundLe E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.hValuePos
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have hμ : ∀ i < E.artinLSeriesLocalResolutionData_10 V, 0 ≤ E.expInProof_68 f V i := fun i _ => valueNonneg_275 E f V i
  have hanti : ∀ i k, i ≤ k → k < E.artinLSeriesLocalResolutionData_10 V → E.expInProof_68 f V k ≤ E.expInProof_68 f V i :=
    fun i k hik hk => hkmMulBoundLe E f hV hik hk
  have hle : ∀ j, E.localStarCondition_2 f V k j ≤ E.localStarCondition f V j := fun j =>
    (LocalImpl.StarCondition.maxDropLeTangent (hμ k hk) j).trans (LocalImpl.StarCondition.tangentLeMatrixGt hμ hanti hk j)
  refine ⟨hle, fun j hj => ?_, fun j => ?_⟩
  · have h1 := hle j
    rw [valueEqZero_299 E f hV hj] at h1
    have h0 : 0 ≤ E.localStarCondition_2 f V k j := le_max_left _ _
    linarith
  · have ht : 0 < E.g.β / E.sc.T := div_pos hb hT
    obtain ⟨hs1, hs2Impl⟩ := valueNonnegDivLeSelfLe E f V k
    have htμ : E.g.β / E.sc.T ≤ E.expInProof_68 f V k := by
      have hbl := unfoldExpLe E (E.iteratedPreimageCoord V k).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.expInProof_12 (E.iteratedPreimageCoord V k).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    rcases LocalImpl.StarCondition.maxDropIdentity hμ ht hk htμ j with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2.trans hs2Impl⟩

end ArtinLSeries.LocalResolutionData

end
