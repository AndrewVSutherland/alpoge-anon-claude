import P.ArithmeticMiyaokaYau.SmoothCurveCharts.ValuationCondition

noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
namespace submoduleSpanInProof_8
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem mulEqSum_18 {n : ℕ} (A B : Matrix (Fin n) (Fin n) E) (s : Fin n → K) :
    mvPolynomialIffEval (A * B) s = fun i => ∑ k, A i k • mvPolynomialIffEval B s k := by
  funext i
  simp only [mvPolynomialIffEval, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem matrixIdentity_1226 {n : ℕ} (i0 : Fin n) (w : Fin n → E) :
    ((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w).det = w i0 := by
  have h : (∑ k, w k • (1 : Matrix (Fin n) (Fin n) E) k) = w := by
    funext j; simp [Finset.sum_apply, Matrix.one_apply]
  have := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) E) i0 w
  rw [h, Matrix.det_one, smul_eq_mul, mul_one] at this
  exact this

theorem matrixEqUpdate_6 {n : ℕ} (constantZeroImpl : Matrix (Fin n) (Fin n) E) (s : Fin n → K) (i0 : Fin n) (w : Fin n → E)
    (m : K) (hm : ∑ k, w k • mvPolynomialIffEval constantZeroImpl s k = m) :
    mvPolynomialIffEval (((1 : Matrix (Fin n) (Fin n) E).updateRow i0 w) * constantZeroImpl) s = Function.update (mvPolynomialIffEval constantZeroImpl s) i0 m := by
  rw [mulEqSum_18]
  funext i
  by_cases hi : i = i0
  · rw [hi]; simp [Matrix.updateRow_self, hm]
  · simp [Matrix.one_apply, hi]

theorem valuationConditionEqFinitePlace (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (s : Fin n → K) (M0 : Submodule (𝓞 E) K) (m : K)
    (hm : m ∉ M0) (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) (constantZeroImpl : Matrix (Fin n) (Fin n) E)
    (h0 : ValuationCondition (FinitePlace.mk P) M0 s constantZeroImpl) :
    ∃ B, ValuationCondition (FinitePlace.mk P) (M0 ⊔ Submodule.span (𝓞 E) {m}) s B ∧
      FinitePlace.mk P B.det = FinitePlace.mk P constantZeroImpl.det * Ideal.absNorm P.asIdeal := by
  have hBlockSizeEqLeTrans := mNotMemSubmodule P M0 m hm hP
  obtain ⟨π, hPMembership, hValuationLtOne⟩ := asIdealEqIdeal P
  set v := FinitePlace.mk P with hvdef
  set p : E := algebraMap (𝓞 E) E π with hp
  have hN : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm P
    exact_mod_cast (zero_lt_one.trans this)
  have hp0 : p ≠ 0 := by
    intro h; rw [h, map_zero] at hValuationLtOne; exact (inv_pos.mpr hN).ne' hValuationLtOne.symm
  have h2 : p • m ∈ Submodule.span (tailGt v) (Set.range (mvPolynomialIffEval constantZeroImpl s)) := by
    rw [h0.2, ← algebraMapIdentity_92]; exact Submodule.subset_span (hP π hPMembership)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h2
  set c' : Fin n → E := fun i => (c i : E) with algebraMapInProof_190
  have hc' : ∑ i, c' i • mvPolynomialIffEval constantZeroImpl s i = p • m := by
    rw [← hc]; simp only [algebraMapInProof_190, algebraMapSmulEq]
  have hcvImpl : ∀ i, v (c' i) ≤ 1 := fun i => (valuationSubringAtPrimeEqValuation.tailGtIffFrame v _).mp (c i).2
  have mapMatrixEqMul : ∑ i, (c' i / p) • mvPolynomialIffEval constantZeroImpl s i = m := by
    have e : ∀ i, (c' i / p) • mvPolynomialIffEval constantZeroImpl s i = p⁻¹ • (c' i • mvPolynomialIffEval constantZeroImpl s i) := fun i => by
      rw [div_eq_inv_mul, mul_smul]
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.smul_sum, hc', smul_smul, inv_mul_cancel₀ hp0, one_smul]
  obtain ⟨i0, hi0Impl⟩ : ∃ i0, v (c' i0) = 1 := by
    by_contra hno
    apply hBlockSizeEqLeTrans
    rw [← h0.2, ← mapMatrixEqMul]
    refine Submodule.sum_mem _ fun i _ => submoduleMembership_6 ?_ (Submodule.subset_span ⟨i, rfl⟩)
    rw [valuationSubringAtPrimeEqValuation.tailGtIffFrame, map_div₀, hValuationLtOne, div_inv_eq_mul]
    have hlt : v (c' i) < 1 := lt_of_le_of_ne (hcvImpl i) (fun h => hno ⟨i, h⟩)
    have := finitePlaceLeIdeal P hlt
    calc v (c' i) * (Ideal.absNorm P.asIdeal : ℝ)
        ≤ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ * Ideal.absNorm P.asIdeal :=
          mul_le_mul_of_nonneg_right this hN.le
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hc0 : c' i0 ≠ 0 := fun h => by rw [h, map_zero] at hi0Impl; exact zero_ne_one hi0Impl
  refine ⟨(1 : Matrix (Fin n) (Fin n) E).updateRow i0 (fun i => c' i / p) * constantZeroImpl, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_mul, matrixIdentity_1226]
    exact mul_ne_zero (div_ne_zero hc0 hp0) h0.1
  · rw [matrixEqUpdate_6 constantZeroImpl s i0 _ m mapMatrixEqMul]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i0
      · rw [hi, Function.update_self]
        exact Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m))
      · have hri : Function.update (mvPolynomialIffEval constantZeroImpl s) i0 m i = mvPolynomialIffEval constantZeroImpl s i := by simp [hi]
        rw [hri]
        have : mvPolynomialIffEval constantZeroImpl s i ∈ Submodule.span (tailGt v) (M0 : Set K) := by
          rw [← h0.2]; exact Submodule.subset_span ⟨i, rfl⟩
        exact Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left)                 this
    · set S := Submodule.span (tailGt v) (Set.range (Function.update (mvPolynomialIffEval constantZeroImpl s) i0 m)) with hS
      have hmSImpl : m ∈ S := Submodule.subset_span ⟨i0, by simp⟩
      have hConstantZeroIdentity : ∀ i, i ≠ i0 → mvPolynomialIffEval constantZeroImpl s i ∈ S := fun i hi =>
        Submodule.subset_span ⟨i, by simp [hi]⟩
      have hsplit : c' i0 • mvPolynomialIffEval constantZeroImpl s i0 + ∑ k ∈ Finset.univ.erase i0, c' k • mvPolynomialIffEval constantZeroImpl s k = p • m := by
        rw [← hc']; exact Finset.add_sum_erase Finset.univ (fun k => c' k • mvPolynomialIffEval constantZeroImpl s k) (Finset.mem_univ i0)
      have e : mvPolynomialIffEval constantZeroImpl s i0 = (c' i0)⁻¹ • (p • m - ∑ k ∈ Finset.univ.erase i0, c' k • mvPolynomialIffEval constantZeroImpl s k) := by
        rw [← hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have hr0 : mvPolynomialIffEval constantZeroImpl s i0 ∈ S := by
        rw [e]
        refine submoduleMembership_6 (tailGtMembership_2 hi0Impl) (sub_mem (submoduleMembership_6 (algebraMapMemTailGt v π) hmSImpl)
          (Submodule.sum_mem _ fun k hk => submoduleMembership_6 (c k).2 (hConstantZeroIdentity k (Finset.ne_of_mem_erase hk))))
      have hr : ∀ i, mvPolynomialIffEval constantZeroImpl s i ∈ S := fun i => by
        by_cases hi : i = i0
        · rw [hi]; exact hr0
        · exact hConstantZeroIdentity i hi
      have hM0Impl : Submodule.span (tailGt v) (M0 : Set K) ≤ S := by
        rw [← h0.2, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hr i
      rw [Submodule.span_le]
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine add_mem (hM0Impl (Submodule.subset_span hy)) ?_
      rw [algebraMapIdentity_92]; exact submoduleMembership_6 (algebraMapMemTailGt v r) hmSImpl
  · rw [Matrix.det_mul, matrixIdentity_1226]
    simp only [map_mul, map_div₀, hi0Impl, hValuationLtOne, one_div, inv_inv]
    ring

end submoduleSpanInProof_8
end Arithmetic.Parshin.SchemeSetting
