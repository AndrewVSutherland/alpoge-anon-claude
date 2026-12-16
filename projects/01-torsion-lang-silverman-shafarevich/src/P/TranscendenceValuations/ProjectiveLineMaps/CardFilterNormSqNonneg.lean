import P.TranscendenceValuations.ProjectiveLineMaps.CenterInvariant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem e5 : BoxSwapCondition → SubmodulePtsCondition → FullCondition := by
  intro finitePlace_4 hMap_66 L _ m O₁ O₂ submoduleResidueField c₁ c₂ hdegImpl h
  have equivPerm := fun G : L[X][X] => finitePlace_4 L m m 0 0 G 0
  have c₁' := (equivPerm O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have flip : ∀ O : L[X][X], IrreducibleSubmoduleCondition m O → ∀ x y, x ∈ pts (swap O) y ↔ y ∈ pts O x := fun O c x y => by
    rw [(hMap_66 L m _ y ((equivPerm O).2.2.2.2.2.2.2.2.2.1 _ c)).2.2, (hMap_66 L m _ x c).2.2, ← (equivPerm O).2.2.2.2.2.2.1 (x, y)]
    rfl
  set n := natDegreeInProof_2 O₁ * mvPolynomialLeOne O₂ with hn
  let c : L → ℕ := fun x' => ∑ v ∈ submoduleResidueField, ∑ y ∈ pts O₁ v, if x' ∈ pts (swap O₂) y then 1 else 0
  have sub : ∀ v ∈ submoduleResidueField, ∀ y ∈ pts O₁ v, (submoduleResidueField.filter fun x' => x' ∈ pts (swap O₂) y) = pts (swap O₂) y := by
    intro v hvImpl y hy
    ext x'
    exact ⟨fun h' => (mem_filter.1 h').2, fun h' => mem_filter.2 ⟨(h v hvImpl).2 x' ⟨y, hy, h'⟩, h'⟩⟩
  have total : ∑ x' ∈ submoduleResidueField, c x' = ∑ hHbasis_16 ∈ submoduleResidueField, n := by
    rw [sum_comm]
    refine sum_congr rfl fun v hvImpl => ?_
    rw [sum_comm, hn, ← (h v hvImpl).1.1, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rw [← card_filter, sub v hvImpl y hy, (h v hvImpl).1.2 y hy]
  have le : ∀ x' ∈ submoduleResidueField, c x' ≤ n := by
    intro x' _
    have e : c x' = ∑ v ∈ submoduleResidueField, ∑ y ∈ pts O₂ x', if v ∈ pts (swap O₁) y then 1 else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter, ← card_filter]
      congr 1
      ext y
      simp only [mem_filter, flip O₁ c₁, flip O₂ c₂, and_comm]
    rw [e, sum_comm]
    calc _ ≤ ∑ _y ∈ pts O₂ x', mvPolynomialLeOne O₁ := sum_le_sum fun y _ => by
          rw [← card_filter, ← (equivPerm O₁).2.2.2.2.2.2.2.2.1]
          exact (card_le_card fun v hvImpl => (mem_filter.1 hvImpl).2).trans (hMap_66 L m _ y c₁').2.1
      _ ≤ mvPolynomialLeOne O₁ * natDegreeInProof_2 O₂ := by
          rw [sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ (hMap_66 L m _ x' c₂).2.1
      _ ≤ n := hdegImpl
  have eq := (sum_eq_sum_iff_of_le le).1 total
  unfold primrecGtUnpair_2
  rw [sum_sub_distrib, sub_eq_zero, ← hn]
  calc ∑ v ∈ submoduleResidueField, (n : L) * v = ∑ x' ∈ submoduleResidueField, ∑ v ∈ submoduleResidueField, ∑ y ∈ pts O₁ v, if x' ∈ pts (swap O₂) y then x' else 0 := by
        refine sum_congr rfl fun x' hx' => ?_
        rw [← eq x' hx']
        simp only [c, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun v hvImpl => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y hy => ?_
        rw [← sum_filter, sub v hvImpl y hy]

theorem e6 : NumberFieldFullCondition := by
  intro L _ _ O₁ O₂ submoduleResidueField hNeInProof h
  obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
  obtain ⟨v, hvImpl, hmax⟩ := exists_max_image submoduleResidueField (fun v => Complex.normSq (φ v)) hNeInProof
  refine ⟨v, hvImpl, fun h0 => ?_⟩
  obtain ⟨full, ⟨v', ⟨y', hy', hv'⟩, hne'⟩, closed⟩ := h v hvImpl
  have e : ∑ y ∈ pts O₁ v, ∑ x' ∈ pts (swap O₂) y, (v - x') = 0 := by
    refine Eq.trans ?_ h0
    have : ∀ y ∈ pts O₁ v, ∑ x' ∈ pts (swap O₂) y, (v - x') = (mvPolynomialLeOne O₂ : L) * v - ∑ x' ∈ pts (swap O₂) y, x' :=
      fun y hy => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, full.2 y hy]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, full.1, primrecGtUnpair_2, Nat.cast_mul, mul_assoc]
  let t : L →+ ℝ := Complex.reAddGroupHom.comp ((AddMonoidHom.mulLeft (starRingEnd ℂ (φ v))).comp φ.toAddMonoidHom)
  have ht : ∀ x' ∈ submoduleResidueField, Complex.normSq (φ v - φ x') ≤ 2 * t (v - x') := by
    intro x' hx'
    have := hmax x' hx'
    simp only [Complex.normSq_apply] at this
    simp [t, Complex.normSq_apply]
    nlinarith
  have t0 : ∀ y ∈ pts O₁ v, ∀ x' ∈ pts (swap O₂) y, 0 ≤ t (v - x') := fun y hy x' hx' => by
    linarith [ht x' (closed x' ⟨y, hy, hx'⟩), Complex.normSq_nonneg (φ v - φ x')]
  have e' := congrArg t e
  simp only [map_sum, map_zero] at e'
  have z := (sum_eq_zero_iff_of_nonneg (t0 y' hy')).1
    ((sum_eq_zero_iff_of_nonneg fun y hy => sum_nonneg (t0 y hy)).1 e' y' hy') v' hv'
  have := ht v' (closed v' ⟨y', hy', hv'⟩)
  rw [z, mul_zero] at this
  exact hne' (φ.injective (sub_eq_zero.1 (Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))))).symm

end ProjectiveLineDynamics.mvPolynomialInProof_2
