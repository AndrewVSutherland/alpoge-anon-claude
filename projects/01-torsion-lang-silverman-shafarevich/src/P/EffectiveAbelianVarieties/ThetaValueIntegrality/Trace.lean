import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ComputableEvalIdentityCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.PowLeAdd

namespace ExplicitAbelianVarieties

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open AbcStatement Arithmetic.GoodReductionImpl in
private theorem logHeightIff {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem letIInProof_3 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (i : K →+* ℂ)
    (j : L →+* ℂ) : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y => (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem NumberFieldLogHeightCondition_3.algebraMapEqMatrixDependent (h : NumberFieldLogHeightCondition_3 B z) (h' : NumberFieldLogHeightCondition_3 B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := letIInProof_3 i j
  rw [logHeightIff] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y, logHeightIff.2 ((Arithmetic.GoodReductionImpl.toAlgebraFinrankEq φ x).trans_le hx),
    logHeightIff.2 ((Arithmetic.GoodReductionImpl.toAlgebraFinrankEq ψ y).trans_le hy)⟩

theorem NumberFieldLogHeightCondition_3.mono (h : NumberFieldLogHeightCondition_3 B z) (hB : B ≤ B') : NumberFieldLogHeightCondition_3 B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem NumberFieldLogHeightCondition_3.map (h : NumberFieldLogHeightCondition_3 B z) (σ : RingAut ℂ) : NumberFieldLogHeightCondition_3 B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem NumberFieldLogHeightCondition_3.isAlgebraicAdjoin_4 (h : NumberFieldLogHeightCondition_3 B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem NumberFieldLogHeightCondition_3.logHeightLeFinrank_5 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K} (h : NumberFieldLogHeightCondition_3 B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := letIInProof_3 i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [logHeightIff] at hy ⊢
  rwa [← Arithmetic.GoodReductionImpl.toAlgebraFinrankEq φ, hxy, Arithmetic.GoodReductionImpl.toAlgebraFinrankEq]

theorem NumberFieldLogHeightCondition_3.mul (h : NumberFieldLogHeightCondition_3 B z) (h' : NumberFieldLogHeightCondition_3 B' w) : NumberFieldLogHeightCondition_3 (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.algebraMapEqMatrixDependent h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem NumberFieldLogHeightCondition_3.add (h : NumberFieldLogHeightCondition_3 B z) (h' : NumberFieldLogHeightCondition_3 B' w) : NumberFieldLogHeightCondition_3 (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.algebraMapEqMatrixDependent h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem algebraMapMapNatCast (t : ℕ) : NumberFieldLogHeightCondition_3 t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t, logHeightIff.2 (Arithmetic.GoodReductionImpl.logBound_29 t)⟩

theorem NumberFieldLogHeightCondition_3.inlMemInr {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, NumberFieldLogHeightCondition_3 B (z j)) : NumberFieldLogHeightCondition_3 (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem NumberFieldLogHeightCondition_3.mprInProof {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, NumberFieldLogHeightCondition_3 B (z j)) : NumberFieldLogHeightCondition_3 (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using algebraMapMapNatCast 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem NumberFieldLogHeightCondition_3.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j, NumberFieldLogHeightCondition_3 B (ω j))
    (h' : ∀ j, NumberFieldLogHeightCondition_3 B' (z j)) : NumberFieldLogHeightCondition_3 (actionInProof_2 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : NumberFieldLogHeightCondition_3 (B * B + B') (ω j ^ i * z j) := by
    have p := NumberFieldLogHeightCondition_3.inlMemInr (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (NumberFieldLogHeightCondition_3.mprInProof term).mono ?_
  rw [actionInProof_2]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem logHeightLeCard_2 {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ} {x : ι → K}
    (h : ∀ l, NumberFieldLogHeightCondition_3 B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := ModelTranscendentalCondition.logHeightBound_9 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ => (logHeight₁_eq_logHeight _).symm.trans_le (h l).logHeightLeFinrank_5

end ExplicitAbelianVarieties
