import P.EffectiveAbelianVarieties.QExpansionSystems.MatrixElimCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SymIsRat

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem ArithmeticActionToGrpCondition.reflImpl (n : ℕ) (a : V ν) : ArithmeticActionToGrpCondition n a a :=
  ⟨0, by rw [nNeValuation, SpanBoundArithmeticActionCondition.valueEqZero_40, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem ArithmeticActionToGrpCondition.trans {n : ℕ} {a b c : V ν} (h : ArithmeticActionToGrpCondition n a b) (h' : ArithmeticActionToGrpCondition n b c) :
    ArithmeticActionToGrpCondition n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by rw [← sub_add_sub_cancel a b c, hl, hl', nNeValuation, nNeValuation, nNeValuation, SpanBoundArithmeticActionCondition.addIdentity_8, smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem ArithmeticActionToGrpCondition.mvPolynomialCastNeZero {n : ℕ} {a b : V ν} (hn : Even n) (h0 : n ≠ 0) (h : ArithmeticActionToGrpCondition 2 a b) :
    ArithmeticActionToGrpCondition n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have mvPolynomialInProof : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, nNeValuation, nNeValuation, SpanBoundArithmeticActionCondition.symEq, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem PhaseMapZeroEvenPhaseData.existsSubZeroMapZero (γ : PhaseMapZeroEvenPhaseData ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (nNeValuation M l) = nNeValuation M l' := by
  obtain ⟨l', hl⟩ := ((γ.hIff M (nNeValuation M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.mvPolynomialCastNeZero hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem PhaseMapZeroEvenPhaseData.nullEqPow : ∃ γ : PhaseMapZeroEvenPhaseData ν, ∀ Ω, γ.NullCondition Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, ArithmeticActionToGrpCondition.reflImpl _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem PhaseMapZeroEvenPhaseData.existsNullCondition (γ δ : PhaseMapZeroEvenPhaseData ν) :
    ∃ ε : PhaseMapZeroEvenPhaseData ν, ∀ Ω W Z, γ.NullCondition Ω W → δ.NullCondition W Z → ε.NullCondition Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.hIff n _ _).trans (γ.hIff n a a'),
    ((δ.hIff 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.phaseEqOne, δ.phaseEqOne, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.existsSubZeroMapZero hM h0 l
      rw [mul_pow, hl, γ.powEqOne M l hM, δ.powEqOne M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end ExplicitAbelianVarieties
