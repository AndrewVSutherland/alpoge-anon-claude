import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.DropEqExistsLtOfLtCsSupTheory

open Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem finiteDimensionalInProof_11 {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V} (h : SubmoduleSpanCondition_2 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem pderivEqAeval {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V} [FiniteDimensional Ω W] {a ε : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hW : ∀ W' ≤ W, integralIdentity_2 ν W' ≤ 0) :
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - integralIdentity_2 ν W ∧ FinrankIntegralIdentityCondition ν U (a + ε) := by
  set S : Set ℝ := {x | ∃ U ≤ W, x = integralIdentity_2 ν U + a * finrank Ω U}
  have hNeInProof : S.Nonempty := ⟨_, W, le_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨a * finrank Ω W, ?_⟩
    rintro x ⟨U, hU, rfl⟩
    have h1 := hW U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith
  have hmax : ∀ U' ≤ W, integralIdentity_2 ν U' + a * finrank Ω U' ≤ sSup S := fun U' hU' =>
    le_csSup hbdd ⟨U', hU', rfl⟩
  obtain ⟨x, ⟨U, hU, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hNeInProof (sub_lt_self (sSup S) hε)
  refine ⟨U, hU, ?_, ?_⟩
  · have h1 := hmax W le_rfl
    have h2 := hW U hU
    linarith
  · intro U' hU'
    have h1 := hmax U' (hU'.trans hU)
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    by_cases heq : finrank Ω U' = finrank Ω U
    · have : U' = U := Submodule.eq_of_le_of_finrank_eq hU' heq
      subst this
      simp
    · have hle : finrank Ω U' ≤ finrank Ω U := Submodule.finrank_mono hU'
      have hlt : (finrank Ω U' : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast lt_of_le_of_ne hle heq
      nlinarith

theorem integralIdentityEqOne (ν : V → ℝ≥0) : ∀ (n : ℕ) (e : Fin n → V), n = 0 → integralIdentity Ω ν e = 1 := by
  rintro n e rfl
  simp [integralIdentity]

theorem submoduleEqZero_2 (hA : NormValuationMeanVData) (hB : ElimInrCondition L t) (ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0) :
    integralIdentity_2 ν (⊥ : Submodule Ω V) = 0 := by
  have hM := hA.mean L Ω t hB
  have h : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (ν b) (algebraMapIdentity (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [integralIdentityEqOne _ _ _ (finrank_bot Ω V), valueEqZero_15]
    rfl
  unfold integralIdentity_2
  rw [h]
  exact hM.vInProof.aevalIff

theorem degreeMean_2 (hA : NormValuationMeanVData) (hB : ElimInrCondition L t) {ν ν' : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V}
    {a : ℝ} (hν : SubmoduleSpanCondition_2 ν W) (hν' : SubmoduleSpanCondition_2 ν' W) (hle : ∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) (hN : FinrankIntegralIdentityCondition ν W a) :
    FinrankIntegralIdentityCondition ν' W a := by
  have hD := hA.degree L Ω t hB V V V
  have hM := hA.mean L Ω t hB
  intro W' hW'
  have hsub := hN W' hW'
  obtain ⟨s1, e1⟩ := hD.drop_eq ν ν' W hν hν'
  obtain ⟨s2, e2⟩ := hD.drop_eq ν ν' W' (hD.sub ν W W' hν hW') (hD.sub ν' W W' hν' hW')
  have hmono : eNNRealLeBall (fun b => drop (ν b) (ν' b) W) ≤ eNNRealLeBall (fun b => drop (ν b) (ν' b) W') := by
    refine hM.vInProof.mono hM.both s1 s2 fun b => ?_
    have h := (hA.norm Ω V V b.1).hValuePos_19 (ν b) (ν' b) W W' 1 (hν.1 b) (hν'.1 b) hW' one_pos
      (fun v hvImpl => by rw [one_mul]; exact hle b v hvImpl)
    simpa [valueEqZero_15] using h
  linarith

theorem finrankBound_22 (hA : NormValuationMeanVData) (hB : ElimInrCondition L t) {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V}
    (hν : SubmoduleSpanCondition_2 ν W) {a : ℝ} (h : ∀ v ∈ W, v ≠ 0 → arithmeticInProof_9 ν v ≤ a) : integralIdentity_2 ν W ≤ finrank Ω W * a := by
  have hD := hA.degree L Ω t hB V V V
  have := finiteDimensionalInProof_11 hν
  by_cases hW : W = ⊥
  · subst hW
    rw [submoduleEqZero_2 hA hB, finrank_bot]
    simp
  · have hpos : (0 : ℝ) < finrank Ω W := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
    have key : ∀ ε : ℝ, 0 < ε → integralIdentity_2 ν W / finrank Ω W ≤ a + ε := by
      intro ε hε
      obtain ⟨v, hvImpl, hv0Impl, hlv⟩ := hD.small ν W ε hν hW hε
      linarith [h v hvImpl hv0Impl]
    have h2 : integralIdentity_2 ν W / finrank Ω W ≤ a := le_of_forall_pos_le_add key
    rwa [div_le_iff₀ hpos, mul_comm] at h2

end Arithmetic.FunctionFieldCurves.Pair.DropEqExistsLtOfLtCsSupTheory
