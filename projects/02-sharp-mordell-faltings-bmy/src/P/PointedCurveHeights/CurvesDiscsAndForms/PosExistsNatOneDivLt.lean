import P.PointedCurveHeights.CurvesDiscsAndForms.SubalgebraConditionCondition
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

open NumberField Module Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData

variable {g n r r' : ℕ} {ε ε' B B' : ℝ}

private theorem logBound_43 (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (F : Type) [Field F] [NumberField F] (S : Set (FinitePlace F))
    (d : ℕ) (hε : ε ≤ ε') (hB : B ≤ B') : d * ((1 + ε) * (primeSum S + Real.log |(discr F : ℝ)|) + B) ≤
      d * ((1 + ε') * (primeSum S + Real.log |(discr F : ℝ)|) + B') := by
  have p := (sumsImpl.1 F S S).1
  have q : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem logBoundSums_2 (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (h : MarkedHeightAt g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : MarkedHeightAt g n r' ε' B' := fun F _ _ hF A χ S hA hχ hS => by
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans (logBound_43 sumsImpl F S _ hε hB)⟩

theorem logBoundSums (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (h : DivisorHeightAt g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : DivisorHeightAt g n r' ε' B' := fun F _ _ hF A I S hA h₀ hI hn hS => by
  obtain ⟨E, _, _, _, χ, μ, ν, a, b, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A I S hA h₀ hI hn hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, χ, μ, ν, a, b, h₁, h₂, h₃,
    h₄.trans (logBound_43 sumsImpl F S _ hε hB)⟩

theorem posSums (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) (descendsImpl : SubmoduleSystemBasisSubmoduleRetData) {G G' : ℕ → ℕ} (hL : Lift G G')
    (h : ∀ s g n : ℕ, 0 < g → g + n ≤ s → MarkedHeightAt g n s (1 / (s + 1)) (G s)) : PairHeightWith G' := by
  intro s g n pos le
  have hG := hL.1
  refine ⟨logBoundSums_2 sumsImpl (h s g n pos le) le_rfl le_rfl (Nat.cast_le.2 (hL.le (i := 1) le_rfl (by norm_num))), ?_⟩
  have a : s ≤ s * n.factorial := Nat.le_mul_of_pos_right s n.factorial_pos
  have b : s * n.factorial ≤ G^[2] s :=
    hG.mulLeMax (hG.bLePow 1 s) (hG.factorialLeExp (i := 0) (le_trans (Nat.le_add_left n g) le))
  have c : G (s * n.factorial) + (s * n.factorial + s * n.factorial) ≤ G' s :=
    hL.le (hG.add_memInProof (hG.powBoundInProof_4 b) (hG.add_memInProof b b)) (by norm_num)
  refine logBoundSums sumsImpl (descendsImpl g n s _ _ pos (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
    (Nat.cast_nonneg _) (logBoundSums_2 sumsImpl (h _ g n pos (le.trans a)) le_rfl (ε' := 1 / (s + 1)) (by gcongr) le_rfl))
    le_rfl le_rfl ?_
  rw [mul_assoc, two_mul]
  exact_mod_cast c

theorem posExistsNatOneDivLt (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) {G : ℕ → ℕ} (h : PairHeightWith G) : ArithmeticCondition_334 ∧ ArithmeticCondition_259 := by
  constructor <;> intro g n r pos ε hε <;> obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε <;>
    have e : (1 / ((g + n + r + k : ℕ) + 1) : ℝ) ≤ ε := le_trans (by gcongr; omega) hk.le
  exacts [⟨_, logBoundSums_2 sumsImpl (h _ g n pos (by omega)).1 (by omega) e le_rfl⟩,
    ⟨_, logBoundSums sumsImpl (h _ g n pos (by omega)).2 (by omega) e le_rfl⟩]

end Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData
