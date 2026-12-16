import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem algebraMapIdentity_474 (x : F) {a a' : Ω} (h : a' - a ≠ 0) (e : Ω) :
    x - algebraMap Ω F e =
      algebraMap Ω F (a' - a) * (metricStrictBound x a a' - algebraMap Ω F ((e - a) / (a' - a))) := by
  have h' : algebraMap Ω F (a' - a) ≠ 0 := (_root_.map_ne_zero _).2 h
  rw [metricStrictBound, map_div₀ (algebraMap Ω F) (e - a), mul_sub, mul_div_cancel₀ _ h', mul_div_cancel₀ _ h',
    map_sub]
  ring

theorem algebraMapIdentity_408 (x : F) {a a' : Ω} (h : a' - a ≠ 0) (p : Ω × Ω → Ω) (π : Ω × Ω) :
    algebraMapInProof_19 x p π = algebraMap Ω F ((π.2 - π.1) / (a' - a)) /
      (metricStrictBound x a a' - algebraMap Ω F ((p π - a) / (a' - a))) := by
  rw [algebraMapInProof_19, algebraMapIdentity_474 x h, map_div₀ (algebraMap Ω F) (π.2 - π.1), div_div]

theorem subEqMax_4 {b : Valuation Ω ℝ≥0} {u v : Ω} (hu : b u = 1) (h : 1 ≤ b (u - v)) :
    b (u - v) = max 1 (b v) := by
  apply le_antisymm
  · have h1 := b.map_sub u v
    rwa [hu] at h1
  · refine max_le h ?_
    have h1 := b.map_sub u (u - v)
    rw [sub_sub_cancel, hu] at h1
    exact h1.trans (max_le h le_rfl)
theorem memOffDiagSubNeZero : ValuationConditionCondition_16 := by
  intro hPL hIMembership errInProof_16 L Ω F _ _ _ _ _ b hb x B p w hp π₀ hπ₀ hz
  obtain ⟨hmem, -, hNeInProof⟩ := Finset.mem_offDiag.1 hπ₀
  have hδ : π₀.2 - π₀.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hNeInProof)
  have hSubNeValuation : b (π₀.2 - π₀.1) ≠ 0 := (Valuation.ne_zero_iff b).2 hδ
  have hw : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hz c).1
  have hwz : ∀ c, w (metricStrictBound x π₀.1 π₀.2 - algebraMap Ω F c) = max 1 (b c) := fun c => (hz c).2
  have hwx : ∀ e, w (x - algebraMap Ω F e) =
      b (π₀.2 - π₀.1) * max 1 (b ((e - π₀.1) / (π₀.2 - π₀.1))) := by
    intro e
    rw [algebraMapIdentity_474 x hδ e, map_mul, hw, hwz]
  have hle : ∀ π ∈ B.offDiag, w (algebraMapInProof_19 x p π) ≤ 1 := by
    intro π hπ
    rw [algebraMapInProof_19, map_div₀, hw, hwx]
    refine div_le_one_of_le₀ ?_ (by positivity)
    calc b (π.2 - π.1) ≤ b (p π - π₀.1) := hp.off π hπ _ hmem
      _ = b (π₀.2 - π₀.1) * b ((p π - π₀.1) / (π₀.2 - π₀.1)) := by
        rw [map_div₀, mul_div_cancel₀ _ hSubNeValuation]
      _ ≤ _ := by gcongr; exact le_max_right _ _
  refine ⟨hle, ?_⟩
  rw [(hIMembership L Ω F b hb w _).1 hw]
  refine ⟨Valuation.map_sum_le w hle, fun l hl => ?_⟩
  obtain ⟨e, he⟩ : ∃ e : Ω × Ω → Ω, ∀ π, e π = (p π - π₀.1) / (π₀.2 - π₀.1) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Ω × Ω → Ω, ∀ π, c π = (π.2 - π.1) / (π₀.2 - π₀.1) := ⟨_, fun _ => rfl⟩
  set z := metricStrictBound x π₀.1 π₀.2 with ratFunc_83
  set s := B.offDiag with hsdef
  have hnc : ∀ d : Ω, z ≠ algebraMap Ω F d := ((hIMembership L Ω F b hb w z).2 hz).2.2.1
  have hzneImpl : ∀ π, z - algebraMap Ω F (e π) ≠ 0 := fun π => sub_ne_zero.2 (hnc _)
  have hpr : ∀ π, algebraMapInProof_19 x p π = algebraMap Ω F (c π) / (z - algebraMap Ω F (e π)) := by
    intro π; rw [he, hc]; exact algebraMapIdentity_408 x hδ p π
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial Ω, Q = ∑ π ∈ s, C (c π) * ∏ π' ∈ s.erase π, (X - C (e π')) -
      C (algebraMap L Ω l) * ∏ π ∈ s, (X - C (e π)) := ⟨_, rfl⟩
  have hComapAlgebraMap : aeval z Q = (∏ π ∈ s, (z - algebraMap Ω F (e π))) *
      (∑ π ∈ s, algebraMapInProof_19 x p π - coeffEqSupport Ω l) := by
    simp only [hQ, map_sub, map_sum, map_mul, map_prod, aeval_C, aeval_X]
    rw [mul_sub, Finset.mul_sum, mul_comm (∏ π ∈ s, (z - algebraMap Ω F (e π)))]
    congr 1
    refine Finset.sum_congr rfl fun π hπ => ?_
    rw [hpr, ← Finset.mul_prod_erase s _ hπ]
    field_simp [hzneImpl π]
  have hDerivativeEqPos : w (∏ π ∈ s, (z - algebraMap Ω F (e π))) = ∏ π ∈ s, max 1 (b (e π)) := by
    rw [map_prod]; exact Finset.prod_congr rfl fun π _ => hwz _
  have hgn : genIdentity b Q = (∏ π ∈ s, max 1 (b (e π))) * w (∑ π ∈ s, algebraMapInProof_19 x p π - coeffEqSupport Ω l) := by
    rw [← ((errInProof_16 L Ω F b hb w z hz).1 Q), hComapAlgebraMap, map_mul, hDerivativeEqPos]
  have heval : Q.eval (e π₀) = c π₀ * ∏ π' ∈ s.erase π₀, (e π₀ - e π') := by
    simp only [hQ, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_X]
    rw [Finset.prod_eq_zero (f := fun π => e π₀ - e π) hπ₀ (sub_self _), mul_zero, sub_zero,
      Finset.sum_eq_single π₀]
    · intro π _ hne'
      rw [Finset.prod_eq_zero (f := fun π => e π₀ - e π) (Finset.mem_erase.2 ⟨Ne.symm hne', hπ₀⟩)
        (sub_self _), mul_zero]
    · intro h; exact absurd hπ₀ h
  have hAddLeArithmetic : b (e π₀) = 1 := by
    rw [he, map_div₀, hp.ofRealEqZero π₀ hπ₀, div_self hSubNeValuation]
  have hValuationDistinct_2 : b (c π₀) = 1 := by
    rw [hc, div_self hδ, map_one]
  have hfarImpl : ∀ π' ∈ s.erase π₀, b (e π₀ - e π') = max 1 (b (e π')) := by
    intro π' hπ'
    obtain ⟨hne', castLengthAppend⟩ := Finset.mem_erase.1 hπ'
    refine subEqMax_4 hAddLeArithmetic ?_
    rw [he, he, ← sub_div, sub_sub_sub_cancel_right, map_div₀, one_le_div₀ (pos_iff_ne_zero.2 hSubNeValuation)]
    exact hp.signIdentity π₀ hπ₀ π' castLengthAppend (Ne.symm hne')
  have hBMemRoots : b (Q.eval (e π₀)) = ∏ π ∈ s, max 1 (b (e π)) := by
    rw [heval, map_mul, hValuationDistinct_2, one_mul, map_prod, Finset.prod_congr rfl hfarImpl,
      ← Finset.mul_prod_erase s (fun π => max 1 (b (e π))) hπ₀, hAddLeArithmetic, max_self, one_mul]
  have hpos : 0 < ∏ π ∈ s, max 1 (b (e π)) :=
    Finset.prod_pos fun π _ => lt_max_of_lt_left one_pos
  have hK := (hPL L Ω b hb).eval Q (e π₀) hAddLeArithmetic.le
  rw [hBMemRoots, hgn] at hK
  exact absurd (hK.trans_lt (mul_lt_of_lt_one_right hpos hl)) (lt_irrefl _)

end Arithmetic.FunctionFieldCurves.NodalReduction
