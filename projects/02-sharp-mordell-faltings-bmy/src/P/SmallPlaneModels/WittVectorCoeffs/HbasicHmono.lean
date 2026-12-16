module

public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

@[expose] public section

namespace Arithmetic.CurveReduction.RootParFinrankBoundJacData

open Polynomial

theorem hbasicHmono : MonotoneConditionCondition_13 := by
  intro hfil hbasic k A _ _ _ F α s b ν Q r e e' hr hQ hν oneLeExpExp
  obtain ⟨hmono, -, hmul⟩ := hfil k A F
  have hC := (hbasic k A F).2.1
  classical
  have key : ∀ t : Finset α, (∀ i ∈ t, ν i ∈ F.level e') → (∀ i ∈ t, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ submoduleInProof_121 F (t.card * (e + e')), (∏ i ∈ t, (X - C (b i))) ∣ 1 - V * Q := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ => ⟨0, zero_mem _, by simp⟩
    | insert i t hi ih =>
      intro hν oneLeExpExp
      obtain ⟨V, hV, hdvd⟩ := ih (fun j hj => hν j (Finset.mem_insert_of_mem hj))
        (fun j hj => oneLeExpExp j (Finset.mem_insert_of_mem hj))
      have hMapNeZeroDistinct_2 := hC _ _ (hν i (Finset.mem_insert_self i t))
      refine ⟨V + C (ν i) - V * C (ν i) * Q, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        refine sub_mem (add_mem (hmono (by nlinarith) hV) (hmono (by nlinarith) hMapNeZeroDistinct_2)) ?_
        exact hmono (le_of_eq (by ring)) (hmul _ _ _ _ (hmul _ _ _ _ hV hMapNeZeroDistinct_2) hQ)
      · have hlinImpl : X - C (b i) ∣ 1 - C (ν i) * Q := by
          rw [dvd_iff_isRoot]
          simp [oneLeExpExp i (Finset.mem_insert_self i t)]
        rw [Finset.prod_insert hi,
          show 1 - (V + C (ν i) - V * C (ν i) * Q) * Q = (1 - C (ν i) * Q) * (1 - V * Q) by ring]
        exact mul_dvd_mul hlinImpl hdvd
  obtain ⟨V, hV, hdvd⟩ := key s hν oneLeExpExp
  exact ⟨V, hmono (Nat.mul_le_mul_right _ hr) hV, hdvd⟩

end Arithmetic.CurveReduction.RootParFinrankBoundJacData
