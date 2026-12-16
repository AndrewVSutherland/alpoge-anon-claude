import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

theorem existsMaxImageUniv : AlgebraMapCondition_3 := by
  intro L K _ _ _ X O hL
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => O.valuation (X.x b))
    Finset.univ_nonempty
  have hchart : ∀ a ∈ X.chartImpl b, a ∈ O := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (X.x_ne b)))]
      exact hb i (Finset.mem_univ _)
    | algebraMap r => exact hL r
    | add y w _ _ hy hw => exact add_mem hy hw
    | mul y w _ _ hy hw => exact mul_mem hy hw
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (valuationLtOne_4 O hchart).isPrime.ne_top
  refine ⟨b, ⟨M, hM.isPrime⟩, hM, fun y hy => ?_⟩
  exact localRingSubsetO O hchart
    (localRingInclusion (show valuationLtOne_4 O hchart ≤ ⟨M, hM.isPrime⟩ from hle) hy)

end Arithmetic.GeneralTypeModels
