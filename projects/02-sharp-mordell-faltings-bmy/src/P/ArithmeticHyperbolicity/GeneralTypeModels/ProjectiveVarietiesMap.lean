import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

theorem projectiveVarietiesMap_2 : SmoothEtaleChartCondition := by
  intro hchart hchart_5 hdivImpl L K _ _ _ _ X n b q w hn hX hw
  refine hchart_5 L K n (X.chartImpl b) (hchart L K X n hn hX b) q w fun p hpq hp => ?_
  obtain ⟨O, hO, hMonoConditionIdentity⟩ := hdivImpl L K n (X.chartImpl b) (hchart L K X n hn hX b) hn p hp
  have h : w ∈ O := hw O p hO.2.1 hpq hMonoConditionIdentity
  rw [← hMonoConditionIdentity]
  exact h

end Arithmetic.GeneralTypeModels
