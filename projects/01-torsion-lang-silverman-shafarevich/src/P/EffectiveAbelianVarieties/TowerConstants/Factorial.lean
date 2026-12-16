import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.TowerConstantsGt

namespace ExplicitAbelianVarieties

open QExpansionSystems

def factorialInProof_46 (g : ℕ) : ℕ := 4 * factorialInProof g

def towerConstantsGt_2 (g M : ℕ) : ℕ := domainInProof (towerConstantsGt g M) 8 (4 * (g + 1)) (4 ^ g)

def systemInProof_6 (g M : ℕ) : ℕ := systemInProof_3 (towerConstantsGt_2 g M) ^ (4 * M ^ 2) *
  (M ^ (8 * (g + 1))) ^ (systemInProof (towerConstantsGt_2 g M) * (4 * M ^ 2) * 4 ^ g)

def factorialInProof_61 (g M : ℕ) : ℕ := (systemInProof_6 g M).factorial

end ExplicitAbelianVarieties
