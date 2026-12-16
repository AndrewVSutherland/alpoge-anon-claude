import Statements.VojtaConjectureDefinitions
import P.VarietiesOverNumberFields.LocalHeightSums.VojtaConjecture

theorem VojtaConjectureProof.theoremProved : VojtaConjecture.Statement :=
  LtaModOfTheory.iff.mpr ⟨Arithmetic.TowerBounds.vojtaExplicit, Arithmetic.TowerBounds.vojtaBothDegrees⟩
