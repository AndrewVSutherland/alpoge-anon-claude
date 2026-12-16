import Statements.HeightConjectureDefinitions
import P.FaltingsHeightBounds.SemiabelianReduction.HeightConjectureIffRoot
import P.FaltingsHeightBounds.SmoothModels.PointEval

theorem HeightConjectureProof.theoremProved : HeightConjecture.Statement := AllVarietiesOccurInFamiliesDegreeTheory.iff.2
  ⟨_root_.Arithmetic.AbelianHeights.Semiabelian.stableHeightWith_ack, _root_.Arithmetic.AckermannBounds.AckDualTheory.stableNeronHeightWith_ack,
    _root_.Arithmetic.AbelianHeights.Semiabelian.degreeIsStable, _root_.Arithmetic.AbelianHeights.Semiabelian.slopeSharp,
    _root_.Arithmetic.AckermannBounds.AckDualTheory.allVarietiesOccurInFamilies⟩
