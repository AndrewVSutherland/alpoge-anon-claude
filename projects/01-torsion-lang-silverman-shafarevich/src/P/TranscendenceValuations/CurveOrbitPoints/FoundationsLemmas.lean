import P.TranscendenceValuations.CurveOrbitPoints.PullIsRelPrime
import P.TranscendenceValuations.CurveOrbitPoints.CrossProduct
set_option autoImplicit false

theorem ProjectiveDynamics.CurveOrbitUltraproduct.conclusionInProof_9 : ProjectiveDynamics.CurveOrbitUltraproduct.SubmoduleMatrixPrimeCondition := fun _ _ _ _ f d q c a b e => ProjectiveDynamics.SubgroupZModCondition.crossProductInProof f q d a b ⟨c, e⟩
