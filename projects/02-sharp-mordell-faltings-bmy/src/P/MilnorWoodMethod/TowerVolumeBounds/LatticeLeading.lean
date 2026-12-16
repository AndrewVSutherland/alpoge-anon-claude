import P.MilnorWoodMethod.HolomorphicFormNorms.Forms
import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated
import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

namespace Arithmetic.MilnorWood.FormsL2Norm

theorem latticeLeading (s : PointedCurveAlgebra.BirationalData) (l : ModelCondition) (e : PointedCurveAlgebra.DegreeMvPolynomialCondition) (b : TopologicalSpaceContinuousOn) (c : GenusImpl.NormalForms.TopIntSmulSubData)
    (v : Core.DegreeMvPolynomialCondition) (a : TopologicalSpaceMeromorphicAt) : DegreeMvPolynomialCondition := by
  have completionIdentity := s.arithmeticCondition_3 s.leadingInProof
  have discr := s.arithmeticCondition_6 completionIdentity s.leadingInProof_2
  have lattice := s.lattice s.leadingInProof
  have leading := s.leading s.leadingInProof_2 discr
  have family := s.family s.leadingInProof
  have submoduleField_2 := s.submoduleField_2 l s.leadingInProof_2
  exact ⟨s.leadingInProof, completionIdentity, s.leadingInProof_2, discr, lattice, s.arithmeticCondition_18 s.leadingInProof completionIdentity s.leadingInProof_2 discr lattice leading,
    family, s.arithmeticCondition_11 s.leadingInProof completionIdentity s.leadingInProof_2 discr
      (s.arithmeticCondition_16 s.leadingInProof completionIdentity s.leadingInProof_2 discr lattice leading) family, submoduleField_2,
    s.leadingInProof_3 l e b s.leadingInProof_2 discr submoduleField_2, c.rootIff.genusInProof_2, c.rootIff.root, c.rootIff.genusInProof,
    c.normalForm, c.genusInProof_3, e.countInProof_4, v.countInProof_2, v.hMap_25, v.dual, a⟩

end Arithmetic.MilnorWood.FormsL2Norm
