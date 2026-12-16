module

public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn

@[expose] public section


open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {n n' m m' x y : X}

private theorem elimEqInProof_3 (hn : n ⊞₂ n' = 0) (casesZero : IdealIndRenameBindData n n' x) (ny : IdealIndRenameBindData n n' y) :
    x ⊞₂ n ⊞₂ y = x ⊞₂ y ⊞₂ n := by
  rw [boxMidIdentityEq (x ⊞₂ n) y, ← IdealIndRenameBindData.elimInProof hn ny casesZero, boxMidIdentityEq y x]

theorem IdealIndRenameBindData.elimBoxEq_2 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (casesZero : IdealIndRenameBindData n n' x) (ny : IdealIndRenameBindData n n' y)
    (valuationBound : IdealIndRenameBindData m m' x) (my : IdealIndRenameBindData m m' y) (aevalEqZero : IdealIndRenameBindData m m' n) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ m) = (x ⊞₂ y) ⊞₂ (n ⊞₂ m) := by
  rw [← IdealIndRenameBindData.elimInProof hm (IdealIndRenameBindData.box hm valuationBound aevalEqZero) my, elimEqInProof_3 hn casesZero ny,
    IdealIndRenameBindData.elimInProof hm (IdealIndRenameBindData.box hm valuationBound my) aevalEqZero]

theorem IdealIndRenameBindData.hnEq (hn : n ⊞₂ n' = 0) (casesZero : IdealIndRenameBindData n n' x) (ny : IdealIndRenameBindData n n' y) :
    (x ⊞₂ n) ⊞₂ (y ⊞₂ n') = x ⊞₂ y := by
  have hn' : n' ⊞₂ n = 0 := by rwa [boxMidIdentityEq]
  have existsIsUnitFactorial_2 : IdealIndRenameBindData n' n n := (matrixIdentitySmul hn).symm
  rw [← IdealIndRenameBindData.elimInProof hn' (IdealIndRenameBindData.box hn' casesZero.symm existsIsUnitFactorial_2) ny.symm, elimEqInProof_3 hn casesZero ny,
    IdealIndRenameBindData.equivEqZero hn (IdealIndRenameBindData.box hn casesZero ny)]

theorem IdealIndRenameBindData.matrixBound_24 (hn : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (casesZero : IdealIndRenameBindData n n' x) (ny : IdealIndRenameBindData n n' y)
    (nm : IdealIndRenameBindData n n' m) (valuationBound : IdealIndRenameBindData m m' x) (my : IdealIndRenameBindData m m' y) (aevalEqZero : IdealIndRenameBindData m m' n) :
    conePairing (x ⊞₂ n) (y ⊞₂ m) = conePairing x y + conePairing n y + (conePairing x m + conePairing n m) := by
  rw [IdealIndRenameBindData.matrixBound hm my (IdealIndRenameBindData.box hm valuationBound aevalEqZero), matrixIdentity (x ⊞₂ n) y, matrixIdentity (x ⊞₂ n) m,
    IdealIndRenameBindData.matrixBound hn casesZero ny, IdealIndRenameBindData.matrixBound hn casesZero nm, matrixIdentity y x, matrixIdentity y n, matrixIdentity m x, matrixIdentity m n]

end ArithmeticProofFramework.RadialMetricAction
