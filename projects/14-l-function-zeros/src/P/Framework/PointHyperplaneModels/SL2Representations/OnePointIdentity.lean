module

public import P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem onePointEq (f g : k[X]) : maxNatDegree (f.map φ) (g.map φ) = maxNatDegree f g := by
  simp [maxNatDegree]
theorem elimVAddIdentity (l : OnePoint k) (f g : k[X]) :
    elimVAdd (l.map φ) (f.map φ) (g.map φ) = (elimVAdd l f g).map φ := by
  induction l using OnePoint.rec <;> simp [elimVAdd]
theorem vAddIdentity_7 (b : OnePoint k) (D : ℕ) (q : k[X]) :
    vAdd (b.map φ) D (q.map φ) = vAdd b D q := by
  induction b using OnePoint.rec <;> simp [vAdd, ← eq_rootMultiplicity_map φ.injective]
theorem stepBoundIdentity_2 (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    stepBoundInProof_2 a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = stepBoundInProof_2 a b l f g := by
  unfold stepBoundInProof_2
  rw [elimVAddIdentity, onePointEq, vAddIdentity_7]
  split_ifs <;> simp_all
theorem algebraMapEqBaseChange (x y : k) : matrixIdentity_3 (φ x) (φ y) = (matrixIdentity_3 x y).map φ := by
  by_cases x = 0 <;> simp_all [matrixIdentity_3]
theorem onePointIdentity_12 (f g : k[X]) (s : OnePoint k) :
    onePoint_4 (f.map φ) (g.map φ) (s.map φ) = (onePoint_4 f g s).map φ := by
  induction s using OnePoint.rec <;> simp [onePoint_4, onePointEq, ← algebraMapEqBaseChange]
end ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory
