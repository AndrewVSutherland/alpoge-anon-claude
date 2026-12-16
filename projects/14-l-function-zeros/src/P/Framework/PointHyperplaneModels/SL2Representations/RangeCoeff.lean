module

public import P.Framework.PointHyperplaneModels.SL2Representations.IsMaxOrderIndexSet
import P.Framework.PointHyperplaneModels.SL2Representations.IntermediateFieldGt
import P.Framework.PointHyperplaneModels.SL2Representations.OnePointIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def rangeCoeff_9 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1),
    C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem rangeCoeffIdentity_15 (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) :
    rangeCoeff_9 γ D q = NatDegreeCMulLeOnePointTheory.intermediateFieldGt γ D q := by
  simp only [rangeCoeff_9, NatDegreeCMulLeOnePointTheory.intermediateFieldGt, NatDegreeCMulLeOnePointTheory.rangeIdentity_13, algebraMap_eq]
theorem isCoprimeEqRangeCoeff (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (rangeCoeff_9 γ (maxNatDegree f g) f) (rangeCoeff_9 γ (maxNatDegree f g) g) ∧
      stepBoundOnePoint a N b l (rangeCoeff_9 γ (maxNatDegree f g) f) (rangeCoeff_9 γ (maxNatDegree f g) g) =
        stepBoundOnePoint a N (fun v => γ • b v) l f g ∧
      ∀ s, onePoint_4 (rangeCoeff_9 γ (maxNatDegree f g) f) (rangeCoeff_9 γ (maxNatDegree f g) g) s =
        onePoint_4 f g (γ • s) := by
  simp only [rangeCoeffIdentity_15]
  exact ⟨NatDegreeCMulLeOnePointTheory.isCoprimeInProof_2 γ h,
    by simp only [stepBoundOnePoint, NatDegreeCMulLeOnePointTheory.dIdentityEq γ h, NatDegreeCMulLeOnePointTheory.stepBoundIdentity_3 γ _ _ _ h],
    NatDegreeCMulLeOnePointTheory.powNeZeroEq γ h⟩
theorem isCoprimeEqAdd (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      stepBoundOnePoint a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f)
          (C (γ 0 0) * g + C (γ 0 1) * f) =
        stepBoundOnePoint a N b l f g ∧
      ∀ s, onePoint_4 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s =
        γ • onePoint_4 f g s := by
  exact ⟨NatDegreeCMulLeOnePointTheory.isCoprimeInProof_3 γ h,
    by simp only [stepBoundOnePoint, NatDegreeCMulLeOnePointTheory.addIdentity_241 γ h, NatDegreeCMulLeOnePointTheory.stepBoundIdentity γ _ _ _ h],
    NatDegreeCMulLeOnePointTheory.addIdentity_192 γ h⟩
omit [DecidableEq k] in
theorem onePointIdentity_22 {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι)
    (b l : ι → OnePoint k)
    (f g : k[X]) : stepBoundOnePoint a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) =
      stepBoundOnePoint a N b l f g ∧
      ∀ s, onePoint_4 (f.map φ) (g.map φ) (s.map φ) = (onePoint_4 f g s).map φ := by
  exact ⟨by simp only [stepBoundOnePoint, NatDegreeCMulLeOnePointTheory.onePointEq, NatDegreeCMulLeOnePointTheory.stepBoundIdentity_2],
    NatDegreeCMulLeOnePointTheory.onePointIdentity_12 φ f g⟩
end ArithmeticProofFramework.ResidueGeometry
