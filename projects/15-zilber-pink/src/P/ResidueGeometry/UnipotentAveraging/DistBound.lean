module

public import P.ResidueGeometry.ResidueFamilies.SumLeData2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}
theorem projEqDist (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) (z : X) :
    radius (proj 𝒦 z) ^ 2 = radius z ^ 2 - dist z (proj 𝒦 z) ^ 2 := by
  have e := (projIdentity h hc z).2.1
  rw [RadialMetricAction.conePairing] at e
  linarith
theorem projBound (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) (z : X) : radius (proj 𝒦 z) ≤ radius z :=
  by nlinarith [projEqDist h hc z, valueNonneg z, valueNonneg (proj 𝒦 z)]
omit [IsCompleteCAT0 X] in
theorem distBound_15 (x y : X) : radius x ≤ radius y + dist x y := by
  unfold RadialMetricAction.radius
  linarith [dist_triangle x y 0]
theorem spanLeCard (x y : X) : radius (x ⊞₂ y) ≤ radius x + radius y :=
  by nlinarith [powEqMatrix x y, (abs_le.1 (matrixLeMul x y)).2, valueNonneg x, valueNonneg y]
theorem powLeProj (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) {u g : X} (hg : g ∈ 𝒦) {ϱ κ : ℝ}
    (hLamBound_3 : 0 ≤ ϱ) (hκ : 0 ≤ κ) (low : ϱ * radius g ^ 2 - κ * radius g ≤ conePairing u g) :
    ϱ ^ 2 * radius g ^ 2 - 2 * κ * ϱ * radius g ≤ radius (proj 𝒦 u) ^ 2 := by
  have l := low.trans (((projIdentity h hc u).2.2.1 g hg).trans
    (abs_le.1 (matrixLeMul (proj 𝒦 u) g)).2)
  nlinarith [mul_le_mul_of_nonneg_left l hLamBound_3, sq_nonneg (radius (proj 𝒦 u) - ϱ * radius g)]

end Cone

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type}
theorem matrixIdentity_7 (W : GaussianGeometry K) : totalRank (W.M.Sub Unit) = 1 := W.mass
theorem distIdentity_7 (x : W.M.F) : dist x.shiftByNegFirstMoment x = |x.firstMoment| := by
  have e := L2Filtration.distIdentity_12 (matrixIdentity_7 W) x.shiftByNegFirstMoment x
  rw [L2Filtration.midEq (matrixIdentity_7 W), dist_self, L2Filtration.valueEqZero_13 (matrixIdentity_7 W)] at e
  exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; nlinarith)
theorem distBound_34 (Z : MixedSampleSpace → Γ) (x y : W.M.F) : dist (projFixedByStabilizer Z x) (projFixedByStabilizer Z y) ≤ dist x y := by
  simpa [projFixedByStabilizer] using (lipschitzWithProj ((submoduleMatrixIsClosed (X := W.M.F) Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2)).dist_le_mul x y
theorem submoduleMatrix_11 (Z : MixedSampleSpace → Γ) (x : W.M.F) : IsFixedByStabilizer Z (projFixedByStabilizer Z x) :=
  (projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 x).1
theorem valueEqZero_100 (Z : MixedSampleSpace → Γ) {x : W.M.F} (hx : x.firstMoment = 0) : (projFixedByStabilizer Z x).firstMoment = 0 := by
  have hm := matrixIdentity_7 W
  have fix : IsFixedByStabilizer Z (projFixedByStabilizer Z x).shiftByNegFirstMoment := fun g hg =>
    congrArg (fun y : W.M.F => y.shift (-(projFixedByStabilizer Z x).firstMoment)) (submoduleMatrix_11 Z x g hg)
  have e₁ := L2Filtration.distIdentity_12 hm x (projFixedByStabilizer Z x)
  have e₂ := L2Filtration.distIdentity_12 hm x (projFixedByStabilizer Z x).shiftByNegFirstMoment
  rw [L2Filtration.midEq hm, L2Filtration.valueEqZero_13 hm] at e₂
  have d : dist x (projFixedByStabilizer Z x).shiftByNegFirstMoment ≤ dist x (projFixedByStabilizer Z x) := (abs_le_of_sq_le_sq'
    (by rw [e₁, e₂, hx]; nlinarith [sq_nonneg (projFixedByStabilizer Z x).firstMoment]) dist_nonneg).2
  have e : (projFixedByStabilizer Z x).shiftByNegFirstMoment = projFixedByStabilizer Z x := pEqProj ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) fix d
  rw [← e]
  exact L2Filtration.valueEqZero_13 hm _
theorem distBound_16 {A : ArithmeticGaussianGeometry} (u : A.M.F) : radius (polynomialIff u) ≤ |u.firstMoment| := by
  have hm := matrixIdentity_7 A.toGaussianGeometry
  obtain ⟨mem, self, -⟩ := projIdentity (isClosedInProof_2 (X := A.M.F)).1 isClosedInProof_2.2 u
  change conePairing u (polynomialIff u) = radius (polynomialIff u) ^ 2 at self
  have c : (polynomialIff u).shiftByNegFirstMoment = 0 := A.valueEqZero_97 _ fun g => mem g
  have n := L2Filtration.powIdentity_3 hm (polynomialIff u)
  have i := L2Filtration.matrixIdentity_23 hm u (polynomialIff u)
  rw [c, RadialMetricAction.valueEqZero_8] at n
  rw [c, matrixEqZero] at i
  have a := (pow_left_inj₀ (abs_nonneg (polynomialIff u).firstMoment) (valueNonneg (polynomialIff u)) two_ne_zero).1
    (by rw [sq_abs]; linarith)
  nlinarith [abs_mul u.firstMoment (polynomialIff u).firstMoment, le_abs_self (u.firstMoment * (polynomialIff u).firstMoment), valueNonneg (polynomialIff u),
    abs_nonneg u.firstMoment]

end ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
