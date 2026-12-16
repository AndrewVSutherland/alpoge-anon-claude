import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition.filterInProof.SubmoduleSizesCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

theorem hCompInProof (hV : SubmoduleConditionZSubmodule) (hZN : SubmodulePrimesCondition_2) : SubmoduleSizesCondition_2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hHComp_3, -, -, -, onePointInfty_2, hZInProof, -, -, -, -, -, -, -,
      hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz hZImpl hp
  have hz0Impl : 0 ≤ z α := S.hZNonneg _ hz
  obtain ⟨g, hg⟩ := hHComp_3 (Z α) (z α) π hZImpl hz0Impl
  obtain ⟨fL, lL, matrixIdentityToLieHom, hL⟩ := S.sizesLift (z α) hz j
  obtain ⟨y, xEqZero, valueEqZero_14, ny, ly⟩ := TransIsBigOCeilLtAddOneTheory.existsAlgebraMapRange d (fL.valuationStrictBound g) ξ
  refine ⟨y, xEqZero, ly _ (TransIsBigOCeilLtAddOneTheory.mapTopMapBot lL g), ?_, ?_⟩
  · rw [d.actNatAbsEq g fL] at valueEqZero_14
    exact valueEqZero_14.trans (mul_le_mul_of_nonneg_left matrixIdentityToLieHom ξ.coe_nonneg)
  intro P hP E hE
  have hZP := S.lamInProof_3 P hP
  obtain ⟨subalgebraInProof_4, hE0, hSubalgebra_3⟩ := hL P hP
  have loc : Loc (ResidueGeometry.submoduleInProof_60 (z α) 0) := ⟨_, ResidueGeometry.dependsOnSubmodule (z α) 0⟩
  have h1 := hZInProof _ _ _ _ hE0 (fun _ => loc) g
  have hoff : subalgebraMvPolynomial (submoduleInProof_21 g fun _ : Unit => ResidueGeometry.submoduleInProof_60 (z α) 0) (fun _ : Unit => Z α) π := by
    unfold subalgebraMvPolynomial submoduleInProof_21
    simpa using hg
  have h1Impl := onePointInfty_2 _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (IsBigOReflAsymptoticsTheory.only α)
  have isOpenMemTarget := hZN S (fun _ : Unit => Z α) P (fun u => moveVar g (subalgebraInProof_4 u)) (E ∘ IsBigOReflAsymptoticsTheory.only α)
      (S.realInProof_14 + π) p
    (Pi.single ((), j) 1) hP h1Impl h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at isOpenMemTarget
  have valuationEqOne_5 : g • S.ζ P subalgebraInProof_4 (Pi.single ((), j) 1) =
      S.ζ P (fun u => moveVar g (subalgebraInProof_4 u)) (Pi.single ((), j) 1) :=
    hZP.zMod_5 subalgebraInProof_4 _ g hE0.1
  have logDetEqMax : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ IsBigOReflAsymptoticsTheory.only α) (Pi.single ((), j) 1) :=
    IsBigOReflAsymptoticsTheory.singleIdentity_23 hZP hE.1 (α, j) 1
  have smImpl : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← hZP.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.reduceFiltration P (ξ • A.toGaussianGeometry.actFiltration g (S.lift (z α) j)) =
      ξ • (A.res P).actFiltration g (A.reduceFiltration P (S.lift (z α) j)) := by
    rw [ArithmeticGaussianGeometry.resIdentity, ArithmeticGaussianGeometry.resIdentity_5]
  have t1 : dist (A.reduceFiltration P y) (A.reduceFiltration P (ξ • A.toGaussianGeometry.actFiltration g (S.lift (z α) j))) ≤ 2 :=
    ((ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).actFiltration g (A.reduceFiltration P (S.lift (z α) j)))
      (g • S.ζ P subalgebraInProof_4 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, ((A.res P).isometryInProof_2 g).dist_eq]
    exact hSubalgebra_3
  have t2 : dist ((A.res P).actFiltration g (A.reduceFiltration P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.binEntropyBound (S.realInProof_14 + π + p) := by
    rw [logDetEqMax]
    calc _ ≤ dist ((A.res P).actFiltration g (A.reduceFiltration P (S.lift (z α) j)))
          (g • S.ζ P subalgebraInProof_4 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P subalgebraInProof_4 (Pi.single ((), j) 1))
              (S.ζ P (E ∘ IsBigOReflAsymptoticsTheory.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.binEntropyBound (S.realInProof_14 + π + p) := by
          exact add_le_add iso (by rw [valuationEqOne_5]; exact isOpenMemTarget)
  calc dist (A.reduceFiltration P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P (ξ • A.toGaussianGeometry.actFiltration g (S.lift (z α) j))) +
        dist (A.reduceFiltration P (ξ • A.toGaussianGeometry.actFiltration g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.binEntropyBound (S.realInProof_14 + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, smImpl, RadialMetricAction.distIdentity]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.binEntropyBound (S.realInProof_14 + π + p)) + 2 := by ring

theorem hCompInProof_2 : HeightTransferCondition_42 := fun hV _ hZN _ => hCompInProof hV hZN

end Arithmetic.E.InlCondition.filterInProof.SubmoduleSizesCondition_2
