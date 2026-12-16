module
public import P.VarietiesOverNumberFields.ProjBasicOpens.HpropHsmooth

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial NumberField

attribute [local instance] MvPolynomial.gradedAlgebra

instance instIsIntegral : IsIntegral schemeInProof_2 := irreducibleSpaceAlgebraicGeometry

instance instIsProper : IsProper schemeSpec := finiteTypeMvPolynomial_2

instance instSmoothOfRelativeDimension : SmoothOfRelativeDimension 1 schemeSpec := unfoldIsZariskiLocalAtSource

instance instOpens : Nonempty (opensInProof_2 0) := specCommRingCat_3 0

noncomputable def functionFieldInProof_5 : Fin 2 → schemeInProof_2.functionField :=
  ![1, functionFieldInProof_2]

noncomputable def affineOpensInProof (b : Fin 2) : schemeInProof_2.affineOpens :=
  ⟨opensInProof_2 b, Proj.isAffineOpen_basicOpen _ _ (mvPolynomialMembership_5 b) one_pos⟩

private lemma regAt_6 (x : schemeInProof_2) : RegAt x 1 :=
  ⟨1, map_one _⟩

private lemma adjoinIdentity_9 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

noncomputable def toBaseDim : SchemeToBaseSpecToBaseData ℚ where
  X := schemeInProof_2
  toBase := schemeSpec
  dim := 1
  algebra := schemeFunctionField
  algebraMap_eq := rfl
  M := 1
  coord := functionFieldInProof_5
  coordNeZero i := by
    have ht : (functionFieldInProof_2 : schemeInProof_2.functionField) ≠ 0 := unfoldFunctionField
    fin_cases i
    · simp [functionFieldInProof_5]
    · simpa [functionFieldInProof_5] using ht
  chartImpl := affineOpensInProof
  chartIffMvPolynomial b x := by
    fin_cases b
    · refine (algebraMapPresheaf x).1.trans ?_
      simp [Fin.forall_fin_two, functionFieldInProof_5, regAt_6]
    · have ht : (functionFieldInProof_2 : schemeInProof_2.functionField) ≠ 0 := unfoldFunctionField
      refine (algebraMapPresheaf x).2.trans ?_
      simp [Fin.forall_fin_two, functionFieldInProof_5, regAt_6, div_self ht]
  hChartMembership x := (projMemBasicOpen x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  hChartIff b y := by
    let _ := schemeFunctionField
    have ht : (functionFieldInProof_2 : schemeInProof_2.functionField) ≠ 0 := unfoldFunctionField
    fin_cases b
    · refine (arithmeticSchemeSetting_5 y).1.trans ?_
      have : (Set.range fun i => functionFieldInProof_5 i / functionFieldInProof_5 0) =
          insert 1 {functionFieldInProof_2} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, functionFieldInProof_5, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, adjoinIdentity_9]
    · refine (arithmeticSchemeSetting_5 y).2.trans ?_
      have : (Set.range fun i => functionFieldInProof_5 i / functionFieldInProof_5 1) =
          insert 1 {functionFieldInProof_2⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, functionFieldInProof_5, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, adjoinIdentity_9]

section

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

noncomputable abbrev coordInProof_5 : toBaseDim.K :=
  toBaseDim.coord 1

noncomputable def mvPolynomialInProof_163 : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  X 0 * X 1 * (X 1 - X 0)

noncomputable def topologicalSpaceCloseds : TopologicalSpace.Closeds schemeInProof_2 :=
  ⟨ProjectiveSpectrum.zeroLocus submoduleMvPolynomial_5 {X 0 * X 1 * (X 1 - X 0)},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

noncomputable def idealSheafData_2 : schemeInProof_2.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal topologicalSpaceCloseds

noncomputable def aevalCoord (b : Fin 2) : toBaseDim.K :=
  aeval (fun i => toBaseDim.coord i / toBaseDim.coord b)
    (mvPolynomialInProof_163.map (algebraMap (𝓞 ℚ) ℚ))

noncomputable def dimInProof_11 :
    Fin 2 → ⋀[toBaseDim.K]^toBaseDim.dim
      Ω[toBaseDim.K⁄ℚ] :=
  ![exteriorPower.ιMulti _ _ fun _ => (coordInProof_5 * (coordInProof_5 - 1))⁻¹ •
      KaehlerDifferential.D ℚ toBaseDim.K coordInProof_5,
    exteriorPower.ιMulti _ _ fun _ => (coordInProof_5 - 1)⁻¹ •
      KaehlerDifferential.D ℚ toBaseDim.K coordInProof_5]

end

end Arithmetic.V.SchemeSetting
