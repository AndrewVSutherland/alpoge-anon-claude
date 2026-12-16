module
public import P.VarietiesOverNumberFields.ProjBasicOpens.OpensConditionCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial SchemeToBaseSpecToBaseData

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def functionFieldInProof_4 [IsIntegral schemeInProof_2] [Nonempty (opensInProof_2 0)] :
    Fin 2 → schemeInProof_2.functionField :=
  ![1, functionFieldInProof_2]

private lemma regAt_6 [IsIntegral schemeInProof_2] (x : schemeInProof_2) :
    RegAt x 1 :=
  ⟨1, map_one _⟩

private lemma adjoinIdentity_9 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

private noncomputable def toBaseDim_3 [IsIntegral schemeInProof_2] [IsProper schemeSpec]
    [SmoothOfRelativeDimension 1 schemeSpec] [Nonempty (opensInProof_2 0)]
    (hNeInProof : IsIntegralSchemeCondition) (hcov : SchemeOpensCondition_2) (hmem : IsIntegralSchemeCondition_3)
    (hreg : IsIntegralSchemeCondition_4) : SchemeToBaseSpecToBaseData ℚ where
  X := schemeInProof_2
  toBase := schemeSpec
  dim := 1
  algebra := schemeFunctionField
  algebraMap_eq := rfl
  M := 1
  coord := functionFieldInProof_4
  coordNeZero i := by
    fin_cases i
    · simp [functionFieldInProof_4]
    · simpa [functionFieldInProof_4] using hNeInProof
  chartImpl i := ⟨opensInProof_2 i, Proj.isAffineOpen_basicOpen _ _ (mvPolynomialMembership_5 i) one_pos⟩
  chartIffMvPolynomial b x := by
    fin_cases b
    · refine (hmem x).1.trans ?_
      simp [Fin.forall_fin_two, functionFieldInProof_4, regAt_6]
    · have ht : (functionFieldInProof_2 : schemeInProof_2.functionField) ≠ 0 := hNeInProof
      refine (hmem x).2.trans ?_
      simp [Fin.forall_fin_two, functionFieldInProof_4, regAt_6, div_self ht]
  hChartMembership x := (hcov x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  hChartIff b y := by
    let _ := schemeFunctionField
    have ht : (functionFieldInProof_2 : schemeInProof_2.functionField) ≠ 0 := hNeInProof
    fin_cases b
    · refine (hreg y).1.trans ?_
      have : (Set.range fun i => functionFieldInProof_4 i / functionFieldInProof_4 0) = insert 1 {functionFieldInProof_2} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, functionFieldInProof_4, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, adjoinIdentity_9]
    · refine (hreg y).2.trans ?_
      have : (Set.range fun i => functionFieldInProof_4 i / functionFieldInProof_4 1) = insert 1 {functionFieldInProof_2⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, functionFieldInProof_4, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, adjoinIdentity_9]

private lemma exteriorPowerIdentity_15 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) :
    (1 / t) ^ 2 • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) =
      -exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, map_neg, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti,
    Derivation.leibniz_inv]
  simp [one_div]

section

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

variable [IsIntegral schemeInProof_2] [IsProper schemeSpec] [SmoothOfRelativeDimension 1 schemeSpec]
  [Nonempty (opensInProof_2 0)] (hNeInProof : IsIntegralSchemeCondition) (hcov : SchemeOpensCondition_2)
  (hmem : IsIntegralSchemeCondition_3) (hreg : IsIntegralSchemeCondition_4)

private lemma coordEqOne : (toBaseDim_3 hNeInProof hcov hmem hreg).coord 0 = 1 := rfl

private lemma coordEqFunctionField :
    (toBaseDim_3 hNeInProof hcov hmem hreg).coord 1 = functionFieldInProof_2 := rfl

private noncomputable def matrixZMod_5 :
    ⋀[(toBaseDim_3 hNeInProof hcov hmem hreg).K]^(toBaseDim_3 hNeInProof hcov hmem hreg).dim
      Ω[(toBaseDim_3 hNeInProof hcov hmem hreg).K⁄ℚ] :=
  exteriorPower.ιMulti (toBaseDim_3 hNeInProof hcov hmem hreg).K 1
    fun _ => KaehlerDifferential.D ℚ (toBaseDim_3 hNeInProof hcov hmem hreg).K functionFieldInProof_2

private lemma matrixZModNeZero_3 (hdiff : IsIntegralSchemeCondition_2) :
    matrixZMod_5 hNeInProof hcov hmem hreg ≠ 0 := by
  intro h
  apply hdiff
  have := congrArg (exteriorPower.oneEquiv (toBaseDim_3 hNeInProof hcov hmem hreg).K
    Ω[(toBaseDim_3 hNeInProof hcov hmem hreg).K⁄ℚ]) h
  dsimp only [matrixZMod_5] at this
  rw [exteriorPower.oneEquiv_ιMulti] at this
  exact this.trans (LinearEquiv.map_zero _)

private lemma matrixZMod_39 :
    (toBaseDim_3 hNeInProof hcov hmem hreg).ChartAffineOpensCondition ⊤ 2 (matrixZMod_5 hNeInProof hcov hmem hreg) := by
  intro x
  rcases hcov x with hx | hx
  · obtain ⟨s, hs⟩ : RegAt (X := (toBaseDim_3 hNeInProof hcov hmem hreg).X) x functionFieldInProof_2 :=
      (hmem x).1.1 hx
    refine ⟨0, hx, (toBaseDim_3 hNeInProof hcov hmem hreg).chartImpl 0, hx, 1, by simp, 1, fun _ => 1,
      fun _ _ => s, ?_⟩
    simp only [coordEqOne, hs, Finset.univ_unique, Finset.sum_singleton, map_one,
      one_mul, div_one, one_pow]
    rfl
  · obtain ⟨s, hs⟩ : RegAt (X := (toBaseDim_3 hNeInProof hcov hmem hreg).X) x functionFieldInProof_2⁻¹ :=
      (hmem x).2.1 hx
    refine ⟨1, hx, (toBaseDim_3 hNeInProof hcov hmem hreg).chartImpl 1, hx, 1, by simp, 1, fun _ => -1,
      fun _ _ => s, ?_⟩
    simp only [coordEqOne, coordEqFunctionField, hs, Finset.univ_unique,
      Finset.sum_singleton, map_one, one_mul, map_neg, neg_smul, one_smul]
    exact exteriorPowerIdentity_15 (k := ℚ) (K := (toBaseDim_3 hNeInProof hcov hmem hreg).K) functionFieldInProof_2

end

theorem hpropHsmooth : OpensConditionCondition_2 := by
  intro hpropHsmooth_3 hprop hsmooth hnon hcov hNeInProof hmem hreg hdiff hptImpl
  have : IsIntegral schemeInProof_2 := hpropHsmooth_3
  have : IsProper schemeSpec := hprop
  have : SmoothOfRelativeDimension 1 schemeSpec := hsmooth
  have : Nonempty (opensInProof_2 0) := hnon 0
  obtain ⟨pt, iso, hiso⟩ := hptImpl
  exact ⟨toBaseDim_3 hNeInProof hcov hmem hreg, rfl, ⟨⟨pt, iso, hiso⟩⟩, matrixZMod_5 hNeInProof hcov hmem hreg,
    matrixZModNeZero_3 hNeInProof hcov hmem hreg hdiff, matrixZMod_39 hNeInProof hcov hmem hreg⟩

end Arithmetic.V.SchemeSetting
