import P.LocalDegreesAtPrimes.ImageDefectEstimates.DataResCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace PrimesDataCondition

section Over
variable {A₀ : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem finrankBoundIdentity_10 (π : Pair F) (t : Matrix κ ι ℤ) : (intMatrixCast (𝓞 F) t).map π.finrankBound = intMatrixCast (AlgebraicClosureZMod π.1) t := by
  ext i j
  simp [intMatrixCast]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem matrixIdentity_108 (t : Matrix κ ι ℤ) : mvPolynomialFractionRing (intMatrixCast (𝓞 F) t) = intMatrixCast F t := by
  ext i j
  simp [intMatrixCast, mvPolynomialFractionRing]

theorem redBound_2 (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (intMatrixCast _ t) ≤ B.red π (S.map (intMatrixCast F t)) := by
  simpa only [finrankBoundIdentity_10, matrixIdentity_108] using B.pairMatrix π (intMatrixCast (𝓞 F) t) S

theorem redEqTop (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  FiniteMassSubmoduleSystem.aEqB_4 le_top (by rw [B.finrankBoundPolynomialIdentity, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, B.mass, (A₀.res π.1).mass])

omit [Fintype ι] [Fintype κ] in
private theorem castRingHomTransposeEq (R : Type) [CommRing R] (f : κ → ι) : intMatrixCast R (matrixInProof_76 ℤ f) = matrixInProof_76 R f :=
  matrixIdentity_112 (Int.castRingHom R) f

omit [Fintype ι] [Fintype κ] in
private theorem transposeIdentity_2 (R : Type) [CommRing R] (f : κ → ι) :
    intMatrixCast R (matrixInProof_76 ℤ f).transpose = (matrixInProof_76 R f).transpose := by
  rw [← castRingHomTransposeEq R]
  rfl

private theorem equivIdentity_4 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (U : ι → M.Sub Unit) :
    BinaryForms.piSubspace U = Finset.univ.inf fun j => (U j).comap (matrixInProof_76 K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

open SubmoduleSystem.Sub in
theorem redEqSupportMonomial (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (BinaryForms.piSubspace U) = BinaryForms.piSubspace fun j => B.red π (U j) := by
  classical
  rw [equivIdentity_4, equivIdentity_4]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (univLeB _ _ (matrixEqOne_16 _ ι) fun j => ?_)
  · rw [← castRingHomTransposeEq]
    exact comapSubmoduleIff_3.1 ((redBound_2 B π (matrixInProof_76 ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (comapSubmoduleIff_3.2 (castRingHomTransposeEq F _ ▸ Finset.inf_le hj))))
  · rw [← transposeIdentity_2]
    exact (redBound_2 B π (matrixInProof_76 ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (transposeIdentity_2 F _ ▸ matrixLeUniv U j))

theorem redEqLam {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (RedDisjointEmptyLeftTheory.lam z R) = RedDisjointEmptyLeftTheory.lam (fun v => B.resInProof π (z v)) R := by
  rw [RedDisjointEmptyLeftTheory.lam, RedDisjointEmptyLeftTheory.lam, redEqSupportMonomial]
  rfl
end Over

variable (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)

theorem subDirectSumSubmodules_3 (e : ℕ) : A.B.IsStepGenerated ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R)) :=
  SubmoduleSystem.GeneratedBy.directSumSubmodules (SubmoduleSystem.GeneratedBy.top _) (by
    rw [RedDisjointEmptyLeftTheory.lam, equivIdentity_4]
    exact SubmoduleSystem.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _)

theorem subEqRes (π : A.PrImpl) (E' : BinaryForms.Data (A.A₀.res π.1).M k) (h : E.ResCondition π E') (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R)).map
          (intMatrixCast A.F (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R))).map
          (intMatrixCast _ (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e))))).toReal := by
  have hΓ := RedDisjointEmptyLeftTheory.lamIdentity_7 E.toData E.cast E.one e
  have hLe_67 : E'.sections e = (A.B.red π (RedDisjointEmptyLeftTheory.lam E.z E.R)).comap (intMatrixCast _ (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)) := by
    rw [RedDisjointEmptyLeftTheory.lamIdentity_7 E' h.1 E.one, redEqLam, h.2.2, funext h.2.1]
  have g₁ := RedDisjointEmptyLeftTheory.selIdentityLeRfl (intMatrixCast A.F (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)) (RedDisjointEmptyLeftTheory.lam E.z E.R)
  have g₂ := RedDisjointEmptyLeftTheory.selIdentityLeRfl (intMatrixCast (AlgebraicClosureZMod π.1) (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e))
    (A.B.red π (RedDisjointEmptyLeftTheory.lam E.z E.R))
  unfold RedDisjointEmptyLeftTheory.evalDistinctEqComapSubmodule at g₁ g₂
  rw [← RedDisjointEmptyLeftTheory.oneApplyEq] at g₁ g₂
  have below := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast A.F (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R))
  have above := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast (AlgebraicClosureZMod π.1) (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).directSum (A.B.red π (RedDisjointEmptyLeftTheory.lam E.z E.R)) := by
    rw [A.B.polynomialIdentityIdentity_3, redEqTop]
  rw [FiniteMassSubmoduleSystem.relEqSub (redBound_2 A.B π _ _), A.B.finrankBoundPolynomialIdentity, hΓ, hLe_67, ← g₁, ← g₂]
  rw [A.B.finrankBoundPolynomialIdentity] at above
  rw [sum] at above
  rw [sum]
  linarith

end PrimesDataCondition

open PrimesDataCondition in
theorem subNonnegTransGe : PrimesDataCondition := by
  intro A k E P s E' e h
  have powNeZero := fun τ (hτ : τ ∈ s) => subEqRes A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((powNeZero τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.polynomialIdentityBound P s (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e))
    ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R))
  rw [← NumberFieldPrimesPlaceDegData.relGrpOver] at bound
  have fin : A.B.relGrpOver P (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e)) _ (subDirectSumSubmodules_3 A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FiniteMassSubmoduleSystem.relDistinct _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl powNeZero, SubmoduleMaskElimMaskData.dim]
  exact real

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
