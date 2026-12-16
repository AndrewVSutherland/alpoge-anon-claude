module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.Matrix
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PowLeAdd
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.RedEqSupportMonomial
public import P.GaloisGeometryBaseChange.BaseChangeData.SubEqEquiv
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace ToRealSumSumProdDistribTheory

theorem matrixOneApplyEq {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι R) :
    (RedDisjointEmptyLeftTheory.evalDistinctElim t).map f = RedDisjointEmptyLeftTheory.evalDistinctElim (t.map f) := by
  ext i j
  rcases j with j | j
  · simp [RedDisjointEmptyLeftTheory.evalDistinctElim]
  · by_cases hij : i = j <;> simp [RedDisjointEmptyLeftTheory.evalDistinctElim, Matrix.one_apply, hij]

theorem comapSubmoduleEqSub_5 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι K) (Λ : M.Sub κ) :
    FiniteMassSubmoduleSystem.rank (Λ.comap t) = FiniteMassSubmoduleSystem.rank ((⊤ : M.Sub ι).directSum Λ) -
      FiniteMassSubmoduleSystem.rank (((⊤ : M.Sub ι).directSum Λ).map (RedDisjointEmptyLeftTheory.evalDistinctElim t)) := by
  have h1 := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (RedDisjointEmptyLeftTheory.evalDistinctElim t) ((⊤ : M.Sub ι).directSum Λ)
  have h2 := RedDisjointEmptyLeftTheory.selIdentityLeRfl t Λ
  unfold RedDisjointEmptyLeftTheory.evalDistinctEqComapSubmodule at h2
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem subBound_2 (p : valuationSubringInProof L) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (E' : BinaryForms.Data (h.A.res p.1.P).M k) (hE : E.ResCondition p E')
    (e : ℕ) (hfin : (h.detEqFromCols p).rankLeMinpoly (RedDisjointEmptyLeftTheory.evalDistinctElim (matrixInProof_182 E.existsIsUnitFactorial E.R e))
      ((⊤ : h.W.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R)) ≠ ∞) :
    FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) ≤
      ((h.detEqFromCols p).rankLeMinpoly (RedDisjointEmptyLeftTheory.evalDistinctElim (matrixInProof_182 E.existsIsUnitFactorial E.R e))
        ((⊤ : h.W.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R))).toReal := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.sections e = (RedDisjointEmptyLeftTheory.lam E.z E.R).comap ((matrixInProof_182 E.existsIsUnitFactorial E.R e).map (algebraMap (𝓞 L) L)) :=
    lamIdentity_13 (algebraMap (𝓞 L) L) E.toData E.existsIsUnitFactorial E.cast E.one e
  have h2 : E'.sections e = (RedDisjointEmptyLeftTheory.lam E'.z E'.R).comap ((matrixInProof_182 E.existsIsUnitFactorial E'.R e).map p.1.ι) :=
    lamIdentity_13 p.1.ι E' E.existsIsUnitFactorial hg E.one e
  have hΛ : RedDisjointEmptyLeftTheory.lam E'.z E.R = (h.res p).red (RedDisjointEmptyLeftTheory.lam E.z E.R) := by
    unfold RedDisjointEmptyLeftTheory.lam
    rw [DepSubalgebraEndDegreeDepData.redEqSupportMonomial]
    congr 1
    funext i
    rw [hz]
    simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2]
  rw [hR] at h2
  rw [hΛ] at h2
  set t := matrixInProof_182 E.existsIsUnitFactorial E.R e
  set Λ := RedDisjointEmptyLeftTheory.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).directSum Λ
  have hS : (⊤ : (h.A.res p.1.P).M.Sub (Fin e)).directSum ((h.res p).red Λ) = (h.res p).red S := by
    rw [(h.res p).polynomialIdentityIdentity_3, DepSubalgebraEndDegreeDepData.redEqTop_4]
  have hmapImpl : ((h.res p).red S).map ((RedDisjointEmptyLeftTheory.evalDistinctElim t).map p.1.ι) ≤
      (h.res p).red (S.map ((RedDisjointEmptyLeftTheory.evalDistinctElim t).map (algebraMap (𝓞 L) L))) :=
    (h.res p).polynomialIdentityBound _ S
  have hrel : (h.A.res p.1.P).M.rel ((h.res p).red (S.map ((RedDisjointEmptyLeftTheory.evalDistinctElim t).map (algebraMap (𝓞 L) L))))
      (((h.res p).red S).map ((RedDisjointEmptyLeftTheory.evalDistinctElim t).map p.1.ι)) ≤ (h.detEqFromCols p).rankLeMinpoly (RedDisjointEmptyLeftTheory.evalDistinctElim t) S :=
    (h.res p).matrixSub_3 _ S
  have a1 := comapSubmoduleEqSub_5 (t.map p.1.ι) ((h.res p).red Λ)
  have a2 := comapSubmoduleEqSub_5 (t.map (algebraMap (𝓞 L) L)) Λ
  rw [hS, ← matrixOneApplyEq] at a1
  rw [← matrixOneApplyEq] at a2
  have a3 := (h.res p).finrankBoundPolynomialIdentity S
  have a4Impl := (h.res p).finrankBoundPolynomialIdentity (S.map ((RedDisjointEmptyLeftTheory.evalDistinctElim t).map (algebraMap (𝓞 L) L)))
  have ackBound_2 := FiniteMassSubmoduleSystem.relEqSub hmapImpl
  have ackBound_3 := ENNReal.toReal_mono hfin hrel
  rw [h1, h2]
  linarith

theorem sumLeSubmoduleSystem (P : Nat.Primes) {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (lamInProof_78 : h.W.IsStepGenerated (RedDisjointEmptyLeftTheory.lam E.z E.R))
    (s : Finset (valuationSubringInProof L)) (hs : ∀ p ∈ s, p.1.P = P) (e : ℕ) (g : valuationSubringInProof L → ℝ)
    (hg : ∀ p ∈ s, ∃ E' : BinaryForms.Data (h.A.res p.1.P).M k, E.ResCondition p E' ∧
      g p = FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)) :
    ∑ p ∈ s, g p ≤
      h.A.localImageDefect P (RedDisjointEmptyLeftTheory.evalDistinctElim (idealMemAdjoin h.ω (matrixInProof_182 E.existsIsUnitFactorial E.R e)))
        (SubmoduleSystem.Sub.directSum ⊤ (h.e (RedDisjointEmptyLeftTheory.TruncCarrier E.R) (RedDisjointEmptyLeftTheory.lam E.z E.R))) := by
  set t := matrixInProof_182 E.existsIsUnitFactorial E.R e
  set Λ := RedDisjointEmptyLeftTheory.lam E.z E.R
  set S := (⊤ : h.W.M.Sub (Fin e)).directSum Λ
  have hW : h.A.IsStepGenerated (SubmoduleSystem.Sub.directSum (⊤ : h.A.M.Sub (Fin e × h.D)) (h.e (RedDisjointEmptyLeftTheory.TruncCarrier E.R) Λ)) :=
    ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules ArithmeticGaussianGeometry.subInProof_24 (h.submoduleSystemFinrank _ lamInProof_78)
  have hfin : h.A.localImageDefectENNReal P (RedDisjointEmptyLeftTheory.evalDistinctElim (idealMemAdjoin h.ω t))
      (SubmoduleSystem.Sub.directSum ⊤ (h.e (RedDisjointEmptyLeftTheory.TruncCarrier E.R) Λ)) ≠ ∞ :=
    ArithmeticGaussianGeometry.matrixDistinct P (h.deg.summable _ _ hW)
  have hA : h.A.localImageDefectENNReal P (idealMemAdjoin h.ω (RedDisjointEmptyLeftTheory.evalDistinctElim t)) (h.e _ S) =
      h.A.localImageDefectENNReal P (RedDisjointEmptyLeftTheory.evalDistinctElim (idealMemAdjoin h.ω t)) (SubmoduleSystem.Sub.directSum ⊤ (h.e (RedDisjointEmptyLeftTheory.TruncCarrier E.R) Λ)) := by
    rw [SumProdDistribMapInfTheory.subEqEquiv h.toExt Λ, SumProdDistribMapInfTheory.submatrixIdentity_12]
    exact ArithmeticGaussianGeometry.submatrixIdentity_4 P (Equiv.sumProdDistrib (Fin e) (RedDisjointEmptyLeftTheory.TruncCarrier E.R) h.D).symm
      (Equiv.refl _) _ _
  have hsum := h.matrixIdentity_85 P s hs (RedDisjointEmptyLeftTheory.evalDistinctElim t) S
  rw [hA] at hsum
  have hNeInProof : ∀ p ∈ s, (h.detEqFromCols p).rankLeMinpoly (RedDisjointEmptyLeftTheory.evalDistinctElim t) S ≠ ∞ := fun p hp =>
    ne_top_of_le_ne_top hfin ((Finset.single_le_sum (fun _ _ => zero_le) hp).trans hsum)
  rw [ArithmeticGaussianGeometry.toRealIdentity]
  calc ∑ p ∈ s, g p ≤ ∑ p ∈ s, ((h.detEqFromCols p).rankLeMinpoly (RedDisjointEmptyLeftTheory.evalDistinctElim t) S).toReal := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨E', hEImpl, hgp⟩ := hg p hp
        rw [hgp]
        exact subBound_2 h p E E' hEImpl e (hNeInProof p hp)
    _ = (∑ p ∈ s, (h.detEqFromCols p).rankLeMinpoly (RedDisjointEmptyLeftTheory.evalDistinctElim t) S).toReal := (ENNReal.toReal_sum hNeInProof).symm
    _ ≤ _ := ENNReal.toReal_mono hfin hsum

end ToRealSumSumProdDistribTheory

end ZeroFreeHalfPlane.Field
