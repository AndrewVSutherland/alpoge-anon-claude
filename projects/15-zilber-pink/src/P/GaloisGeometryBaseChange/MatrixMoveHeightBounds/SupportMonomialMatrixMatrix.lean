module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.HeightLog
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ResE
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.RedEqSupportMonomial
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ToFunInvFun
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogBound
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ELeMatrix
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MatrixMatrix
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsUnitGtElim
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

namespace InfSubTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def supportMonomialMatrixMatrix_2 {k : ℕ} (existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (R : Fin k → ℕ) : (𝓞 L)[X] :=
  ∏ v, BinaryForms.rowPolynomial (existsIsUnitFactorial v) 0 ^ (2 * R v)

theorem supportMonomialIdentity_21 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) :
    (BinaryForms.rowPolynomial g 0).map φ = BinaryForms.rowPolynomial (g.map φ) 0 := by
  simp [BinaryForms.rowPolynomial, Matrix.map_apply]

theorem supportMonomialEqToF {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e e' : ℕ) :
    BinaryForms.polyMulMatrix E.vanishingPoly e e' = toF (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_2 E.existsIsUnitFactorial E.R) e e') := by
  show _ = (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_2 E.existsIsUnitFactorial E.R) e e').map (algebraMap (𝓞 L) L)
  rw [BinaryForms.matrixIdentity_66]
  congr 1
  simp only [BinaryForms.Data.vanishingPoly, supportMonomialMatrixMatrix_2, Polynomial.map_prod, Polynomial.map_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [E.cast v, supportMonomialIdentity_21]

theorem supportMonomialIdentity_13 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (q : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res q.1.P).M k)
    (hE : E.ResCondition q E') (e e' : ℕ) :
    (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_2 E.existsIsUnitFactorial E.R) e e').map q.1.ι = BinaryForms.polyMulMatrix E'.vanishingPoly e e' := by
  obtain ⟨hg, -, hR⟩ := hE
  rw [BinaryForms.matrixIdentity_66]
  congr 1
  simp only [BinaryForms.Data.vanishingPoly, supportMonomialMatrixMatrix_2, Polynomial.map_prod, Polynomial.map_pow, hR]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hg v, supportMonomialIdentity_21]

theorem toFEqMatrix_2 {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toF (toidealMvPowerSeries t : Matrix κ' κ (𝓞 L)) : Matrix κ' κ L) = intMatrixCast L t := by
  ext i j
  simp [toF, toidealMvPowerSeries, intMatrixCast]

theorem matrixIdentity_682 {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P) {κ κ' : Type} (t : Matrix κ' κ ℤ) :
    (toidealMvPowerSeries t : Matrix κ' κ (𝓞 L)).map ι = intMatrixCast (AlgebraicClosureZMod P) t := by
  ext i j
  simp [toidealMvPowerSeries, intMatrixCast]

theorem redLeSubmoduleSystem {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (q : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res q.1.P).M k)
    (hE : E.ResCondition q E') (e : ℕ) (J : Type) [Fintype J] [DecidableEq J] :
    (h.res q).red (SubmoduleSystem.Sub.pi fun _ : J => E.sections e) ≤ SubmoduleSystem.Sub.pi fun _ : J => E'.sections e := by
  rw [SubmoduleSystem.Sub.subEqUniv, SubmoduleSystem.Sub.subEqUniv]
  refine Finset.le_inf fun j _ => ?_
  have h1 : (h.res q).red (Finset.univ.inf fun j : J => (E.sections e).comap (selImpl L fun i : Fin e => (i, j))) ≤
      (h.res q).red ((E.sections e).comap (selImpl L fun i : Fin e => (i, j))) :=
    (h.res q).red.monotone (Finset.inf_le (Finset.mem_univ j))
  have h2 : (selImpl L fun i : Fin e => (i, j)) = toF (selImpl (𝓞 L) fun i : Fin e => (i, j)) := by
    rw [toF, mulVecLinInProof_2]
  rw [h2] at h1
  refine h1.trans (((h.res q).redBound _ _).trans ?_)
  rw [mulVecLinInProof_2]
  exact SubmoduleSystem.Sub.monotoneSetoid _ (h.resBound E q E' hE e)

theorem finInProof {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ) : h.W.IsStepGenerated (E.sections e) := by
  unfold BinaryForms.Data.sections
  exact BinaryForms.DetFinTwoValSuccTheory.submoduleSystemSub fun v =>
    SubmoduleSystem.GeneratedBy.map _ (BinaryForms.KroneckerWordTheory.submoduleSystem fun _ => (E.fin v).2 _)

theorem relLeMatrix {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ) (he : e ≤ 2 * E.sumR) (q : valuationSubringInProof L)
    (E' : BinaryForms.Data (h.A.res q.1.P).M k) (hE : E.ResCondition q E')
    (hfin : (h.detEqFromCols q).rankLeMinpoly (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e (e + 2 * E.sumR)) : Matrix _ _ (𝓞 L))
      (SubmoduleSystem.Sub.pi fun _ : Fin (e + 2 * E.sumR - e + 1) => E.sections e) ≠ ∞) :
    RealValuedLattice.rel ((h.res q).red (E.saturatedHullFamily e e)) (E'.saturatedHullFamily e e) ≤
      ((h.detEqFromCols q).rankLeMinpoly (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e (e + 2 * E.sumR)) : Matrix _ _ (𝓞 L))
        (SubmoduleSystem.Sub.pi fun _ : Fin (e + 2 * E.sumR - e + 1) => E.sections e)).toReal := by
  have hCardLeR : E'.sumR = E.sumR := by
    show ∑ v, E'.R v = ∑ v, E.R v
    rw [hE.2.2]
  have hm : min e (2 * E.sumR + 1) = e := by omega
  have hF : E.saturatedHullFamily e e = (E.generatedSections e (e + 2 * E.sumR)).comap (BinaryForms.polyMulMatrix E.vanishingPoly e (e + 2 * E.sumR)) := by
    unfold BinaryForms.Data.saturatedHullFamily
    rw [hm]
  have hF' : E'.saturatedHullFamily e e = (E'.generatedSections e (e + 2 * E.sumR)).comap (BinaryForms.polyMulMatrix E'.vanishingPoly e (e + 2 * E.sumR)) := by
    unfold BinaryForms.Data.saturatedHullFamily
    rw [hCardLeR, hm]
  have hJImpl : E.generatedSections e (e + 2 * E.sumR) = (SubmoduleSystem.Sub.pi fun _ : Fin (e + 2 * E.sumR - e + 1) => E.sections e).map
      (toF (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e (e + 2 * E.sumR)) : Matrix _ _ (𝓞 L))) := by
    rw [ResTrivTheory.submoduleSystemIdentity_19, toFEqMatrix_2]
  have s1 : (h.res q).red (E.saturatedHullFamily e e) ≤
      ((h.res q).red (E.generatedSections e (e + 2 * E.sumR))).comap (BinaryForms.polyMulMatrix E'.vanishingPoly e (e + 2 * E.sumR)) := by
    rw [hF, supportMonomialEqToF, ← supportMonomialIdentity_13 h E q E' hE]
    exact (h.res q).redBound _ _
  have s2 : RealValuedLattice.rel ((h.res q).red (E.saturatedHullFamily e e)) (E'.saturatedHullFamily e e) ≤
      RealValuedLattice.rel ((h.res q).red (E.generatedSections e (e + 2 * E.sumR))) (E'.generatedSections e (e + 2 * E.sumR)) := by
    rw [hF']
    refine (RealValuedLattice.relBound_3 s1 _).trans ?_
    have := MeasuredSubmoduleSystem.relBound_8 _ (BinaryForms.polyMulMatrix E'.vanishingPoly e (e + 2 * E.sumR))
      ((h.res q).red (E.generatedSections e (e + 2 * E.sumR))) (E'.generatedSections e (e + 2 * E.sumR))
    rw [← FiniteMassSubmoduleSystem.relIdentity_4, ← FiniteMassSubmoduleSystem.relIdentity_4]
    exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) this
  have s3Impl : ((h.res q).red (SubmoduleSystem.Sub.pi fun _ : Fin (e + 2 * E.sumR - e + 1) => E.sections e)).map
      ((toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e (e + 2 * E.sumR)) : Matrix _ _ (𝓞 L)).map q.1.ι) ≤ E'.generatedSections e (e + 2 * E.sumR) := by
    rw [ResTrivTheory.submoduleSystemIdentity_19, matrixIdentity_682]
    exact SubmoduleSystem.Sub.monoIdentity _ (redLeSubmoduleSystem h E q E' hE e _)
  have s4Impl := (h.res q).matrixSub_3 (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e (e + 2 * E.sumR)) : Matrix _ _ (𝓞 L))
    (SubmoduleSystem.Sub.pi fun _ : Fin (e + 2 * E.sumR - e + 1) => E.sections e)
  refine s2.trans ((RealValuedLattice.relBound _ s3Impl).trans ?_)
  rw [← FiniteMassSubmoduleSystem.relIdentity_4, hJImpl]
  exact ENNReal.toReal_mono hfin s4Impl

end InfSubTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

open InfSubTheory in
theorem valuationSubringBound_2 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.sumR →
    ∃ g : valuationSubringInProof L → ℝ, (∀ q, 0 ≤ g q) ∧ (∀ s : Finset (valuationSubringInProof L), ∑ q ∈ s, g q * h.logCard q ≤ heightLog h c E 1) ∧
      ∀ (q : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res q.1.P).M k), E.ResCondition q E' →
        RealValuedLattice.rel ((h.res q).red (E.saturatedHullFamily e e)) (E'.saturatedHullFamily e e) ≤ g q := by
  obtain ⟨c, hc, hvImpl⟩ := eLeMatrix h
  refine ⟨c, hc, fun {k} E e he1 he2Impl => ?_⟩
  have hX : h.W.IsStepGenerated (SubmoduleSystem.Sub.pi fun _ : Fin (e + 2 * E.sumR - e + 1) => E.sections e) :=
    submoduleSystemSub_3 h _ fun _ => finInProof h E e
  obtain ⟨hfin, hsum⟩ := logBound_49 h (toidealMvPowerSeries (ResTrivTheory.matrixInProof_95 e (e + 2 * E.sumR)) : Matrix _ _ (𝓞 L)) _ hX
  exact ⟨fun q => _, fun q => ENNReal.toReal_nonneg, fun s => (hsum s).trans (hvImpl E e he1 he2Impl),
    fun q E' hE => relLeMatrix h E e he2Impl q E' hE (hfin q)⟩

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory
