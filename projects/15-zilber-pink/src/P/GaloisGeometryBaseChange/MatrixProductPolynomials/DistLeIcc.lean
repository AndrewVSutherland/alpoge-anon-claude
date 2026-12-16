module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.Matrix
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.RedEqSupportMonomial
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace CeilIntCastSumNbijTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem supportMonomialIdentity_26 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (BinaryForms.monomialRow x e).map φ = BinaryForms.monomialRow (φ x.1, φ x.2) e := by
  ext i j
  simp [BinaryForms.monomialRow, map_mul, map_pow]

theorem infLeInfRightComapSubmodule {K : Type} [CommRing K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) {A B : M.Sub ι} (hAB : A ≤ B) :
    FiniteMassSubmoduleSystem.rank (B.map t) - FiniteMassSubmoduleSystem.rank (A.map t) ≤ FiniteMassSubmoduleSystem.rank B - FiniteMassSubmoduleSystem.rank A := by
  have hA := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t A
  have hB := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t B
  have hK : FiniteMassSubmoduleSystem.rank (A ⊓ SubmoduleSystem.Sub.comap t ⊥) ≤ FiniteMassSubmoduleSystem.rank (B ⊓ SubmoduleSystem.Sub.comap t ⊥) :=
    FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_inf_right _ hAB)
  linarith

theorem extIffInt {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res p.1.P).M k)
    (hE : E.ResCondition p E') (q : 𝓞 L × 𝓞 L) (hq : E'.subalgebraMvPolynomial (p.1.ι q.1, p.1.ι q.2)) :
    E.subalgebraMvPolynomial ((q.1 : L), (q.2 : L)) := by
  obtain ⟨h0, hvImpl⟩ := hq
  refine ⟨fun h' => h0 ?_, fun v hv0Impl => hvImpl v ?_⟩
  · have h1 : (q.1 : L) = 0 := congrArg Prod.fst h'
    have h2 : (q.2 : L) = 0 := congrArg Prod.snd h'
    have h1Impl : q.1 = 0 := by exact_mod_cast h1
    have h2' : q.2 = 0 := by exact_mod_cast h2
    simp [h1Impl, h2']
  · have hc : (((E.existsIsUnitFactorial v 0 0 * q.1 + E.existsIsUnitFactorial v 0 1 * q.2 : 𝓞 L)) : L) = 0 := by
      have := hv0Impl
      simp only [BinaryForms.Data.natDegreeNeEval, E.cast v, toF, Matrix.map_apply] at this
      push_cast
      exact this
    have hz : E.existsIsUnitFactorial v 0 0 * q.1 + E.existsIsUnitFactorial v 0 1 * q.2 = 0 := by exact_mod_cast hc
    have := congrArg p.1.ι hz
    simp only [BinaryForms.Data.natDegreeNeEval, hE.1 v, Matrix.map_apply]
    simpa [map_add, map_mul] using this

theorem relLeDist {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res p.1.P).M k)
    (hE : E.ResCondition p E') (q : 𝓞 L × 𝓞 L) (n : ℕ) :
    RealValuedLattice.rel ((E'.sections n).map (BinaryForms.monomialRow (p.1.ι q.1, p.1.ι q.2) n))
        ((h.res p).red ((E.sections n).map (BinaryForms.monomialRow ((q.1 : L), (q.2 : L)) n))) ≤
      FiniteMassSubmoduleSystem.rank (E'.sections n) - FiniteMassSubmoduleSystem.rank (E.sections n) := by
  have hlam : (h.res p).red (RedDisjointEmptyLeftTheory.lam E.z E.R) = RedDisjointEmptyLeftTheory.lam E'.z E.R := by
    simp only [RedDisjointEmptyLeftTheory.lam, DepSubalgebraEndDegreeDepData.redEqSupportMonomial]
    congr 1
    funext i
    rw [hE.2.1]
    simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2]
  have hΓ := lamIdentity_13 (algebraMap (𝓞 L) L) E.toData E.existsIsUnitFactorial (fun v => E.cast v) E.one n
  have hLe_67 := lamIdentity_13 p.1.ι E' E.existsIsUnitFactorial hE.1 E.one n
  rw [hE.2.2] at hLe_67
  have hred : (h.res p).red (E.sections n) ≤ E'.sections n := by
    rw [hΓ, hLe_67, ← hlam]
    exact DepSubalgebraEndDegreeDepData.redBound (h.res p) _ _
  have logHeightLeFinrank : toF (BinaryForms.monomialRow q n) = BinaryForms.monomialRow ((q.1 : L), (q.2 : L)) n := supportMonomialIdentity_26 _ q n
  have hMvPolynomialIdentity_3 : (BinaryForms.monomialRow q n).map p.1.ι = BinaryForms.monomialRow (p.1.ι q.1, p.1.ι q.2) n := supportMonomialIdentity_26 _ q n
  have hJX : ((h.res p).red (E.sections n)).map (BinaryForms.monomialRow (p.1.ι q.1, p.1.ι q.2) n) ≤
      (h.res p).red ((E.sections n).map (BinaryForms.monomialRow ((q.1 : L), (q.2 : L)) n)) := by
    rw [← logHeightLeFinrank, ← hMvPolynomialIdentity_3]
    exact (h.res p).polynomialIdentityBound _ _
  have hJY : ((h.res p).red (E.sections n)).map (BinaryForms.monomialRow (p.1.ι q.1, p.1.ι q.2) n) ≤
      (E'.sections n).map (BinaryForms.monomialRow (p.1.ι q.1, p.1.ι q.2) n) := SubmoduleSystem.Sub.monoIdentity _ hred
  have hlen := infLeInfRightComapSubmodule (BinaryForms.monomialRow (p.1.ι q.1, p.1.ι q.2) n) hred
  rw [(h.res p).finrankBoundPolynomialIdentity] at hlen
  have hmono := FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_inf hJY hJX)
  simp only [RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq]
  linarith

theorem distLeIcc {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res p.1.P).M k)
    (hE : E.ResCondition p E') (q : 𝓞 L × 𝓞 L) (hq : E'.subalgebraMvPolynomial (p.1.ι q.1, p.1.ι q.2)) :
    dist (h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))) (E'.ringHomBound (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤
      4 * E.sumR * ∑ e ∈ Finset.Icc 1 (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)) := by
  have hoff := extIffInt h E p E' hE q hq
  have hCardLeR : E'.sumR = E.sumR := by
    unfold BinaryForms.Data.sumR
    rw [hE.2.2]
  have hidx : ∀ a, E'.sectionCoeffCountAt a = E.sectionCoeffCountAt a := fun a => by
    unfold BinaryForms.Data.sectionCoeffCountAt
    rw [hCardLeR]
  have hXs : ∀ a, (h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.sections (E.sectionCoeffCountAt a)).map (BinaryForms.monomialRow ((q.1 : L), (q.2 : L)) (E.sectionCoeffCountAt a))) := fun a => by
    simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2]
    rw [E.stepEqComapDistinct hoff a]
  have hYLeS : ∀ a, (E'.ringHomBound (p.1.ι q.1, p.1.ι q.2)).step a =
      (E'.sections (E.sectionCoeffCountAt a)).map (BinaryForms.monomialRow (p.1.ι q.1, p.1.ι q.2) (E.sectionCoeffCountAt a)) := fun a => by
    rw [E'.stepEqComapDistinct hq a, hidx a]
  have withTopInProof_5 : L2Filtration.LowStepFtopData (E.ringHomBound ((q.1 : L), (q.2 : L))) E.sumR := by
    rw [← E.stepIdentityUnusedVariablesEq hoff]
    exact BinaryForms.lowTopLeIff (E.onePointInfty hoff.1)
  have hWY : L2Filtration.LowStepFtopData (E'.ringHomBound (p.1.ι q.1, p.1.ι q.2)) E.sumR := by
    rw [← hCardLeR, ← E'.stepIdentityUnusedVariablesEq hq]
    exact BinaryForms.lowTopLeIff (E'.onePointInfty hq.1)
  have hResIdentity_11 : ∀ a, (h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.ringHomBound ((q.1 : L), (q.2 : L))).step a) := fun a => by
    simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2]
  have indepInProof_42 : L2Filtration.LowStepFtopData (h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))) E.sumR := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [hResIdentity_11, withTopInProof_5.low a ha, DepSubalgebraEndDegreeDepData.redEqTop_4]
    · rw [hResIdentity_11, withTopInProof_5.high a ha, DepSubalgebraEndDegreeDepData.redEqBot_2]
  have spanUniv_33 : (E'.ringHomBound (p.1.ι q.1, p.1.ι q.2)).firstMoment = (h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))).firstMoment := by
    rw [← E'.stepIdentityUnusedVariablesEq hq, E'.sumIdentity_3 hq.1]
    simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.measurableSndEq]
    rw [← E.stepIdentityUnusedVariablesEq hoff, E.sumIdentity_3 hoff.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hE.2.1 v]
    simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.measurableSndEq]
  set G : ℕ → ℝ := fun n => RealValuedLattice.rel ((E'.sections n).map (BinaryForms.monomialRow (p.1.ι q.1, p.1.ι q.2) n))
    ((h.res p).red ((E.sections n).map (BinaryForms.monomialRow ((q.1 : L), (q.2 : L)) n))) with hGdef
  have hG : ∀ a, RealValuedLattice.rel ((E'.ringHomBound (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))).step a) = G (E.sectionCoeffCountAt a) := fun a => by
    rw [hXs, hYLeS]
  have hint : ∫ a, RealValuedLattice.rel ((E'.ringHomBound (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))).step a) =
      1 * ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, G (E.sectionCoeffCountAt ((i : ℝ) * 1)) := by
    rw [integralEqIoc one_pos (r := E.sumR)]
    · simp only [hG]
    · intro a
      rw [hG, hG]
      congr 1
      unfold BinaryForms.Data.sectionCoeffCountAt
      simp [Int.ceil_intCast]
    · intro a ha
      have ha' : a ≤ -(E.sumR : ℝ) := by linarith
      rw [hWY.low a ha', indepInProof_42.low a ha']
      simp [RealValuedLattice.rel]
    · intro a ha
      have ha' : a > (E.sumR : ℝ) := by linarith
      rw [hWY.high a ha']
      simp [RealValuedLattice.rel]
  have hComapDistinctEqToNat : ∀ i : ℤ, E.sectionCoeffCountAt ((i : ℝ) * 1) = ((E.sumR : ℤ) - i + 1).toNat := fun i => by
    unfold BinaryForms.Data.sectionCoeffCountAt
    simp [Int.ceil_intCast]
  have hsum : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, G (E.sectionCoeffCountAt ((i : ℝ) * 1)) ≤
      ∑ e ∈ Finset.Icc 1 (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)) := by
    calc ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, G (E.sectionCoeffCountAt ((i : ℝ) * 1))
        ≤ ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, (FiniteMassSubmoduleSystem.rank (E'.sections ((E.sumR : ℤ) - i + 1).toNat) -
            FiniteMassSubmoduleSystem.rank (E.sections ((E.sumR : ℤ) - i + 1).toNat)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hComapDistinctEqToNat]
          exact relLeDist h E p E' hE q _
      _ = ∑ e ∈ Finset.Icc 1 (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)) := by
          refine Finset.sum_nbij' (fun i => ((E.sumR : ℤ) - i + 1).toNat) (fun e => (E.sumR : ℤ) + 1 - e)
            ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at hi ⊢
            omega
          · intro e he
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at he ⊢
            omega
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_coe] at hi
            omega
          · intro e he
            simp only [Finset.mem_Icc, Finset.mem_coe] at he
            omega
          · intro i _
            rfl
  have dirInProof_9 : (0 : ℝ) ≤ E.sumR := Nat.cast_nonneg _
  rw [dist_comm]
  calc dist (E'.ringHomBound (p.1.ι q.1, p.1.ι q.2)) (h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))) ^ 2
      ≤ 2 * E.sumR * ∫ x, |x.1 - x.2| ∂ L2Filtration.jointRankMeasure (E'.ringHomBound (p.1.ι q.1, p.1.ι q.2))
          (h.resInProof p (E.ringHomBound ((q.1 : L), (q.2 : L)))) := (L2Filtration.distLeMeasure hWY indepInProof_42).1
    _ = 2 * E.sumR * (2 * (1 * ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, G (E.sectionCoeffCountAt ((i : ℝ) * 1)))) := by
      rw [L2Filtration.measureEqRel spanUniv_33, hint]
    _ ≤ 2 * E.sumR * (2 * (1 * ∑ e ∈ Finset.Icc 1 (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)))) := by
      gcongr
    _ = 4 * E.sumR * ∑ e ∈ Finset.Icc 1 (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)) := by ring

end CeilIntCastSumNbijTheory

end ZeroFreeHalfPlane.Field
