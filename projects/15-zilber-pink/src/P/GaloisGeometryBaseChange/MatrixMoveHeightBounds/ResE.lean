module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.Matrix
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResSubBound
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.DistLeIcc
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogLeFinrank
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem resEqResSub (p : valuationSubringInProof L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    (h.res p).red S = h.resSub p.1.ι S :=
  h.finrankBoundEqPolynomialIdentity p S

theorem resIdentity_34 (p : valuationSubringInProof L) (y : h.W.M.F) (a : ℝ) : (h.resInProof p y).step a = (h.res p).red (y.step a) := by
  simp only [SubmoduleMaskElimMaskData.resInProof, DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2]

theorem resSubLeSupportMonomial {J : Type} [Fintype J] [DecidableEq J] (P : Nat.Primes) (ι : 𝓞 L →+* AlgebraicClosureZMod P)
    (A : J → h.W.M.Sub Unit) : h.resSub ι (BinaryForms.piSubspace A) ≤ BinaryForms.piSubspace fun j => h.resSub ι (A j) := by
  unfold BinaryForms.piSubspace
  refine le_iInf fun j => (h.resSubBound ι (iInf_le _ j)).trans ?_
  have h4 := h.resSubBound_2 ι (fun (_ : Unit) (i : J) => if i = j then (1 : 𝓞 L) else 0) (⊤ : h.W.M.Sub J) (A j)
  rw [top_inf_eq] at h4
  convert h4.trans inf_le_right using 3
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, toF, Matrix.map, Matrix.of_apply]
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, Matrix.map, Matrix.of_apply]

theorem apItEq {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : valuationSubringInProof L) {E₁ E₂ : BinaryForms.Data (h.A.res p.1.P).M k}
    (h₁ : E.ResCondition p E₁) (h₂ : E.ResCondition p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', hApplyIteIdentity, ap', z', R', it'⟩
  obtain ⟨hg1, hz1Impl, hR1⟩ := h₁
  obtain ⟨hg2, hz2, hR2Impl⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (hz1Impl v).trans (hz2 v).symm
  have e3Impl : R = R' := hR1.trans hR2Impl.symm
  subst e1 e2 e3Impl
  rfl

theorem iccEqRange_5 (n : ℕ) (f : ℕ → ℝ) : ∑ e ∈ Finset.Icc 1 n, f e = ∑ e ∈ Finset.range n, f (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

def icc_13 {k : ℕ} {K : Type} [Field K] {M' : FiniteMassSubmoduleSystem.{0} K} (E : h.SupportMonomialDataMatrixExtData k) (E' : BinaryForms.Data M' k) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e))

variable {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (p : valuationSubringInProof L) (E' : BinaryForms.Data (h.A.res p.1.P).M k)

theorem resBound (hE : E.ResCondition p E') (e : ℕ) : (h.res p).red (E.sections e) ≤ E'.sections e := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.sections e = (RedDisjointEmptyLeftTheory.lam E.z E.R).comap ((matrixInProof_182 E.existsIsUnitFactorial E.R e).map (algebraMap (𝓞 L) L)) :=
    lamIdentity_13 (algebraMap (𝓞 L) L) E.toData E.existsIsUnitFactorial E.cast E.one e
  have h2 : E'.sections e = (RedDisjointEmptyLeftTheory.lam E'.z E'.R).comap ((matrixInProof_182 E.existsIsUnitFactorial E'.R e).map p.1.ι) :=
    lamIdentity_13 p.1.ι E' E.existsIsUnitFactorial hg E.one e
  rw [hR] at h2
  rw [h1, h2, h.resEqResSub]
  have h3 := h.resSubBound_2 p.1.ι (matrixInProof_182 E.existsIsUnitFactorial E.R e) (⊤ : h.W.M.Sub (Fin e)) (RedDisjointEmptyLeftTheory.lam E.z E.R)
  rw [top_inf_eq] at h3
  refine h3.trans (inf_le_right.trans (SubmoduleSystem.Sub.monotoneSetoid _ ?_))
  refine (h.resSubLeSupportMonomial p.1.P p.1.ι _).trans (le_of_eq ?_)
  unfold RedDisjointEmptyLeftTheory.lam
  congr 1
  funext i
  rw [← h.resEqResSub, ← h.resIdentity_34, hz]

theorem iccNonneg_3 (hE : E.ResCondition p E') : 0 ≤ h.icc_13 E E' := by
  unfold icc_13
  refine Finset.sum_nonneg fun e _ => sub_nonneg.2 ?_
  have h1 := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (h.resBound E p E' hE e)
  rwa [(h.res p).finrankBoundPolynomialIdentity] at h1

theorem resEqMass (hE : E.ResCondition p E') (q : L × L) (q' : AlgebraicClosureZMod p.1.P × AlgebraicClosureZMod p.1.P) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    radius ((E'.h (h.A.res p.1.P).mass).fiber q') ^ 2 = radius ((E.h h.W.mass).fiber q) ^ 2 + 2 * h.icc_13 E E' := by
  obtain ⟨hg, hz, hR⟩ := hE
  have hCardLeR : E'.sumR = E.sumR := by unfold BinaryForms.Data.sumR; rw [hR]
  have s1 := BinaryForms.Data.rangeEqSum E' hq'
  have s2 := BinaryForms.Data.rangeEqSum E.toData hq
  have hm : ∀ v, (E'.z v).firstMoment = (E.z v).firstMoment := fun v => by rw [hz v]; exact (h.resIdentity_2 p _).1
  have m1 : (h.A.res p.1.P).M.mass = 1 := (h.A.res p.1.P).mass
  have prodEqMul : h.W.M.mass = 1 := h.W.mass
  simp only [hm, hCardLeR, m1] at s1
  rw [prodEqMul] at s2
  rw [icc_13, iccEqRange_5, Finset.sum_sub_distrib, s1, s2]
  simp only [BinaryForms.Data.h]
  ring

theorem algebraMapGe_5 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.EvalValuationSubringCondition algebraMapInProof := by
  classical
  obtain ⟨c, hc⟩ := SumFiberwiseOfMapsToLogRpowTheory.logLeFinrank_4 h
  refine ⟨max c 0, fun algebraMapInProof hAlgebraMapLeT k E => ?_⟩
  let ex : valuationSubringInProof L → ℝ := fun p =>
    if hx : ∃ E' : BinaryForms.Data (h.A.res p.1.P).M k, E.ResCondition p E' then h.icc_13 E hx.choose else 0
  have hex : ∀ p (E' : BinaryForms.Data (h.A.res p.1.P).M k), E.ResCondition p E' → ex p = h.icc_13 E E' := by
    intro p E' hE
    have hx : ∃ E'' : BinaryForms.Data (h.A.res p.1.P).M k, E.ResCondition p E'' := ⟨E', hE⟩
    simp only [ex, dif_pos hx]
    rw [h.apItEq E p hx.choose_spec hE]
  refine ⟨ex, fun p => ?_, fun s => ?_, fun p E' hE => ⟨fun q q' hq hq' => ?_, fun q hq => ?_⟩⟩
  · simp only [ex]
    split_ifs with hx
    · exact h.iccNonneg_3 E p _ hx.choose_spec
    · exact le_rfl
  · have hsub : ∑ p ∈ s, ex p * h.logCard p =
        ∑ p ∈ s.filter (fun p => ∃ E' : BinaryForms.Data (h.A.res p.1.P).M k, E.ResCondition p E'), ex p * h.logCard p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hx
      · rfl
      · simp [ex, dif_neg hx]
    rw [hsub]
    refine (hc E _ ex fun p hp => ?_).trans ?_
    · have hx := (Finset.mem_filter.1 hp).2
      exact ⟨hx.choose, hx.choose_spec, by simp only [ex, dif_pos hx]; rfl⟩
    · have differentiableOnEqExp : 0 ≤ Real.log (2 * E.H * E.sumR) := by
        rcases Nat.eq_zero_or_pos E.sumR with h0 | h0
        · simp [h0]
        · apply Real.log_nonneg
          have e1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
          have e2 : (1 : ℝ) ≤ E.sumR := by exact_mod_cast h0
          nlinarith
      have hcc : c ≤ algebraMapInProof := le_trans (le_max_left _ _) hAlgebraMapLeT
      have key : c * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) differentiableOnEqExp
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hex p E' hE]
    exact h.resEqMass E p E' hE q q' hq hq'
  · rw [hex p E' hE]
    exact CeilIntCastSumNbijTheory.distLeIcc h E p E' hE q hq

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
