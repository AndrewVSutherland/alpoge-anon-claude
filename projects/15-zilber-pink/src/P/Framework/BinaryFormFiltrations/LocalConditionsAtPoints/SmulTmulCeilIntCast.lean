module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Clear
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
open BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

def lab (D : Data M k) (v : Fin k) (a : ℤ) : Submodule K M.W := analyticAtIdentity ((D.z v).step a)

private theorem onePointIdentity_5 (a : K) : toZeroMatrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl

variable {D : Data M k} {b : Fin k → K}
theorem antitoneLab (v : Fin k) : Antitone (lab D v) := fun _ _ h => hALe ((D.z v).anti (Int.cast_le.2 h))
theorem labEqBot (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : lab D v a = ⊥ := by
  have hle := SubmoduleSystem.Sub.iffIffConst.1 ((D.z v).anti (by exact_mod_cast ha : (D.R v : ℝ) + 1 ≤ a))
  rw [(D.int v).2.2] at hle
  refine eq_bot_iff.2 fun x hx => ?_
  simpa [Submodule.mem_bot, funext_iff] using hle (iffIffSub_4.1 hx)

variable (hg : ∀ v, D.g v = toZeroMatrix (b v : OnePoint K))
include hg
theorem injectiveInProof_23 : Function.Injective b := by
  intro v w h
  by_contra hvw
  simpa [hg, onePointIdentity_5, h] using D.pairwise_point_ne hvw
theorem mulIdentity_766 : D.vanishingPoly = monicMonicProdOfMonic b fun v => 2 * D.R v := by
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [hg v, onePointIdentity_5, rowPolynomial, sub_eq_add_neg]
theorem arithmeticActionIff_2 {e : ℕ} {x : Fin e → M.W} : x ∈ (D.sections e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ lab D v (D.R v - (j : ℕ))) ∧ arithmeticAction M.W (symPowMatrix (toZeroMatrix (b v : OnePoint K)) e) u = x := by
  rw [Data.sections, ← Finset.inf_univ_eq_iInf, SubmoduleSystem.Sub.infIdentity, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  refine forall_congr' fun v => ?_
  rw [← hg v, SubmoduleSystem.Sub.specIffTop]
  refine exists_congr fun u => and_congr_left' ?_
  simp only [iffEquivIdentity, lab, iffIffSub_4]
  push_cast
  rfl

theorem labSupIdentity {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.sections e).1) {c : ℤ} (hc : c + e ≤ D.sumR + 1) :
    mvPowerSeries_2 b (lab D) c ((mNePolynomial (monicMonicProdOfMonic b D.R))⁻¹ • supIdentity K e x) := by
  refine ⟨fun v => ?_, fun s hs => nMembershipLinearMapMem (detDistinct (evalNeZero_13 D.R hs))
    (by rw [supIdentityEqAlgebraMap]; exact sum_mem fun i _ => submoduleSubsetSpanMem (onePointMembership s _) trivial), ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (arithmeticActionIff_2 hg).1 hx v
    obtain ⟨q, hq0Impl, realInProof_31⟩ := evalNePow D.R (injectiveInProof_23 hg) v
    rw [supIdentityEqSum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    have e1 : (mNePolynomial (monicMonicProdOfMonic b D.R))⁻¹ * mNePolynomial ((X - C (b v)) ^ (j : ℕ)) =
        aevalIdentity (b v) ^ (-((D.R v : ℤ) - (j : ℕ))) * (mNePolynomial q)⁻¹ := by
      rw [realInProof_31, map_mul, map_pow, map_pow, subEqAevalIdentity, neg_sub, zpow_sub₀ (aevalIdentityNeZero _), zpow_natCast, zpow_natCast]
      field_simp
    rw [smul_tmul', smul_eq_mul, e1, ← smul_eq_mul, ← smul_tmul']
    exact aevalIdentityMembership_3 _ (detDistinct hq0Impl) (hu j)
  · rw [smul_smul, supIdentityEqAlgebraMap, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, inv_mul_eq_div]
    refine submoduleSubsetSpanMem (ratFuncMemOnePoint c (valueNeZero_62 b D.R) ?_) trivial
    rw [natDegree_X_pow, natDegreeEqSum]
    simp only [Data.sumR] at hc
    omega

theorem supIdentityMemGen_3 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.sections e).1) {c : ℤ} (hc : c + e ≤ D.sumR + 1) :
    supIdentity K e x ∈ gen b (lab D) c := by
  exact (Submodule.smul_mem_iff _ (inv_ne_zero (iffNotIffNotNotNot (valueNeZero_62 _ _)))).1
    (Submodule.subset_span (s := {w | mvPowerSeries_2 b (lab D) c w}) (labSupIdentity hg hx hc))

theorem supIdentityMemGen_2 {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.generatedSections e e').1) {c : ℤ}
    (hc : c + e ≤ D.sumR + 1) : supIdentity K e' x ∈ gen b (lab D) c := by
  rw [Data.generatedSections, FiniteMassSubmoduleSystem.ofFiniteSupUnivEqISupEq] at hx
  refine Submodule.iSup_induction _ (motive := fun x => supIdentity K e' x ∈ gen b (lab D) c) hx (fun i y hy => ?_)
    (by simp) (fun _ _ hy hy' => by simpa using add_mem hy hy')
  obtain ⟨x0, hx0, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [supIdentityIdentity_7 (by rw [natDegree_X_pow]; omega)]
  exact Submodule.smul_mem _ _ (supIdentityMemGen_3 hg hx0 hc)

theorem supIdentityMemGen {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.saturatedHullFamily e e).1) {c : ℤ} (hc : c + e ≤ D.sumR + 1) :
    supIdentity K e y ∈ gen b (lab D) c := by
  have h := supIdentityMemGen_2 hg ((min_le_left _ _).trans (Nat.le_add_right e (2 * D.sumR))) hy
    (c := c) (by push_cast; omega)
  rw [supIdentityIdentity_7 (le_of_eq (by rw [mulIdentity_766 hg, natDegreeEqSum, Data.sumR, Finset.mul_sum]))] at h
  exact (Submodule.smul_mem_iff _ (iffNotIffNotNotNot (mulIdentity_766 hg ▸ valueNeZero_62 _ _))).1 h

theorem labMembership_2 {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ submoduleRatFunc (b v) (lab D v))
    (h : ∑ j : Fin e, mNePolynomial ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = mNePolynomial (monicMonicProdOfMonic b D.R) • w) (j : Fin e) :
    u j ∈ lab D v (D.R v - (j : ℕ)) := by
  by_contra hj
  obtain ⟨φ, sumSubtypeAddSumSubtype_2, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have hConstantCoeffEqZero : ∀ y ∈ lab D v (D.R v - (j : ℕ)), φ y = 0 := fun y hy => by
    simpa [hφ] using Submodule.mem_map_of_mem (f := φ) hy
  have hO := aevalIdentityMemOnePoint_4 (antitoneLab v) hConstantCoeffEqZero hw
  obtain ⟨q, -, realInProof_31⟩ := evalNePow D.R (injectiveInProof_23 hg) v
  have hcoImpl := congrArg (co φ) h
  rw [monomialIdentity, LinearMap.map_smul, realInProof_31, map_mul, map_pow, subEqAevalIdentity, smul_eq_mul] at hcoImpl
  have hR : aevalIdentity (b v) ^ D.R v = aevalIdentity (b v) ^ ((j : ℕ) + 1) * aevalIdentity (b v) ^ (((D.R v : ℤ) - (j : ℕ)) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (aevalIdentityNeZero _)]; congr 1; push_cast; ring
  refine sumSubtypeAddSumSubtype_2 (valueEqZero_274 (fun i => φ (u i)) j (powDvdP_2 (mul_mem (onePointMembership _ q) hO) ?_))
  rw [hcoImpl, hR]; ring

variable [IsAlgClosed K]
theorem supIdentityIdentity_27 {c : ℤ} {w} (hw : mvPowerSeries_2 b (lab D) c w) {e : ℕ} (he : (D.sumR : ℤ) < c + e) :
    ∃ x ∈ (D.sections e).1, supIdentity K e x = mNePolynomial (monicMonicProdOfMonic b D.R) • w := by
  have hP := iffNotIffNotNotNot (valueNeZero_62 b D.R)
  have hreg : ∀ s : K, mNePolynomial (monicMonicProdOfMonic b D.R) • w ∈ submoduleRatFunc_2 (s : OnePoint K) (⊤ : Submodule K M.W) := fun s => by
    by_cases hs : ∃ v, s = b v
    · obtain ⟨v, rfl⟩ := hs
      obtain ⟨q, -, realInProof_31⟩ := evalNePow D.R (injectiveInProof_23 hg) v
      rw [realInProof_31, map_mul, map_pow, subEqAevalIdentity, mul_comm, mul_smul]
      exact nMembershipLinearMapMem (onePointMembership _ _) (aevalIdentityMemOnePoint_2 (labEqBot v) (hw.node v))
    · exact nMembershipLinearMapMem (onePointMembership _ _) (hw.off s (not_exists.1 hs))
  obtain ⟨e0, y, hy⟩ := strictMonoEqValuation hreg
  have hinf : (RatFunc.X ^ c * (mNePolynomial (monicMonicProdOfMonic b D.R))⁻¹) • supIdentity K e0 y ∈ submoduleRatFunc_2 OnePoint.infty (⊤ : Submodule K M.W) := by
    rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty
  obtain ⟨x, hx⟩ := supIdentityIdentity_8 y (valueNeZero_62 b D.R) (by rw [natDegreeEqSum]; exact he) hinf
  refine ⟨x, (arithmeticActionIff_2 hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hback : arithmeticAction M.W (symPowMatrix (toZeroMatrix (b v : OnePoint K)) e)
      (arithmeticAction M.W (symPowMatrix (toZeroMatrix ((-b v : K) : OnePoint K)) e) x) = x := by
    rw [arithmeticActionIdentity_4, ← matrixIdentity_16, show toZeroMatrix ((-b v : K) : OnePoint K) * toZeroMatrix (b v : OnePoint K) = 1 by
      simp [onePointIdentity_5, Matrix.one_fin_two], matrixEqOne_3, arithmeticActionEqEval]
  refine ⟨_, fun j => labMembership_2 hg v (hw.node v) ?_ j, hback⟩
  rw [← supIdentityEqSum, hback, hx, hy]

theorem xMemStep {c : ℤ} {w} (hw : w ∈ gen b (lab D) c) {s : K} {x : M.W} (hx : OnePointSubmoduleCondition s w x) :
    x ∈ analyticAtIdentity ((D.saturatedFiltration.fiber (s, 1)).step c) := by
  have hle : gen b (lab D) c ≤ clear (D.saturatedHull (D.sectionCoeffCountAt c)).sat.mul := by
    refine Submodule.span_le.2 fun w' hw' => ?_
    obtain ⟨y, hy, hy'⟩ := supIdentityIdentity_27 hg hw' (e := D.sectionCoeffCountAt c) (by simp only [Data.sectionCoeffCountAt, Int.ceil_intCast]; omega)
    exact ⟨monicMonicProdOfMonic b D.R, valueNeZero_62 _ _, D.sectionCoeffCountAt c, y, SubmoduleSystem.Sub.iffIffConst.1 (D.leRflMonotoneLe le_rfl) hy, hy'.symm⟩
  rw [SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
  exact iffOrderEmbOfFin (D.saturatedHull (D.sectionCoeffCountAt c)) (hle hw) hx

theorem appIdentity_2 {c : ℤ} {s : K} {x : M.W} (hx : x ∈ analyticAtIdentity ((D.saturatedFiltration.fiber (s, 1)).step c)) :
    ∃ w ∈ gen b (lab D) c, OnePointSubmoduleCondition s w x := by
  rw [SaturatedFiltration.fiber, IsL2Filtration.stepEqApp] at hx
  change x ∈ analyticAtIdentity ((D.saturatedHull (D.sectionCoeffCountAt c)).fiber (s, 1)) at hx
  rw [Data.isSaturatedIdentity _ _ (by simp : ((s, 1) : K × K) ≠ 0), iffIffSub_4, SubmoduleSystem.Sub.specIffTop] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨supIdentity K (D.sectionCoeffCountAt c) y, ?_, ?_⟩
  · by_cases h : c + (D.sectionCoeffCountAt c : ℤ) ≤ D.sumR + 1
    · exact supIdentityMemGen hg hy h
    · have h0 : D.sectionCoeffCountAt c = 0 := by simp only [Data.sectionCoeffCountAt, Int.ceil_intCast] at h ⊢; omega
      rw [supIdentityEqAlgebraMap, Finset.sum_eq_zero  fun i _ => absurd i.isLt (by omega)]
      exact zero_mem _
  · simpa only [hxy] using supIdentityArithmeticAction s (D.sectionCoeffCountAt c) y

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
