module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem leIInfSubLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.mapFiltration (D.z v)) (e : ℕ) : d.app _ (D.sections e) ≤ D'.sections e := by
  classical
  unfold Data.sections
  refine le_iInf fun v => ((d.app _).mono (iInf_le _ v)).trans ?_
  have hu := (matrixNeZero_2 (D.det v) e).isUnit
  rw [d.subSubmoduleSystemEq (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu), hg, hR, hz v]
  refine SubmoduleSystem.Sub.monoIdentity _ ?_
  unfold piSubspace
  exact le_iInf fun j => ((d.app _).mono (iInf_le _ j)).trans (d.le_comap _ _)
namespace Data
variable (D : Data M k)
theorem stepIdentity_4 (p : K × K) (a : ℝ) : (D.saturatedFiltration.fiber p).step a = (D.saturatedHull (D.sectionCoeffCountAt a)).fiber p :=
  (D.saturatedFiltration.stepGt_2 p).stepEqApp a
theorem stepIdentityUnusedVariablesEq {p : K × K} (hp : D.subalgebraMvPolynomial p) : D.saturatedFiltration.fiber p = D.ringHomBound p :=
  L2Filtration.ext (funext fun a => by rw [stepIdentity_4, D.stepEqComapDistinct hp, D.isSaturatedIdentity_2 _ hp])
set_option linter.unusedVariables false in
theorem onePointInfty {p : K × K} (hp : p ≠ 0) : IsIntegerStepWithin (D.saturatedFiltration.fiber p) D.sumR := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [stepIdentity_4, stepIdentity_4, sectionCoeffCountAt, sectionCoeffCountAt, Int.ceil_intCast]
  · rw [stepIdentity_4, AntiSumRangeSuccTheory.isSaturatedEqConst_2 D (by simp [sectionCoeffCountAt, Int.ceil_neg]; omega),
      SaturatedFamily.constEqS]
  · rw [stepIdentity_4, show D.sectionCoeffCountAt (D.sumR + 1) = 0 by simp [sectionCoeffCountAt], AntiSumRangeSuccTheory.isSaturatedEqConst,
      SaturatedFamily.constEqS]
private theorem stepEqAdd_2 (p : K × K) (j : ℕ) :
    (D.saturatedFiltration.fiber p).step (D.sumR - j) = (D.saturatedHull (j + 1)).fiber p := by
  rw [stepIdentity_4, AntiSumRangeSuccTheory.comapDistinctEqAdd]
theorem rangeIdentity_12 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections e) = ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) := by
  simp only [stepEqAdd_2, SaturatedFamily.tendstoNhdsUniqueEq _ hp, isSaturatedEqMatrixZMod, matrixZMod, Nat.add_one_sub_one]
  rw [Finset.sum_range_sub (fun j => FiniteMassSubmoduleSystem.rank (D.sections j)), ValCastSuccValSuccTheory.valueEqZero_77, sub_zero]
theorem sumIdentity_3 {p : K × K} (hp : p ≠ 0) : (D.saturatedFiltration.fiber p).firstMoment = ∑ v, (D.z v).firstMoment := by
  have h := (D.onePointInfty hp).addEqRange
  have h' := D.addEqSum_2 0
  rw [zero_add] at h'
  simp only [Nat.cast_zero, zero_mul, zero_add] at h'
  rw [← D.rangeIdentity_12 hp, h', Finset.sum_add_distrib, ← Finset.sum_mul] at h
  simp only [sumR, Nat.cast_sum] at h
  linarith
theorem rangeEqSum {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.sumR), FiniteMassSubmoduleSystem.rank (D.sections (e + 1)) =
    (radius (D.saturatedFiltration.fiber p) ^ 2 + (2 * D.sumR + 1) * ∑ v, (D.z v).firstMoment + D.sumR * (D.sumR + 1) * M.mass) / 2 := by
  have hI := D.onePointInfty hp
  have h1 :=
    AntiSumRangeSuccTheory.rangeIdentity_48 (fun j => FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j))) (2 * D.sumR)
  simp only [← D.rangeIdentity_12 hp] at h1
  rw [h1, hI.powEqFinrank, ← D.sumIdentity_3 hp]
  have h2 := hI.addEqRange
  have h3 : ∑ j ∈ Finset.range (2 * D.sumR),
        ((2 * D.sumR : ℕ) - j : ℝ) * FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) =
      (∑ j ∈ Finset.range (2 * D.sumR),
          (2 * ((D.sumR : ℝ) - j) - 1) * FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) +
        (2 * D.sumR + 1) *
          ∑ j ∈ Finset.range (2 * D.sumR), FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j))) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h3, ← h2]
  ring
set_option linter.unusedSectionVars false in
theorem tendstoGt_34 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : Tendsto
    (fun e : ℕ => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) - (e - D.sumR) * 𝔟.rank) atTop (𝓝 (D.matrixInProof_240 𝔟)) := by
  have hq : ∑ v, 2 * D.R v = 2 * D.sumR := by rw [sumR, Finset.mul_sum]
  have hj := 𝔟.tendstoGt_5 D.g D.det D.pairwise_point_ne (fun v => 2 * D.R v) fun v => mulEqPrime (D.z v) (D.R v)
  beta_reduce at hj
  rw [hq] at hj
  simp only [← comapSubmoduleIdentity_11] at hj
  rw [← Filter.tendsto_add_atTop_iff_nat (2 * D.sumR)]
  convert (hj.sub h.tendstoGtAtTop_5).sub_const (D.sumR * 𝔟.rank) using 1
  · funext e
    push_cast
    ring
  · simp only [matrixInProof_240, SaturatedFamily.matrixLimUnder, Finset.sum_sub_distrib, ← Finset.sum_mul, sumR, Nat.cast_sum]
    ring_nf
theorem leOfTendstoTendstoGtLe {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {p : K × K} (hp : p ≠ 0) :
    D.matrixInProof_240 𝔟 ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber p)) (D.saturatedFiltration.fiber p) := by
  refine le_of_tendsto (D.tendstoGt_34 h) (eventually_atTop.2 ⟨2 * D.sumR, fun e he => ?_⟩)
  have h1 := AntiSumRangeSuccTheory.matrixEqRange_5 (D.onePointInfty hp) (𝔟.fiber p) he
  have h2 := AntiSumRangeSuccTheory.rangeIsSaturated D 𝔟 hp e
  simp only [stepEqAdd_2, SaturatedFamily.tendstoNhdsUniqueEq _ hp] at h1
  linarith
private theorem matrixZModIdentity_29 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    conePairing (L2Filtration.ofLatticeElement ((D.saturatedHull e).fiber p)) (D.saturatedFiltration.fiber p) = FiniteMassSubmoduleSystem.rank (D.sections e) - (e - D.sumR) * D.matrixZMod e := by
  have h1 :=
    AntiSumRangeSuccTheory.matrixEqRange_5 (D.onePointInfty hp) ((D.saturatedHull e).fiber p) (n := e + 2 * D.sumR) (by omega)
  rw [Finset.sum_range_add] at h1
  have h2 : ∀ i ∈ Finset.range e,
      FiniteMassSubmoduleSystem.rank (M := M) ((D.saturatedHull e).fiber p ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - i)) =
        FiniteMassSubmoduleSystem.rank (M := M) ((D.saturatedFiltration.fiber p).step (D.sumR - i)) := fun i hi => by
    rw [stepEqAdd_2,
      inf_eq_right.2 (SaturatedFamily.iSupMonoSubmoduleSystemLe (AntiSumRangeSuccTheory.isSaturatedBound_2 D (by simp at hi; omega)) p)]
  have h3 : ∀ i ∈ Finset.range (2 * D.sumR),
      FiniteMassSubmoduleSystem.rank (M := M) ((D.saturatedHull e).fiber p ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - (e + i : ℕ))) =
        D.matrixZMod e := fun i _ => by
    rw [stepEqAdd_2, inf_eq_left.2 (SaturatedFamily.iSupMonoSubmoduleSystemLe (AntiSumRangeSuccTheory.isSaturatedBound_2 D (by omega)) p),
      SaturatedFamily.tendstoNhdsUniqueEq _ hp, isSaturatedEqMatrixZMod]
  rw [Finset.sum_congr rfl h2, ← D.rangeIdentity_12 hp, Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, SaturatedFamily.tendstoNhdsUniqueEq _ hp, isSaturatedEqMatrixZMod] at h1
  push_cast at h1
  linarith
theorem antisymmGeOfTendstoEq (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.matrixInProof_240 (D.saturatedHull e) = conePairing (L2Filtration.ofLatticeElement ((D.saturatedHull e).fiber p)) (D.saturatedFiltration.fiber p) := by
  refine le_antisymm (D.leOfTendstoTendstoGtLe (D.isSaturated_2 e) hp) ?_
  rw [D.matrixZModIdentity_29 e hp]
  refine ge_of_tendsto (D.tendstoGt_34 (D.isSaturated_2 e)) (eventually_atTop.2 ⟨e, fun n hn => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : D.generatedSections e (e + j) ≤ (D.saturatedHull e).b (e + j) ⊓ D.sections (e + j) :=
    le_inf (D.ltOrGeLeTopLe (by omega)) (D.famLe (by omega))
  have h2 := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe h1
  rw [D.addEqMatrixZMod] at h2
  rw [isSaturatedEqMatrixZMod]
  push_cast
  linarith
theorem addBound_203 {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    D.matrixInProof_240 𝔟 + D.matrixInProof_240 limInProof_3 ≤ D.matrixInProof_240 (𝔟.algebraicIndependentAlgebraic limInProof_3) + D.matrixInProof_240 (𝔟.degreeOfLeN limInProof_3) := by
  refine le_of_tendsto_of_tendsto' ((D.tendstoGt_34 h).add (D.tendstoGt_34 h'))
    ((D.tendstoGt_34 (h.algebraicIndependentAlgebraic h')).add (D.tendstoGt_34 (h.degreeOfLeN h'))) fun e => ?_
  have hm := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (𝔟.b e ⊓ D.sections e) (limInProof_3.b e ⊓ D.sections e)
  have h1 : 𝔟.b e ⊓ D.sections e ⊔ limInProof_3.b e ⊓ D.sections e ≤ (𝔟.algebraicIndependentAlgebraic limInProof_3).b e ⊓ D.sections e :=
    sup_le (inf_le_inf_right _ (SaturatedFamily.iffIffConst.1 SaturatedFamily.leSupLeftLeSupRightLe e))
      (inf_le_inf_right _ (SaturatedFamily.iffIffConst.1 SaturatedFamily.leSupRightLe_2 e))
  have h2 : 𝔟.b e ⊓ D.sections e ⊓ (limInProof_3.b e ⊓ D.sections e) = (𝔟.degreeOfLeN limInProof_3).b e ⊓ D.sections e := by
    show _ = 𝔟.b e ⊓ limInProof_3.b e ⊓ D.sections e
    exact (inf_inf_distrib_right _ _ _).symm
  have hr : ((e : ℝ) - D.sumR) * (𝔟.algebraicIndependentAlgebraic limInProof_3).rank + ((e : ℝ) - D.sumR) * (𝔟.degreeOfLeN limInProof_3).rank =
      ((e : ℝ) - D.sumR) * 𝔟.rank + ((e : ℝ) - D.sumR) * limInProof_3.rank := by
    rw [← mul_add, ← mul_add, SaturatedFamily.addIdentity_132 h h']
  rw [h2] at hm
  linarith [FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe h1]
theorem finLeOfTendstoOfTendstoLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (D' : Data N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.mapFiltration (D.z v)) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : D.matrixInProof_240 𝔟 ≤ D'.matrixInProof_240 (𝔟.valueNonnegPolynomialLe d) := by
  obtain ⟨hf, hrk, -, -⟩ := 𝔟.tendstoIdentity_2 d h
  have hCardLeR : D'.sumR = D.sumR := by simp [sumR, hR]
  refine le_of_tendsto_of_tendsto' (D.tendstoGt_34 h) (D'.tendstoGt_34 hf) fun e => ?_
  rw [hrk, hCardLeR]
  have hs : d.app (Fin e) (𝔟.b e) ≤ (𝔟.valueNonnegPolynomialLe d).b e :=
    ValCastSuccValSuccTheory.famBound_2 (fun e => d.app (Fin e) (𝔟.b e)) e
  have h1 : d.app _ (𝔟.b e ⊓ D.sections e) ≤ (𝔟.valueNonnegPolynomialLe d).b e ⊓ D'.sections e :=
    ((d.app _).mono.map_inf_le _ _).trans (inf_le_inf hs (leIInfSubLe d D D' hg hR hz e))
  linarith [FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe h1, d.rank_app _ (𝔟.b e ⊓ D.sections e)]
omit [Infinite K] in
private theorem integrableEqStep_4 (c : SaturatedFiltration M) :
    Integrable (fun a => D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) ∧
      D.TotalDegreeTopCondition c = ∫ a, (D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) := by
  have hi : ∀ v, Integrable fun a =>
      (c.step a).matrixLimUnder (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).firstMoment else 0 := fun v =>
    AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 : SaturatedFamily M => 𝔟.matrixLimUnder (D.g v) (D.z v) (D.R v))
      ((AntiSumRangeSuccTheory.constEqMatrix (D.det v) (D.int v) ⊥).trans
        (by rw [L2Filtration.botEqZero, matrixEqZero_2]))
      ((AntiSumRangeSuccTheory.constEqMatrix (D.det v) (D.int v) ⊤).trans (L2Filtration.topIdentity_3 _))
  have hd : Integrable fun a => (c.step a).degree := by
    simpa using
      AntiSumRangeSuccTheory.integrableGtStep_4 c SaturatedFamily.degree (SaturatedFamily.constEqZero ⊥).2 (SaturatedFamily.constEqZero ⊤).2
  have he : ∀ a, D.matrixInProof_240 (c.step a) - (if a < 0 then ∑ v, (D.z v).firstMoment else 0) =
      ∑ v, ((c.step a).matrixLimUnder (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).firstMoment else 0) -
        (c.step a).degree := by
    intro a
    split_ifs <;> simp [matrixInProof_240, Finset.sum_sub_distrib, sub_right_comm]
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun v _ => hi v).sub hd, ?_⟩
  rw [integral_sub (integrable_finsetSum _ fun v _ => hi v) hd,
    integral_finsetSum _ fun v _ => hi v]
  rfl
private theorem intEqLe (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) :
    D.TotalDegreeTopCondition c ≤ conePairing (c.fiber p) (D.saturatedFiltration.fiber p) := by
  obtain ⟨hi, he⟩ := D.integrableEqStep_4 c
  obtain ⟨hi', heImpl⟩ := AntiSumRangeSuccTheory.integrableEqStep (c.fiber p) (D.saturatedFiltration.fiber p)
  rw [D.sumIdentity_3 hp] at hi' heImpl
  rw [he, heImpl]
  refine integral_mono hi hi' fun a => ?_
  simp only [SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
  exact sub_le_sub_right (D.leOfTendstoTendstoGtLe (c.deg a) hp) _
theorem finrankPos (c : SaturatedFiltration M) : D.TotalDegreeTopCondition c ≤ c.limUnderCofinite D.saturatedFiltration :=
  ge_of_tendsto' (SaturatedFiltration.tendstoGtMatrix_7 c D.saturatedFiltration) fun s => D.intEqLe c (valueNeZero_4 s)
theorem onePointInftyEq : D.TotalDegreeTopCondition D.saturatedFiltration = D.saturatedFiltration.limUnderCofinite D.saturatedFiltration := by
  have hp : ((1 : K), (0 : K)) ≠ 0 := by simp
  refine le_antisymm (D.finrankPos _) (le_of_eq ?_)
  rw [SaturatedFiltration.powIdentity_8 _ hp, ← matrixEqPow, (D.integrableEqStep_4 _).2,
    (AntiSumRangeSuccTheory.integrableEqStep _ _).2, D.sumIdentity_3 hp]
  congr 1
  funext a
  rw [stepIdentity_4, ← D.antisymmGeOfTendstoEq _ hp]
  rfl
end Data
theorem distBound_197 (D D' : Data M k) (hg : D.g = D'.g) : D.saturatedFiltration.matrixStep D'.saturatedFiltration ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have hD : ∀ c : SaturatedFiltration M, D.TotalDegreeTopCondition c = ∑ v, c.isIntegralToSubring (D.g v) (D.z v) - c.ringHomEqSupport := fun c => by
    rw [Data.TotalDegreeTopCondition, Finset.sum_congr rfl fun v _ => (SaturatedFiltration.natAbsInlBoundEq (D.det v) c (D.int v)).symm]
  have hD' : ∀ c : SaturatedFiltration M, D'.TotalDegreeTopCondition c = ∑ v, c.isIntegralToSubring (D.g v) (D'.z v) - c.ringHomEqSupport := fun c => by
    rw [Data.TotalDegreeTopCondition,
      Finset.sum_congr rfl fun v _ => (SaturatedFiltration.natAbsInlBoundEq (D'.det v) c (D'.int v)).symm, hg]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    SaturatedFiltration.subLeDist_7 (D.det v) D.saturatedFiltration D'.saturatedFiltration (D.z v) (D'.z v)
  rw [← Finset.sum_mul] at hs
  simp only [Finset.sum_sub_distrib] at hs
  have a1 := hD D'.saturatedFiltration ▸ D.finrankPos D'.saturatedFiltration
  have a2 := hD' D.saturatedFiltration ▸ D'.finrankPos D.saturatedFiltration
  have a3 := hD D.saturatedFiltration ▸ D.onePointInftyEq
  have a4Impl := hD' D'.saturatedFiltration ▸ D'.onePointInftyEq
  have hc := AntiSumRangeSuccTheory.matrixIdentityEq_5 D.saturatedFiltration D'.saturatedFiltration
  unfold SaturatedFiltration.matrixStep at hs ⊢
  exact AntiSumRangeSuccTheory.sqrtBound_8 (Finset.sum_nonneg fun v _ => dist_nonneg) (by linarith)
theorem distBound_11 (D D' : Data M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine le_trans ?_ (distBound_197 D D' hg)
  refine Real.le_sqrt_of_sq_le ?_
  rw [integrableOnEqIoi, ← SaturatedFiltration.powIdentity_8 _ hp, ← SaturatedFiltration.powIdentity_8 _ hp]
  linarith [SaturatedFiltration.matrixBound_73 D.saturatedFiltration D'.saturatedFiltration hp]
theorem aIdentity (D : Data M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, conePairing (D.z v) y ≤ conePairing (D.saturatedFiltration.fiber p) y := by
  have hS : ∀ S : M.Sub Unit,
      ∑ v, conePairing (L2Filtration.ofLatticeElement S) (D.z v) ≤ conePairing (L2Filtration.ofLatticeElement S) (D.saturatedFiltration.fiber p) := fun S => by
    have := D.leOfTendstoTendstoGtLe (SaturatedFamily.constEqZero S).1 hp
    rwa [Data.matrixInProof_240, (SaturatedFamily.constEqZero S).2, sub_zero, SaturatedFamily.constEqS,
      Finset.sum_congr rfl fun v _ => AntiSumRangeSuccTheory.constEqMatrix (D.det v) (D.int v) S] at this
  have hvImpl := fun v => AntiSumRangeSuccTheory.integrableEqStep y (D.z v)
  obtain ⟨hi, he⟩ := AntiSumRangeSuccTheory.integrableEqStep y (D.saturatedFiltration.fiber p)
  rw [matrixIdentity, he, Finset.sum_congr rfl fun v _ => (matrixIdentity _ _).trans (hvImpl v).2,
    ← integral_finsetSum _ fun v _ => (hvImpl v).1]
  refine integral_mono (integrable_finsetSum _ fun v _ => (hvImpl v).1) hi fun a => ?_
  have := hS (y.step a)
  simp only [Finset.sum_sub_distrib, D.sumIdentity_3 hp]
  split_ifs <;> simp <;> linarith
theorem sumIdentitySumUnivTwoEq (D : Data M 2) (p : K × K) (hp : p ≠ 0) : D.saturatedFiltration.fiber p = D.z 0 ⊞₂ D.z 1 := by
  refine (L2Filtration.zIdentity_6 (fun a b => ?_) ?_).symm
  · have h := AntiSumRangeSuccTheory.stepBoundInProof_30 D ![a, b] p
    rw [Fin.sum_univ_two] at h
    refine le_trans (le_iInf fun v => ?_) h
    fin_cases v
    exacts [inf_le_left, inf_le_right]
  · rw [D.sumIdentity_3 hp, Fin.sum_univ_two]
theorem sumIdentitySumUnivOneEq (D : Data M 1) (p : K × K) (hp : p ≠ 0) : D.saturatedFiltration.fiber p = D.z 0 := by
  refine (L2Filtration.xEqY_5 (fun a => ?_) ?_).symm
  · simpa using AntiSumRangeSuccTheory.stepBoundInProof_30 D (fun _ => a) p
  · rw [D.sumIdentity_3 hp, Fin.sum_univ_one]
theorem valueEqZero_127 (D : Data M 0) (p : K × K) (hp : p ≠ 0) : D.saturatedFiltration.fiber p = 0 := by
  have hI := D.onePointInfty hp
  rw [show D.sumR = 0 by simp [Data.sumR]] at hI
  refine (L2Filtration.xEqY_5 (fun a => ?_) ?_).symm
  · rw [L2Filtration.stepEqBot]
    split_ifs with ha
    · exact hI.2.1.symm.trans_le ((D.saturatedFiltration.fiber p).anti (by simpa using ha))
    · exact bot_le
  · rw [D.sumIdentity_3 hp, L2Filtration.valueEqZero_6]
    simp
end BinaryForms
end ArithmeticProofFramework
