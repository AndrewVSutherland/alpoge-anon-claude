module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.LinearMapMulLeft
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace submoduleInProof_28
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem sumIdentity_208 {J : Type} [Fintype J] (x : J → M.F) : (subInProof_42 x).firstMoment = ∑ j, (x j).firstMoment := by
  have h1 : (subInProof_42 fun _ : J => (L2Filtration.const 1 : M.F)) = L2Filtration.const 1 := by
    refine L2Filtration.ext (funext fun a => (IsL2Filtration.stepEqApp (stepGt_11 _) a).trans ?_)
    simp only [L2Filtration.constEqBot]
    split_ifs <;> simp [subEqTop, subEqBot_6]
  have h2 := matrixIdentity_142 (fun _ : J => (L2Filtration.const 1 : M.F)) x
  rw [h1, L2Filtration.matrixEqMul, one_mul] at h2
  simp [h2, L2Filtration.matrixEqMul]

theorem subEqMul_6 (q : ℕ) : totalRank (M.Sub (Fin q)) = q * M.mass := by
  have h : totalRank (M.Sub (Fin q)) = FiniteMassSubmoduleSystem.rank (piSubspace fun _ : Fin q => (⊤ : M.Sub Unit)) := by
    rw [subEqTop]
    rfl
  rw [h, sumIdentity_7]
  simp [FiniteMassSubmoduleSystem.mass]

theorem addIdentity_422 (z : M.F) (q : ℕ) : (subInProof_25 z q).firstMoment = (subInProof_25 (0 : M.F) q).firstMoment + q * z.firstMoment := by
  show (subInProof_42 _).firstMoment = (subInProof_42 _).firstMoment + _
  rw [sumIdentity_208, sumIdentity_208]
  simp [L2Filtration.natAbsEqAdd, L2Filtration.valueEqZero_6, Finset.sum_add_distrib]
  ring

theorem stepIdentity_13 (z : M.F) (q : ℕ) (a : ℝ) : (subInProof_25 z q).step a = piSubspace fun i : Fin q => z.step (a - (i : ℕ)) := by
  refine (IsL2Filtration.stepEqApp (stepGt_11 _) a).trans ?_
  simp only [L2Filtration.natAbsEqStep]

theorem natAbsIdentity_11 (z : M.F) (c : ℝ) (q : ℕ) : subInProof_25 (z.shift c) q = (subInProof_25 z q).shift c := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [L2Filtration.natAbsEqStep, stepIdentity_13, stepIdentity_13]
  simp only [L2Filtration.natAbsEqStep, sub_right_comm]

theorem natAbsIdentity_9 {L : Type*} [CompleteRankLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (c : ℝ) :
    t • x.shift c = (t • x).shift (t * c) := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [L2Filtration.stepBoundInProof ht, L2Filtration.natAbsEqStep, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof ht]
  rw [sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast ht)]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem mulIdentity_640 (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.supportMemIdeal g hg q).firstMoment = q * (c.fiber p).firstMoment := by
  rw [L2Filtration.stepIdentity_16, L2Filtration.stepIdentity_16, ← integral_const_mul]
  congr 1
  funext a
  have h1 : (c.supportMemIdeal g hg q).step a = (c.step a).supportMemIdeal g q := IsL2Filtration.stepEqApp _ a
  have h2 : (c.fiber p).step a = (c.step a).fiber p := IsL2Filtration.stepEqApp _ a
  have h3 : val ((c.step a).supportMemIdeal g q) = q * val ((c.step a).fiber p) := by
    show FiniteMassSubmoduleSystem.rank _ = _ * FiniteMassSubmoduleSystem.rank _
    rw [SaturatedFamily.mulIdentity_17 _ hg, SaturatedFamily.tendstoNhdsUniqueEq _ hp]
  have h4 : totalRank (M.Sub Unit) = M.mass := rfl
  rw [h1, h2, h3, subEqMul_6, h4]
  split_ifs <;> ring

include hg in
theorem addMembership_31 (𝔟 : SaturatedFamily M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.supportMemIdeal g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.supportMemIdeal g m).1 := by
  rw [← SaturatedFamily.comapSubmoduleIdentity_12 𝔟 hg m n]
  refine SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 ?_
  convert hy using 1
  funext i
  simp only [arithmeticAction, LinearMap.coe_mk, AddHom.coe_mk, polyMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
  by_cases hi : (i : ℕ) < n
  · rw [h i hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨i - n, by omega⟩ (fun j _ hj => by
      rw [ite_eq_right (fun e => hj (Fin.ext (by simp only; omega))), zero_smul]) (by simp)]
    rw [ite_eq_left (by simp only; omega), one_smul]
    congr 1
    ext
    simp only
    omega

variable [Infinite K] (D : Data M k) (hk : 2 ≤ k) (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem invNeZeroLowEq (q : ℕ) : subInProof_25 (0 : M.F) q ⊞₂ ξ⁻¹ • D.saturatedFiltration.supportMemIdeal g hg q = subInProof_25 (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) q := by
  refine L2Filtration.zIdentity_6 (fun a b => ?_) ?_
  · rw [SubmoduleSystem.Sub.iffIffConst]
    rintro y ⟨hy0, hyJImpl⟩
    rw [stepIdentity_13] at hy0
    rw [stepIdentity_13, iffEquivIdentity]
    have hJImpl : (ξ⁻¹ • D.saturatedFiltration.supportMemIdeal g hg q).step b = (D.saturatedFiltration.step (b * ξ)).supportMemIdeal g q := by
      rw [L2Filtration.stepBoundInProof (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
      exact IsL2Filtration.stepEqApp _ _
    rw [hJImpl] at hyJImpl
    have hz : ∀ i : Fin q, (i : ℝ) < a → y i = 0 := fun i hi => by
      have := (iffEquivIdentity _ y).1 hy0 i
      rw [L2Filtration.stepEqBot, ite_eq_right (by linarith), SubmoduleSystem.Sub.subEqBot_3] at this
      exact congrFun ((Submodule.mem_bot K).1 this) ()
    obtain ⟨n, hnq, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩ : ∃ n ≤ q, (∀ i : Fin q, (i : ℕ) < n → y i = 0) ∧
        ∀ i : Fin q, n ≤ (i : ℕ) → a ≤ n := by
      refine ⟨min ⌈a⌉₊ q, min_le_right _ _, fun i hi => hz i ?_, fun i hi => ?_⟩
      · exact Nat.lt_ceil.1 (lt_of_lt_of_le hi (min_le_left _ _))
      · rw [min_eq_left (by omega)]
        exact Nat.le_ceil a
    obtain ⟨m, rfl⟩ : ∃ m, q = m + n := ⟨q - n, by omega⟩
    have ht := addMembership_31 hg (D.saturatedFiltration.step (b * ξ)) hyJImpl colIdentityMemValuationSubring
    have hl := (iffEquivIdentity _ _).1 (SubmoduleSystem.Sub.iffIffConst.1 (stepBoundInProof_8 D hk hg hoff (b * ξ) m) ht)
    intro i
    rw [L2Filtration.stepBoundInProof (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
    by_cases hi : (i : ℕ) < n
    · rw [colIdentityMemValuationSubring i hi]
      exact Submodule.zero_mem _
    · have hinImpl : (n : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      have han := BinaryPolynomialImpl i (not_lt.1 hi)
      have hj := hl ⟨i - n, by omega⟩
      have hyi : y ⟨n + (i - n), by     omega⟩ = y i := congrArg y (Fin.ext (by simp only; omega))
      rw [hyi] at hj
      refine SubmoduleSystem.Sub.iffIffConst.1 ((D.saturatedFiltration.fiber (onePointMatrix g)).anti ?_) hj
      simp only [Nat.cast_sub (not_lt.1 hi)]
      nlinarith
  · rw [addIdentity_422, L2Filtration.mulIdentity_2, L2Filtration.mulIdentity_2, mulIdentity_640 hg D.saturatedFiltration hoff.1 q]
    exact le_of_eq (by push_cast; ring)

theorem matrixBound_224 (q : ℕ) (y : L2Filtration (M.Sub (Fin q))) : conePairing (D.saturatedFiltration.supportMemIdeal g hg q) y / ξ ≤
    conePairing (subInProof_25 (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) q) y - conePairing (subInProof_25 (0 : M.F) q) y := by
  rw [← invNeZeroLowEq hg D hk hoff hξ h0 q]
  have h1 := matrixBound y (subInProof_25 (0 : M.F) q) (ξ⁻¹ • D.saturatedFiltration.supportMemIdeal g hg q)
  rw [matrixIdentity_2] at h1
  rw [matrixIdentity (D.saturatedFiltration.supportMemIdeal g hg q), matrixIdentity _ y, matrixIdentity _ y, div_eq_inv_mul]
  push_cast at h1
  linarith

include hg in
theorem geOfTendstoEventuallyGtAtTopLe (c : SaturatedFiltration M) : D.saturatedFiltration.limUnderCofinite c / ξ ≤ c.isIntegralToSubring g (ξ⁻¹ • D.saturatedFiltration.fiber (onePointMatrix g)) := by
  refine ge_of_tendsto (SaturatedFiltration.tendstoGtMatrix_2 hg c _) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h1 := matrixBound_224 hg D hk hoff hξ h0 q (c.supportMemIdeal g hg q)
  have h2 := SaturatedFiltration.mulLeMatrix_7 hg D.saturatedFiltration c q
  rw [le_div_iff₀ (by exact_mod_cast hq), div_mul_eq_mul_div, mul_comm]
  exact le_trans (by gcongr) h1

include hg in
theorem distBound_149 (hM : M.mass = 1) (z : M.F) :
    radius (D.saturatedFiltration.fiber (onePointMatrix g)).shiftByNegFirstMoment ^ 2 / ξ - dist z.shiftByNegFirstMoment (ξ⁻¹ • (D.saturatedFiltration.fiber (onePointMatrix g)).shiftByNegFirstMoment) * radius (D.saturatedFiltration.fiber (onePointMatrix g)).shiftByNegFirstMoment
      + z.firstMoment * (D.saturatedFiltration.fiber (onePointMatrix g)).firstMoment ≤ D.saturatedFiltration.isIntegralToSubring g z := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have haddImpl : ∀ (x : M.F) (t : ℝ), D.saturatedFiltration.isIntegralToSubring g (x.shift t) = D.saturatedFiltration.isIntegralToSubring g x + t *
      (D.saturatedFiltration.fiber (onePointMatrix g)).firstMoment :=
    fun x t => by
    refine tendsto_nhds_unique (SaturatedFiltration.tendstoGtMatrix_2 hg D.saturatedFiltration _) ?_
    refine ((SaturatedFiltration.tendstoGtMatrix_2 hg D.saturatedFiltration x).add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [natAbsIdentity_11, L2Filtration.matrixIdentity_33, mulIdentity_640 hg D.saturatedFiltration hoff.1 q]
    field_simp
    ring
  have hct := geOfTendstoEventuallyGtAtTopLe hg D hk hoff hξ h0 D.saturatedFiltration
  rw [SaturatedFiltration.powIdentity_8 D.saturatedFiltration hoff.1] at hct
  set h := D.saturatedFiltration.fiber (onePointMatrix g)
  have hw : (ξ⁻¹ • h).shiftByNegFirstMoment = ξ⁻¹ • h.shiftByNegFirstMoment := by
    rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, natAbsIdentity_9 (inv_ne_zero h0), L2Filtration.mulIdentity_2]
    congr 1
    ring
  have hAddBound_20 : radius h ^ 2 = radius h.shiftByNegFirstMoment ^ 2 + h.firstMoment ^ 2 := by rw [L2Filtration.powIdentity_3 hm]; ring
  have listHeightLog : 0 ≤ radius h := dist_nonneg
  have hdist : ∀ s : ℝ, dist ((ξ⁻¹ • h).shift s) z ^ 2 =
      dist z.shiftByNegFirstMoment (ξ⁻¹ • h.shiftByNegFirstMoment) ^ 2 + ((ξ : ℝ)⁻¹ * h.firstMoment + s - z.firstMoment) ^ 2 := fun s => by
    rw [L2Filtration.distIdentity_12 hm, L2Filtration.natAbsIdentity_6 hm, hw, L2Filtration.natAbsEqAdd, L2Filtration.mulIdentity_2, hm,
        dist_comm]
    push_cast
    ring
  set A := radius h.shiftByNegFirstMoment
  set m := h.firstMoment
  set μ := z.firstMoment
  set d := dist z.shiftByNegFirstMoment (ξ⁻¹ • h.shiftByNegFirstMoment)
  have hA : 0 ≤ A := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (d + 1)
  have hε : 0 < ε := by positivity
  have hDistEqTransLe_2 : d * ε ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hA' : 0 < A + ε := by positivity
  set S := √((A + ε) ^ 2 + m ^ 2)
  have hS : S ^ 2 = (A + ε) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set s := d * m / (A + ε) + μ - (ξ : ℝ)⁻¹ * m with hs
  have hlip := SaturatedFiltration.subLeDist hg D.saturatedFiltration ((ξ⁻¹ • h).shift s) z
  rw [SaturatedFiltration.powIdentity_8 D.saturatedFiltration hoff.1, Real.sqrt_sq listHeightLog, haddImpl] at hlip
  have hD : dist ((ξ⁻¹ • h).shift s) z ≤ d * S / (A + ε) := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 (le_of_eq ?_)
    rw [hdist, div_pow, mul_pow, hS, hs]
    field_simp
    ring
  have hSumMemRange_2 : radius h ≤ S := (sq_le_sq₀ listHeightLog hS0).1 (by rw [hS, hAddBound_20]; nlinarith)
  have e1 : dist ((ξ⁻¹ • h).shift s) z * radius h ≤ d * S / (A + ε) * S := mul_le_mul hD hSumMemRange_2 listHeightLog
      (by positivity)
  have e2 : d * S / (A + ε) * S = d * (A + ε) + d * m ^ 2 / (A + ε) := by
    rw [div_mul_eq_mul_div, mul_assoc, ← sq, hS]
    field_simp
  have e3Impl : s * m = d * m ^ 2 / (A + ε) + μ * m - (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hs]; ring
  have e4 : radius h ^ 2 / ξ = A ^ 2 / ξ + (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hAddBound_20]; ring
  linarith

end submoduleInProof_28
end BinaryForms
end ArithmeticProofFramework
