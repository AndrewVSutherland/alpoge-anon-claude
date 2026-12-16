module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.ExpandCondition
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace submoduleInProof_28
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k q : ℕ}

theorem stepIdentity_42 (D : Data M k) (e : ℕ) :
    D.sections e = ⨅ v, maximalIdealMembership (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem expandCondition_2 (Λ : Frobenius K) : ExpandCondition K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  have hn : (-β) ^ Λ.q = -β ^ Λ.q := by
    simpa [Λ.apply_eq_pow, zero_pow Λ.q_pos.ne'] using congrArg (eval 0) (Λ.poly β)
  have h := congrArg (aeval (C α * X)) (Λ.poly (-β))
  rw [map_pow, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C, Λ.apply_eq_pow, hn] at h
  simp only [algebraMap_eq, map_neg, sub_neg_eq_add, mul_pow] at h
  simp only [h, map_add, map_mul, map_pow, expand_C, expand_X]

theorem expandCondition (P i : ℕ) [Fact P.Prime] [CharP K P] : ExpandCondition K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  rw [add_pow_char_pow, mul_pow, ← C_pow, ← C_pow]
  simp

theorem stepIdentity_67 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [L2Filtration.stepBoundInProof (by exact_mod_cast hq.ne'), hz.1, NNReal.coe_natCast]
  congr 1
  have e1 : ((q * R : ℕ) - j : ℝ) / q = (R : ℤ) + -((j : ℝ) / q) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hq'.ne', Int.cast_natCast, sub_eq_add_neg]
  rw [e1, Int.ceil_intCast_add, Int.ceil_neg, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_div]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]

theorem famIdentity_21 (hq : ExpandCondition K q) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.sections e = GradedFamily.pull q D.sections e := by
  calc D'.sections e = ⨅ v, maximalIdealMembership (D'.g v) (fun j => (D.z v).step (D.R v - (j / q : ℕ))) e := by
        have hs := fun v j => stepIdentity_67 (M := M) hq.1 (D.int v) j
        simp only [stepIdentity_42, hz, hR, hs]
    _ = ⨅ v, GradedFamily.pull q (maximalIdealMembership (D.g v) fun j => (D.z v).step (D.R v - j)) e := iInf_congr fun v =>
        famIdentity_3 (g := D.g v) (g' := D'.g v) (A := fun j => (D.z v).step (D.R v - j)) hq.1
            (D.det v) (D'.det v)
          (by rw [rowPolynomial, rowPolynomial, hq.2, hg, hg])
          (fun i j h => (D.z v).anti (by simp only [sub_le_sub_iff_left, Nat.cast_le]; exact h)) e
    _ = GradedFamily.pull q D.sections e :=
        by simp only [GradedFamily.pull, Data.sections, maximalIdealMembership, FiniteMassSubmoduleSystem.comap_iInfImpl]; exact iInf_comm

theorem indexDistinct_2 (hq : 0 < q) (D D' : Data M k) (hR : D'.sumR = q * D.sumR) (a : ℝ) : D'.sectionCoeffCountAt a ≤
    q * D.sectionCoeffCountAt (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (((q : ℤ) * (⌈a / q⌉ - 1) : ℤ) : ℝ) < (⌈a⌉ : ℤ) := by
    push_cast; exact
        ((lt_div_iff₀' hq').1 (by linarith [Int.ceil_lt_add_one (a / q)])).trans_le (Int.le_ceil a)
  have h3 := mul_le_mul_of_nonneg_left (Int.self_le_toNat ((D.sumR : ℤ) - ⌈a / q⌉ + 1))
      (Int.natCast_nonneg q)
  simp only [Data.sectionCoeffCountAt, hR, Int.toNat_le, Nat.cast_mul]
  linarith [Int.cast_lt.1 h2]

variable [Infinite K]
theorem powIdentity_303 (hq : ExpandCondition K q) (D D' : Data M k)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.saturatedFiltration.fiber p = (q : ℝ≥0) • D.saturatedFiltration.fiber (p.1 ^ q, p.2 ^ q) := by
  have hCardLeR : D'.sumR = q * D.sumR := by simp only [Data.sumR, hR, ← Finset.mul_sum]
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := by simpa [Prod.ext_iff, pow_eq_zero_iff hq.1.ne'] using hp
  refine L2Filtration.xEqY_5 (fun a => ?_) (le_of_eq ?_)
  · rw [L2Filtration.stepBoundInProof
      (by exact_mod_cast hq.1.ne'), D.stepIdentity_4, D'.stepIdentity_4, NNReal.coe_natCast]
    have hi := indexDistinct_2 hq.1 D D' hCardLeR a
    generalize D.sectionCoeffCountAt (a / q) = e0, D'.sectionCoeffCountAt a = e at hi ⊢
    let 𝔟 : SaturatedFamily M := ⟨GradedFamily.pull q (D.saturatedHullFamily e0), pullIsSaturated hq (D.isSaturated_3 e0) (D.isSaturated_3 e0).mul⟩
    have hle : D'.saturatedHull e ≤ 𝔟 := D'.isSaturatedBound <| by
      rw [famIdentity_21 hq D D' hg hz hR]
      refine pullBound_2 fun r hr => D.leRflMonotoneLe ?_
      exact Nat.lt_succ_iff.1
          ((Nat.div_lt_iff_lt_mul hq.1).2 (by rw [Nat.succ_mul, mul_comm]; omega))
    unfold SaturatedFamily.fiber
    refine iSup_le fun n => (SubmoduleSystem.Sub.monoIdentity _ (SaturatedFamily.iffIffConst.1 hle n)).trans ?_
    exact pullLeS hq.1 p n fun m => le_iSup (fun m => (D.saturatedHullFamily e0 m).map (monomialRow _ m)) m
  · rw [L2Filtration.mulIdentity_2, D.sumIdentity_3 hp', D'.sumIdentity_3 hp, Finset.mul_sum]
    simp only [hz, L2Filtration.mulIdentity_2]

omit [Infinite K] in
private theorem mulGe_4 (hq : 0 < q) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) :
    IsIntegerStepWithin ((q : ℝ≥0) • z) (q * R) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : ∀ a, ((q : ℝ≥0) • z).step a = z.step ⌈a / q⌉ := fun a => by
    rw [L2Filtration.stepBoundInProof (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have key : ∀ x : ℝ, ⌈x / q⌉ = -(⌊-x⌋ / q) := fun x => by
      rw [← Int.floor_div_natCast, neg_div, Int.floor_neg, neg_neg]
    rw [hs, hs, key, key, Int.floor_neg, Int.floor_neg, Int.ceil_intCast]
  · have : -((q * R : ℕ) : ℝ) / q = ((-R : ℤ) : ℝ) := by
      rw [Nat.cast_mul, neg_div, mul_div_cancel_left₀ _ hq'.ne']; simp
    rw [hs, this, Int.ceil_intCast]
    exact_mod_cast hz.2.1
  · have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : ⌈((q * R : ℕ) + 1 : ℝ)     / q⌉ = ((R + 1 : ℕ) : ℤ) := Int.ceil_eq_iff.2
      ⟨by push_cast; rw [lt_div_iff₀  hq']; nlinarith, by push_cast; rw [div_le_iff₀ hq']; nlinarith⟩
    rw [hs, this]
    exact_mod_cast hz.2.2

theorem powIdentity_140 (hq : ExpandCondition K q) (D D' : Data M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.saturatedFiltration.fiber p = (q : ℝ≥0) • D.saturatedFiltration.fiber (p.1 ^ q, p.2 ^ q) := by
  let D'' : Data M k :=
    { D' with R := fun v => q * D.R v, int :=
        fun v => by rw [hz]; exact mulGe_4 hq.1 (D.int v) }
  have h := natAbsIdentity_4 D'' D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩)
    (fun v => by simp [D'']) (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, L2Filtration.natAbsEqX] at h
  rw [h]
  exact powIdentity_303 hq D D'' hg hz (fun v => rfl) hp

end submoduleInProof_28
end BinaryForms
end ArithmeticProofFramework
