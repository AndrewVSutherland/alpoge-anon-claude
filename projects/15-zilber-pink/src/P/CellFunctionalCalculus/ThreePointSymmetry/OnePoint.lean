module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace CoeffConditionEvalEvalCondition
open RadialMetricAction BinaryForms Classical
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}

abbrev onePoint_2 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section monotoneInProof_97
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem imageIdentityMemImageEq (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    radius (frobeniusLimit p N w s) = radius (frobeniusLimit p N z s) := by
  have hvImpl : ∀ v ∈ N, w v = z (γ⁻¹ • v) := by
    intro v hvImpl
    rw [← hN] at hvImpl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hvImpl
    rw [inv_smul_smul, h u hu]
  have e := imageIdentity p N z s γ
  rw [hN] at e
  rw [sqEqSqValueNonnegEq p N w s (γ • s), rangeConditionOnePointEq p N w _ _ hvImpl, e]

variable {z w : OnePoint K → M.F}

theorem onePointIdentity_21 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    radius (frobeniusLimit p (onePoint_2 K) w s) = radius (frobeniusLimit p (onePoint_2 K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧ γ • (∞ : OnePoint K) = ∞ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine imageIdentityMemImageEq γ ?_ ?_ s
  · simp only [onePoint_2, Finset.image_insert, Finset.image_singleton, h0, h1, hi]
    exact Finset.insert_comm _ _ _
  · intro v hvImpl
    simp only [onePoint_2, Finset.mem_insert, Finset.mem_singleton] at hvImpl
    rcases hvImpl with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]

theorem onePointIdentity_23 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    radius (frobeniusLimit p (onePoint_2 K) w s) = radius (frobeniusLimit p (onePoint_2 K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ∞ ∧ γ • (∞ : OnePoint K) = ((1 : K) : OnePoint K) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine imageIdentityMemImageEq γ ?_ ?_ s
  · ext v
    simp only [onePoint_2, Finset.image_insert, Finset.image_singleton, h0, h1, hi, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  · intro v hvImpl
    simp only [onePoint_2, Finset.mem_insert, Finset.mem_singleton] at hvImpl
    rcases hvImpl with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]
end monotoneInProof_97

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem zModEqOnePoint_3 : onePointEmbedding 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    onePointEmbedding 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ onePointEmbedding (K := K) 2 ∞ = ∞ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [onePointEmbedding]

omit [Infinite K] in
theorem onePointIdentity_35 : onePoint_7 2 K = onePoint_2 K := by
  obtain ⟨e0, e1, condInr⟩ := zModEqOnePoint_3 (K := K)
  ext v
  simp only [onePoint_7, onePoint_2, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using OnePoint.rec with
    | infty => exact Or.inr (Or.inr condInr)
    | coe a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      exacts [Or.inl e0, Or.inr (Or.inl e1)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨_, e0⟩, ⟨_, e1⟩, ⟨_, condInr⟩]

variable [CharP K 2] [PerfectRing K 2]

theorem onePointIdentity_40 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    frobeniusLimit 2 (onePoint_7 2 K) (onePoint_6 2 y) s = frobeniusLimit 2 (onePoint_2 K) w s := by
  obtain ⟨e0, e1, condInr⟩ := zModEqOnePoint_3 (K := K)
  rw [onePointIdentity_35]
  refine rangeConditionOnePointEq 2 _ _ _ s fun v hvImpl => ?_
  simp only [onePoint_2, Finset.mem_insert, Finset.mem_singleton] at hvImpl
  rcases hvImpl with rfl | rfl | rfl
  exacts [by rw [h₀, ← e0, leftInverseInvFunInjective], by rw [h₁, ← e1, leftInverseInvFunInjective], by rw [h, ← condInr, leftInverseInvFunInjective]]

theorem onePointElimEq (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    frobeniusLimit 2 (onePoint_7 2 K) (onePoint_12 0 z j) s = z j 0 ⊞₂ z j 1 := by
  obtain ⟨e0, e1, condInr⟩ := zModEqOnePoint_3 (K := K)
  have lab (t : OnePoint (ZMod 2)) : onePoint_12 (K := K) 0 z j (onePointEmbedding 2 t) = t.elim 0 (z j) := leftInverseInvFunInjective _ t
  have h01Impl : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  rw [onePointIdentity_35, offRangeConditionEq 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}), injInjectiveEq 2 _ s h01Impl,
    ← e0, ← e1, lab, lab]
  · rfl
  · intro v
    simp only [onePoint_2, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro v hvImpl hv'
    simp only [onePoint_2, Finset.mem_insert, Finset.mem_singleton] at hvImpl hv'
    obtain rfl : v = ∞ := by tauto
    rw [← condInr, lab]
    rfl

theorem zModBound_19 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = frobeniusLimit 2 (onePoint_2 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, radius (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, radius (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, radius (z j a) ^ 2 ≤
      radius (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have key (y : OnePoint (ZMod 2) → M.F) :
      frobeniusLimit 2 (onePoint_7 2 K) (onePoint_6 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := by
    obtain ⟨w, h0, h1, hi, hw⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [hw, onePointIdentity_40 h0 h1 hi]
  obtain ⟨c, hc, hc'⟩ : ∃ c : TopIntSmulSubData M, c.z = 0 ∧ c.z' = 0 := ⟨⟨0, 0, 0, boxEqTop 0, IsIntegerStepWithin.aevalIff⟩, rfl, rfl⟩
  have hp := finsuppEqAdd 0 c z ∞
  simp only [hc, hc', RadialMetricAction.valueEqZero_10] at hp
  have star (j : OnePoint (ZMod 2)) : (submoduleInProof_34 2 (onePoint_7 2 K) (onePoint_12 0 z j)).subInProof_12 0 ∞ c = z j 0 ⊞₂ z j 1 := by
    rw [submonoidEnd.submonoidEndAevalIffEq (hz := hc), submoduleIdentity_2, onePointElimEq]
  simp only [star, submoduleIdentity_7 _ _ _ ∞, onePointElimEq, boxEqTop, valueEqZero_8] at hp
  rw [key] at hp
  have off (a b : ZMod 2) : radius (frobeniusLimit 2 (onePoint_7 2 K) (onePoint_13 z a b) ∞) =
      radius (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) := by
    rw [onePoint_13, key]
    simp
  simp only [off] at hp
  simpa using hp
end Two

end CoeffConditionEvalEvalCondition
end ArithmeticProofFramework.ResidueGeometry
