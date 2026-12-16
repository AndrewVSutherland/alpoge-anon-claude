import P.NumberFieldHouses.WeightedWittVectors.PrimeGrpOverCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleMaxBeta cardInProof submoduleMaxBeta_3 submoduleMaxBeta_5 submoduleMaxBeta_2)
open Arithmetic.BinaryForms.WittVectorWeights (residualByPow)

namespace CardPrimeCondition_9

theorem grpOverMemSubmoduleDep_3 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] (f : MvPolynomial (IhCases r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : grpOver p (arithmeticInProof_2 r m) K f ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupport.2 fun b hb => ?_
  rw [depIffSupport_2.1 (grpOverMemSubmoduleDep (p := p) (fun _ => Nat.succ_pos m) (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem grpOverMemSubmoduleDep_14 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K] {S : Submodule K (idealMvPowerSeries K (arithmeticInProof_2 r m))}
    {x f : MvPolynomial (IhCases r) K} {n : ℕ} (hx : grpOver p (arithmeticInProof_2 r m) K x ∈ S) (hf : f.totalDegree ≤ n) :
    grpOver p (arithmeticInProof_2 r m) K (x * f) ∈ S * submoduleDep p (arithmeticInProof_2 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (grpOverMemSubmoduleDep_3 f hf)

theorem totalDegreeLeAdd_2 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ} (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem finrankBound_10 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submoduleInProof_151 q s l m κ 1 = 8 * submoduleMaxBeta_5 q s l m κ ∧ 24 * submoduleMaxBeta_5 q s l m κ ≤ cardInProof 1 q r s l m κ / 2 := by
  refine ⟨by simp [submoduleInProof_151, submoduleMaxBeta_3], ?_⟩
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  unfold cardInProof
  simp only [submoduleMaxBeta_3]
  set T := submoduleMaxBeta_2 q m + BinaryForms.submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m
  set S := submoduleMaxBeta_5 q s l m κ
  calc 24 * S * 2 ≤ 1 * (100 * (T + 64 * S)) := by omega
    _ ≤ q * r ^ 4 * (100 * (T + 64 * S)) := Nat.mul_le_mul_right _ hqr
    _ = _ := by ring

end CardPrimeCondition_9

open CardPrimeCondition_9 in
theorem finrankBoundSubfield : CardPrimeCondition_9 := by
  intro arithmeticAllDegreesForm hL0Impl q s l m κ r k hq hr hk p _ _ g₀ θ s₀ n₀ M hM h δ h0 hh hδ
  obtain ⟨hG, hN⟩ := finrankBound_10 q s l m κ r hq hr
  set subfieldInProof := ResidueGeometry.PrimeFieldClosure p
  set depInProof_5 := submoduleMaxBeta q s l m with hAsIdealIffValuation
  set B := submoduleMaxBeta_5 q s l m κ with hB
  set G := submoduleInProof_151 q s l m κ 1
  set N := cardInProof 1 q r s l m κ / 2
  set c := residualByPow p subfieldInProof m M
  have hc : c ≠ 0 := (hM.map (residualByPow p subfieldInProof m)).ne_zero
  obtain ⟨Q₁, Q₂, Q₃, h1, h2, h3, hE⟩ := hL0Impl subfieldInProof r h δ G c h0 hh hc
  set a := (X IhCases.polynomialMvPolynomial_4 : MvPolynomial (IhCases r) subfieldInProof)
  set u := (C c⁻¹ ^ G : MvPolynomial (IhCases r) subfieldInProof) with hu
  have hu1 : u * C c ^ G = 1 := by
    rw [hu, ← mul_pow, ← C_mul, inv_mul_cancel₀ hc, C_1, one_pow]
  have key : a ^ (depInProof_5 + δ) = a ^ depInProof_5 * aeval ![a, X IhCases.valuationEqSubring] h * (u * Q₁) + a ^ G * (u * a ^ depInProof_5 * Q₂) +
      (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) * (u * a ^ depInProof_5 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ depInProof_5) * hE - (a ^ δ * a ^ depInProof_5) * hu1
  have hB1 : depInProof_5 + κ + 1 ≤ B := by rw [hAsIdealIffValuation, hB, submoduleMaxBeta_5]
  have hk1Impl : 1 ≤ k := by omega
  have hrootsInProof_8 : grpOver p (arithmeticInProof_2 r m) subfieldInProof (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) ∈
      submoduleInProof_76 p subfieldInProof r m k (mvPolynomialWittVector_4 p subfieldInProof r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) := by
    have e : (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c : MvPolynomial (IhCases r) subfieldInProof) =
        map (residualByPow p subfieldInProof m) (mvPolynomialWittVector_4 p subfieldInProof r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M 4) := by
      simp [a, c, mvPolynomialWittVector_4, mvPolynomialInProof_33]
    rw [e]
    exact arithmeticAllDegreesForm p subfieldInProof r m k _ 4 hk1Impl
  have hu0 : u.totalDegree ≤ 0 := by rw [hu, ← map_pow, totalDegree_C]
  have haK : (a ^ depInProof_5).totalDegree ≤ depInProof_5 := (totalDegree_X_pow _ _).le
  rw [key, map_add, map_add]
  refine add_mem (add_mem (grpOverMemSubmoduleDep_14 ?_ ?_) (grpOverMemSubmoduleDep_14 ?_ ?_)) (grpOverMemSubmoduleDep_14 ?_ ?_)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · have := totalDegreeLeAdd_2 hu0 h1
    omega
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    rw [map_pow]
    exact Submodule.mem_span_singleton_self _
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) h2
    omega
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hrootsInProof_8)
  · have := totalDegreeLeAdd_2 (totalDegreeLeAdd_2 hu0 haK) h3
    omega

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
