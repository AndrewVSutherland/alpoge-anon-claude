module
public import P.NumberFieldHouses.WeightedWittVectors.ArithmeticConditionCondition
import P.NumberFieldHouses.WeightedWittVectors.DepAsSum
import P.NumberFieldHouses.WeightedWittVectors.ValuationEqAlgebraMap

public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace PrimeConditionCondition_6

section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem qMemDep_2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem algebraMapMemSubmoduleDep (ω : ι → ℝ) (c : K) : algebraMap K (idealMvPowerSeries K dep) c ∈ submoduleDep p dep K ω 0 := by
  have h := powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ h

theorem submoduleDepBound_2 (N : Submodule K (idealMvPowerSeries K dep)) {c c' : ℝ} (h : c ≤ c') {x : idealMvPowerSeries K dep}
    (hx : x ∈ N * submoduleDep p dep K 1 c) : x ∈ N * submoduleDep p dep K 1 c' :=
  Submodule.mul_le.2 (fun _ hu _ hvImpl => Submodule.mul_mem_mul hu (qMemDep_2 h hvImpl)) hx

omit [Fact p.Prime] in
theorem xMemSubmoduleDep (N N' : Submodule K (idealMvPowerSeries K dep)) {c : ℝ} {x : idealMvPowerSeries K dep} (hx : x ∈ N * submoduleDep p dep K 1 c) :
    x ∈ (N' ⊔ N) * submoduleDep p dep K 1 c :=
  Submodule.mul_le.2 (fun _ hu _ hvImpl => Submodule.mul_mem_mul (Submodule.mem_sup_right hu) hvImpl) hx

theorem mulMemDep_2 (N : Submodule K (idealMvPowerSeries K dep)) {c c' : ℝ} {x y : idealMvPowerSeries K dep}
    (hx : x ∈ N * submoduleDep p dep K 1 c) (hy : y ∈ submoduleDep p dep K 1 c') : x * y ∈ N * submoduleDep p dep K 1 (c + c') := by
  have h : N * submoduleDep p dep K 1 c * submoduleDep p dep K 1 c' ≤ N * submoduleDep p dep K 1 (c + c') := by
    rw [mul_assoc]
    exact Submodule.mul_le.2 fun u hu v hvImpl =>
      Submodule.mul_mem_mul hu (Submodule.mul_le.2 (fun f hf g hg => mulMemDep hf hg) hvImpl)
  exact h (Submodule.mul_mem_mul hx hy)

theorem sumMemRange_2 {x y : idealMvPowerSeries K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ submoduleDep p dep K 1 c)
    (hy : y ∈ submoduleDep p dep K 1 c) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i) ∈ submoduleDep p dep K 1 (n * c) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine qMemDep_2 ?_ (mulMemDep (powMemDep hx i) (powMemDep hy (n - 1 - i)))
  have h : (i : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]
    exact Nat.cast_le.2 (by omega)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h hc

end General

section IntermediateFieldAlgebraicCondition_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submoduleMembership_54 {N : Submodule K (idealMvPowerSeries K dep)} {a z b φ ψ Pt E : idealMvPowerSeries K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ submoduleDep p dep K 1 1) (hz : z ∈ submoduleDep p dep K 1 1) (hb : b ∈ submoduleDep p dep K 1 1)
    (hφ : φ ∈ submoduleDep p dep K 1 1) (hψ : ψ ∈ submoduleDep p dep K 1 Ψ) (hEvalGtElim : Pt ∈ submoduleDep p dep K 1 c)
    (hzb : z * b - algebraMap K (idealMvPowerSeries K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * Pt ∈ N * submoduleDep p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * submoduleDep p dep K 1 c) :
    Pt ∈ (Submodule.span K {φ ^ G} ⊔ N) * submoduleDep p dep K 1 (c + 2 * g + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (idealMvPowerSeries K dep) s with hxs
  set B : ℝ := c + 2 * g + K' * G + G * (K' + Ψ + 1) with hB
  have hMulIdentity_78 : (0 : ℝ) ≤ K' * G := by positivity
  have hAddIdentity_71 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hG1Impl := geom_sum₂_mul x (z * b) g
  have hG2Impl := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range g, x ^ i * (z * b) ^ (g - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ g * Pt = (z * b - x) * -(S₁ * Pt) + -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * Pt) * z ^ g) +
      e * (z ^ g * a ^ (K' * G)) + (φ - a ^ K' * ψ) * -(S₂ * (z ^ g * d)) + φ ^ G * (z ^ g * d) := by
    rw [pow_mul]
    linear_combination (-Pt) * hG1Impl - (z ^ g * d) * hG2Impl
  have hMvPolynomialIdentity_25 : Pt = (s ^ g)⁻¹ • (x ^ g * Pt) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero g hs), map_one,
      one_mul]
  have hx0 : x ∈ submoduleDep p dep K 1 2 := qMemDep_2 (by norm_num) (algebraMapMemSubmoduleDep 1 s)
  have hSubmoduleDepEqBy_11 : z * b ∈ submoduleDep p dep K 1 2 := by
    have := mulMemDep hz hb
    norm_num at this
    exact this
  have hMulIdentity_13 : z ^ g ∈ submoduleDep p dep K 1 g := by simpa using powMemDep hz g
  have haK : a ^ (K' * G) ∈ submoduleDep p dep K 1 (K' * G) := by simpa using powMemDep ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have hSubmoduleDepEqBy_3 : a ^ K' * ψ ∈ submoduleDep p dep K 1 (K' + Ψ + 1) :=
    by
    have h1 : a ^ K' ∈ submoduleDep p dep K 1 K' := by simpa using powMemDep ha K'
    exact qMemDep_2 (by linarith) (mulMemDep h1 hψ)
  have hφ' : φ ∈ submoduleDep p dep K 1 (K' + Ψ + 1) := qMemDep_2 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  rw [hMvPolynomialIdentity_25, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine xMemSubmoduleDep _ _ (Submodule.mul_mem_mul hzb (qMemDep_2 ?_ (neg_mem (mulMemDep
      (sumMemRange_2 (by norm_num) hx0 hSubmoduleDepEqBy_11 g) hEvalGtElim))))
    linarith
  · exact xMemSubmoduleDep _ _ (neg_mem (submoduleDepBound_2 _ (by linarith) (mulMemDep_2 _ hx hMulIdentity_13)))
  · exact xMemSubmoduleDep _ _ (submoduleDepBound_2 _ (by linarith) (mulMemDep_2 _ he (mulMemDep hMulIdentity_13 haK)))
  · refine xMemSubmoduleDep _ _ (Submodule.mul_mem_mul hφψ (qMemDep_2 ?_ (neg_mem (mulMemDep
      (sumMemRange_2 hC hSubmoduleDepEqBy_3 hφ' G) (mulMemDep hMulIdentity_13 hd)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (qMemDep_2 (by linarith) (mulMemDep hMulIdentity_13 hd))

end IntermediateFieldAlgebraicCondition_2

section RedData
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

omit [Fact p.Prime] in
theorem grpOverIdentity_18 (h : MvPolynomial (Fin 2) K) :
    ev K _ (aevalIdentity_29 p K r m) (grpOver p (depInProof 2 (m + 1)) K h) =
      grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) := by
  have e : (ev K _ (aevalIdentity_29 p K r m)).comp (grpOver p (depInProof 2 (m + 1)) K) =
      (grpOver p (arithmeticInProof_2 r m) K).comp (aeval ![(X IhCases.polynomialMvPolynomial_4 : MvPolynomial (IhCases r) K), X IhCases.valuationEqSubring]) := by
    have hu : ∀ l : Fin 2, (aevalIdentity p (depInProof 2 (m + 1)) K l).coeff 0 = X ⟨(l, 0), Nat.succ_pos m⟩ := fun l => by
      simp only [aevalIdentity, WittVector.coeff_mk, Nat.succ_pos, dite_true]
    refine algHom_ext fun i => ?_
    fin_cases i <;>
    · simp only [AlgHom.comp_apply, grpOver, aeval_X, map_pow, hu]
      rw [ev]
      erw [aeval_X, aeval_X]
      rfl
  exact DFunLike.congr_fun e h

theorem coeffMemSubmoduleDep_11 (i : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (aevalIdentity_29 p K r m i).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (1 * (p : ℝ) ^ j / (p : ℝ) ^ m) := by
  have hvImpl : j < m + 1 := Nat.lt_succ_of_le hj
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (aevalIdentity_29 p K r m i).coeff j =
      X (⟨(![IhCases.polynomialMvPolynomial_4, IhCases.valuationEqSubring] i, j), hvImpl⟩ : elimInr (arithmeticInProof_2 r m)) := by
    fin_cases i <;> simp [aevalIdentity_29, aevalIdentity, hj] <;> rfl
  rw [e]
  refine depIffSupport.2 fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  show asIdealEqP p 1 (Finsupp.single _ 1) ≤ _
  simp only [asIdealEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  erw [Finsupp.sum_single_index (by simp)]
  simp only [natDegreeBound, one_smul, arithmeticInProof_2, pow_succ]
  field_simp
  rfl

theorem submoduleDepMembership_11 {γ : ℝ} {Q : idealMvPowerSeries K (depInProof 2 (m + 1))} (hQ : Q ∈ submoduleDep p _ K 1 γ) :
    ev K _ (aevalIdentity_29 p K r m) Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 γ := by
  simpa using depAsSum p K (arithmeticInProof_2 r m) m 1 2 (aevalIdentity_29 p K r m) 1 γ Q zero_le_one (fun _ => zero_le_one)
    (fun i j hj => coeffMemSubmoduleDep_11 i hj) hQ

theorem grpOverMemSubmoduleDep_9 (y : IhCases r) : grpOver_2 p K r m y ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 1 := by
  have h := CardPrimeCondition_6.grpOverMemSubmoduleDep_3 (p := p) (dep := arithmeticInProof_2 r m) (fun _ => Nat.succ_pos m)
    (X y : MvPolynomial (IhCases r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem grpOverMemSubmoduleDep_12 :
    grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine CardPrimeCondition_6.grpOverMemSubmoduleDep_3 (fun _ => Nat.succ_pos m) _ ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have h : ∀ j : Fin (r ^ 2 + 1), (X (IhCases.zMemRange j) ^ (ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory.ex r j - 1) :
      MvPolynomial (IhCases r) K).totalDegree ≤ r ^ 2 := by
    intro j
    rw [totalDegree_X_pow]
    have hj := j.2
    have hr : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    unfold ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory.ex
    split_ifs <;> omega
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  simp

end RedData

section Relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {r m q : ℕ}

theorem grpOverIdentity_20 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    grpOver p (arithmeticInProof_2 r m) K (map (residualByPow p K m) (mvPolynomialWittVector_4 p K r K' g₀ θ s₀ n₀ M 2)) =
      grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta - algebraMap K _ (residualByPow p K m s₀) := by
  simp [mvPolynomialWittVector_4, hNeBoundedDegree, grpOver_2]

theorem grpOverIdentity_22 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    grpOver p (arithmeticInProof_2 r m) K (map (residualByPow p K m) (mvPolynomialWittVector_4 p K r K' g₀ θ s₀ n₀ M 3)) =
      grpOver_2 p K r m IhCases.lead - grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ K' * grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) := by
  simp [mvPolynomialWittVector_4, hNeBoundedDegree, grpOver_2, mvPolynomialInProof_93]

end Relations

theorem powBoundInProof_317 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * submoduleInProof_99 r s l m + submoduleMaxBeta_2 q m * submoduleInProof_77 s l m +
        submoduleInProof_77 s l m * (submoduleMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) + κ ≤ cardInProof_10 q r s l m κ := by
  unfold cardInProof_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hg : submoduleInProof_99 r s l m ≤ submoduleInProof_26 m * (r * l) :=
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  have hG : submoduleInProof_77 s l m ≤ submoduleInProof_26 m * l := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hC : 2 * (submoduleInProof_26 m * l) ≤ submoduleMaxBeta_4 s l m := by
    unfold submoduleMaxBeta_4 totalDegreeNatDegree
    nlinarith [Nat.zero_le (submoduleInProof_26 m * s)]
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hPowEqOneLePow_37 : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hΨ : (r ^ 2 + 1) * r ^ 2 ≤ 2 * r ^ 4 := by nlinarith [Nat.one_le_pow 2 r (by omega)]
  have h1 : 2 * submoduleInProof_99 r s l m ≤ r ^ 4 * submoduleMaxBeta_4 s l m := by
    calc 2 * submoduleInProof_99 r s l m ≤ r * (2 * (submoduleInProof_26 m * l)) := by nlinarith
      _ ≤ r ^ 4 * submoduleMaxBeta_4 s l m := Nat.mul_le_mul hr4 hC
  have h2 : submoduleInProof_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ r ^ 4 * submoduleMaxBeta_4 s l m := by
    calc submoduleInProof_77 s l m * ((r ^ 2 + 1) * r ^ 2) ≤ submoduleInProof_26 m * l * (2 * r ^ 4) := Nat.mul_le_mul hG hΨ
      _ = r ^ 4 * (2 * (submoduleInProof_26 m * l)) := by ring
      _ ≤ r ^ 4 * submoduleMaxBeta_4 s l m := Nat.mul_le_mul_left _ hC
  have h3 : submoduleInProof_77 s l m ≤ r ^ 4 * submoduleMaxBeta_4 s l m :=
    (hG.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hPowEqOneLePow_37)
  set Y := submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1) with hY
  have hY' : submoduleMaxBeta_3 1 q s l m κ (1 + 1) = 64 * (submoduleMaxBeta q s l m + κ + 1) := by
    simp [submoduleMaxBeta_3, submoduleMaxBeta_5]
  have hqr : 1 ≤ q * r ^ 4 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hHahnSeriesIdentity : r ^ 4 * submoduleMaxBeta_4 s l m ≤ q * r ^ 4 * Y :=
    calc r ^ 4 * submoduleMaxBeta_4 s l m ≤ q * r ^ 4 * submoduleMaxBeta_4 s l m := by nlinarith
      _ ≤ q * r ^ 4 * Y := Nat.mul_le_mul_left _ (by omega)
  have hOneIdentity_12 : submoduleMaxBeta q s l m + κ ≤ q * r ^ 4 * Y := (show submoduleMaxBeta q s l m + κ ≤ Y by omega).trans (Nat.le_mul_of_pos_left _ hqr)
  have hA : submoduleMaxBeta_2 q m * submoduleInProof_77 s l m = submoduleMaxBeta q s l m := rfl
  have e : submoduleInProof_77 s l m * (submoduleMaxBeta_2 q m + (r ^ 2 + 1) * r ^ 2 + 1) =
      submoduleMaxBeta q s l m + submoduleInProof_77 s l m * ((r ^ 2 + 1) * r ^ 2) + submoduleInProof_77 s l m := by
    rw [← hA]; ring
  rw [hA, e, show cardInProof 1 q r s l m κ = 100 * (q * r ^ 4 * Y) by unfold cardInProof; ring]
  omega

end PrimeConditionCondition_6

open PrimeConditionCondition_6 in
theorem hRootSubmodule : PrimeConditionCondition_6 := by
  intro comonInProof_2 hRootInProof_10 hRoot hRootInProof_27 hRootInProof_29 hRootInProof_26 clsInProof_10 overInProof_24 hIso mulPos_21 mulPos_20 arithmeticAllDegreesForm q s l m κ r k hq hr hl hk
    p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M)
  set linearIndependentInProof := cardInProof_10 q r s l m κ
  set w := depInProof_2 p (depInProof 2 (m + 1))
  have hcap := powBoundInProof_317 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hLinearIndependent : (linearIndependentInProof : ℝ) + 2 * (submoduleInProof_99 r s l m : ℕ) + (submoduleMaxBeta_2 q m : ℕ) * (submoduleInProof_77 s l m : ℕ) +
      (submoduleInProof_77 s l m : ℕ) * ((submoduleMaxBeta_2 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) + κ ≤ 2 * linearIndependentInProof := by
    have h := (Nat.cast_le (α := ℝ)).2 hcap
    push_cast at h ⊢
    linarith
  have hk1Impl : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold cardInProof submoduleMaxBeta_2
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta - algebraMap K _ (residualByPow p K m s₀) ∈ I := by
    rw [← grpOverIdentity_20 (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithmeticAllDegreesForm p K r m k _ 2 hk1Impl
  have hφψ : grpOver_2 p K r m IhCases.lead -
      grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta_2 q m * grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ∈ I := by
    rw [← grpOverIdentity_22 (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithmeticAllDegreesForm p K r m k _ 3 hk1Impl
  have hs : residualByPow p K m s₀ ≠ 0 := (hs₀.map (residualByPow p K m)).ne_zero
  have nonnegativeLeMax : ∀ P' : idealMvPowerSeries K (depInProof 2 (m + 1)), P' ∈ submoduleInProof_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ Pt : idealMvPowerSeries K (arithmeticInProof_2 r m),
        grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m * ev K _ (aevalIdentity_29 p K r m) P' -
            grpOver_2 p K r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt ∈ I * submoduleDep p (arithmeticInProof_2 r m) K 1 (linearIndependentInProof : ℝ) ∧
          Pt ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * linearIndependentInProof : ℝ) ∧
          (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
            Pt ∈ submoduleDep p (arithmeticInProof_2 r m) K τ
              ((submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submoduleInProof_99 r s l m * τ IhCases.beta)) ∧
          Pt ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submoduleInProof_77 s l m} ⊔ I) *
            submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * linearIndependentInProof : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨Pt, hx, hEvalGtElim, hτ⟩ := mulPos_21 comonInProof_2 hRootInProof_10 hRoot hRootInProof_27 hRootInProof_29 hRootInProof_26 overInProof_24 q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := mulPos_20 comonInProof_2 hRootInProof_10 hRoot hRootInProof_27 clsInProof_10 overInProof_24 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀
      hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ linearIndependentInProof := Nat.cast_nonneg _
    refine ⟨Pt, hx, qMemDep_2 (by linarith) hEvalGtElim, hτ, ?_⟩
    exact submoduleDepBound_2 _ (by linarith) (submoduleMembership_54 (K' := submoduleMaxBeta_2 q m) (G := submoduleInProof_77 s l m)
      (g := submoduleInProof_99 r s l m) hs (Nat.cast_nonneg _) (grpOverMemSubmoduleDep_9 _) (grpOverMemSubmoduleDep_9 _) (grpOverMemSubmoduleDep_9 _) (grpOverMemSubmoduleDep_9 _)
      grpOverMemSubmoduleDep_12 hEvalGtElim hzb hφψ hx hE)
  obtain ⟨n, f, univIdentityMemSpan, hsum⟩ := Submodule.mem_span_set'.1 hO
  choose P hP A hA absoluteValueInProof_13 using fun i => (univIdentityMemSpan i).2
  set S : Finset ℕ := Finset.univ.biUnion fun i => (P i).support.image (Finsupp.weight w)
  have errInProof_14 : ∀ i, ∑ N ∈ S, weightedHomogeneousComponent w N (P i) = P i := by
    intro i
    conv_rhs => rw [← finsum_weightedHomogeneousComponent w (P i)]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra hNS
    refine hN (weightedHomogeneousComponent_eq_zero_of_notMem w (P i) N fun h' => hNS ?_)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h'⟩
  choose Pt hEvalGtElim using fun x : Fin n × S => nonnegativeLeMax _ (hIso _ _ _ _ _ _ _ _ _ _ (x.2 : ℕ) (hP x.1)) _
    (weightedHomogeneousComponent_isWeightedHomogeneous (x.2 : ℕ) (P x.1))
  set A' : Fin n × S → idealMvPowerSeries K (arithmeticInProof_2 r m) := fun x => f x.1 • ev K _ (aevalIdentity_29 p K r m) (A x.1) with starProjectionInProof_2
  have hA' : ∀ x, A' x ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 κ := fun x =>
    Submodule.smul_mem _ _ (submoduleDepMembership_11 (qMemDep_2 (Nat.cast_le.2 hδ) (hA x.1)))
  have hEqInProof_34 : grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
      grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) =
      ∑ x : Fin n × S, grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
        ev K _ (aevalIdentity_29 p K r m) (weightedHomogeneousComponent w (x.2 : ℕ) (P x.1)) * A' x := by
    rw [← grpOverIdentity_18, ← hsum, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, absoluteValueInProof_13 i, map_mul]
    conv_lhs => rw [← errInProof_14 i]
    rw [map_sum, Finset.sum_mul, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun N _ => ?_
    simp only [starProjectionInProof_2, Algebra.smul_def]
    ring
  have hdiff : grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
      grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) -
      ∑ x : Fin n × S, grpOver_2 p K r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt x * A' x ∈
        I * submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * linearIndependentInProof : ℝ) := by
    rw [hEqInProof_34, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [← sub_mul]
    have hκ := (Nat.cast_le (α := ℝ)).2 (le_trans (Nat.le_add_left κ _) hcap)
    exact submoduleDepBound_2 _ (by linarith) (mulMemDep_2 _ (hEvalGtElim x).1 (hA' x))
  set e := (Fintype.equivFin (Fin n × S)).symm
  refine ⟨Fintype.card (Fin n × S), fun j => Pt (e j), fun j => A' (e j), ?_, fun j =>
    ⟨hA' (e j), (hEvalGtElim (e j)).2.1, (hEvalGtElim (e j)).2.2.1, (hEvalGtElim (e j)).2.2.2⟩⟩
  convert hdiff using 2
  exact Equiv.sum_comp e (fun x => grpOver_2 p K r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt x * A' x)

end Arithmetic.BinaryForms.WittVectorWeights
