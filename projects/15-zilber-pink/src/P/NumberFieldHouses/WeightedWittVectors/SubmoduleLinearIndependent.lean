import P.NumberFieldHouses.WeightedWittVectors.PrimeCharPCondition2
import P.NumberFieldHouses.WeightedWittVectors.WittVectorCoeff2
import P.NumberFieldHouses.WeightedWittVectors.MulAssocMapAdd
import P.NumberFieldHouses.WeightedWittVectors.FormallySmoothIsLocalRing
import P.NumberFieldHouses.WeightedWittVectors.KeySupport
import P.NumberFieldHouses.WeightedWittVectors.SubmoduleSubmodule
import P.NumberFieldHouses.WeightedWittVectors.Bottom
import P.NumberFieldHouses.WeightedWittVectors.ElimInr
import P.NumberFieldHouses.WeightedWittVectors.DepVarsNeg
import P.NumberFieldHouses.WeightedWittVectors.DepLam
import P.NumberFieldHouses.WeightedWittVectors.DepSubmodule
import P.NumberFieldHouses.WeightedWittVectors.AevalIdentity
import P.NumberFieldHouses.WeightedWittVectors.DepAsSum
import P.NumberFieldHouses.WeightedWittVectors.ValuationEqAlgebraMap
import P.NumberFieldHouses.WeightedWittVectors.HRootSubmodule

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submoduleInProof_78 submoduleInProof_143 submoduleMaxBeta submoduleInProof_99 submoduleInProof_77 submoduleMaxBeta_2 totalDegreeNatDegree cardInProof)
open Arithmetic.BinaryForms.WittVectorWeights (depInProof_2 cardInProof_10 residualByPow)
open Arithmetic.BinaryForms.WittVectorWeights.PrimeConditionCondition_6 (qMemDep_2 algebraMapMemSubmoduleDep submoduleDepBound_2 xMemSubmoduleDep mulMemDep_2
  sumMemRange_2 powBoundInProof_317)

namespace PrimeCharPCondition_44

section IntermediateFieldAlgebraicCondition_2
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem powEqSubmoduleDep {u v : idealMvPowerSeries K dep} {c : ℝ} (hu : u ∈ submoduleDep p dep K 1 c) (hvImpl : v ∈ submoduleDep p dep K 1 c) (g G : ℕ) :
    ∃ A B : idealMvPowerSeries K dep, (u + v) ^ (g + G) = u ^ g * A + v ^ G * B ∧ A ∈ submoduleDep p dep K 1 (G * c) ∧
      B ∈ submoduleDep p dep K 1 (g * c) := by
  set n := g + G with hn
  refine ⟨∑ i ∈ (Finset.range (n + 1)).filter (fun i => g ≤ i), (n.choose i) • (u ^ (i - g) * v ^ (n - i)),
    ∑ i ∈ (Finset.range (n + 1)).filter (fun i => ¬g ≤ i), (n.choose i) • (u ^ i * v ^ (n - i - G)), ?_, ?_, ?_⟩
  · rw [add_pow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i => g ≤ i)]
    simp only [Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_filter.1 hi).2
      have e : u ^ i = u ^ g * u ^ (i - g) := by rw [← pow_add, Nat.add_sub_cancel' hi']
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hi2Impl⟩ := Finset.mem_filter.1 hi
      have hOneBound_48 := Finset.mem_range.1 hi1
      have e : v ^ (n - i) = v ^ G * v ^ (n - i - G) := by rw [← pow_add]; congr 1; omega
      rw [mul_smul_comm, nsmul_eq_mul, e]
      ring
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (qMemDep_2 (le_of_eq ?_)
      (mulMemDep (powMemDep hu (i - g)) (powMemDep hvImpl (n - i))))
    have hi' := (Finset.mem_filter.1 hi).2
    have hi1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    rw [← add_mul, ← Nat.cast_add, show i - g + (n - i) = G by omega]
  · refine Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _ (qMemDep_2 (le_of_eq ?_)
      (mulMemDep (powMemDep hu i) (powMemDep hvImpl (n - i - G))))
    have hi' := (Finset.mem_filter.1 hi).2
    rw [← add_mul, ← Nat.cast_add, show i + (n - i - G) = g by omega]

theorem submoduleMembership_54 {N : Submodule K (idealMvPowerSeries K dep)} {a z b ρ φ ψ Pt E : idealMvPowerSeries K dep} {s : K} (hs : s ≠ 0)
    {K' G g : ℕ} {c Ψ : ℝ} (hΨ : 0 ≤ Ψ)
    (ha : a ∈ submoduleDep p dep K 1 1) (hz : z ∈ submoduleDep p dep K 1 1) (hb : b ∈ submoduleDep p dep K 1 1)
    (hρ : ρ ∈ submoduleDep p dep K 1 1) (hφ : φ ∈ submoduleDep p dep K 1 1) (hψ : ψ ∈ submoduleDep p dep K 1 Ψ) (hEvalGtElim : Pt ∈ submoduleDep p dep K 1 c)
    (hzb : z * b + ρ * φ - algebraMap K (idealMvPowerSeries K dep) s ∈ N) (hφψ : φ - a ^ K' * ψ ∈ N)
    (hx : a ^ (K' * G) * E - b ^ g * Pt ∈ N * submoduleDep p dep K 1 c)
    (hE : E ∈ (Submodule.span K {ψ ^ G} ⊔ N) * submoduleDep p dep K 1 c) :
    Pt ∈ (Submodule.span K {φ ^ G} ⊔ N) *
      submoduleDep p dep K 1 (c + 2 * g + 2 * G + K' * G + G * (K' + Ψ + 1)) := by
  rw [Submodule.sup_mul] at hE
  obtain ⟨y, hy, e, he, rfl⟩ := Submodule.mem_sup.1 hE
  obtain ⟨d, hd, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  set x := algebraMap K (idealMvPowerSeries K dep) s with hxs
  have hMulIdentity_78 : (0 : ℝ) ≤ K' * G := by positivity
  have hAddIdentity_71 : (0 : ℝ) ≤ G * (K' + Ψ + 1) := by positivity
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hG0Impl : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hu : z * b ∈ submoduleDep p dep K 1 2 := by
    have := mulMemDep hz hb
    norm_num at this
    exact this
  have hvImpl : ρ * φ ∈ submoduleDep p dep K 1 2 := by
    have := mulMemDep hρ hφ
    norm_num at this
    exact this
  obtain ⟨A, B, hAB, hA, hB⟩ := powEqSubmoduleDep hu hvImpl g G
  have hG1Impl := geom_sum₂_mul x (z * b + ρ * φ) (g + G)
  have hG2Impl := geom_sum₂_mul (a ^ K' * ψ) φ G
  set S₁ := ∑ i ∈ Finset.range (g + G), x ^ i * (z * b + ρ * φ) ^ (g + G - 1 - i)
  set S₂ := ∑ i ∈ Finset.range G, (a ^ K' * ψ) ^ i * φ ^ (G - 1 - i)
  have hsplit : x ^ (g + G) * Pt = (z * b + ρ * φ - x) * -(S₁ * Pt) +
      -((a ^ (K' * G) * (ψ ^ G * d + e) - b ^ g * Pt) * (z ^ g * A)) + e * (a ^ (K' * G) * (z ^ g * A)) +
      (φ - a ^ K' * ψ) * -(S₂ * (d * (z ^ g * A))) + φ ^ G * (d * (z ^ g * A) + ρ ^ G * (B * Pt)) := by
    rw [pow_mul]
    linear_combination (-Pt) * hG1Impl - (d * (z ^ g * A)) * hG2Impl + Pt * hAB
  have hMvPolynomialIdentity_25 : Pt = (s ^ (g + G))⁻¹ • (x ^ (g + G) * Pt) := by
    rw [Algebra.smul_def, ← mul_assoc, hxs, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hs), map_one,
      one_mul]
  have hx0 : x ∈ submoduleDep p dep K 1 2 := qMemDep_2 (by norm_num) (algebraMapMemSubmoduleDep 1 s)
  have hw : z * b + ρ * φ ∈ submoduleDep p dep K 1 2 := add_mem hu hvImpl
  have hzAImpl : z ^ g * A ∈ submoduleDep p dep K 1 (g + G * 2) := by simpa using mulMemDep (powMemDep hz g) hA
  have haK : a ^ (K' * G) ∈ submoduleDep p dep K 1 (K' * G) := by simpa using powMemDep ha (K' * G)
  have hC : (0 : ℝ) ≤ K' + Ψ + 1 := by positivity
  have hSubmoduleDepEqBy_3 : a ^ K' * ψ ∈ submoduleDep p dep K 1 (K' + Ψ + 1) := by
    have h1 : a ^ K' ∈ submoduleDep p dep K 1 K' := by simpa using powMemDep ha K'
    exact qMemDep_2 (by linarith) (mulMemDep h1 hψ)
  have hφ' : φ ∈ submoduleDep p dep K 1 (K' + Ψ + 1) := qMemDep_2 (by linarith [Nat.cast_nonneg (α := ℝ) K']) hφ
  have hBBound_9 : ρ ^ G * (B * Pt) ∈ submoduleDep p dep K 1 (G * 1 + (g * 2 + c)) := mulMemDep (powMemDep hρ G) (mulMemDep hB hEvalGtElim)
  rw [hMvPolynomialIdentity_25, hsplit]
  refine Submodule.smul_mem _ _ (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_)
  · refine xMemSubmoduleDep _ _ (Submodule.mul_mem_mul hzb (qMemDep_2 ?_ (neg_mem (mulMemDep
      (sumMemRange_2 (by norm_num) hx0 hw (g + G)) hEvalGtElim))))
    push_cast
    linarith
  · exact xMemSubmoduleDep _ _ (neg_mem (submoduleDepBound_2 _ (by linarith) (mulMemDep_2 _ hx hzAImpl)))
  · exact xMemSubmoduleDep _ _ (submoduleDepBound_2 _ (by linarith) (mulMemDep_2 _ he (mulMemDep haK hzAImpl)))
  · refine xMemSubmoduleDep _ _ (Submodule.mul_mem_mul hφψ (qMemDep_2 ?_ (neg_mem (mulMemDep
      (sumMemRange_2 hC hSubmoduleDepEqBy_3 hφ' G) (mulMemDep hd hzAImpl)))))
    linarith
  · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (add_mem (qMemDep_2 (by linarith) (mulMemDep hd hzAImpl)) (qMemDep_2 (by linarith) hBBound_9))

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
  simpa using Arithmetic.BinaryForms.WittVectorWeights.depAsSum p K (arithmeticInProof_2 r m) m 1 2 (aevalIdentity_29 p K r m) 1 γ Q zero_le_one
    (fun _ => zero_le_one) (fun i j hj => coeffMemSubmoduleDep_11 i hj) hQ

theorem grpOverMemSubmoduleDep_9 (y : IhCases r) : grpOver_2 p K r m y ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 1 := by
  have h := Arithmetic.BinaryForms.WittVectorWeights.CardPrimeCondition_6.grpOverMemSubmoduleDep_3 (p := p) (dep := arithmeticInProof_2 r m)
    (fun _ => Nat.succ_pos m) (X y : MvPolynomial (IhCases r) K) (n := 1) (totalDegree_X _).le
  rw [Nat.cast_one] at h
  exact h

theorem grpOverMemSubmoduleDep_12 :
    grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by
  refine Arithmetic.BinaryForms.WittVectorWeights.CardPrimeCondition_6.grpOverMemSubmoduleDep_3 (fun _ => Nat.succ_pos m) _ ?_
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
      grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta +
          grpOver_2 p K r m IhCases.inlLead * grpOver_2 p K r m IhCases.lead -
        algebraMap K _ (residualByPow p K m s₀) := by
  simp [mvPolynomialWittVector_4, mvPolynomialInProof_33, grpOver_2]

theorem grpOverIdentity_22 (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    grpOver p (arithmeticInProof_2 r m) K (map (residualByPow p K m) (mvPolynomialWittVector_4 p K r K' g₀ θ s₀ n₀ M 3)) =
      grpOver_2 p K r m IhCases.lead - grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ K' * grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) := by
  simp [mvPolynomialWittVector_4, mvPolynomialInProof_33, grpOver_2, mvPolynomialInProof_93]

end Relations

end PrimeCharPCondition_44

open PrimeCharPCondition_44 in
theorem submoduleLinearIndependent : PrimeCharPCondition_44 := by
  intro hIso mulPos_21 mulPos_20 arithmeticAllDegreesForm q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ _ hδ hO
  classical
  set I := submoduleInProof_76 p K r m k (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M)
  set linearIndependentInProof := cardInProof_10 q r s l m κ
  set w := depInProof_2 p (depInProof 2 (m + 1))
  have hcap := powBoundInProof_317 (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hLinearIndependent : (linearIndependentInProof : ℝ) + 2 * (submoduleInProof_99 r s l m : ℕ) + 2 * (submoduleInProof_77 s l m : ℕ) +
      (submoduleMaxBeta_2 q m : ℕ) * (submoduleInProof_77 s l m : ℕ) +
      (submoduleInProof_77 s l m : ℕ) * ((submoduleMaxBeta_2 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) ≤ 4 * linearIndependentInProof := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hcap
    have h2 : (submoduleInProof_77 s l m : ℝ) ≤ (submoduleInProof_77 s l m : ℕ) * ((submoduleMaxBeta_2 q m : ℕ) + (((r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (submoduleMaxBeta_2 q m), Nat.cast_nonneg (α := ℝ) ((r ^ 2 + 1) * r ^ 2)])
    push_cast at h1 h2 ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) κ, Nat.cast_nonneg (α := ℝ) (submoduleInProof_99 r s l m),
      Nat.cast_nonneg (α := ℝ) (submoduleMaxBeta_2 q m * submoduleInProof_77 s l m)]
  have hk1Impl : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold cardInProof submoduleMaxBeta_2
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  have hzb : grpOver_2 p K r m IhCases.zeta * grpOver_2 p K r m IhCases.beta +
      grpOver_2 p K r m IhCases.inlLead * grpOver_2 p K r m IhCases.lead - algebraMap K _ (residualByPow p K m s₀) ∈ I := by
    rw [← grpOverIdentity_20 (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithmeticAllDegreesForm p K r m k _ 2 hk1Impl
  have hφψ : grpOver_2 p K r m IhCases.lead -
      grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta_2 q m * grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_93 K r) ∈ I := by
    rw [← grpOverIdentity_22 (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M]
    exact arithmeticAllDegreesForm p K r m k _ 3 hk1Impl
  have hs : residualByPow p K m s₀ ≠ 0 := (hs₀.map (residualByPow p K m)).ne_zero
  have hRoot := wittVectorCoeff mulAssocMapAdd wittVector_29
  have finrankLog_3 := keySupport submoduleSubmodule_5
  have nonnegativeLeMax : ∀ P' : idealMvPowerSeries K (depInProof 2 (m + 1)), P' ∈ submoduleInProof_78 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
      ∀ N₀, P'.IsWeightedHomogeneous w N₀ → ∃ Pt : idealMvPowerSeries K (arithmeticInProof_2 r m),
        grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m * ev K _ (aevalIdentity_29 p K r m) P' -
            grpOver_2 p K r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt ∈ I * submoduleDep p (arithmeticInProof_2 r m) K 1 (linearIndependentInProof : ℝ) ∧
          Pt ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (2 * linearIndependentInProof : ℝ) ∧
          (∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
            Pt ∈ submoduleDep p (arithmeticInProof_2 r m) K τ
              ((submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submoduleInProof_99 r s l m * τ IhCases.beta)) ∧
          Pt ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ submoduleInProof_77 s l m} ⊔ I) *
            submoduleDep p (arithmeticInProof_2 r m) K 1 (4 * linearIndependentInProof : ℝ) := by
    intro P' hP' N₀ hN₀
    obtain ⟨Pt, hx, hEvalGtElim, hτ⟩ := mulPos_21 Arithmetic.BinaryForms.WittVectorWeights.depArithmetic Arithmetic.BinaryForms.WittVectorWeights.depLam hRoot finrankLog_3
      Arithmetic.BinaryForms.WittVectorWeights.depSubmodule primeCondition_2 Arithmetic.BinaryForms.mvPolynomialAevalIdentity_2 q s l m κ r k hq hr hl hk p K
      g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hE := mulPos_20 Arithmetic.BinaryForms.WittVectorWeights.depArithmetic Arithmetic.BinaryForms.WittVectorWeights.depLam hRoot finrankLog_3 injectiveElimInr
      Arithmetic.BinaryForms.mvPolynomialAevalIdentity_2 q s l m κ r k hq hr hl hk p K g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM P' N₀ hP' hN₀
    have hc0 : (0 : ℝ) ≤ linearIndependentInProof := Nat.cast_nonneg _
    refine ⟨Pt, hx, qMemDep_2 (by linarith) hEvalGtElim, hτ, ?_⟩
    exact submoduleDepBound_2 _ (by linarith) (submoduleMembership_54 (K' := submoduleMaxBeta_2 q m) (G := submoduleInProof_77 s l m)
      (g := submoduleInProof_99 r s l m) hs (Nat.cast_nonneg _) (grpOverMemSubmoduleDep_9 _) (grpOverMemSubmoduleDep_9 _) (grpOverMemSubmoduleDep_9 _) (grpOverMemSubmoduleDep_9 _)
      (grpOverMemSubmoduleDep_9 _) grpOverMemSubmoduleDep_12 hEvalGtElim hzb hφψ hx hE)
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

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
