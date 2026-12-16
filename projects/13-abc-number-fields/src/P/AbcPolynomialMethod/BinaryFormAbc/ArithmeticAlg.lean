import P.AbcPolynomialMethod.BinaryFormAbc.BetaWittVector2
import P.AbcPolynomialMethod.BinaryFormAbc.DepMulLe
import P.AbcPolynomialMethod.BinaryFormAbc.MvPolynomial
import P.AbcPolynomialMethod.BinaryFormAbc.Bottom
import P.AbcPolynomialMethod.BinaryFormAbc.HcoeffHnorm
import P.AbcPolynomialMethod.BinaryFormAbc.SubmoduleLinearIndependent

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleInProof_143 submoduleMaxBeta submoduleInProof_99 totalDegreeNatDegree submoduleInProof_77 submoduleMaxBeta_2 cardInProof inlInProof_4)
open Arithmetic.BinaryForms.WittVectorWeights (cardInProof_10)
open Arithmetic.BinaryForms.WittVectorWeights.ArithmeticConditionCondition_3 (qMemDep xMemMul depBound depMembership_4
  xMemArithmetic finrankBound_10)

private theorem betaIdentity (q r s l m κ : ℕ) (τ : IhCases r → ℝ) :
    inlInProof_4 1 q r s l m κ (τ ∘ elimInl r) 0 =
      (submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submoduleInProof_99 r s l m * τ IhCases.beta := by
  simp only [inlInProof_4, Arithmetic.BinaryForms.maxBeta, maxBeta, Function.comp_apply, Nat.cast_one,
      one_mul]
  rfl

theorem finrankBoundLeRfl : PrimeLocalResolutionDataCondition := by
  intro hIso mulPos_21 mulPos_20 inverseInProof_4 hOne q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ
      hh hδ hEqInProof_34 τ hτ
  obtain ⟨-, hS2, -⟩ := finrankBound_10 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, Pt, A, h1, h2⟩ := hOne hIso mulPos_21 mulPos_20 inverseInProof_4 q s l m κ r k hq hr hl hk p
      (ResidueGeometry.PrimeFieldClosure p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ hEqInProof_34
  have hc : 16 * cardInProof_10 q r s l m κ ≤ cardInProof 1 q r s l m κ := by unfold cardInProof_10; omega
  have hTotalDegreeLePow : (4 * cardInProof_10 q r s l m κ : ℝ) ≤ k := by
    exact_mod_cast (show 4 * cardInProof_10 q r s l m κ ≤ k by omega)
  have hN : (2 * cardInProof_10 q r s l m κ : ℝ) + submoduleInProof_99 r s l m + κ ≤
      ((cardInProof 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * cardInProof_10 q r s l m κ + submoduleInProof_99 r s l m + κ ≤
        cardInProof 1 q r s l m κ / 2 by omega)
  have hEvalGtElim : ∀ j, Pt j ∈ submoduleSubfield_12 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, valuationInProof_91, hlead⟩ := h2 j
    refine xMemArithmetic (j := 0) (γ := inlInProof_4 1 q r s l m κ (τ ∘ elimInl r))
      (qMemDep hd (by linarith)) ?_ fun _ => xMemMul le_sup_left (depBound hTotalDegreeLePow) hlead
    rw [betaIdentity]
    exact valuationInProof_91 τ hτ
  have hy : grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (X IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
        aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) =
      grpOver_2 p (ResidueGeometry.PrimeFieldClosure p) r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
        grpOver p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, grpOver_2 p (ResidueGeometry.PrimeFieldClosure p) r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt j * A j)]
  refine add_mem (xMemMul le_sup_right (depBound (by linarith)) h1)
      (Submodule.sum_mem _ fun j _ => ?_)
  rw [show grpOver_2 p (ResidueGeometry.PrimeFieldClosure p) r m IhCases.beta ^ submoduleInProof_99 r s l m * Pt j * A j =
    Pt j * (grpOver_2 p (ResidueGeometry.PrimeFieldClosure p) r m IhCases.beta ^ submoduleInProof_99 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (hEvalGtElim j))
    (qMemDep (mulMemDep (powMemDep (depMembership_4 m IhCases.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open MvPolynomial Arithmetic.AllDegreesForm.BinaryForms

namespace MvPolynomialIsHomogeneousCondition_29

theorem renameEqAeval_4 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem elimInlIdentity_3 (r : ℕ) : elimInl r BinaryForms.IhCases.polynomialMvPolynomial_4 = IhCases.polynomialMvPolynomial_4 := rfl

theorem elimInlIdentity_2 (r : ℕ) : elimInl r BinaryForms.IhCases.valuationEqSubring = IhCases.valuationEqSubring := rfl

theorem elimInlEqInlInr_2 (r : ℕ) : elimInl r BinaryForms.IhCases.inlInr_9 = IhCases.inlInr_9 := rfl

theorem elimInlEqInlInr (r : ℕ) : elimInl r BinaryForms.IhCases.inlInr_12 = IhCases.inlInr_12 := rfl

end MvPolynomialIsHomogeneousCondition_29

open MvPolynomialIsHomogeneousCondition_29 in
theorem arithmeticAlg_2 : MvPolynomialIsHomogeneousCondition_29 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    Arithmetic.BinaryForms.WittVectorWeights.mvPolynomialTotalDegreeNeg K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => elimInl r y.1) Q₁, rename (fun y => elimInl r y.1) Q₂,
    rename (fun y => elimInl r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : BinaryForms.IhCases r × Fin 1 => elimInl r y.1)) hQ
  simp only [Arithmetic.BinaryForms.WittVectorWeights.mvPolynomialInProof_63, Arithmetic.BinaryForms.WittVectorWeights.mvPolynomialInProof_157, map_add, map_mul, map_sub,
      map_pow,
    rename_X, rename_C, renameEqAeval_4, elimInlIdentity_3, elimInlIdentity_2, elimInlEqInlInr_2,
    elimInlEqInlInr] at hR
  have hvImpl : (fun i => rename (fun y : BinaryForms.IhCases r × Fin 1 => elimInl r y.1)
      (![X (BinaryForms.IhCases.polynomialMvPolynomial_4, 0), X (BinaryForms.IhCases.valuationEqSubring, 0)] i)) =
      ![(X IhCases.polynomialMvPolynomial_4 : MvPolynomial (IhCases r) K), X IhCases.valuationEqSubring] := by
    funext i
    fin_cases i <;> simp [elimInlIdentity_3, elimInlIdentity_2]
  rw [hvImpl] at hR
  exact hR

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleMaxBeta cardInProof submoduleMaxBeta_3 submoduleMaxBeta_5 submoduleMaxBeta_2)
open Arithmetic.BinaryForms.WittVectorWeights (residualByPow)

namespace CardPrimeCondition_9

theorem grpOverMemSubmoduleDep_3 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    (f : MvPolynomial (IhCases r) K) {n : ℕ}
    (hf : f.totalDegree ≤ n) : grpOver p (arithmeticInProof_2 r m) K f ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (n : ℝ) := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  refine depIffSupport.2 fun b hb => ?_
  rw [depIffSupport_2.1 (grpOverMemSubmoduleDep (p := p) (fun _ => Nat.succ_pos m)
      (isHomogeneous_monomial _ rfl)) b hb]
  exact Nat.cast_le.2 ((le_totalDegree ha).trans hf)

theorem grpOverMemSubmoduleDep_14 {p : ℕ} [Fact p.Prime] {r m : ℕ} {K : Type} [Field K]
    {S : Submodule K (idealMvPowerSeries K (arithmeticInProof_2 r m))}
    {x f : MvPolynomial (IhCases r) K} {n : ℕ} (hx : grpOver p (arithmeticInProof_2 r m) K x ∈ S)
    (hf : f.totalDegree ≤ n) :
    grpOver p (arithmeticInProof_2 r m) K (x * f) ∈ S * submoduleDep p (arithmeticInProof_2 r m) K 1 (n : ℝ) := by
  rw [map_mul]
  exact Submodule.mul_mem_mul hx (grpOverMemSubmoduleDep_3 f hf)

theorem totalDegreeLeAdd_2 {σ K : Type} [Field K] {x y : MvPolynomial σ K} {m n : ℕ}
    (hx : x.totalDegree ≤ m)
    (hy : y.totalDegree ≤ n) : (x * y).totalDegree ≤ m + n :=
  (totalDegree_mul x y).trans (add_le_add hx hy)

theorem finrankBound_10 (q s l m κ r : ℕ) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submoduleInProof_151 q s l m κ 1 = 8 * submoduleMaxBeta_5 q s l m κ ∧ 24 * submoduleMaxBeta_5 q s l m κ ≤
        cardInProof 1 q r s l m κ / 2 := by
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
  have key : a ^ (depInProof_5 + δ) = a ^ depInProof_5 * aeval ![a, X IhCases.valuationEqSubring] h * (u * Q₁) + a ^ G *
      (u * a ^ depInProof_5 * Q₂) +
      (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c) * (u * a ^ depInProof_5 * Q₃) := by
    rw [pow_add]
    linear_combination (u * a ^ depInProof_5) * hE - (a ^ δ * a ^ depInProof_5) * hu1
  have hB1 : depInProof_5 + κ + 1 ≤ B := by rw [hAsIdealIffValuation, hB, submoduleMaxBeta_5]
  have hk1Impl : 1 ≤ k := by omega
  have hrootsInProof_8 : grpOver p (arithmeticInProof_2 r m) subfieldInProof (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X
      IhCases.valuationEqSubring - C c) ∈
      submoduleInProof_76 p subfieldInProof r m k (mvPolynomialWittVector_4 p subfieldInProof r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) := by
    have e : (X IhCases.inlInr_9 * a + X IhCases.inlInr_12 * X IhCases.valuationEqSubring - C c :
        MvPolynomial (IhCases r) subfieldInProof) =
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

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms (submoduleMaxBeta cardInProof inlInProof_4)

namespace PrimeGrpOverCondition_2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev elimInrDep_8 (r m : ℕ) (y : IhCases r) : elimInr (arithmeticInProof_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem grpOverEqMonomial_3 (y : IhCases r) (N : ℕ) :
    grpOver p (arithmeticInProof_2 r m) K (X y ^ N) = monomial (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [grpOver, aevalIdentity, arithmeticInProof_2, elimInrDep_8, ← pow_mul]

private theorem finsuppEqMul (y : IhCases r) (N : ℕ) (ω : IhCases r → ℝ) :
    asIdealEqP p ω (Finsupp.single (elimInrDep_8 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natDegreeBound, arithmeticInProof_2]
  push_cast
  field_simp
  ring

private theorem grpOverMembership_2 (y : IhCases r) (N : ℕ) {ω : IhCases r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    grpOver p (arithmeticInProof_2 r m) K (X y ^ N) ∈ submoduleDep p (arithmeticInProof_2 r m) K ω γ := by
  rw [grpOverEqMonomial_3]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]
  exact h

private theorem addBound_396 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    submoduleMaxBeta q s l m + κ ≤ cardInProof 1 q r s l m κ := by
  unfold cardInProof
  have hr4 : 0 < r ^ 4 := by positivity
  have hst : submoduleMaxBeta q s l m + κ ≤ Arithmetic.BinaryForms.submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [Arithmetic.BinaryForms.submoduleMaxBeta_3, Arithmetic.BinaryForms.submoduleMaxBeta_5]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hr4
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end PrimeGrpOverCondition_2

open PrimeGrpOverCondition_2 in
theorem addBoundOneApply : PrimeGrpOverCondition_2 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : submoduleMaxBeta q s l m + δ ≤ submoduleMaxBeta q s l m + κ := by omega
  have hS := addBound_396 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨grpOverMembership_2 _ _ ?_, grpOverMembership_2 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ IhCases.polynomialMvPolynomial_4 ≤ Arithmetic.BinaryForms.maxBeta q r (τ ∘ elimInl r) := le_max_left _ _
    have h0 : 0 ≤ τ IhCases.polynomialMvPolynomial_4 := hτ _
    have hN' : ((submoduleMaxBeta q s l m + δ : ℕ) : ℝ) ≤ (submoduleMaxBeta q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [inlInProof_4, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

theorem arithmeticAlg : PrimeIsUnitCondition :=
  mulPosUnfold Arithmetic.BinaryForms.WittVectorWeights.supportNonemptyWeightedHomogeneous hRootZeroMem hRootZeroLeOne haveICharP submoduleLinearIndependent finrankBoundLeRfl
      arithmeticAlg_2
    finrankBoundSubfield addBoundOneApply

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
