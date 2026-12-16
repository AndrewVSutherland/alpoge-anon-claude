import P.AbcPolynomialMethod.BinaryFormAbc.BetaWittVector2
import P.AbcPolynomialMethod.BinaryFormAbc.BetaWittVector

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm

namespace PrimeCondition_4

abbrev bottomImpl (r m : ℕ) (y : IhCases r) : elimInr (arithmeticInProof_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem grpOverEqElimInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (bottomImpl r m y) ^ p ^ m := by
  simp [grpOver_2, grpOver, aevalIdentity, arithmeticInProof_2, bottomImpl]

theorem grpOverEqMonomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r)
    (N : ℕ) :
    grpOver_2 p K r m y ^ N = monomial (Finsupp.single (bottomImpl r m y) (p ^ m * N)) 1 := by
  rw [grpOverEqElimInr, ← pow_mul, X_pow_eq_monomial]

theorem finsuppEqMul_2 (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : IhCases r) (N : ℕ)
    (ω : IhCases r → ℝ) :
    asIdealEqP p ω (Finsupp.single (bottomImpl r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natDegreeBound, arithmeticInProof_2]
  push_cast
  field_simp
  ring

end PrimeCondition_4

open PrimeCondition_4 in
theorem primeCondition_2 : PrimeCondition_4 := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [submoduleDep, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (bottomImpl r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, grpOverEqMonomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hdegImpl : asIdealEqP p ω (Finsupp.single (bottomImpl r m y) (p ^ m * N) + a) ≤ γ :=
      hmem (Finset.mem_coe.mpr hs)
  rw [mLeAdd, finsuppEqMul_2] at hdegImpl
  show asIdealEqP p ω a ≤ γ - N * ω y
  linarith

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.WittVectorWeights (residualByPow)

namespace PrimeCharPCondition_15

theorem grpOverEqEval (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ)
    (f : MvPolynomial (IhCases r) (WittVector p K)) :
    grpOver p (arithmeticInProof_2 r m) K (map (residualByPow p K m) f) =
      (eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity p (arithmeticInProof_2 r m) K) f).coeff
          0 ^ p ^ m := by
  have : CharP (idealMvPowerSeries K (arithmeticInProof_2 r m)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (idealMvPowerSeries K (arithmeticInProof_2 r m)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (arithmeticInProof_2 r m) K).toRingHom.comp (map (residualByPow p K m)) =
      (iterateFrobenius (idealMvPowerSeries K (arithmeticInProof_2 r m)) p m).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity p (arithmeticInProof_2 r m) K))) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun y => ?_)
    · simp [residualByPow, iterateFrobenius_def, WittVector.constantCoeff_apply, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq]
    · simp [grpOver, iterateFrobenius_def, WittVector.constantCoeff_apply, arithmeticInProof_2]
  have := RingHom.congr_fun h f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom,
    iterateFrobenius_def, WittVector.constantCoeff_apply] at this
  exact this

theorem finsuppEqMul_2 (p : ℕ) [Fact p.Prime] {ι : Type} (m : ℕ) (v : elimInr (fun _ : ι => m + 1))
    (hvImpl : v.1.2 = 0) : asIdealEqP p (1 : ι → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natDegreeBound, nsmul_eq_mul, Nat.cast_pow, hvImpl, zero_add]
  field_simp
  ring

end PrimeCharPCondition_15

open PrimeCharPCondition_15 in
theorem haveICharP : PrimeCharPCondition_15 := by
  intro p _ K _ _ r m k ρ j hk
  let v : elimInr (fun _ : Fin 5 => m + 1) := ⟨(j, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : idealMvPowerSeries K (fun _ : Fin 5 => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegImpl := finsuppEqMul_2 p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupport_3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegImpl.ge
  · refine (depIffSupport (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegImpl]
    exact_mod_cast hk
  · rw [grpOverEqEval]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submoduleInProof_78 submoduleMaxBeta submoduleInProof_99 submoduleInProof_77 submoduleMaxBeta_2 totalDegreeNatDegree cardInProof submoduleMaxBeta_4 submoduleMaxBeta_3
  submoduleInProof_85 InjectiveMvPolynomialCondition_2)
open Arithmetic.BinaryForms.WittVectorWeights (PrimeCharPCondition_14 PrimeDepCondition PrimeDepCondition_3 depInProof_2 cardInProof_10 supportFilter residualByPow)

namespace PrimeCharPCondition_22
open RootSubPowCharPowTheory

section Misc
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem sumIdentity_14 (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    asIdealEqP p 1 a = (Finsupp.weight (depInProof_2 p (depInProof 2 (m + 1))) a : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, depInProof_2, natDegreeBound, Pi.one_apply, one_mul,
      smul_eq_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [depInProof]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

theorem powBoundInProof_138 {P : idealMvPowerSeries K (depInProof 2 (m + 1))} {N₀ : ℕ}
    (hP : P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀) :
    P ∈ submoduleDep p _ K 1 ((N₀ : ℝ) / p ^ m) ∧
      ∀ D : ℕ, P ≠ 0 → P ∈ submoduleDep p _ K 1 (D : ℝ) → N₀ ≤ p ^ m * D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hdegImpl : ∀ a ∈ P.support, asIdealEqP p 1 a = (N₀ : ℝ) / p ^ m := fun a ha => by
    rw [sumIdentity_14, hP (mem_support_iff.1 ha)]
  refine ⟨depIffSupport.2 fun a ha => (hdegImpl a ha).le, fun D hNeInProof hD => ?_⟩
  obtain ⟨a, ha⟩ : P.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.2 fun h => hNeInProof (support_eq_empty.1 h)
  have h := depIffSupport.1 hD a ha
  rw [hdegImpl a ha, div_le_iff₀ hp0] at h
  exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (p : ℝ) ^ m * D)

theorem powOneMemSingletonMem (ω : IhCases r → ℝ) (y : IhCases r) :
    grpOver_2 p K r m y ∈ submoduleDep p (arithmeticInProof_2 r m) K ω (ω y) := by
  have h := PrimeCondition_4.grpOverEqMonomial p K r m y 1
  rw [pow_one] at h
  rw [h]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), PrimeCondition_4.finsuppEqMul_2]
  simp

theorem grpOverMemMul {q : ℕ} {τ : IhCases r → ℝ} {h : MvPolynomial (Fin 2) K} {n : ℕ}
    (hh : h.IsHomogeneous n) :
    grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] h) ∈
      submoduleDep p (arithmeticInProof_2 r m) K τ (n * maxBeta q r τ) := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine depBound (mulMemDep (powMemDep (powOneMemSingletonMem τ IhCases.polynomialMvPolynomial_4) (d 0))
    (powMemDep (powOneMemSingletonMem τ IhCases.valuationEqSubring) (d 1))) ?_
  rw [← hw]
  push_cast
  nlinarith [maxBetaBound (q := q) (τ := τ), maxBetaBound_2 (q := q) (τ := τ),
    (Nat.cast_nonneg (d 0) : (0 : ℝ) ≤ d 0), (Nat.cast_nonneg (d 1) : (0 : ℝ) ≤ d 1)]

theorem mulMemAdd_5 {I : Submodule K (idealMvPowerSeries K (arithmeticInProof_2 r m))} {a b : ℝ} {x H : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hx : x ∈ I * submoduleDep p (arithmeticInProof_2 r m) K 1 a) (hH : H ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 b) :
    H * x ∈ I * submoduleDep p (arithmeticInProof_2 r m) K 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact mulMemDep hH hn)
  · rw [mul_add]
    exact add_mem hx hy

end Misc

section NumberFieldLogHeightCondition

theorem mulBoundInProof_58 {q s l m : ℕ} (hl : 5 * s + 2 ≤ l) : q * submoduleMaxBeta_4 s l m ≤ submoduleMaxBeta q s l m := by
  unfold submoduleMaxBeta_4 totalDegreeNatDegree submoduleMaxBeta submoduleMaxBeta_2 submoduleInProof_77
  have h : 2 * (l + s) ≤ 4 * (l - (2 * s + 1)) := by omega
  calc q * ((m + 1) * (2 * submoduleInProof_26 m * (l + s))) = q * (m + 1) * submoduleInProof_26 m * (2 * (l + s)) := by ring
    _ ≤ q * (m + 1) * submoduleInProof_26 m * (4 * (l - (2 * s + 1))) := Nat.mul_le_mul_left _ h
    _ = 4 * q * (m + 1) * (submoduleInProof_26 m * (l - (2 * s + 1))) := by ring

theorem powBoundInProof_412 {r s l m : ℕ} (hr : 2 ≤ r) (hl : 5 * s + 2 ≤ l) :
    (submoduleInProof_99 r s l m : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r) - (r + m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have h1 : (s + 1) * (r + 2) ≤ (r + 2 - 1) * l := by
    rw [show r + 2 - 1 = r + 1 by omega]
    nlinarith
  unfold submoduleInProof_99 submoduleInProof_26
  rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_mul, show r + 2 - 1 = r + 1 by omega]
  push_cast
  have key : (r : ℝ) + 2 + m + 1 ≤ 8 * ((m : ℝ) + 1) ^ 2 * ((r : ℝ) + 2) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      sq_nonneg (m : ℝ), mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  linarith [key]

theorem addBound_226 {q r : ℕ} (hq : 1 ≤ q) : maxBeta q r 1 ≤ r + 1 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold maxBeta
  simp only [Pi.one_apply, mul_one]
  refine max_le (by linarith) (max_le (by linarith) ?_)
  exact div_le_self (by linarith) hq'

theorem addBound_237 {q r s l m κ : ℕ} (hr : 2 ≤ r) :
    3 * q * (r + 1) * (submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m) ≤ cardInProof_10 q r s l m κ := by
  unfold cardInProof_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h4 : 48 * (r + 1) ≤ 100 * r ^ 4 := by nlinarith [pow_le_pow_left₀ (Nat.zero_le 2) hr 3]
  unfold cardInProof
  have hle : submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m ≤
      submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by omega
  calc 3 * q * (r + 1) * (submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m) * 16
      = q * (48 * (r + 1)) * (submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m) := by ring
    _ ≤ q * (100 * r ^ 4) * (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ
        (1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) hle
    _ = 100 * 1 * q * r ^ 4 * (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ
        (1 + 1)) := by
      ring

end NumberFieldLogHeightCondition

section GenLogCondition

theorem disjointUnionBound {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    (((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r 1 + m * (((q : ℝ) - 1) * maxBeta q r 1) +
        (m + 1) * q) *
          (totalDegreeNatDegree s l m : ℝ) +
        ((submoduleMaxBeta q s l m - (q - 1) * submoduleMaxBeta_4 s l m : ℕ) : ℝ) * maxBeta q r 1 ≤
            cardInProof_10 q r s l m κ ∧
      (submoduleMaxBeta q s l m + totalDegreeNatDegree s l m : ℝ) * maxBeta q r 1 ≤ cardInProof_10 q r s l m κ := by
  have hχ : maxBeta q r 1 ≤ r + 1 := addBound_226 hq
  have hValueEqZero_20 : 0 ≤ maxBeta q r 1 := maxBetaNonneg fun _ => zero_le_one
  have hcap : ((3 * q * (r + 1) * (submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m) : ℕ) : ℝ) ≤
      cardInProof_10 q r s l m κ := by
    exact_mod_cast addBound_237 hr
  have hK : ((submoduleMaxBeta q s l m - (q - 1) * submoduleMaxBeta_4 s l m : ℕ) : ℝ) ≤ submoduleMaxBeta q s l m := by
    exact_mod_cast Nat.sub_le _ _
  have hC : (submoduleMaxBeta_4 s l m : ℝ) = (m + 1) * totalDegreeNatDegree s l m := by
    unfold submoduleMaxBeta_4
    push_cast
    ring
  push_cast at hcap
  rw [hC] at hcap
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD0 : (0 : ℝ) ≤ totalDegreeNatDegree s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ submoduleMaxBeta q s l m := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ (m + 1) * q * (r + 1) := by positivity
  have e1 : ((m + 1) * ((q : ℝ) - 1) + 1) * maxBeta q r 1 ≤ (m + 1) * q * (r + 1) := by
    have h : (m + 1) * ((q : ℝ) - 1) + 1 ≤ (m + 1) * q := by nlinarith
    calc _ ≤ ((m + 1) * q) * maxBeta q r 1 := mul_le_mul_of_nonneg_right h hValueEqZero_20
      _ ≤ (m + 1) * q * (r + 1) := mul_le_mul_of_nonneg_left hχ (by positivity)
  have e2 : m * (((q : ℝ) - 1) * maxBeta q r 1) ≤ (m + 1) * q * (r + 1) := by
    have h : ((q : ℝ) - 1) * maxBeta q r 1 ≤ q * (r + 1) := by nlinarith
    nlinarith
  have e3Impl : ((m : ℝ) + 1) * q ≤ (m + 1) * q * (r + 1) := by nlinarith
  have e4 : ((submoduleMaxBeta q s l m - (q - 1) * submoduleMaxBeta_4 s l m : ℕ) : ℝ) * maxBeta q r 1 ≤
      submoduleMaxBeta q s l m * (r + 1) :=
    mul_le_mul hK hχ hValueEqZero_20 hK0
  constructor
  · calc _ ≤ (3 * ((m + 1) * q * (r + 1))) * (totalDegreeNatDegree s l m : ℝ) + submoduleMaxBeta q s l m * (r + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hD0) e4
      _ ≤ 3 * q * (r + 1) * ((m + 1) * totalDegreeNatDegree s l m + submoduleMaxBeta q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ cardInProof_10 q r s l m κ := hcap
  · calc (submoduleMaxBeta q s l m + totalDegreeNatDegree s l m : ℝ) * maxBeta q r 1 ≤
          (submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * (r + 1) :=
          mul_le_mul_of_nonneg_left hχ (by positivity)
      _ ≤ 3 * q * (r + 1) * ((m + 1) * totalDegreeNatDegree s l m + submoduleMaxBeta q s l m) := by
          nlinarith [mul_nonneg (mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ r + 1))
              (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0,
            mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1))
                (by linarith : (0 : ℝ) ≤ 3 * q - 1),
            mul_nonneg (mul_nonneg (mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ r + 1)) hm0)
              (by linarith : (0 : ℝ) ≤ 3 * q - 1)]
      _ ≤ cardInProof_10 q r s l m κ := hcap

theorem kBound {q r s l m κ k : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r)
    (hk : cardInProof 1 q r s l m κ ≤ k) :
    totalDegreeNatDegree s l m ≤ k := by
  have h1 := addBound_237 (q := q) (s := s) (l := l) (m := m) (κ := κ) hr
  have h2 : cardInProof_10 q r s l m κ ≤ cardInProof 1 q r s l m κ := Nat.div_le_self _ _
  have h3 : totalDegreeNatDegree s l m ≤ submoduleMaxBeta_4 s l m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m ≤ 3 * q * (r + 1) * (submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

end GenLogCondition

end PrimeCharPCondition_22

open PrimeCharPCondition_22 RootSubPowCharPowTheory in
theorem hRootZeroMem : PrimeCharPCondition_22 := by
  intro hInv hW hRoot finrankLog_3 betaInProof_4 hRootInProof_24 overInProof_24 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · refine ⟨0, ?_, zero_mem _, fun τ _ => zero_mem _⟩
    simp [hP0]
  have hPdeg : P ∈ submoduleDep p _ K 1 ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
      unfold totalDegreeNatDegree submoduleInProof_26
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v, P ∈ submoduleInProof_85 p K m (θ v) r
      (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * l - s * r)) := by
    intro v
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v r (by omega) (by nlinarith)
  obtain ⟨hMvPolynomialEqZero_2, hdInProof⟩ := powBoundInProof_138 hhom
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := hdInProof _ hP0 hPdeg
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * s₀ ^ r = 1 :=
    ⟨(↑hs₀.unit⁻¹ : WittVector p K) ^ r, by rw [← mul_pow, IsUnit.val_inv_mul, one_pow]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)),
      Y = WittVector.map C c' * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.beta ^ r * aevalIdentity p
          (arithmeticInProof_2 r m) K IhCases.sMemEval := ⟨_, rfl⟩
  have hCardEqBy_4 : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) → CoeffSubmoduleDepCondition p K r m τ (q * maxBeta q r τ) Y :=
      fun τ hτ => by
    rw [hY]
    exact maxBetaWittVector_3 hW hτ hq c'
  have hsplit : wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * aevalAevalIdentity p K r m
          (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 + Y := by
    have h1 : WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m)) c' * WittVector.map C s₀ ^ r = 1 := by
      rw [← map_pow, ← map_mul, hc', map_one]
    rw [wittVectorIdentity_20, hY]
    linear_combination (-wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  choose w hw1 hw2Impl hPowIdentity_11 using fun v => existsWittVectorTruncate (r := r) (m := m) hInv
      (wittVector_14 p K r m g₀ θ v)
  have hWittVectorIdentity_5 : ∀ v, wittVector_14 p K r m g₀ θ v ∈ subringWittVector_3 p K r m := fun v =>
    Subring.mul_mem _ (wittVectorMembership g₀) (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (aevalIdentityMembership_4 (by simp)) (Subring.mul_mem _ (wittVectorMembership _) (aevalIdentityMembership_4 (by simp))))
  have hdivImpl : ∀ v, ∃ R, supportFilter p K m P
      ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) * aevalIdentity p
          (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
        WittVector.map C (θ v) * (WittVector.teichmuller p
            ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w v]
      ![0, WittVector.map C c' * aevalAevalIdentity p K r m
          (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 * w v] =
        grpOver_2 p K r m IhCases.beta ^ submoduleInProof_99 r s l m * R := by
    intro v
    have hMulEqAevalIdentity : Y * w v = aevalIdentity p (arithmeticInProof_2 r m) K IhCases.beta ^ r *
        (WittVector.map C c' * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.sMemEval * w v) := by
      rw [hY]
      ring
    rw [hMulEqAevalIdentity]
    have hc : (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : elimInr (arithmeticInProof_2 r m) | x ≠ elimInr_25 r m} :=
      Subalgebra.pow_mem _ (coeffIff_5.1 (hWittVectorIdentity_5 v) 0) _
    have hL := Subring.mul_mem _ (wittVectorMembership_2 hc)
        (aevalIdentityMembership_4 (p := p) (K := K) (r := r) (m := m)
      (l := IhCases.polynomialMvPolynomial_4) (by simp))
    have hU := Subring.mul_mem _ (Subring.mul_mem _ (wittVectorMembership c')
        (aevalIdentityMembership_4 (p := p) (K := K)
      (r := r) (m := m) (l := IhCases.sMemEval) (by simp))) (hPowIdentity_11 v (hWittVectorIdentity_5 v))
    exact finrankLog_3 p K r m (θ v) r _ P IhCases.beta _ _ _ (submoduleInProof_99 r s l m) (hframe v) (powBoundInProof_412 hr hl)
      fun j _ => ⟨elimInrNotMemCoeff hL j, elimInrNotMemCoeff hU j⟩
  choose R hR using hdivImpl
  have hq1Impl : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hDegreeLeMul : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) → ∀ v,
      ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R v ∈
        submoduleDep p (arithmeticInProof_2 r m) K τ ((((q : ℝ) - 1) *
                ((m + 1) * (totalDegreeNatDegree s l m : ℝ)) + totalDegreeNatDegree s l m) *
          maxBeta q r τ - submoduleInProof_99 r s l m * τ IhCases.beta) := by
    intro τ hτ v
    have hy := maxBetaWittVector (m := m) hW hτ hq g₀ θ v
    have hdegImpl := coeffMemSubmoduleDep hW betaInProof_4 hτ hq (θ v) hy
      (hw2Impl v τ _ (mul_nonneg hq1Impl (maxBetaNonneg hτ)) hτ hy)
      (hCardEqBy_4 τ hτ) (maxBetaWittVector_2 hW hτ hq (submoduleMaxBeta_2 q m) c' g₀ θ s₀ n₀ M)
      P N₀ (totalDegreeNatDegree s l m) hMvPolynomialEqZero_2 hN
    refine hRootInProof_24 p K r m IhCases.beta (submoduleInProof_99 r s l m) _ _ τ _ ?_ hdegImpl
    rw [hR v]
    ring
  have hg' : residualByPow p K m g₀ ≠ 0 := (hg₀.map (residualByPow p K m)).ne_zero
  have hIcoMembership : Function.Injective fun v => residualByPow p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  obtain ⟨hh, permInProof_12, hsum⟩ := overInProof_24 K q (submoduleMaxBeta_4 s l m) (submoduleMaxBeta q s l m) (residualByPow p K m g₀)
    (fun v => residualByPow p K m (θ v)) hq hg' hIcoMembership (mulBoundInProof_58 hl) (X 0 ^ submoduleMaxBeta q s l m)
        (isHomogeneous_X_pow _ _)
  have hEqInProof_34 : grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m = ∑ v, grpOver p (arithmeticInProof_2 r m) K
      (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) *
        (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) := by
    have h := congrArg (fun f => grpOver p (arithmeticInProof_2 r m) K
        (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] f)) hsum
    simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, grpOverEqWittVector] at h
    rw [grpOver_2, h]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← pow_mul, submoduleMaxBeta_4]
  obtain ⟨coeffInProof_52, hCardIdentity_17⟩ := disjointUnionBound (s := s) (l := l) (m := m) (κ := κ) hq hr
  have hKC : (q - 1) * submoduleMaxBeta_4 s l m ≤ submoduleMaxBeta q s l m :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (mulBoundInProof_58 hl)
  have hMulIdentity_94 : ((submoduleMaxBeta q s l m - (q - 1) * submoduleMaxBeta_4 s l m : ℕ) : ℝ) =
      submoduleMaxBeta q s l m - ((q : ℝ) - 1) * ((m + 1) * totalDegreeNatDegree s l m) := by
    rw [Nat.cast_sub hKC, Nat.cast_mul, Nat.cast_sub hq]
    unfold submoduleMaxBeta_4
    push_cast
    ring
  have hBeta : ∀ τ : IhCases r → ℝ, (∀ x, 0 ≤ τ x) →
      ∑ v, grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) *
          (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l
              m - N₀) * R v) ∈
        submoduleDep p (arithmeticInProof_2 r m) K τ ((submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ -
          submoduleInProof_99 r s l m * τ IhCases.beta) := by
    intro τ hτ
    refine Submodule.sum_mem _ fun v _ =>
        depBound (mulMemDep (grpOverMemMul (q := q) (permInProof_12 v)) (hDegreeLeMul τ hτ v)) ?_
    rw [hMulIdentity_94]
    nlinarith
  refine ⟨_, ?_, depBound (hBeta 1 fun _ => zero_le_one) ?_, hBeta⟩
  · rw [hEqInProof_34, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    have hτ1 : ∀ l : IhCases r, (0 : ℝ) ≤ (1 : IhCases r → ℝ) l := fun _ => zero_le_one
    have hy := maxBetaWittVector (m := m) hW hτ1 hq g₀ θ v
    have hw := hw2Impl v 1 _ (mul_nonneg hq1Impl (maxBetaNonneg hτ1)) hτ1 hy
    obtain ⟨-, hL, hx1, -⟩ := coeffMemSubmoduleDep_2 hW hτ1 hq (θ v) hy hw (hCardEqBy_4 1 hτ1)
      (maxBetaWittVector_2 hW hτ1 hq (submoduleMaxBeta_2 q m) c' g₀ θ s₀ n₀ M)
    have h1 := hRoot p K r m k q g₀ θ v (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 c' Y
        (w v) P N₀
      (totalDegreeNatDegree s l m) _ _ (hw1 v) hsplit hhom hN (by exact_mod_cast kBound hq hr hk)
      (mul_nonneg (by nlinarith) (maxBetaNonneg hτ1)) (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg hq1Impl (maxBetaNonneg hτ1))) hL hx1 hw
    have h2 := mulMemAdd_5 h1 (grpOverMemMul (q := q) (τ := 1) (permInProof_12 v))
    have h3 : grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) *
        (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
          ev K (depInProof 2 (m + 1)) (aevalIdentity_29 p K r m) P -
        grpOver_2 p K r m IhCases.beta ^ submoduleInProof_99 r s l m *
          (grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) *
            (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l
                m - N₀) * R v)) =
        grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (hh v)) *
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
            ev K (depInProof 2 (m + 1)) (aevalIdentity_29 p K r m) P -
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) *
            supportFilter p K m P
              ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
                WittVector.map C (θ v) *
                    (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                  aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w v]
              ![0, WittVector.map C c' * aevalAevalIdentity p K r m
                  (mvPolynomialWittVector_4 p K r (submoduleMaxBeta_2 q m) g₀ θ s₀ n₀ M) 0 *
                w v]) := by
      rw [hR v]
      ring
    rw [h3]
    refine SetLike.le_def.1 (mul_le_mul' le_rfl ?_) h2
    exact fun x hx => depBound hx coeffInProof_52
  · simp only [Pi.one_apply, mul_one]
    have : (0 : ℝ) ≤ submoduleInProof_99 r s l m := Nat.cast_nonneg _
    linarith

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end
