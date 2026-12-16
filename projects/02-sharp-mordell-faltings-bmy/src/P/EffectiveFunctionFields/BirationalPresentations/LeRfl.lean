module
public import P.EffectiveFunctionFields.BirationalPresentations.Shift

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

namespace NormedAddCommGroupInnerProduct_4

variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : NormedAddCommGroupInnerProduct_4 ι κ c p)
  (K : Type) [Field K]

private def polynomialInProof_106 {R : Type} [CommRing R] (e i : ℕ) (q : R) : Polynomial (Polynomial R) :=
  Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e

private theorem polynomialIdentity_150 {R : Type} [CommRing R] (e i e' i' : ℕ) (q q' : R) :
    polynomialInProof_106 e i q * polynomialInProof_106 e' i' q' = polynomialInProof_106 (e + e') (i + i') (q * q') := by
  simp only [polynomialInProof_106, pow_add, map_mul]
  ring

omit [Fact p.Prime] in
private theorem addIdentity_965 {ν : Type} {dep : ν → ℕ} {ω ω₁ ω₂ : ν → ℝ} (a b : ℝ)
    (h : ∀ l, ω l = a * ω₁ l + b * ω₂ l) (m : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω m = a * asIdealEqP p ω₁ m + b * asIdealEqP p ω₂ m := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, h, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

omit [Fact p.Prime] in
private theorem finsuppEqDep {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) (v : elimInr dep) :
    asIdealEqP p ω (Finsupp.single v 1) = ω v.1.1 * natDegreeBound p v := by
  simp [asIdealEqP, Finsupp.weight_single]

omit [Fact p.Prime] in
private theorem valueEqZero_753 {ν : Type} {dep : ν → ℕ} (m : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (0 : ν → ℝ) m = 0 := by
  simp [asIdealEqP, Finsupp.weight_apply]

private theorem depBound_12 {ν : Type} {dep : ν → ℕ} {ω : ν → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem depMembership_8 {ν : Type} {dep : ν → ℕ} (ω : ν → ℝ) :
    (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Q := 0) (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

private def elimInProof_130 : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 0 fun _ => 1

private def elimInProof_154 : ι ⊕ Option κ → ℝ := Sum.elim 0 fun e => e.elim 1 fun _ => 0

variable (p) in
private def PolynomialElimCondition (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ)
    (F : Polynomial (Polynomial (MatrixCoeffCarrier K 2 ι))) (m : ProjectiveVarietiesCondition fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : MatrixCoeffCarrier K 2 ι), F = polynomialInProof_106 e i q ∧
    (e : ℝ) = p * asIdealEqP p (elimInProof_130 (κ := κ)) m ∧ (i : ℝ) = p * asIdealEqP p (elimInProof_154 (κ := κ)) m ∧
      q ∈ submoduleDep p _ K τ (asIdealEqP p ω m)

omit [Fintype ι] [Fintype κ] in
private theorem inrPolynomial (τ : ι → ℝ) (ω : ι ⊕ Option κ → ℝ) :
    PolynomialElimCondition p K τ ω 1 0 :=
  Or.inr ⟨0, 0, 1, by simp [polynomialInProof_106], by simp [asIdealEqP], by simp [asIdealEqP], by
    simpa [asIdealEqP] using depMembership_8 K τ⟩

omit [Fintype ι] [Fintype κ] in
private theorem PolynomialElimCondition.mul {τ : ι → ℝ} {ω : ι ⊕ Option κ → ℝ} {F F'} {m m'}
    (h : PolynomialElimCondition p K τ ω F m) (h' : PolynomialElimCondition p K τ ω F' m') :
    PolynomialElimCondition p K τ ω (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, rfl, he, hi, hq⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', rfl, heImpl, hi', hq'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', polynomialIdentity_150 .., ?_, ?_, ?_⟩
  · simp only [asIdealEqP, map_add] at he heImpl ⊢
    push_cast
    rw [he, heImpl]
    ring
  · simp only [asIdealEqP, map_add] at hi hi' ⊢
    push_cast
    rw [hi, hi']
    ring
  · simpa only [asIdealEqP, map_add] using mulMemDep hq hq'

private theorem elimGt_49 (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (wittVector_20 p K (S.ρ b)).coeff 0 ∈ submoduleDep p _ K τ (c * t₀ / p))
    (v : elimInr fun _ : ι ⊕ Option κ => 2) :
    PolynomialElimCondition p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.polynomialInProof_22 K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, ?_, ?_, ?_, ?_⟩
    · simp [polynomialInProof_22, polynomialInProof_106, aevalIdentity, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · simp [finsuppEqDep, elimInProof_130, hl]
    · simp [finsuppEqDep, elimInProof_154, hl]
    · refine depIffSupport.2 fun a ha => ?_
      unfold X at ha
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqDep]
      simp only [hl, Sum.elim_inl]
      exact (finsuppEqDep (dep := fun _ : ι => 2) τ ⟨(l, v.1.2), hj⟩).le
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, ?_, ?_, ?_, ?_⟩
      · simp [polynomialInProof_22, polynomialInProof_106, WittVector.teichmuller_coeff_zero]
      · simp [finsuppEqDep, elimInProof_130, hl]
      · simp only [finsuppEqDep, elimInProof_154, natDegreeBound, hl, hj']
        field_simp
        simp
      · simpa [finsuppEqDep, hl] using depMembership_8 K τ
    · refine Or.inl ?_
      simp only [polynomialInProof_22]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (wittVector_20 p K (S.ρ b)).coeff 0, ?_, ?_, ?_, ?_⟩
      · simp only [polynomialInProof_22, WittVector.teichmuller_coeff_zero, polynomialInProof_106, pow_zero, pow_one,
          mul_one]
        ring
      · simp only [finsuppEqDep, elimInProof_130, natDegreeBound, hl, hj']
        field_simp
        simp
      · simp [finsuppEqDep, elimInProof_154, hl]
      · refine depBound_12 K (le_of_eq ?_) (hρ b)
        simp [finsuppEqDep, natDegreeBound, hl, hj']
        field_simp
    · refine Or.inl ?_
      simp only [polynomialInProof_22]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem elimGt_40 (τ : ι → ℝ) (t₀ : ℝ)
    (hρ : ∀ b, (wittVector_20 p K (S.ρ b)).coeff 0 ∈ submoduleDep p _ K τ (c * t₀ / p))
    (m : ProjectiveVarietiesCondition fun _ : ι ⊕ Option κ => 2) :
    PolynomialElimCondition p K τ (Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
      (ev K _ (S.polynomialInProof_22 K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using inrPolynomial K τ _
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using inrPolynomial K τ _
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul K (elimGt_49 S K τ t₀ hρ v)

private theorem polynomialMemSubmoduleDep (τ : ι → ℝ) (t₀ γ : ℝ) (ht₀ : 0 ≤ t₀)
    (hΔ : (wittVector_20 p K S.Δ).coeff 0 ∈ submoduleDep p _ K τ (c * t₀ / p))
    (hρ : ∀ b, (wittVector_20 p K (S.ρ b)).coeff 0 ∈ submoduleDep p _ K τ (c * t₀ / p))
    (m : ProjectiveVarietiesCondition fun _ : ι ⊕ Option κ => 2)
    (hm₁ : asIdealEqP p (Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) m ≤ γ)
    (hm₂ : asIdealEqP p (Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0)) m ≤ 0)
    {j : ℕ} (hj : j < p) :
    Polynomial.eval ((wittVector_20 p K S.Δ).coeff 0) (Polynomial.reflect (2 * p)
      ((ev K _ (S.polynomialInProof_22 K) (monomial m 1)).coeff j)) ∈ submoduleDep p _ K τ (γ + 4 * c * t₀) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rcases elimGt_40 S K τ t₀ hρ m with h | ⟨e, i, q, h, he, hi, hq⟩
  · simp [h]
  rw [h, polynomialInProof_106, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hje
  swap
  · simp
  subst hje
  have hjpImpl : (j : ℝ) < p := Nat.cast_lt.2 hj
  have memMul := addIdentity_965 (p := p) (ω := Sum.elim τ fun e => e.elim 0 fun _ => c * t₀)
    (ω₁ := Sum.elim τ fun e => e.elim 0 fun _ => -(2 * 0 + c * t₀)) (ω₂ := elimInProof_130 (κ := κ))
    1 (2 * c * t₀) (by rintro (l | _ | b) <;> simp [elimInProof_130]; ring) m
  have hAddIdentityIdentity_8 := addIdentity_965 (p := p)
    (ω := Sum.elim (0 : ι → ℝ) fun e => e.elim 1 fun _ => -(2 * 1 + c * 0))
    (ω₁ := elimInProof_154 (κ := κ)) (ω₂ := elimInProof_130 (κ := κ)) 1 (-2)
    (by rintro (l | _ | b) <;> simp [elimInProof_130, elimInProof_154]) m
  set y := asIdealEqP p (elimInProof_130 (κ := κ)) m
  have hy1 : y ≤ 1 := by nlinarith
  have hy0 : 0 ≤ y := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hMulIdentity_254 : i ≤ 2 * p := by exact_mod_cast (show (i : ℝ) ≤ 2 * p by nlinarith)
  rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hMulIdentity_254, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine depBound_12 K ?_ (mulMemDep hq (powMemDep hΔ (2 * p - i)))
  have hct : (0 : ℝ) ≤ c * t₀ := by positivity
  have hsub : ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * c * t₀ := by
    have h2 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by
      rw [Nat.cast_sub hMulIdentity_254]
      push_cast
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    calc ((2 * p - i : ℕ) : ℝ) * (c * t₀ / p) ≤ 2 * p * (c * t₀ / p) := by gcongr
      _ = 2 * c * t₀ := by field_simp
  nlinarith

end NormedAddCommGroupInnerProduct_4

open NormedAddCommGroupInnerProduct_4

theorem leRfl_20 : ArithmeticSubmoduleMatrixCondition_6 := by
  intro hcf hMulMemAdjoin ι κ _ _ c p _ S K _ _ τ t₀ γ ht₀ hτ A hA
  have hΔ := ((hcf p K ι S.Δ).1 c τ t₀ S.hTotalDegreeLeC_2 ht₀ fun l => (hτ l).2).1
  have hρ := fun b => ((hcf p K ι (S.ρ b)).1 c τ t₀ (S.hTotalDegreeLeC b) ht₀ fun l => (hτ l).2).1
  have h₁ := hMulMemAdjoin ι κ c p S K τ t₀ 0 γ ht₀ le_rfl hτ A hA
  have h₂ := hMulMemAdjoin ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (depIffSupport.2 fun a _ => (valueEqZero_753 a).le)
  rw [posBound, ← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Submodule.sum_mem _ fun j hj => Finset.sum_induction _
    (fun F : Polynomial (Polynomial (MatrixCoeffCarrier K 2 ι)) =>
      Polynomial.eval ((wittVector_20 p K S.Δ).coeff 0) (Polynomial.reflect (2 * p) (F.coeff j)) ∈
        submoduleDep p _ K τ (γ + 4 * c * t₀))
    (fun F F' hF hF' => by
      rw [Polynomial.coeff_add, Polynomial.reflect_add, Polynomial.eval_add]
      exact add_mem hF hF')
    (by simp) fun m hm => ?_
  have hmonImpl : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmonImpl, map_smul, Polynomial.coeff_smul, Algebra.smul_def, Polynomial.algebraMap_apply,
    Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (polynomialMemSubmoduleDep S K τ t₀ γ ht₀ hΔ hρ m
    (depIffSupport.1 h₁ m hm) (depIffSupport.1 h₂ m hm) (Finset.mem_range.1 hj))

end Arithmetic.CurveReduction.EffectiveFormImpl
