import P.FixedDegreeWittMethod.WittCoordinateIdeals.ElimInr2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.WittVectorMethod.Core (rowInProof)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

lemma ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_9 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : OfEquivEquivCondition p K (m + 1) w c u) (hu₁ : OfEquivEquivCondition p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      submoduleInProof_17 p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  have hCoeffEqBy_5 := ConstantCoeffApplyTeichmullerTheory.powMemMul_6 hSLImpl (m + 1) w (ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_5 hSLImpl m c w hu) N
  have hInlIdentity_5 : (δ : S) ∈ submoduleInProof_17 p K (m + 1) w 0 := by
    have := ConstantCoeffApplyTeichmullerTheory.addMembership_4 hSLImpl (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ hInlIdentity_5 (ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_5 hSLImpl m c w hu₁)
  have hrj := ConstantCoeffApplyTeichmullerTheory.powMemMul_6 hSLImpl (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at hCoeffEqBy_5
  refine hmono ?_ (hmul _ _ _ _ hCoeffEqBy_5 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem arithmeticFixedDegree_18 : ArithmeticFixedDegreeCondition_40 := by
  intro hSLImpl hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 hsetImpl hu1 hlowImpl
    J hJImpl
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, hUuImpl, hUx, -⟩ := hsetImpl
  obtain ⟨R, aevalCoeff_5, hR⟩ := hT
  have hWittVector_9 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : OfEquivEquivCondition p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', hHa_2⟩ := hUuImpl
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (hSLImpl p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set SubmoduleCardCondition_3 := arithmeticFixedDegree_2 p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with hArgIdentity
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hArgIdentity]
    simp [Polynomial.eval_finset_sum, ConstantCoeffApplyTeichmullerTheory.rangeEqOne_2 (Nat.succ_pos B)]
  have key := ConstantCoeffApplyTeichmullerTheory.idealQuotient_2 (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ hWittVector_9
  have hcoefImpl := ConstantCoeffApplyTeichmullerTheory.coeffEqZero_8 (Ideal.Quotient.eq.mp key) hJImpl
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at hcoefImpl
  have hL := ConstantCoeffApplyTeichmullerTheory.polynomialEval_3 hSLImpl (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF SubmoduleCardCondition_3 J hJImpl hlowImpl
    (ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_9 hSLImpl w u u₁ hUuImpl.1 hu₁ hWittVector_9)
  have hW := ConstantCoeffApplyTeichmullerTheory.elimInrMemSubmodule (b := B) (D := D) (θ := θ) hWittVector_9 R aevalCoeff_5 u u' t y J
    (lt_of_le_of_lt (ConstantCoeffApplyTeichmullerTheory.finsuppWeightLeIndex hΓ J) hJImpl)
  rw [hcoefImpl] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * SubmoduleCardCondition_3.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) * (ConstantCoeffApplyTeichmullerTheory.elimInr_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (ConstantCoeffApplyTeichmullerTheory.elimInr_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff 0 ^ (N * p ^ m) * SubmoduleCardCondition_3.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((hSLImpl p K (m + 1) _ S _).1 ?_ hW))) (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end Arithmetic.FixedDegree
