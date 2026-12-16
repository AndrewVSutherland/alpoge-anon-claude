import P.FixedDegreeWittMethod.WittCoordinateIdeals.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma mulLeAdd_11 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) (a b : ℝ) :
    submoduleInProof_17 p K n x a * submoduleInProof_17 p K n x b ≤ submoduleInProof_17 p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma mulMemSubmodule_4 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * submoduleInProof_17 p K n x a) (hz : z ∈ submoduleInProof_17 p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * submoduleInProof_17 p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((mulLeAdd_11 hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma powBoundInProof_659 {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem arithmeticFixedDegreeMap : UniformlyEncardCondition.PrimeCharPCondition_2 → PrimeCharPCondition_86 → PrimeCharPCondition_96 →
    PrimeCharPCondition_102 → PrimeCharPCondition_53 := by
  intro hS hTr hBe isOpenInProof_32 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk hQ eReal_10 hδ
    ht hx hvImpl hu hxs hysImpl finrankLog_3 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have hsetImpl : CardNatAbsCondition_3 p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, eReal_10, hδ, ht, hx, hvImpl, hu, hxs, hysImpl⟩
  obtain ⟨M, hsum, hidx, hw, hbig⟩ := hTr p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w hsetImpl hu₁
  have hlowImpl := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 hsetImpl hu₁ finrankLog_3
  have hdescInProof := isOpenInProof_32 p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 hsetImpl hu₁ hlowImpl
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have integerInProof_15 : N + δ ≤ k + 1 := by omega
  have hIcoInclusion : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have hInrMvPolynomial : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    powBoundInProof_659 (by omega) (by norm_num) (by norm_num)
  have hPowIdentity_182 : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    powBoundInProof_659 (by omega) (by norm_num) (by norm_num)
  have eqnsInProof_3 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    powBoundInProof_659 (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases hJImpl : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := hlowImpl J hJImpl
    have h2 := hw J I (N + δ) integerInProof_15
    rw [mul_left_comm]
    exact mulMemSubmodule_4 hS h1 h2 (by exact_mod_cast hInrMvPolynomial)
  · push_neg at hJImpl
    have h1 := hdescInProof J (lt_of_le_of_lt hJI hI)
    have h2 := hbig J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (arithmeticFixedDegree_2 p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (mulMemSubmodule_4 hS ha h2 (by exact_mod_cast eqnsInProof_3))
      (mulMemSubmodule_4 hS hb h3 (by exact_mod_cast hPowIdentity_182))

end Arithmetic.FixedDegree
