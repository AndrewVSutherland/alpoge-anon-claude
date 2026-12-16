module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

private theorem mulMemDep_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
    (M : Submodule K (MatrixCoeffCarrier K n ι)) {k₁ κ k₂ : ℝ} (hk : k₁ + κ ≤ k₂) {x y : MatrixCoeffCarrier K n ι}
    (hx : x ∈ M * submoduleDep p (fun _ : ι => n) K 1 k₁) (hy : y ∈ submoduleDep p (fun _ : ι => n) K 1 κ) :
    x * y ∈ M * submoduleDep p (fun _ : ι => n) K 1 k₂ := by
  have hle : M * submoduleDep p (fun _ : ι => n) K 1 k₁ * submoduleDep p (fun _ : ι => n) K 1 κ ≤
      M * submoduleDep p (fun _ : ι => n) K 1 k₂ := by
    rw [mul_assoc]
    refine Submodule.mul_le.2 fun m hm z hz => Submodule.mul_mem_mul hm ?_
    exact (Submodule.mul_le.2 fun u hu v hvImpl =>
      depIffSupport.2 fun b hb => (depIffSupport.1 (mulMemDep hu hvImpl) b hb).trans hk) hz
  exact hle (Submodule.mul_mem_mul hx hy)

end Arithmetic.WittVectorMethod.CharPElimination

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof in
theorem Arithmetic.WittVectorMethod.CharPElimination.arithmeticSubmoduleMatrix_40 : Arithmetic.WittVectorMethod.CharPElimination.PrimeCharPCondition_100 := by
  intro s n k θ a κ naturalInProof_54 p _ hMem_37 K _ _ _ α β _ _ den num σ _ _ e M E k₁ k₂ Q γ hn hcard hθ he overInProof_24 hAevalGtElim hQ hγ hk hH
  classical
  have heImpl : Function.Injective fun x : σ => (Sum.inl (e x) : α ⊕ β) := Sum.inl_injective.comp he
  have h1 : ∀ _ : σ, 1 ≤ n := fun _ => hn
  have hsum : ∑ _l : σ, (n - 1) ≤ s * (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have hγ' : ((a + θ : ℕ) : ℝ) * γ ≤ (((a + θ) * k : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg _)
  obtain ⟨h₀, δ, hh₀, hhom, hδ, valuationSubringInProof_116⟩ := naturalInProof_54 p hMem_37 K σ (fun _ => n) (Q ^ (a + θ)) ((a + θ : ℕ) * γ) h1 hsum
    (pow_ne_zero _ hAevalGtElim) (powMemDep_2 hQ _) hγ'
  have hEqInProof_34 : grpOver p (fun _ : σ => n) K h₀ ∈ submoduleDep_2 p (fun _ : σ => n) K 1 δ := grpOverMemSubmoduleDep h1 hhom
  have hG := rMemSubmodule (powMemDep_2 hQ _) hEqInProof_34 valuationSubringInProof_116
  obtain ⟨s₀⟩ := ‹Nonempty σ›
  set B := grpOver p (fun _ : σ => n) K (X s₀ ^ (κ - δ)) with hBdefImpl
  have hB : B ∈ submoduleDep p (fun _ : σ => n) K 1 (κ - δ : ℕ) :=
    depIffSupport.2 fun b hb => (depIffSupport_2.1 (grpOverMemSubmoduleDep h1 (isHomogeneous_X_pow s₀ (κ - δ))) b hb).le
  have sideInProof_6 : ((κ - δ : ℕ) : ℝ) + δ = κ := by rw [← Nat.cast_add, Nat.sub_add_cancel hδ]
  have hIcoMembership : (2 * ((s * (n - 1) : ℕ) : ℝ)) ≤ (θ : ℝ) - 1 := by
    have h2 : ((2 * (s * (n - 1)) + 1 : ℕ) : ℝ) ≤ θ := by
      exact_mod_cast (show 2 * (s * (n - 1)) + 1 ≤ θ by rw [← mul_assoc]; exact hθ)
    push_cast at h2 ⊢
    linarith
  let Φ : MatrixCoeffCarrier K n σ →ₗ[K] MatrixCoeffCarrier K n (α ⊕ β) :=
    (LinearMap.mulLeft K (aevalIdentityInl p K n (β := β) den ^ E)).comp
      ((pull p K n fun x : σ => (Sum.inl (e x) : α ⊕ β)).toLinearMap.comp (LinearMap.mulLeft K B))
  have hΦ : Φ (grpOver p (fun _ : σ => n) K h₀) ∈ M * submoduleDep p _ K 1 (k₂ : ℝ) := by
    refine (Submodule.span_le (p := (M * submoduleDep p _ K 1 (k₂ : ℝ)).comap Φ)).2 ?_ hG
    rintro x ⟨I, hI, A, hA, rfl⟩
    have hWeight : asIdealEqP p 1 I ≤ (θ : ℝ) - 1 := by
      push_cast at hI hIcoMembership ⊢
      linarith
    have hBA : B * A ∈ submoduleDep p (fun _ : σ => n) K 1 κ := by
      have := mulMemDep hB hA
      rwa [sideInProof_6] at this
    have hpullImpl := (overInProof_24 _ heImpl).1 1 κ (B * A) hBA
    have hk' : (k₁ : ℝ) + κ ≤ k₂ := by exact_mod_cast hk
    have hmem := mulMemDep_2 M hk' (hH I hWeight) hpullImpl
    show Φ (D p K I (Q ^ (a + θ)) * A) ∈ M * submoduleDep p _ K 1 (k₂ : ℝ)
    simp only [Φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    convert hmem using 1
    rw [map_mul, map_mul, map_mul]
    ring
  refine ⟨X s₀ ^ (κ - δ) * h₀, mul_ne_zero (pow_ne_zero _ (X_ne_zero s₀)) hh₀, ?_, ?_⟩
  · have := (isHomogeneous_X_pow s₀ (κ - δ)).mul hhom
    rwa [Nat.sub_add_cancel hδ] at this
  · rw [← (overInProof_24 _ heImpl).2.2.2.1, map_mul]
    exact hΦ
