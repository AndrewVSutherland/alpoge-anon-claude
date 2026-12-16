import P.AbcRelativeForms.TowerExponentBounds.DerivationPderivEqZero

noncomputable section
namespace Arithmetic.RelativeForm.PderivCInrInjectiveTheory
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.RelativeForm.PderivXSubstitutionTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

variable {k : Type} [Field k] {d N : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0} {a : Fin d → k} (ξ : Fin N → MvPolynomial (Fin d) ℤ)

def matrixVariants (c : 𝓛.γ → k) : Matrix (VariantsImpl 𝓛 a ξ) (VariantsImpl 𝓛 a ξ) k :=
  fun δ δ' => derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr (.inr ((cardOnePoint_2 𝓛 a ξ).symm δ'))) (matrixCard 𝓛 a ξ δ))

omit [Field k] in
theorem aevalIdentity_292 {ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (x : ι → k) (Q : MvPolynomial ι ℤ)
    (n : ι) : ∑ l, aeval x (pderiv l Q) * (if l = n then 1 else 0) = aeval x (pderiv n Q) := by
  simp

omit [Field k] in
theorem derivationIdentity_72 {γ ι : Type} [Fintype ι] [DecidableEq ι] [Field k] (c : γ → k) (x : ι → k) (n : ι)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : derivationPderiv c x (fun l => if l = n then 1 else 0) P = derivationInProof_2 c x (pderiv (.inr n) P) := by
  simp [derivationPderiv]

theorem aevalIdentity_350 (m : Fin d) (u : UnivCarrier 𝓛) :
    aeval (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr ((cardOnePoint_2 𝓛 a ξ).symm (.inl u))) (coordImpl 𝓛 a ξ m)) = if m = u.1 then 1 else 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    have hNeInProof : 𝓛.e j ≠ u.1 := fun he => u.2 (he ▸ univMembership_2 𝓛 j)
    rw [coordEqInl, pderiv_X, if_neg hNeInProof]
    simp [Pi.single_apply]
  · rw [coordEqMvPolynomial 𝓛 a ξ ⟨m, h⟩, mvPolynomialInProof_197]
    simp only [map_sub, pderiv_C, sub_zero, pderiv_X, Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.ext_iff]
    split_ifs <;> simp_all

theorem aevalEqZero_45 (m : Fin d) (ε : Unit ⊕ AevalCarrier a ξ) :
    aeval (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr ((cardOnePoint_2 𝓛 a ξ).symm (.inr ε))) (coordImpl 𝓛 a ξ m)) = 0 := by
  classical
  by_cases h : m ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coordEqInl, pderiv_X]
    simp [Pi.single_apply]
  · rw [coordEqMvPolynomial 𝓛 a ξ ⟨m, h⟩, mvPolynomialInProof_197]
    simp [pderiv_X, Pi.single_apply]

theorem derivationIdentity_68 (c : 𝓛.γ → k) (P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ) (δ : VariantsImpl 𝓛 a ξ) :
    derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr (.inr ((cardOnePoint_2 𝓛 a ξ).symm δ))) (lift 𝓛 a ξ P)) =
      ∑ m, derivationInProof_2 c a (pderiv (.inr m) P) *
        aeval (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr ((cardOnePoint_2 𝓛 a ξ).symm δ)) (coordImpl 𝓛 a ξ m)) := by
  classical
  rw [← derivationIdentity_72, derivationPderivEqDerivation]
  simp only [aevalIdentity_292]

theorem matrixVariants_5 (c : 𝓛.γ → k) (u u' : UnivCarrier 𝓛) :
    matrixVariants (a := a) ξ c (.inl u) (.inl u') = derivationInProof_2 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
  rw [matrixVariants, matrixCard, derivationIdentity_68]
  simp only [aevalIdentity_350, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem matrixVariants_4 (c : 𝓛.γ → k) (u : UnivCarrier 𝓛) (ε : Unit ⊕ AevalCarrier a ξ) :
    matrixVariants (a := a) ξ c (.inl u) (.inr ε) = 0 := by
  rw [matrixVariants, matrixCard, derivationIdentity_68]
  simp [aevalEqZero_45]

theorem matrixVariants_3 (c : 𝓛.γ → k) (ε ε' : Unit ⊕ AevalCarrier a ξ) :
    matrixVariants (a := a) ξ c (.inr ε) (.inr ε') = if ε = ε' then 1 else 0 := by
  classical
  rcases ε with _ | z
  · simp only [matrixVariants, matrixCard, mvPolynomialInProof_197, rename_X, map_sub, pderiv_X, Pi.single_apply, Sum.inr.injEq,
      Equiv.apply_eq_iff_eq, map_one, Derivation.map_one_eq_zero, sub_zero]
    split_ifs <;> simp_all [eq_comm]
  · rw [matrixVariants, matrixCard, map_sub, map_sub, derivationIdentity_68]
    simp only [aevalEqZero_45, mul_zero, Finset.sum_const_zero, sub_zero, mvPolynomialInProof_197, rename_X, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all [eq_comm]

theorem matrixNeZero_58 (c : 𝓛.γ → k) (hS : LamAevalCondition 𝓛 c a) :
    (Matrix.of fun u u' : UnivCarrier 𝓛 => derivationInProof_2 c a (pderiv (.inr u'.1) (𝓛.R u.1))).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨w, hw, hInlIdentity_3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hw
  have key := hS.2 (fun l => if h : l ∈ Finset.univ.map 𝓛.e then 0 else w ⟨l, h⟩) (fun l hl => by simp [hl])
    (fun i hi => ?_)
  · funext u
    simpa [u.2] using congrFun key u.1
  · have h1 := congrFun hInlIdentity_3 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ Finset.univ.map 𝓛.e)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [l.2]), zero_add, ← h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [pderivEqAeval_2, aevalIdentity_15, dif_neg u.2, mul_comm]

theorem matrixVariants_2 (c : 𝓛.γ → k) (hS : LamAevalCondition 𝓛 c a) : (matrixVariants (a := a) ξ c).det ≠ 0 := by
  classical
  have h12 : (matrixVariants (a := a) ξ c).toBlocks₁₂ = 0 := by
    ext u ε
    exact matrixVariants_4 ξ c u ε
  have memComplSingletonIff_2 : (matrixVariants (a := a) ξ c).toBlocks₂₂ = 1 := by
    ext ε ε'
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, matrixVariants_3, Matrix.one_apply]
  have h11Impl : (matrixVariants (a := a) ξ c).toBlocks₁₁ = Matrix.of fun u u' : UnivCarrier 𝓛 => derivationInProof_2 c a (pderiv (.inr u'.1) (𝓛.R u.1)) := by
    ext u u'
    exact matrixVariants_5 ξ c u u'
  rw [← Matrix.fromBlocks_toBlocks (matrixVariants (a := a) ξ c), h12, Matrix.det_fromBlocks_zero₁₂, memComplSingletonIff_2, Matrix.det_one, mul_one,
    h11Impl]
  exact matrixNeZero_58 c hS

theorem aevalEqDerivation_5 (c : 𝓛.γ → k) (i j : Fin (uNeFinrank 𝓛 a ξ)) :
    aeval (valuationIdentity_4 𝓛 a ξ) (pderiv (Sum.inr j : ArithmeticRelativeFormCarrier 𝓛 a ξ) (subst c (matrixCard 𝓛 a ξ (cardOnePoint_2 𝓛 a ξ i)))) =
      derivationInProof_2 c (valuationIdentity_4 𝓛 a ξ) (pderiv (.inr (.inr j)) (matrixCard 𝓛 a ξ (cardOnePoint_2 𝓛 a ξ i))) := by
  classical
  rw [pderivEqAeval_2, aevalIdentity_15]

theorem aevalNeZero_13 (c : 𝓛.γ → k) (hS : LamAevalCondition 𝓛 c a) :
    aeval (valuationIdentity_4 𝓛 a ξ) (Arithmetic.V.GrowthSteps.matrixDependent fun j => subst c ((supportMatrix 𝓛 a ξ).ρ j)) ≠ 0 := by
  classical
  rw [Arithmetic.V.GrowthSteps.matrixDependent, AlgHom.map_det]
  have hE : (aeval (valuationIdentity_4 𝓛 a ξ)).mapMatrix (Matrix.of fun i j => pderiv (.inr j) (subst c ((supportMatrix 𝓛 a ξ).ρ i))) =
      (matrixVariants (a := a) ξ c).submatrix (cardOnePoint_2 𝓛 a ξ) (cardOnePoint_2 𝓛 a ξ) := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, matrixVariants,
      Equiv.symm_apply_apply]
    exact aevalEqDerivation_5 ξ c i j
  rw [hE, Matrix.det_submatrix_equiv_self]
  exact matrixVariants_2 ξ c hS

end Arithmetic.RelativeForm.PderivCInrInjectiveTheory
