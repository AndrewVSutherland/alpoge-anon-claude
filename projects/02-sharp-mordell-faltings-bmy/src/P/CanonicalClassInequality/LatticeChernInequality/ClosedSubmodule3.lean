import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem closedSubmodule_3 : GeneratorsConditionCondition := by
  intro hO overIndep_2 skelInProof_2 hTopInProof_2 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G A w w' M₁ M₂ N₁ N₂ h1 h2 h3 h4
  have := hx.closed
  obtain ⟨⟨o, hordImpl⟩, ⟨o', hValuationIdentityIdentity⟩⟩ := hO 2
  obtain ⟨f1, hSubmoduleExistsLeKerOfNotMem, hSubmoduleExistsLeKerOfNotMem_2⟩ := Submodule.exists_le_ker_of_notMem h2.1
  obtain ⟨pairIdentity, hPairIdentitySubmodule_2, hPairIdentitySubmodule⟩ := Submodule.exists_le_ker_of_notMem h1.1
  have hSubmoduleIdentity_81 : ∀ a ∈ A, f1 a = 0 := fun a ha => hSubmoduleExistsLeKerOfNotMem_2 (Submodule.mem_sup_left ha)
  have hSubmoduleIdentity_151 : f1 w = 0 := hSubmoduleExistsLeKerOfNotMem_2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have hZeroLeLogHeight_2 : ∀ a ∈ A, pairIdentity a = 0 := fun a ha => hPairIdentitySubmodule ha
  let g1 : W →ₗ[K] K := (f1 w')⁻¹ • f1
  let g0Impl : W →ₗ[K] K := (pairIdentity w)⁻¹ • pairIdentity - ((pairIdentity w)⁻¹ * pairIdentity w') • g1
  have hg1 : ∀ v, g1 v = (f1 w')⁻¹ * f1 v := fun v => rfl
  have hg0 : ∀ v, g0Impl v = (pairIdentity w)⁻¹ * pairIdentity v - ((pairIdentity w)⁻¹ * pairIdentity w') * g1 v := fun v => rfl
  have hMulZeroIdentity_2 : ∀ a ∈ A, g1 a = 0 := fun a ha => by rw [hg1, hSubmoduleIdentity_81 a ha, mul_zero]
  have hExistsLeKerOfNotMem_2 : ∀ a ∈ A, g0Impl a = 0 := fun a ha => by rw [hg0, hZeroLeLogHeight_2 a ha, hMulZeroIdentity_2 a ha]; ring
  have hMulZeroIdentity : g1 w = 0 := by rw [hg1, hSubmoduleIdentity_151, mul_zero]
  have hInvMulCancelIdentity_7 : g1 w' = 1 := by rw [hg1, inv_mul_cancel₀ hSubmoduleExistsLeKerOfNotMem]
  have hInvMulCancelIdentity_6 : g0Impl w = 1 := by rw [hg0, hMulZeroIdentity, inv_mul_cancel₀ hPairIdentitySubmodule_2]; ring
  have hExistsLeKerOfNotMem_3 : g0Impl w' = 0 := by rw [hg0, hInvMulCancelIdentity_7]; ring
  let π : W →ₗ[K] (Fin 2 → K) := LinearMap.pi ![g0Impl, g1]
  let e := Pi.basisFun K (Fin 2)
  have hMvPolynomial_3 : ∀ a ∈ A, π a = 0 := fun a ha => by
    funext i; fin_cases i <;> simp [π, hExistsLeKerOfNotMem_2 a ha, hMulZeroIdentity_2 a ha]
  have hDvdNegIdentity : π w = e 0 := by funext i; fin_cases i <;> simp [π, e, hInvMulCancelIdentity_6, hMulZeroIdentity]
  have hFinCasesIdentity_5 : π w' = e 1 := by funext i; fin_cases i <;> simp [π, e, hExistsLeKerOfNotMem_3, hInvMulCancelIdentity_7]
  have hAMembership_3 : A.map π = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨a, ha, h⟩ => h ▸ hMvPolynomial_3 a ha
  have hExistsLeKerOfNotMem_4 : (A ⊔ K ∙ w).map π = K ∙ e 0 := by
    rw [Submodule.map_sup, hAMembership_3, bot_sup_eq, Submodule.map_span, Set.image_singleton, hDvdNegIdentity]
  have hExistsLeKerOfNotMem : (A ⊔ K ∙ w').map π = K ∙ e 1 := by
    rw [Submodule.map_sup, hAMembership_3, bot_sup_eq, Submodule.map_span, Set.image_singleton, hFinCasesIdentity_5]
  set A' := A ⊔ K ∙ w ⊔ K ∙ w' with hA'
  have hABound_3 : A ≤ A' := le_sup_left.trans le_sup_left
  have hSubmoduleIdentity_120 : w ∈ A' := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have hSubmoduleIdentity_110 : w' ∈ A' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w')
  have hLeSupLeftIdentity_3 : A ⊔ K ∙ w ≤ A' := le_sup_left
  have hSupLeIdentity_3 : A ⊔ K ∙ w' ≤ A' := sup_le hABound_3 le_sup_right
  have hkerImpl : A' ⊓ LinearMap.ker π ≤ A := by
    intro v hvImpl
    have hv0Impl := LinearMap.mem_ker.mp hvImpl.2
    obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp hvImpl.1
    obtain ⟨y0Impl, hy0, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have e0 := congrFun hv0Impl 0
    have e1 := congrFun hv0Impl 1
    simp [π, hExistsLeKerOfNotMem_2 y0Impl hy0, hMulZeroIdentity_2 y0Impl hy0, hInvMulCancelIdentity_6, hExistsLeKerOfNotMem_3, hMulZeroIdentity, hInvMulCancelIdentity_7] at e0 e1
    subst e0 e1
    simpa using hy0
  have hk : ∀ A₁, A ≤ A₁ → A' ⊓ LinearMap.ker π ≤ A₁ := fun A₁ h => hkerImpl.trans h
  obtain ⟨G', E, -, hstepImpl⟩ := overIndep_2 L Ω K t x ht hx W (Fin 2 → K) G A' π
  have s1 := (hstepImpl A w hSubmoduleIdentity_120 M₁ (hk A le_rfl) hABound_3).mp h1
  have s2 := (hstepImpl _ w' hSubmoduleIdentity_110 M₂ (hk _ le_sup_left) hLeSupLeftIdentity_3).mp h2
  have s3Impl := (hstepImpl A w' hSubmoduleIdentity_110 N₁ (hk A le_rfl) hABound_3).mp h3
  have s4Impl := (hstepImpl _ w hSubmoduleIdentity_120 N₂ (hk _ le_sup_left) hSupLeIdentity_3).mp h4
  rw [hAMembership_3, hDvdNegIdentity] at s1
  rw [hExistsLeKerOfNotMem_4, hFinCasesIdentity_5] at s2
  rw [hAMembership_3, hFinCasesIdentity_5] at s3Impl
  rw [hExistsLeKerOfNotMem, hDvdNegIdentity] at s4Impl
  have hFinCasesIdentity_2 : {j | FinsuppSingleCondition o j (0 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [hordImpl]
  have hAlgebraMapAlgebraicClosure : {j | FinsuppSingleCondition o j (1 : Fin 2)} = {0} := by ext j; fin_cases j <;> simp [hordImpl]
  have hFinCasesIdentity : {j | FinsuppSingleCondition o' j (1 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [hValuationIdentityIdentity]
  have hFinCasesIdentity_3 : {j | FinsuppSingleCondition o' j (0 : Fin 2)} = {1} := by ext j; fin_cases j <;> simp [hValuationIdentityIdentity]
  have hc : MvPolynomialReflMoveIntegerCases L Ω o G' e ![M₁ + E, M₂ + E] := by
    intro i; fin_cases i
    · show MatrixTranslateIsSymmPhaseCases L Ω G' (Submodule.span K (e '' {j | FinsuppSingleCondition o j 0})) (e 0) (M₁ + E)
      rw [hFinCasesIdentity_2, Set.image_empty, Submodule.span_empty]; exact s1
    · show MatrixTranslateIsSymmPhaseCases L Ω G' (Submodule.span K (e '' {j | FinsuppSingleCondition o j 1})) (e 1) (M₂ + E)
      rw [hAlgebraMapAlgebraicClosure, Set.image_singleton]; exact s2
  have hc' : MvPolynomialReflMoveIntegerCases L Ω o' G' e ![N₂ + E, N₁ + E] := by
    intro i; fin_cases i
    · show MatrixTranslateIsSymmPhaseCases L Ω G' (Submodule.span K (e '' {j | FinsuppSingleCondition o' j 0})) (e 0) (N₂ + E)
      rw [hFinCasesIdentity_3, Set.image_singleton]; exact s4Impl
    · show MatrixTranslateIsSymmPhaseCases L Ω G' (Submodule.span K (e '' {j | FinsuppSingleCondition o' j 1})) (e 1) (N₁ + E)
      rw [hFinCasesIdentity, Set.image_empty, Submodule.span_empty]; exact s3Impl
  have hd := skelInProof_2 L Ω K t x ht hx (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have hw1 := hTopInProof_2 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have hw2Impl := hTopInProof_2 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o' G' e _ hc' o _ hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd hw1 hw2Impl
  have hS : ReadCondition L Ω (M₁ + M₂) (N₁ + N₂) := fun V hV => by
    have h := hd V hV
    rw [show M₁ + E + (M₂ + E) = (M₁ + M₂) + (E + E) by abel,
      show N₂ + E + (N₁ + E) = (N₁ + N₂) + (E + E) by abel, addBound_14 (M₁ + M₂), addBound_14 (N₁ + N₂)] at h
    exact mul_right_cancel₀ (valueNeZero_25 _ V) h
  refine ⟨hS, ?_⟩
  have hX : B (M₁ + M₂) E = B (N₁ + N₂) E := ProjectiveVarietiesCondition_3.both hB hS.natDegreeNeEval ProjectiveVarietiesCondition_3.rfl
  simp only [map_add, LinearMap.add_apply] at hw1 hw2Impl hX
  rw [hB.symm E M₁, hB.symm E M₂, hB.symm E N₁, hB.symm E N₂] at hw1 hw2Impl
  linarith

end Arithmetic.Parshin.LatticeChernInequality
