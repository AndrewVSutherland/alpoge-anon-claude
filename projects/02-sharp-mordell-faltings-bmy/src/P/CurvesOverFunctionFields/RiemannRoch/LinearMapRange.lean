import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

private theorem powMemB_2 {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {B : Submodule k V} (hB : ∀ v ∈ B, φ v ∈ B) (N : ℕ) :
    ∀ v ∈ B, (φ ^ N) v ∈ B := by
  induction N with
  | zero => exact fun v hvImpl => by simpa using hvImpl
  | succ N ih =>
    intro v hvImpl
    rw [pow_succ', Module.End.mul_apply]
    exact hB _ (ih v hvImpl)

private theorem linearMapIdentity_38 {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {A B : Submodule k V} [FiniteDimensional k A] (hBA : B ≤ A)
    (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B) (hAB : ∀ v ∈ A, φ v ∈ B) :
    LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  have : FiniteDimensional k B := Submodule.finiteDimensional_of_le hBA
  have hf : ∀ x : A, φ.restrict hA x ∈ B.comap A.subtype := fun x => hAB x x.2
  rw [← LinearMap.trace_restrict_eq_of_forall_mem _ (φ.restrict hA) hf,
    ← LinearMap.trace_conj' _ (Submodule.comapSubtypeEquivOfLe hBA)]
  congr 1

private theorem linearMapIdentity_34 {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] (φ : V →ₗ[k] V) (N : ℕ) :
    ∀ {A B : Submodule k V} [FiniteDimensional k A], B ≤ A →
      ∀ (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B), (∀ v ∈ A, (φ ^ N) v ∈ B) →
      LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  induction N with
  | zero =>
    intro A B _ hBA hA hB hAB
    have hAB' : A = B := le_antisymm (fun v hvImpl => by simpa using hAB v hvImpl) hBA
    subst hAB'
    rfl
  | succ N ih =>
    intro A B _ hBA hA hB hAB
    let C : Submodule k V := B ⊔ A.map φ
    have hCA : C ≤ A := sup_le hBA (by
      rintro _ ⟨v, hvImpl, rfl⟩
      exact hA v hvImpl)
    have hBC : B ≤ C := le_sup_left
    have hC : ∀ v ∈ C, φ v ∈ C := fun v hvImpl => Submodule.mem_sup_right ⟨v, hCA hvImpl, rfl⟩
    have hAC : ∀ v ∈ A, φ v ∈ C := fun v hvImpl => Submodule.mem_sup_right ⟨v, hvImpl, rfl⟩
    have : FiniteDimensional k C := Submodule.finiteDimensional_of_le hCA
    have hCB : ∀ v ∈ C, (φ ^ N) v ∈ B := by
      intro v hvImpl
      obtain ⟨b, hb, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hvImpl
      rw [map_add]
      refine B.add_mem (powMemB_2 φ hB N b hb) ?_
      rw [← Module.End.mul_apply, ← pow_succ]
      exact hAB a ha
    rw [ih hBC hC hB hCB, linearMapIdentity_38 φ hCA hA hC hAC]

theorem linearMapRange : ModelConditionCondition_16 := by
  intro k V _ _ _ φ W n h hW hn
  have hR : ∀ m, ∀ v ∈ LinearMap.range (φ ^ m), φ v ∈ LinearMap.range (φ ^ m) := by
    rintro m _ ⟨y, rfl⟩
    exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩
  have schemeInProof_21 : LinearMap.range (φ ^ n) ≤ W := by
    rintro _ ⟨y, rfl⟩
    exact hn y
  have hfin : FiniteDimensionalLinearMapCondition φ := ⟨n, Submodule.finiteDimensional_of_le schemeInProof_21⟩
  refine ⟨hfin, ?_⟩
  simp only [linearMapTrace_2, hfin, ↓reduceDIte]
  have : FiniteDimensional k (LinearMap.range (φ ^ Nat.find hfin)) := Nat.find_spec hfin
  have hB : ∀ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin),
      φ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v hvImpl => ⟨h v hvImpl.1, hR _ v hvImpl.2⟩
  have hPolynomialIdentity_2 : ∀ v ∈ LinearMap.range (φ ^ Nat.find hfin),
      (φ ^ n) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨hn _, (φ ^ n) y, ?_⟩
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm]
  have supportCoeff_38 : ∀ v ∈ W, (φ ^ Nat.find hfin) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v hvImpl => ⟨powMemB_2 φ h _ v hvImpl, v, rfl⟩
  rw [← linearMapIdentity_34 φ n inf_le_right (hR _) hB hPolynomialIdentity_2,
    linearMapIdentity_34 φ _ inf_le_left h hB supportCoeff_38]

end Arithmetic.FunctionFieldCurves
