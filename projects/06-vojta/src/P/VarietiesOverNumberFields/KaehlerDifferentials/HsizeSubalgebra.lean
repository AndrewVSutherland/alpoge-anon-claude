module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.PairLogFinrankCondition
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.TowerBounds
open MvPolynomial Arithmetic.V.EffectiveForm

namespace CharZeroAlgebraicIndependent_10

theorem aevalInProof_34 {τ K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (t : τ → K) (θ : S)
    (H : MvPolynomial (Option τ) ℤ) :
    aeval t (map (aeval (R := ℤ) fun _ : Unit => θ).toRingHom
      (sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H))) =
      aeval (fun o : Option τ => o.elim (θ : K) t) H := by
  have h : (aeval t).toRingHom.comp ((map (aeval (R := ℤ) fun _ : Unit => θ).toRingHom).comp
      ((sumAlgEquiv ℤ τ Unit).toRingEquiv.toRingHom.comp (rename (Equiv.optionEquivSumPUnit τ)).toRingHom)) =
      (aeval fun o : Option τ => o.elim (θ : K) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [sumAlgEquiv_C_inl]
    · intro o
      cases o <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact DFunLike.congr_fun h H

theorem aevalIdentity_865 {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (θ : S) (c : MvPolynomial Unit ℤ) :
    ((aeval fun _ : Unit => θ) c : K) = aeval (fun _ : Unit => (θ : K)) c := by
  have h : S.val.toRingHom.comp (aeval (R := ℤ) fun _ : Unit => θ).toRingHom = (aeval (R := ℤ) fun _ : Unit => (θ : K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h c

end CharZeroAlgebraicIndependent_10

open CharZeroAlgebraicIndependent_10 in
theorem hsizeSubalgebra : CharZeroAlgebraicIndependent_10 := by
  intro g K τ _ _ t θ ht hθ hsize
  classical
  obtain ⟨H, hH0, boundedDegree_138, hHe⟩ := hsize
  have hAlgebraMapEqIntermediateField : θ ∈ Subalgebra.algebraicClosure ℚ K := (Subalgebra.mem_algebraicClosure ℚ K).2 hθ
  have hS : AlgebraicIndependent (Subalgebra.algebraicClosure ℚ K) t := ht.subalgebraAlgebraicClosure
  obtain ⟨-, -, -, -, -, -, -, -, -, hAevalIdentity_4, -⟩ := boundedDegree_2 (Option τ) (τ ⊕ Unit) g g H H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := boundedDegree_2 τ Unit g g 0 0
  have hb2 := hAevalIdentity_4 boundedDegree_138 (Equiv.optionEquivSumPUnit τ)
  have hH2 : sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H) ≠ 0 := by
    intro h
    apply hH0
    have h1 : rename (Equiv.optionEquivSumPUnit τ) H = 0 :=
      (sumAlgEquiv ℤ τ Unit).injective (h.trans (map_zero _).symm)
    exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hH2
  have hQ : map (aeval (R := ℤ) fun _ : Unit => (⟨θ, hAlgebraMapEqIntermediateField⟩ : Subalgebra.algebraicClosure ℚ K)).toRingHom
      (sumAlgEquiv ℤ τ Unit (rename (Equiv.optionEquivSumPUnit τ) H)) = 0 := by
    refine (injective_iff_map_eq_zero
      (aeval t : MvPolynomial τ (Subalgebra.algebraicClosure ℚ K) →ₐ[_] K)).1 hS _ ?_
    rw [aevalInProof_34]
    exact hHe
  refine ⟨_, hm, hsum _ hb2 m, ?_⟩
  have h1 := congrArg (fun q : MvPolynomial τ (Subalgebra.algebraicClosure ℚ K) => q.coeff m) hQ
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  have h2 := congrArg Subtype.val h1
  exact (aevalIdentity_865 _ ⟨θ, hAlgebraMapEqIntermediateField⟩ _).symm.trans h2

end Arithmetic.TowerBounds
