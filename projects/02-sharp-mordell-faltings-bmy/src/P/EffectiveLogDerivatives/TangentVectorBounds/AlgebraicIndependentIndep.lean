module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionEtaleCoordinates

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

private theorem notAlgebraicIndependent_16 {e : ℕ} {σ K : Type} [Field K] [CharZero K] {t : σ → K}
    (h : Exceptional e t) : ¬ AlgebraicIndependent ℚ t := by
  obtain ⟨H, hH, -, he⟩ := h
  intro hind
  have hZImpl : AlgebraicIndependent ℤ t := hind.restrictScalars (Int.cast_injective (α := ℚ))
  exact hH (hZImpl (by rw [he, map_zero]))

private theorem elimIdentity_121 (X : EtaleCoordinates) (k : X.γ) :
    (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) =
      Sum.elim X.T (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ∘
        fun o => o.elim (Sum.inr none) (Sum.elim (fun i => Sum.inr (some i)) Sum.inl) := by
  funext o
  rcases o with _ | _ | _ <;> rfl

theorem algebraicIndependentIndep : EtaleCoordinatesIsAlgebraicCondition := by
  intro X g hX k
  by_contra htrImpl
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hcj : AlgebraicIndependent ℚ (X.c ∘ X.j) := hy.comp Sum.inl Sum.inl_injective
  have ringKrullDimInProof : Transcendental (Algebra.adjoin ℚ (Set.range (X.c ∘ X.j))) (X.c k) :=
    Transcendental.of_tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _) htrImpl
  have hu := (AlgebraicIndependent.option_iff (x := X.c ∘ X.j) (a := X.c k)).2 ⟨hcj, ringKrullDimInProof⟩
  have hmem : ∀ x ∈ Set.range (X.c ∘ X.j) ∪ {X.c k}, x ∈ X.κ := by
    rw [hX.base]
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    · rw [Set.mem_singleton_iff.1 h]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hrange : Set.range (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ⊆
      Set.range (algebraMap X.κ X.K) := by
    rintro _ ⟨o, rfl⟩
    refine ⟨⟨_, hmem _ ?_⟩, rfl⟩
    rcases o with _ | i
    · exact Or.inr rfl
    · exact Or.inl ⟨i, rfl⟩
  have hallImpl := hu.sumElim_of_tower hrange X.basis.1
  have hH : AlgOfSize g X.y (X.c k) := hX.size.1 k
  apply notAlgebraicIndependent_16 hH
  rw [elimIdentity_121]
  refine hallImpl.comp _ ?_
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
