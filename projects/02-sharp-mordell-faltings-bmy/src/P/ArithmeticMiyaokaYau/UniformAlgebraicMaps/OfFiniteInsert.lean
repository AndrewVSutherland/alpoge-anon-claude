import P.ArithmeticMiyaokaYau.UniformAlgebraicMaps.PullVar

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial Module DynamicalSetting Parshin IdPUnitTheory
open scoped Classical

theorem ofFiniteInsert : AlgebraicDualCondition := by
  intro hP hJImpl D T hR hH P _ V κ _ a R keyInProof_5 inrGt thin I _ S hS
  have d : SubmoduleEtaleCoordinatesCondition (fun p : Σ π, I π => V p.1 ⊕ Unit) fun p y => R p.1 (y ∘ .inl) ∧
      y (.inr ()) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    D.and (isSaturatedIffGt (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) inrGt (.matrixGt_2 .id') fun _ => Sum.inl)
      (varEtaleCoordinatesGt D T (V' := fun p : Σ π, I π => V p.1 ⊕ Unit) hS.2 (fun _ => Sum.inl) fun _ => Sum.inr ())
  obtain ⟨c₀, hInlMatrixGt, hc₀⟩ := hR (Σ π, I π) _ (fun p => κ p.1) (fun p j => Sum.inl (a p.1 j)) _ (keyInProof_5.comp (.matrixGt_2 .id')) d
  obtain ⟨c, algebraMapIdentity_3, hc⟩ := hInlMatrixGt.iocLeB
  have addBoundGt := hS.1.2
  refine ⟨fun π => Nat.card (I π) * (c π + 1) ^ 2 + c π, by fun_prop, fun π σ y v hy => ?_⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  let s : I π → AlgebraicClosureCarrier := S π ⟨AlgebraicClosureCarrier, y, v⟩
  have key : ∀ i, ht ![s i] ≤ (c π + 1) ^ 2 * (ht (y ∘ a π) + 1) ∧ PluricanonicalDegree.NumberFieldCondition_2 fun F _ _ _ =>
      (∀ j, subalgebraInProof F (y (a π j))) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (s i) q = 0 := by
    intro i
    obtain ⟨p, hp, hz, t, ht⟩ := hc₀ ⟨π, i⟩ (Sum.elim (σ ∘ y) fun _ => σ (s i)) (.inr ())
      ⟨hy, (IdPUnitTheory.map hS π σ y v _ i).symm⟩ (by
        refine ((thin π (σ ∘ y ∘ a π)).image fun x => (S π ⟨ℂ, x, .trivial⟩ i : ℂ)).mono ?_
        rintro _ ⟨y', ⟨h1, h2⟩, h3, rfl⟩
        exact ⟨y' ∘ .inl, ⟨h1, h3⟩, h2.symm⟩)
    have hp' : primrecInProof_2 p ≤ c π := hp.trans (hc π i)
    have hz' : aeval (fun o : Option (κ π) => o.elim (s i) (y ∘ a π)) p = 0 := by
      apply σ.injective
      rw [map_zero, ← hz]
      refine (comp_aeval_apply (φ := σ.toIntAlgHom) _ p).trans ?_
      congr 2
      funext o
      cases o <;> rfl
    obtain ⟨h1, h2⟩ := hH (κ π) p σ (y ∘ a π) (s i) t hz' ht
    refine ⟨h1.trans (by gcongr), fun F _ _ _ hF => ?_⟩
    obtain ⟨q, q0, q1Impl, q2Impl⟩ := h2 F hF
    exact ⟨q, q0, q1Impl.trans hp', q2Impl⟩
  have := Fintype.ofFinite (I π)
  refine ⟨(hJImpl (I π) s _ fun i => (key i).1).trans ?_, fun F _ _ _ hF i => ?_⟩
  · rw [← mul_assoc, ← Nat.card_eq_fintype_card]
    gcongr
    push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · obtain ⟨q, q0, q1Impl, q2Impl⟩ := (key i).2 F hF
    exact ⟨q, q0, q1Impl.trans (Nat.le_add_left _ _), q2Impl⟩

end Arithmetic.EffectiveFormImpl
