import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.SeparableDerivations.OptionEquivSumPUnitPowMemPow
import P.TranscendenceValuations.SeparableDerivations.PowMemO
set_option autoImplicit false

open Set UniformBoundedness.ReductionModP.J

namespace UniformBounds.FiniteRangeIntermediateFieldTheory

theorem uniformBounds_51 (coeffMembership : UniformBounds.OverRelativeInequalityAtCondition) (ch : UniformBounds.ValuationSubringOverCondition_4) : UniformBounds.SubmoduleLamCondition_4 := by
  intro F K _ _ _ _ fg κ _ _ y D isHomogeneousIdentity m m0 a a0 n g hg
  obtain ⟨Z₀, hZImpl⟩ := id fg
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := ExistsFinsetProdUnivAddTheory.insertLeSpan (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × (Fin l → ℤ))
    (fun O _ _ _ s => RegSpanRangeEqISupTheory.valuationBound_42 O s) (fun u => HasDerivAtCondition (Option.elim · 1 u.2.1) a 1 u.2.1 u.2.2.1 u.2.2.2 ∧ evalInProof D u.2.2.1 ≠ 0)
    (fun u => range u.2.1 ∪ range fun j => g j / logLeNatAbs D u.2.1 u.2.2.1 ^ m) (fun _ => (finite_range _).union (finite_range _)) (fun O o => by
      obtain ⟨v, hvImpl, k⟩ := ExistsFinsetProdUnivAddTheory.powMemO O (evalInProof D) g fun j => coeffMembership F K fg κ y D isHomogeneousIdentity m m0 _ (submoduleIff_5.1 (hg j)) O o
      obtain ⟨l, e, h, δ, c, oMembership, j0Impl, q⟩ := ch F K fg κ y D isHomogeneousIdentity O o a a0 v hvImpl
      exact ⟨⟨l, e, h, δ⟩, ⟨c, j0Impl⟩, union_subset (range_subset_iff.2 oMembership) (range_subset_iff.2 (k _ q))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 e3Impl using fun i => ExistsFinsetProdUnivAddTheory.mvPolynomialIdentity_6 (hL i) (u i).2.1
  choose δ hδ using fun i => e3Impl i (u i).2.2.2
  refine ⟨M, x, (insert_subset_insert subset_union_left).trans h1, top_le_iff.1 (hZImpl.ge.trans (IntermediateField.adjoin.mono _ _ _
    ((subset_union_right.trans (subset_insert _ _)).trans h1))), b, L, X, e, fun i => (u i).2.2.1, δ, fun i => ?_, h3⟩
  obtain ⟨⟨c, j0Impl⟩, x0, t⟩ := h2 i
  refine ⟨⟨⟨x0, fun j => ?_⟩, ⟨mul_one (X i) ▸ t 1 (.inl rfl), fun j => t _ (insert_subset_insert subset_union_left (e1 i j))⟩,
    c.mon.1.trans (hδ i), fun r => ?_⟩, j0Impl, fun j => ?_⟩
  · rcases e1 i j with z | ⟨r, z⟩
    · exact z ▸ one_ne_zero
    · exact z ▸ c.ne.2 r
  · obtain ⟨A, hA⟩ := c.mon.2 r
    exact (e3Impl i A).imp fun _ z => hA.trans z
  · rw [mul_div_assoc, logLeNatAbs, e2]
    exact t _ (.inr (.inr ⟨j, rfl⟩))

end UniformBounds.FiniteRangeIntermediateFieldTheory
