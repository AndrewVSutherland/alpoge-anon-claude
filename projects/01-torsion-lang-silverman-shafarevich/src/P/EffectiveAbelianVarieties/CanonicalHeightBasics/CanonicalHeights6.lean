import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CompElimSpanPow
set_option autoImplicit false

open CanonicalHeights.P.ExistsSubOneMemAndSmulLeOfFgOfLeTheory MvPolynomial in
theorem CanonicalHeights.P.canonicalHeights_21 : CanonicalHeights.CanonicalHeightsCondition_3 := by
  intro G I I' _ _ _ y z s ρ ne inj reg mapDomainEqDegree
  have p1 : ∀ {J : Type} (c : CanonicalHeights.Q) (x : J → CanonicalHeights.Q), c ≠ 0 → CanonicalHeights.IdealIndRenameBindData (c • x) x := fun c x c0 => ⟨c, c0, rfl⟩
  have g : submoduleCompletion y z := fun b c η c0 hValuePos_3 m => by
    obtain ⟨a, ⟨d, d0, e⟩, c', -, e'⟩ := (reg _ (smul_ne_zero c0 (ne b).1) η hValuePos_3).1 fun P o => m P (by
      rintro _ ⟨a, d, d', d0, hslInProof, rfl⟩
      exact (reg _ (smul_ne_zero d0 (ne a).1) _ (smul_ne_zero hslInProof (ne a).2)).2 ⟨a, p1 d _ d0, p1 d' _ hslInProof⟩ P o)
    obtain rfl := inj b a ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero c0) d0, by rw [mul_smul, ← e, inv_smul_smul₀ c0]⟩
    exact ⟨c', e'⟩
  have s0 : ∀ a, s ∘ z a ≠ 0 := fun a o => (ne a).2 (funext fun i => (map_eq_zero s).1 (congrFun o i))
  have two : ∀ S, CanonicalHeights.isAlgClosedIsLocalRing y S ⊆ CanonicalHeights.isAlgClosedIsLocalRing (fun a => CanonicalHeights.evalEqSum (z (ρ a)) (s ∘ z a)) S := fun S b m =>
    (centerInvariant (b := b) (g.valuationStrictBound ρ mapDomainEqDegree) (g.mapDomainEqDegree s) (fun a => (ne _).2) s0 (ZcImpl.mapDomainEqDegree (coneImpl m) s (by
      rintro _ ⟨a, o, c, c0, rfl⟩
      exact ⟨a, o, s c, (map_ne_zero s).2 c0, funext fun i => map_mul s _ _⟩))).2
  refine ⟨fun S => ⟨fun b m => (centerInvariant g g (fun a => (ne a).2) (fun a => (ne a).2) (coneImpl m)).1, two S⟩, fun h b => ?_⟩
  have m : b ∈ CanonicalHeights.isAlgClosedIsLocalRing y {a | IsOfFinAddOrder a} := fun e p o => by
    obtain ⟨P, hP⟩ := mNePolynomial (σ := I ⊕ I') p fun i => X (.inl i)
    simp only [eval_X] at hP
    refine (hP (Sum.elim (y b) (z b))).symm.trans ((reg _ (ne b).1 _ (ne b).2).2
      ⟨b, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩ P fun a n c c' n0 q => ?_)
    exact (hP _).trans ((prodIdentity_66 p c (y a)).trans (mul_eq_zero_of_right _ (o a (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero n0, q⟩))))
  exact evalIffAeval (ne _).2 (s0 b) (natDegreeNeEval (u := fun a => z (ρ a)) (w := fun a => s ∘ z a) (two _ m 1) h)
