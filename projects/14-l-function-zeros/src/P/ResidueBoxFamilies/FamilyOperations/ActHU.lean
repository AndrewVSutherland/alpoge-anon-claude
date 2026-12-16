module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.BijectiveIffHasInverseDistLeMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]


theorem equivOfBijective_2 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {E : MixedSampleSpace → Γ'} (h : IsUniformLocal E) {f : Γ' → Δ'}
    (hf : Function.Bijective f) : IsUniformLocal (f ∘ E) :=
  h.comp (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (Equiv.ofBijective f hf))

theorem existsSubmodule_45 (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ}
    (h : IsUniformLocal (pairVariables A X)) : ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables (pairVariables A U) X) := by
  obtain ⟨U, hU, hi⟩ := isRatLeSqrt Φ h.1
  have h3 : IsUniformLocal (pairVariables U (pairVariables A X)) := indepIff.2 ⟨hU, h, hi⟩
  exact ⟨U, equivOfBijective_2 h3 (f := fun x => ((x.2.1, x.1), x.2.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.1.2, x.1.1, x.2), fun _ => rfl, fun _ => rfl⟩)⟩

theorem existsSubmodule_61 (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ}
    (h : IsUniformLocal (pairVariables A X)) : ∃ U : MixedSampleSpace → Φ, IsUniformLocal (pairVariables A (pairVariables X U)) := by
  obtain ⟨U, hU, hi⟩ := isRatLeSqrt Φ h.1
  have h3 : IsUniformLocal (pairVariables U (pairVariables A X)) := indepIff.2 ⟨hU, h, hi⟩
  exact ⟨U, equivOfBijective_2 h3 (f := fun x => (x.2.1, x.2.2, x.1))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩)⟩

theorem actGt_8 {Γ' : Type} [Fintype Γ'] {act : Γ' → Δ → Γ'}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : MixedSampleSpace → Γ'} {X : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables A X)) :
    IsUniformLocal (pairVariables (fun o => act (A o) (X o)) X) := by
  refine equivOfBijective_2 h (f := fun p : Γ' × Δ => (act p.1 p.2, p.2)) ⟨?_, ?_⟩
  · rintro ⟨a, d⟩ ⟨a', d'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    rw [(hb d).1 h1]
  · rintro ⟨c, d⟩
    obtain ⟨a, ha⟩ := (hb d).2 c
    exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩

omit [Fintype Γ] [Fintype Δ] in
theorem distBound_30 {Γ' : Type} (Z : MixedSampleSpace → Γ') (u u' : w.A.M.F) : dist (projFixedByStabilizer Z u) (projFixedByStabilizer Z u') ≤ dist u u' := by
  simpa [projFixedByStabilizer] using (IsCompleteCAT0.lipschitzWithProj ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2)).dist_le_mul u u'

omit [Fintype Γ] [Fintype Δ] in
theorem injEqGt_5 {hMap_290 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => hMap_290 a d)
    (A : MixedSampleSpace → Γ) (X : MixedSampleSpace → Δ) (u : w.A.M.F) :
    projFixedByStabilizer (pairVariables X fun o => hMap_290 (A o) (X o)) u = projFixedByStabilizer (pairVariables X A) u := by
  refine projMonoEq (fun o o' e => ?_) (fun o o' e => ?_) u
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by rw [e.1, e.2]⟩
  · simp only [Prod.mk.injEq] at e ⊢
    refine ⟨e.1, (h₀ (X o)).1 ?_⟩
    simp only
    rw [e.2, e.1]

theorem pushInProof {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {hMap_290 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => hMap_290 a d) (hfst : ∀ p d, (act p d).1 = hMap_290 p.1 d)
    {ξ : FamImpl w (Γ × Φ)} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le hMap_290 (push ξ) y δ := by
  refine ⟨h₀, fun A X modInProof => ?_⟩
  obtain ⟨U, hU⟩ := existsSubmodule_45 Φ modInProof
  obtain ⟨hAU, hX, hi⟩ := indepIff.1 hU
  have pairInProof_27 : (fun o => act (pairVariables A U o) (X o)) =
      pairVariables (fun o => hMap_290 (A o) (X o)) (fun o => (act (A o, U o) (X o)).2) :=
    funext fun o => Prod.ext (hfst _ _) rfl
  have hU' := actGt_8 h.1 hU
  rw [pairInProof_27] at hU'
  obtain ⟨hHiIndepIff, -, hi'⟩ := indepIff.1 hU'
  have hd := h.2 (pairVariables A U) X hU
  rw [pairInProof_27] at hd
  have toExtInProof : IsPolarToInvariants (y.Y X) := matrixCondition_4 w.A.prod (y.mean X hX)
  have p1 := distBoundUIdentityEq hi.symm (fun _ _ e => congrArg Prod.fst e) toExtInProof (y.fix X hX) (ξ.fix _ hAU)
  have p2 := distBoundUIdentityEq hi'.symm (fun _ _ e => congrArg Prod.fst e) toExtInProof (y.fix X hX) (ξ.fix _ hHiIndepIff)
  rw [injEqGt_5 h₀] at p2
  rw [pushIdentity ξ A U hAU, pushIdentity ξ _ _ hHiIndepIff, boxMidIdentityEq _ (y.Y X), boxMidIdentityEq _ (y.Y X), ← p1, ← p2]
  refine (distBound_30 _ _ _).trans ?_
  rw [boxMidIdentityEq (y.Y X), boxMidIdentityEq (y.Y X)]
  exact hd

theorem pushInProof_2 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {hMap_290 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = hMap_290 a p.1) {ξ : FamImpl w Γ} {y : FamImpl w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le hMap_290 ξ (push y) δ := by
  have h₀ : ∀ d, Function.Bijective fun a => hMap_290 a d := fun d => by
    obtain ⟨φ⟩ := ‹Nonempty Φ›
    simpa only [hsnd] using h.1 (d, φ)
  refine ⟨h₀, fun A X modInProof => ?_⟩
  obtain ⟨U, hU⟩ := existsSubmodule_61 Φ modInProof
  obtain ⟨hA, evalInProof_31, hi⟩ := indepIff.1 hU
  have hact : (fun o => act (A o) (pairVariables X U o)) = fun o => hMap_290 (A o) (X o) :=
    funext fun o => hsnd _ _
  have hU' := actGt_8 h.1 hU
  rw [hact] at hU'
  obtain ⟨hA', -, hi'⟩ := indepIff.1 hU'
  have hd := h.2 A (pairVariables X U) hU
  rw [hact] at hd
  have p1 := distBoundUIdentityEq hi (fun _ _ e => congrArg Prod.fst e) (matrixCondition_4 w.A.prod (ξ.mean A hA)) (ξ.fix A hA)
    (y.fix _ evalInProof_31)
  have p2 := distBoundUIdentityEq hi' (fun _ _ e => congrArg Prod.fst e) (matrixCondition_4 w.A.prod (ξ.mean _ hA'))
    (ξ.fix _ hA') (y.fix _ evalInProof_31)
  have e : ∀ u : w.A.M.F, projFixedByStabilizer (pairVariables (fun o => hMap_290 (A o) (X o)) X) u = projFixedByStabilizer (pairVariables A X) u := by
    intro u
    rw [projMonoEq (Z' := pairVariables X fun o => hMap_290 (A o) (X o)) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩), injEqGt_5 h₀,
      projMonoEq (Z := pairVariables X A) (Z' := pairVariables A X) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)]
  rw [e] at p2
  rw [pushIdentity y X U evalInProof_31, ← p1, ← p2]
  exact (distBound_30 _ _ _).trans hd

theorem pushInProof_4 {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {hMap_290 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => hMap_290 a d)
    (hfst : ∀ p r, (act p r).1 = hMap_290 p.1 r.1) {ξ : FamImpl w (Γ × Φ)} {y : FamImpl w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le hMap_290 (push ξ) (push y) δ :=
  pushInProof_2 (act := fun a r => hMap_290 a r.1) (fun _ _ => rfl)
    (pushInProof (hMap_290 := fun a r => hMap_290 a r.1) (fun r => h₀ r.1) hfst h)

end ArtinLSeries.FamilyOperations.BijectiveIffHasInverseDistLeMulTheory
