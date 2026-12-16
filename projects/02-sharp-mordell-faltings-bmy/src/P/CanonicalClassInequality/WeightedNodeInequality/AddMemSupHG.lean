import P.CanonicalClassInequality.WeightedNodeInequality.Uniform

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

section

variable {F F' W W' : Type} [Field F] [Field F'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F' W']
  {V : ValuationSubring F} {V' : ValuationSubring F'} {S S' : Set W} {a a' c : F} {s w : W}

theorem aevalIdentityIffValuationBound (a : F) (h : s ∈ S) : a • s ∈ aevalIdentity_2 V a S := Submodule.subset_span ⟨s, h, rfl⟩

theorem uMembership_5 {U : Submodule V W} (ha : a ≠ 0) (hc : c / a ∈ V) (h : a • s ∈ U) : c • s ∈ U := by
  have := submoduleMembership_6 hc h
  rwa [smul_smul, div_mul_cancel₀ _ ha] at this

theorem aevalIdentityMembership_2 (ha : a ≠ 0) (hc : c / a ∈ V) (h : s ∈ S) : c • s ∈ aevalIdentity_2 V a S := uMembership_5 ha hc (aevalIdentityIffValuationBound a h)

theorem submoduleLeW {U : Submodule V W} (h : ∀ s ∈ S, a • s ∈ U) : aevalIdentity_2 V a S ≤ U :=
  Submodule.span_le.2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs

theorem impGcongrSubset (h : S ⊆ S') : aevalIdentity_2 V a S ≤ aevalIdentity_2 V a S' := submoduleLeW fun _ hs => aevalIdentityIffValuationBound a (h hs)

theorem aevalIdentityBound_17 (ha : a' ≠ 0) (hc : a / a' ∈ V) : aevalIdentity_2 V a S ≤ aevalIdentity_2 V a' S := submoduleLeW fun _ hs => aevalIdentityMembership_2 ha hc hs

theorem uNeIdeal_2 : aevalIdentity_2 V 1 S = .span V S := by simp [aevalIdentity_2]

theorem aevalIdentityIdentity_137 : aevalIdentity_2 V a (insert s S) = aevalIdentity_2 V a {s} ⊔ aevalIdentity_2 V a S := by
  rw [aevalIdentity_2, aevalIdentity_2, aevalIdentity_2, ← Submodule.span_union, ← Set.image_union, Set.singleton_union]

theorem tensorProductMemAdjoin (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    {U : Submodule V' W'} (h : ∀ s ∈ S, T s ∈ U) (hw : w ∈ Submodule.span V S) : T w ∈ U := by
  induction hw using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul e x _ hx => exact (hT e x).symm ▸ submoduleMembership_6 (hV e e.2) hx

theorem addMemLifts [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, T s ∈ U)
    (hw : w ∈ Submodule.span V S) : T w ∈ U :=
  tensorProductMemAdjoin (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul h hw

theorem uMembership_6 [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, a • T s ∈ U)
    (hw : w ∈ aevalIdentity_2 V a S) : T w ∈ U :=
  addMemLifts T (by rintro _ ⟨s, hs, rfl⟩; exact (T.map_smul a s).symm ▸ h s hs) hw

theorem uMembership_7 {U : Submodule V W} (c : F) (h : ∀ s ∈ S, c • s ∈ U) (hw : w ∈ Submodule.span V S) : c • w ∈ U :=
  addMemLifts (c • (LinearMap.id : W →ₗ[F] W)) h hw

theorem uMembership_8 {U : Submodule V W} (c : F) (h : ∀ s ∈ S, (c * a) • s ∈ U) (hw : w ∈ aevalIdentity_2 V a S) : c • w ∈ U :=
  uMembership_7 c (by rintro _ ⟨s, hs, rfl⟩; exact (smul_smul c a s).symm ▸ h s hs) hw

theorem aevalIdentityMembership_7 (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    (c : F') {S' : Set W'} (h : ∀ s ∈ S, T s ∈ S') (hw : w ∈ aevalIdentity_2 V a S) : c • T w ∈ aevalIdentity_2 V' (c * σ a) S' :=
  uMembership_8 c (a := σ a) (fun _ hs => aevalIdentityIffValuationBound _ hs) <| tensorProductMemAdjoin σ hV T hT
    (by rintro _ ⟨s, hs, rfl⟩; exact (hT a s).symm ▸ aevalIdentityIffValuationBound _ (h s hs)) hw

end

theorem Loc.map {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] {ρ ρ' N : ℕ}
    {V : ValuationSubring F} {V' : ValuationSubring F'} {κ : Fin ρ → Ω} {κ' : Fin ρ' → Ω} {E G G' : Set (submoduleAddSubmonoid F ρ)}
    {E₁ H H' : Set (submoduleAddSubmonoid F' ρ')} {Λ : Set (F × F)} {Λ' : Set (F' × F')} {p l : submoduleAddSubmonoid F ρ} {u ξ z m : F}
    (h : Loc V N κ E G G' Λ p l u ξ z m) (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : submoduleAddSubmonoid F ρ →+ submoduleAddSubmonoid F' ρ')
    (hT : ∀ (a : F) w, T (a • w) = σ a • T w) (h2 : ∀ g, (T g).2 = σ g.2)
    (hκ : ∀ g, matrixZMod κ' (T g) = Prod.map σ σ (matrixZMod κ g)) (c : F') (hE : ∀ e ∈ E, T e ∈ E₁)
    (hΛ : ∀ ω ∈ Λ, Prod.map σ σ ω ∈ Λ') (hG : ∀ g ∈ H, g ∈ aevalIdentity_2 V' c (T '' G))
    (hG' : Submodule.span V' H' = aevalIdentity_2 V' c (T '' G')) :
    Loc V' N κ' E₁ H H' Λ' (T p) (T l) (c * σ u) (σ ξ) (σ z) (σ m) := by
  have pr : ∀ (c : F') (a : F) ω, ω ∈ aevalIdentity_2 V a Λ → c • Prod.map σ σ ω ∈ aevalIdentity_2 V' (c * σ a) Λ' := fun c a ω hω =>
    aevalIdentityMembership_7 σ hV (σ.toAddMonoidHom.prodMap σ.toAddMonoidHom) (fun a w => by ext <;> simp) c hΛ hω
  have e : c * σ u * σ ξ = c * σ (u * ξ) := by rw [map_mul, mul_assoc]
  refine ⟨hV _ h.xiImpl, by simpa using hV _ h.zzImpl, by simpa using hV _ h.mm, by rw [h2, h.one, map_one],
    fun g hg => ?_, fun g hg => ?_, by simpa [hκ] using pr 1 _ _ h.hMatrixZModMemAevalIdentity, fun v hvImpl => ?_, ?_⟩
  · refine uMembership_6 (LinearMap.id - (LinearMap.snd F' _ _).smulRight (T l)) ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    have := aevalIdentityMembership_7 σ hV T hT c (S' := insert (σ z • T p) E₁) ?_ (h.sec g hg)
    · simpa [e, hT, h2] using this
    · rintro _ (rfl | hs)
      · exact Or.inl (hT _ _)
      · exact Or.inr (hE _ hs)
  · refine uMembership_6 (toFunMatrixZMod κ') ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    rw [matrixZModIdentity_6, hκ, e]
    exact pr _ _ _ (h.log g hg)
  · refine submoduleLeW ?_ (hG' ▸ Submodule.subset_span hvImpl)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub g hg)
    rw [map_add, smul_add, e]
    exact Submodule.add_mem_sup (aevalIdentityMembership_7 σ hV T hT c (by simp) hy) (aevalIdentityMembership_7 σ hV T hT c hE hy')
  · obtain ⟨y, hy, y', hy', hp⟩ := Submodule.mem_sup.1 h.gen
    rw [mul_smul, ← hT, ← hp, map_add, smul_add, e, hG']
    refine Submodule.add_mem_sup ?_ (aevalIdentityMembership_7 σ hV T hT c hE hy')
    simpa using aevalIdentityMembership_7 σ hV T hT c (a := 1) (fun s hs => Set.mem_image_of_mem T hs) (uNeIdeal_2.ge hy)

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
