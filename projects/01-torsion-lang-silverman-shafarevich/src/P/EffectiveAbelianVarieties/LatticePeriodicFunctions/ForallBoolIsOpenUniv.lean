import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Subring
import P.EffectiveAbelianVarieties.EtaleCoordinates.AMemRange
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.TotalDegreeEqAeval
set_option autoImplicit false

namespace CanonicalHeights.P
open AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K
theorem AlgImpl.evalDistinctEqComapSubmodule {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (valuationLtOne_3 : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w)) :
    ∃ S : Finset (MvPolynomial (Σ j, ι j) subringInProof_16), ∀ P : ∀ j, ι j → ℂ, (∀ j, P j ≠ 0) →
      (EvalCondition_2 (e.comp (algebraMap subringInProof_16 AlgebraicNumbers)) S P ↔ ∃ z ∈ (Set.univ : Set (Fin g → ℂ)), ∀ j, ∃ c : ℂ, P j = c • f j z) := by
  obtain ⟨n, Λ', F, le, T⟩ := B.continuousLinearMapProj
  obtain ⟨⟨C, cp, hC⟩, de⟩ := AlgImpl.weierstrassPIdentity B.weierstrassPIdentity.2
  have analyticAtGtPolynomial : ∀ j, AnalyticOnNhd ℂ (f j) Set.univ := fun j => analyticOnNhdInProof isOpen_univ (d j).differentiableOn
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  have co : IsOpenIsOpenConnConnData (J := Unit) (ι := fun _ => Fin n) Set.univ fun _ => F := ⟨isOpen_univ, isPreconnected_univ, fun _ => analyticOnNhdInProof isOpen_univ T.diff.differentiableOn, fun z _ _ => T.ne z,
    ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun _ => pr z w h.2⟩⟩, fun z _ t h => (h ()).elim fun c q => T.imm z t c q⟩
  obtain ⟨S, hS⟩ := co.ringHomIff_2 analyticAtGtPolynomial (fun z _ => ne z) ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, fun j => by
    have := valuationLtOne_3 _ h.2 w j
    rwa [add_sub_cancel] at this, fun _ => pr z w h.2⟩⟩
  exact EvalCondition_2.vanishingIdealIff analyticAtGtPolynomial (fun z _ => ne z) hS e (T := {z | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ}) (Set.subset_univ _)
    (fun φ a h z _ => congrFun ((continuousOn_univ.1 a.continuousOn).ext_on de continuous_const h) z) fun z ⟨n, a, b⟩ => al z n a b

theorem AlgImpl.conj {g : ℕ} {G J : Type} [AddCommGroup G] [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) (e : Q →+* ℂ) {f : ∀ j, (Fin g → ℂ) → ι j → ℂ} (d : ∀ j, Differentiable ℂ (f j)) (ne : ∀ z j, f j z ≠ 0)
    (valuationLtOne_3 : ∀ l ∈ Λ, ∀ z j, ∃ c : ℂ, f j (z + l) = c • f j z) (al : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∀ j, ∃ (c : ℂ) (w : ι j → Q), f j z = c • (e ∘ w))
    (σ : ℂ →+* ℂ) (s : σ.comp e = e) (z : Fin g → ℂ) : ∃ w, ∀ j, ∃ c : ℂ, (fun i => σ (f j z i)) = c • f j w := by
  obtain ⟨S, hS⟩ := AlgImpl.evalDistinctEqComapSubmodule B e d ne valuationLtOne_3 al
  have k := (EvalCondition_2.map σ).2 ((hS (fun j => f j z) (ne z)).2 ⟨z, trivial, fun j => ⟨1, (one_smul _ _).symm⟩⟩)
  rw [← RingHom.comp_assoc, s] at k
  exact ((hS _ fun j o => ne z j (funext fun i => (map_eq_zero σ).1 (congrFun o i))).1 k).imp fun _ h => h.2

theorem vanishingIdealIff : CanonicalHeights.CharZeroFamCondition := by
  intro g G _ e Λ u B I I' infinitePlaceInProof_42 injInProof_5 H H' ϑ sumSubtypeAddSumSubtype y t t' ne hy inj al z a m
  have valuationLtOne_3 : ∀ l ∈ Λ, ∀ z, (∃ c : ℂ, ϑ (z + l) = c • ϑ z) ∧ ∃ c : ℂ, sumSubtypeAddSumSubtype (z + l) = c • sumSubtypeAddSumSubtype z := fun l q z =>
    ⟨(t.mapsToIdentity l q).elim fun _ h => ⟨_, h.2 z⟩, (t'.mapsToIdentity l q).elim fun _ h => ⟨_, h.2 z⟩⟩
  have logBound_4 : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → (∃ (c : ℂ) (w : I → Q), ϑ z = c • (e ∘ w)) ∧ ∃ (c : ℂ) (w : I' → Q), sumSubtypeAddSumSubtype z = c • (e ∘ w) := fun z n p q =>
    ⟨(B.tor z n p q).elim fun a h => (hy z a h).imp fun _ r => ⟨y a, r⟩, al z n p q⟩
  obtain ⟨c₀, h₀⟩ := hy z a m
  refine AlgImpl.totalDegreeEqAeval (fun x h => ThetaCharacteristics.K.aMemRange 1 e.fieldRange h) (ne z).2 fun σ s => ?_
  obtain ⟨w, h⟩ := @AlgImpl.conj g G Bool _ _ (@Bool.rec (fun _ => Type) I I') (@Bool.rec (fun b => Fintype (@Bool.rec (fun _ => Type) I I' b)) infinitePlaceInProof_42 injInProof_5) Λ u B e
    (@Bool.rec (fun b => (Fin g → ℂ) → @Bool.rec (fun _ => Type) I I' b → ℂ) ϑ sumSubtypeAddSumSubtype) (Bool.forall_bool.2 ⟨t.diff, t'.diff⟩) (fun z => Bool.forall_bool.2 (ne z))
    (fun l q z => Bool.forall_bool.2 (valuationLtOne_3 l q z)) (fun z n p q => Bool.forall_bool.2 (logBound_4 z n p q)) σ s z
  obtain ⟨c, p⟩ : ∃ c : ℂ, (fun i => σ (ϑ z i)) = c • ϑ w := h false
  obtain ⟨c', p'⟩ : ∃ c : ℂ, (fun i => σ (sumSubtypeAddSumSubtype z i)) = c • sumSubtypeAddSumSubtype w := h true
  obtain ⟨c'', q⟩ := (valuationLtOne_3 _ (neg_mem (inj z w _ (AlgImpl.pNeNatDegree_2 s (ne z).1 h₀ p))) z).2
  rw [neg_sub, add_sub_cancel] at q
  exact ⟨c' * c'', p'.trans (by rw [q, smul_smul])⟩
end CanonicalHeights.P
