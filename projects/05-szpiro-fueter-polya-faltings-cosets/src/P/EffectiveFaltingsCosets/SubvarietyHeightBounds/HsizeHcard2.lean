module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GroupConditionCondition
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Restrict
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.DerivationGtTrue
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.ZeroLocusRingHom

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Module MvPolynomial

namespace CorollariesLogCotangentCondition_9
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}

theorem infiniteMemSubring_2 [CharZero k] (memFieldRange_3 : CharZeroMvPolynomialCondition) (hρ : Homogeneous ρ)
    (hσ : Homogeneous σ) (G : ω.GroupLaw) (hω : ω.ValuationIdentityElimCondition) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E]
    {z : Fin (r + 1) → E} {P : G.Point E} (hP : P.SrcCompatAevalIffTgtData z) (hs : (restrictImpl ω σ).ArithmeticActionCondition z) :
    ∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).subringInProof_3 σ := by
  classical
  obtain ⟨o, K, _, _, ξ, hΛ, hzo, applyNonneg_2, hadj, hSqrtEqBy_4, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hξ : ω.AevalCondition o ξ :=
    ⟨hΛ, applyNonneg_2, fun i => by simpa [aeval_map_algebraMap] using hSqrtEqBy_4 (Sum.inl i)⟩
  obtain ⟨Ξ, powerSeriesCoeff_13⟩ : ∃ Ξ : G.Point K, Ξ.SrcCompatAevalIffTgtData ξ :=
    LogForms.Point.existsPoint (ω := ω) hρ hξ.2.2 ⟨o, hΛ, by rw [applyNonneg_2]; exact one_ne_zero⟩
  have hsub := memFieldRange_3 k r ι ρ hρ ω G hω E K o ξ Ξ hξ powerSeriesCoeff_13 hadj (derivationGtTrue hω hξ hadj hpos hrank)
  have hP1 : P.SrcCompatAevalIffTgtData fun l => z l / z o := by
    convert hP.smul (inv_ne_zero hzo) using 1
    funext l
    simp [div_eq_inv_mul]
  have hSpecialisesIdentity_3 : Ξ.Specialises E P :=
    (LogForms.Point.aevalEqZero_5 powerSeriesCoeff_13 hP1 applyNonneg_2 (div_self hzo)).2 fun q hq => hspec q hq
  let H : AddSubgroup (G.Point E) :=
    { carrier := {b | Ξ.Specialises E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact hSpecialisesIdentity_3
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha hSpecialisesIdentity_3 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P hSpecialisesIdentity_3 ha hSpecialisesIdentity_3
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have hS := zeroLocusRingHom (E := E) hadj hpos
    set S := zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with hSdef
    have hmem : ∀ x ∈ S, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ S, ∃ p : G.Point E, p.SrcCompatAevalIffTgtData x ∧ Ξ.Specialises E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [applyNonneg_2])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.Point E, p.SrcCompatAevalIffTgtData x :=
        LogForms.Point.existsPoint (ω := ω) hρ (fun i => by
          have := hmem x hx _ (hSqrtEqBy_4 (Sum.inl i))
          simpa [aeval_map_algebraMap] using this) ⟨o, hΛ, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (LogForms.Point.aevalEqZero_5 powerSeriesCoeff_13 hp applyNonneg_2 hxo).2 (hmem x hx), hxo⟩
    choose! pt hptImpl using hex
    have hinj : Set.InjOn pt S := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := hptImpl x hx
      obtain ⟨hpy, -, hyo⟩ := hptImpl y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.existsAlgebraMapRange hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have hmemH : ∀ x ∈ S, pt x - P ∈ H := fun x hx => by
      have h := (hptImpl x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite S := hS.to_subtype
    exact Infinite.of_injective (fun x : S => (⟨pt x - P, hmemH x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    have hAevalIdentity_101 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
      (powerSeriesCoeff_13.subringIffEval hσ).2 fun i => by simpa [aeval_map_algebraMap] using hSqrtEqBy_4 (Sum.inr i)
    have hb' : Ξ.Specialises E (P + b) := hb
    intro i
    obtain ⟨e, he⟩ := hσ i
    have := hb' (map (algebraMap k E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact hAevalIdentity_101 i)
    rwa [aeval_map_algebraMap] at this

theorem subringIff_5 (hρ : Homogeneous ρ) (hσ : Homogeneous σ) (G : ω.GroupLaw) {L L' : Type} [Field L] [Field L']
    [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L') {Q : G.Point L} (h : Q.subringInProof_3 σ) : (G.map hρ f Q).subringInProof_3 σ := by
  have hQ := LogForms.Point.repInProof Q
  refine ((G.pointGtHIdentityGt hρ f hQ).subringIffEval hσ).2 fun i => ?_
  rw [← MvPolynomial.comp_aeval_apply, (hQ.subringIffEval hσ).1 h i, map_zero]

end CorollariesLogCotangentCondition_9

open CorollariesLogCotangentCondition_9 in
theorem hsizeHcard_3 : CorollariesLogCotangentCondition_9 := by
  intro memFieldRange_3 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω hclImpl hsize σ hσ hcard sizedInProof_31 F E _ _ _ _ _ _ _ _ z P hP subringInProof_502
  have hEIdentity_2 : ∀ i, aeval (fun l => algebraMap F E (z l)) (Sum.elim ρ σ i) = 0 := by
    rintro (i | i)
    · exact hP.aevalIffEval hρ i
    · exact (hP.subringIffEval hσ).1 subringInProof_502 i
  have hz : ∀ i, aeval z (Sum.elim ρ σ i) = 0 := fun i => by
    have := hEIdentity_2 i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.interiorInProof
  have hzo : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : Interior ω.Λ z := ⟨o, hΛ, hzo⟩
  by_cases hs : (restrictImpl ω σ).ArithmeticActionCondition fun l => algebraMap F (AlgebraicClosure F) (z l)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz (Sum.inl i))
    obtain ⟨P', hP'⟩ : ∃ P' : G.Point (AlgebraicClosure F), P'.SrcCompatAevalIffTgtData z' :=
      LogForms.Point.existsPoint (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 hzo⟩
    obtain ⟨H', hHP_19, hHP_17⟩ := infiniteMemSubring_2 memFieldRange_3 hρ hσ G hω hP' hs
    let f : AlgebraicClosure F →ₐ[k] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E).restrictScalars k
    have hPf : G.map hρ f P' = P := by
      refine LogForms.Point.SrcCompatAevalIffTgtData.ext (G.pointGtHIdentityGt hρ f hP') ?_
      convert hP using 2 with l
      simp [f, z']
    refine ⟨H'.map (G.map hρ f), ?_, fun b hb => ?_⟩
    · haveI := hHP_19
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.injectiveRingHom hρ f))
        (AddSubgroup.equivMapOfInjective H' _ (G.injectiveRingHom hρ f)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      exact subringIff_5 hρ hσ G f (hHP_17 b' hb')
  · right
    exact hoff g k θ r (ι ⊕ ι') (Sum.elim ρ σ) (homogeneousElim hρ hσ) (restrictImpl ω σ)
      (restrictInProof_29 σ hω) (restrictClosed σ hclImpl) (elimRestrict hsize hcard sizedInProof_31) F z hz hint hs

end Corollaries.LogCotangent
