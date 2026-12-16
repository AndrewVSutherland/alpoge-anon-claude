module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.GaussValuationExtensions.LawSelf

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Filter

theorem genCastNeZero : FilterConditionCondition_12 := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have hM0Impl : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (M : ℂ) ^ 2 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ pow_ne_zero _ hM0Impl
  have hs : Tendsto (fun z : Unit → Fin g → ℂ => c • z) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap (continuous_const_smul c) (isOpenMap_smul₀ hc0)
  obtain ⟨z, ⟨ev, logHeightLeFinrank, -⟩, evalEqZero_5, hMvPolynomialIdentity_3, -⟩ :=
    (dense_of_mem_residual ((gen Unit).and (hs.eventually (gen Unit)))).nonempty
  replace logHeightLeFinrank : ExpCondition_5 τ x (z ()) (ev ()) := logHeightLeFinrank ()
  replace hMvPolynomialIdentity_3 : ExpCondition_5 τ x (c • z ()) (evalEqZero_5 ()) := hMvPolynomialIdentity_3 ()
  have hBijectiveConditionEqBy : ∀ {w : Fin g → ℂ}, BijectiveCondition τ M w → BijectiveCondition τ M (c • w) := by
    rintro w ⟨n, rfl⟩
    refine ⟨fun j => (M : ℤ) ^ 2 * n j, ?_⟩
    rw [mapsToIdentity, mapsToIdentity, ← Matrix.mulVec_smul]
    congr 1
    ext j
    simp [hc]
    ring
  obtain ⟨T, hT⟩ : ∃ T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = c • y () :=
    ⟨{ toFun := fun y => c • y ()
       map_add' := fun y y' => smul_add _ _ _
       map_smul' := fun a y => by
         simp only [Pi.smul_apply, RingHom.id_apply]
         exact smul_comm _ _ _ }, fun _ => rfl⟩
  have hper : ∀ y : Unit → Fin g → ℂ, (∀ j, BijectiveCondition τ M (y j)) → BijectiveCondition τ M (T y) := fun y hy => by
    rw [hT]
    exact hBijectiveConditionEqBy (hy ())
  have scale : ∀ {σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ} {w w' : Fin g → ℂ}, MatrixAlgCondition τ M σ w w' → MatrixAlgCondition τ M σ (c • w) (c • w') := by
    intro σ w w' hm
    have key := hL g M hM τ he hτ g M τ Unit T hM he hτ hper σ (fun _ => w) (fun _ => w') fun _ => hm
    rwa [hT, hT] at key
  have hrange : ∀ y, evalEqZero_5 () y ∈ Set.range (ev ()) := fun y =>
    ((V _ _ logHeightLeFinrank).2.2.2 _).2 fun σ hm => by
      have h1 := ((V _ _ hMvPolynomialIdentity_3).2.1 σ _).1 (scale hm)
      have h2 := (V _ _ hMvPolynomialIdentity_3).1 _ h1
      exact congrArg (fun f : E →ₐ[AlgebraicClosureCarrier] ℂ => f y) h2
  obtain ⟨ν, hν⟩ := existsAlgEquivOfInjectiveField (ev ()) (evalEqZero_5 ()) hrange
  refine ⟨ν, fun a y => ?_⟩
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  obtain ⟨n, rfl⟩ : ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a :=
    ⟨fun j => (a j).val, funext fun j => by simp⟩
  have hva := hΘ.value n (z ()) (ev ()) logHeightLeFinrank
  obtain ⟨σ, hσ⟩ := (hG E (ev ())).2 ((ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  have valuationCondition_93 : (σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ).comp (ev ()) = (ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))) :=
    AlgHom.ext hσ
  have hm : MatrixAlgCondition τ M σ (z ()) (z () + mapsToIdentity τ fun j => n j / M) := by
    refine ((V _ _ logHeightLeFinrank).2.1 σ _).2 ?_
    rw [valuationCondition_93]
    exact hva
  have h1 := ((V _ _ hMvPolynomialIdentity_3).2.1 σ _).1 (scale hm)
  have h2 : ExpCondition_5 τ x (c • (z () + mapsToIdentity τ fun j => n j / M)) (evalEqZero_5 ()) := by
    refine ((V _ _ hMvPolynomialIdentity_3).2.2.1 _).2 ⟨fun j => -n j, ?_⟩
    have hsub : c • z () - c • (z () + mapsToIdentity τ fun j => n j / M) = -(c • mapsToIdentity τ fun j => n j / M) := by
      rw [smul_add]
      abel
    rw [hsub, mapsToIdentity, mapsToIdentity, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg]
    congr 1
    ext j
    simp [hc]
    field_simp
  have h3 := (V _ _ h2).1 _ h1
  apply (ev ()).injective
  calc (ev ()) (Θ.t _ (ν y)) = σ (ev () (ν y)) := (hσ (ν y)).symm
    _ = σ (evalEqZero_5 () y) := by rw [hν]
    _ = evalEqZero_5 () y := congrArg (fun f : E →ₐ[AlgebraicClosureCarrier] ℂ => f y) h3
    _ = ev () (ν y) := (hν y).symm

end Arithmetic.AbelianHeights.Dual
