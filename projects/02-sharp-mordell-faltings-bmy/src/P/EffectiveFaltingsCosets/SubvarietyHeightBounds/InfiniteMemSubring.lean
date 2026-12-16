module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Closed
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.MulEqPow
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.FinsuppMembership
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Restrict
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.DerivationGtTrue
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.ZeroLocusRingHom
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GroupConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
open MvPolynomial Module CorollariesLogCotangentCondition_9
variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

theorem infiniteMemSubring [CharZero k] (memFieldRange_3 : CharZeroMvPolynomialCondition) (hρ : Homogeneous ρ)
    {ω : LogForms ρ} (G : ω.GroupLaw) (hω : ω.ValuationIdentityElimCondition) [Algebra k F] {σ : ι' → MvPolynomial (Fin (r + 1)) F}
    (hσ : Homogeneous σ) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {z : Fin (r + 1) → F} {P : G.Point E} (hP : P.SrcCompatAevalIffTgtData fun l => algebraMap F E (z l))
    (hs : (restrictImpl (eqnsInProof (ArithmeticHyperbolicCarrier σ) ω) (finsuppMembership k σ)).ArithmeticActionCondition fun j => algebraMap F E (isHomogeneousEqEval_2 z (elimCoeff_3 σ) j)) :
    ∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).subringInProof_3 σ := by
  classical
  obtain ⟨o', K, _, _, ξ, hValueNonneg_27, hWittVectorEqSubtype, hHspecHrank, hadj, hSqrtEqBy_4, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  haveI : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨o, κ⟩, rfl⟩ : ∃ p, o' = oneLeValuation (ArithmeticHyperbolicCarrier σ) r p := ⟨_, ((oneLeValuation (ArithmeticHyperbolicCarrier σ) r).apply_symm_apply o').symm⟩
  obtain ⟨hnone, hEmptyIdentity⟩ := dimEqEmptyIffForallNotMem (S := ArithmeticHyperbolicCarrier σ) hValueNonneg_27
  simp only [Equiv.symm_apply_apply] at hnone hEmptyIdentity
  subst hnone
  have hInlIdentity_6 : ∀ i, aeval ξ (eqns (S := ArithmeticHyperbolicCarrier σ) ρ i) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using hSqrtEqBy_4 (Sum.inl i)
  have hAevalIdentity_202 : ∀ i, aeval ξ (finsuppMembership k σ (o, i)) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using hSqrtEqBy_4 (Sum.inr (o, i))
  set ω' := restrictImpl (eqnsInProof (ArithmeticHyperbolicCarrier σ) ω) (finsuppMembership k σ) with hScIdentity_4
  have hinImpl : ω'.AevalCondition (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, none)) ξ :=
    ⟨hValueNonneg_27, hHspecHrank, fun i => by simpa [aeval_map_algebraMap] using hSqrtEqBy_4 i⟩
  obtain ⟨m, e, he⟩ := derivationGtTrue (restrictInProof_29 _ (emptyIdentityCard hω)) hinImpl hadj hpos hrank
  have mulLeAdd : ∀ s : ArithmeticHyperbolicCarrier σ, ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 0))) ∈ (algebraMap E K).fieldRange := by
    intro s
    obtain ⟨h0, h1, h2⟩ := mulEqPow_16 hInlIdentity_6 o s
    simp only [hHspecHrank, one_pow] at h0 h1 h2
    set cs := ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 0)))
    have hw0 : ∀ D : Derivation E K K, ω'.value (cardInProof_48 (ArithmeticHyperbolicCarrier σ) ω.g (.inr (s, 0))) (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, none)) ξ D =
        ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 1))) * D cs := fun D => valueEqDen ω s 0 o hHspecHrank (D.restrictScalars k)
    have hw1 : ∀ D : Derivation E K K, ω'.value (cardInProof_48 (ArithmeticHyperbolicCarrier σ) ω.g (.inr (s, 1))) (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, none)) ξ D =
        -(ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 3))) * cs) * (ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 1))) * D cs) := by
      intro D
      refine (valueEqDen ω s 1 o hHspecHrank (D.restrictScalars k)).trans ?_
      have hu : ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 2))) = 1 - cs := by linear_combination h1
      simp only [ackBound, den, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      rw [hu]
      simp only [Derivation.coe_restrictScalars, map_sub, Derivation.map_one_eq_zero]
      linear_combination (ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 3))) * D cs) * h0
    set i0 := cardInProof_48 (ArithmeticHyperbolicCarrier σ) ω.g (.inr (s, 0))
    set i1Impl := cardInProof_48 (ArithmeticHyperbolicCarrier σ) ω.g (.inr (s, 1))
    set sumLeIsNonarchimedean := ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 3)))
    set lam := -(sumLeIsNonarchimedean * cs) with hlam
    have hds : ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 1))) ≠ 0 := fun h => by simp [h] at h0
    have hvs : sumLeIsNonarchimedean ≠ 0 := fun h => by simp [sumLeIsNonarchimedean, h] at h2
    have infinitePlaceInProof_41 : ∀ j, algebraMap E K (e j i1Impl) = lam * algebraMap E K (e j i0) := by
      intro j
      obtain ⟨D, -, hD⟩ := (he _).2 (Submodule.subset_span ⟨j, rfl⟩)
      have h0Impl := congrFun hD i0
      have h1Impl := congrFun hD i1Impl
      simp only at h0Impl h1Impl
      rw [← h0Impl, ← h1Impl, hw0, hw1]
    by_cases hex : ∃ j, e j i0 ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hmem : lam ∈ (algebraMap E K).fieldRange := by
        have : lam = algebraMap E K (e j i1Impl) / algebraMap E K (e j i0) := by
          rw [infinitePlaceInProof_41 j, mul_div_assoc, div_self ((map_ne_zero _).2 hj), mul_one]
        rw [this]
        exact div_mem (RingHom.mem_fieldRange.2 ⟨_, rfl⟩) (RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
      have hl1Impl : lam - 1 = -sumLeIsNonarchimedean := by linear_combination (-sumLeIsNonarchimedean) * h1 + h2
      have hcs : cs = lam / (lam - 1) := by
        rw [hl1Impl, hlam, neg_div_neg_eq, mul_div_cancel_left₀ _ hvs]
      rw [hcs]
      exact div_mem hmem (sub_mem hmem (one_mem _))
    · push_neg at hex
      have hD0 : ∀ D : Derivation E K K, D cs = 0 := by
        intro D
        have hmem := (he _).1 ⟨D, trivial, rfl⟩
        have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) ≤
            LinearMap.ker (LinearMap.proj i0 : (Fin ω'.g → K) →ₗ[K] K) :=
          Submodule.span_le.2 (by
            rintro _ ⟨j, rfl⟩
            show algebraMap E K (e j i0) = 0
            rw [hex j, map_zero])
        have h : ω'.value i0 (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, none)) ξ D = 0 := hle hmem
        rw [hw0] at h
        exact (mul_eq_zero.1 h).resolve_left hds
      have halg := FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 hD0
      have hdegImpl := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible halg.isIntegral)
      exact RingHom.mem_fieldRange.2 (RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E cs hdegImpl))
  have hAlgebraMapEqBy_21 : ∀ κ : CorollariesLogCotangentCarrier (ArithmeticHyperbolicCarrier σ), ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, κ)) ∈ (algebraMap E K).fieldRange := by
    rintro (_ | ⟨s, t⟩)
    · rw [hHspecHrank]
      exact one_mem _
    · obtain ⟨h0, h1, h2⟩ := mulEqPow_16 hInlIdentity_6 o s
      simp only [hHspecHrank, one_pow] at h0 h1 h2
      have hc := mulLeAdd s
      have hds : ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 1))) = (ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 0))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h0
      have hus : ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 2))) = 1 - ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 0))) := by
        linear_combination h1
      have hvs : ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 3))) = (ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 2))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h2
      fin_cases t
      · exact hc
      · convert inv_mem hc using 1
        exact hds
      · convert sub_mem (one_mem _) hc using 1
        exact hus
      · convert inv_mem (sub_mem (one_mem _) hc) using 1
        exact hvs.trans (congrArg _ hus)
  set memFieldRange_4 : Fin (r + 1) → K := fun l => ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (l, none)) with memFieldRange_5
  have hIntermediateFieldEqTop_14 : IntermediateField.adjoin E (Set.range memFieldRange_4) = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨⟨l, κ⟩, rfl⟩ : ∃ p, j = oneLeValuation (ArithmeticHyperbolicCarrier σ) r p := ⟨_, ((oneLeValuation (ArithmeticHyperbolicCarrier σ) r).apply_symm_apply j).symm⟩
    rw [mulIdentity_387 hInlIdentity_6 hHspecHrank l κ]
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (hAlgebraMapEqBy_21 κ)
    rw [← hx]
    exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.algebraMap_mem _ x)
  have hCharPIdentity : ω.AevalCondition o memFieldRange_4 := ⟨hEmptyIdentity, hHspecHrank, fun i => by
    have := hInlIdentity_6 (.inr (.inl (i, none)))
    simpa [eqns, aeval_rename, Function.comp_def, memFieldRange_5] using this⟩
  have elimPos : SubmoduleSpanCondition_16 (fun (D : Derivation E K K) a => ω.value a o memFieldRange_4 D) fun _ => True := by
    refine ⟨m, fun j a => e j (cardInProof_48 (ArithmeticHyperbolicCarrier σ) ω.g (.inl a)), fun t => ?_⟩
    let π : (Fin ω'.g → K) →ₗ[K] (Fin ω.g → K) :=
      LinearMap.pi fun a => LinearMap.proj (cardInProof_48 (ArithmeticHyperbolicCarrier σ) ω.g (.inl a))
    have hπ : ∀ D : Derivation E K K,
        π (fun a => ω'.value a (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, none)) ξ D) = fun a => ω.value a o memFieldRange_4 D := by
      intro D
      funext a
      exact valueIdentity_14 ω a o hHspecHrank D
    have hspanImpl : Submodule.span K (Set.range fun j a => algebraMap E K (e j (cardInProof_48 (ArithmeticHyperbolicCarrier σ) ω.g (.inl a)))) =
        (Submodule.span K (Set.range fun j a => algebraMap E K (e j a))).map π := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [hspanImpl]
    constructor
    · rintro ⟨D, -, rfl⟩
      exact ⟨_, (he _).1 ⟨D, trivial, rfl⟩, hπ D⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨D, -, rfl⟩ := (he u).2 hu
      exact ⟨D, trivial, (hπ D).symm⟩
  obtain ⟨Ξ, powerSeriesCoeff_13⟩ : ∃ Ξ : G.Point K, Ξ.SrcCompatAevalIffTgtData memFieldRange_4 :=
    LogForms.Point.existsPoint (ω := ω) hρ hCharPIdentity.2.2 ⟨o, hEmptyIdentity, by rw [hCharPIdentity.2.1]; exact one_ne_zero⟩
  have hsub := memFieldRange_3 k r ι ρ hρ ω G hω E K o memFieldRange_4 Ξ hCharPIdentity powerSeriesCoeff_13 hIntermediateFieldEqTop_14 elimPos
  have hzo : algebraMap F E (z o) ≠ 0 := by simpa [isHomogeneousEqEval_2, inlIdentity] using hWittVectorEqSubtype
  have hP1 : P.SrcCompatAevalIffTgtData fun l => algebraMap F E (z l) / algebraMap F E (z o) := by
    convert hP.smul (inv_ne_zero hzo) using 1
    funext l
    simp [div_eq_inv_mul]
  have hspec' : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval memFieldRange_4 q = 0 →
      aeval (fun l => algebraMap F E (z l) / algebraMap F E (z o)) q = 0 := by
    intro q hq
    have := hspec (rename (fun l => oneLeValuation (ArithmeticHyperbolicCarrier σ) r (l, none)) q) (by rw [aeval_rename]; exact hq)
    simpa [eval_rename, isHomogeneousEqEval_2, inlIdentity, Function.comp_def] using this
  have hSpecialisesIdentity_3 : Ξ.Specialises E P :=
    (LogForms.Point.aevalEqZero_5 powerSeriesCoeff_13 hP1 hCharPIdentity.2.1 (div_self hzo)).2 hspec'
  have infInProof_4 : ∀ s, ξ (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 0))) = algebraMap F K (elimCoeff_3 σ s) := by
    intro s
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (mulLeAdd s)
    have := hspec (X (oneLeValuation (ArithmeticHyperbolicCarrier σ) r (o, some (s, 0))) - C x) (by simp [← hx])
    have hAlgebraMapDistinct_33 : algebraMap F E (z o) ≠ 0 := hzo
    simp [isHomogeneousEqEval_2, inlIdentity, sub_eq_zero] at this
    rw [← hx, ← this]
    field_simp
    rfl
  have hAevalIdentity_101 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
    (powerSeriesCoeff_13.subringIffEval hσ).2 fun i => aevalEqZero_51 σ ξ o hHspecHrank infInProof_4 hAevalIdentity_202 i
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
    have hZImpl := zeroLocusRingHom (E := E) hIntermediateFieldEqTop_14 hpos
    set Z := zeroLocus E (RingHom.ker (aeval memFieldRange_4 : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with spaceInProof_38
    have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval memFieldRange_4 q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ Z, ∃ p : G.Point E, p.SrcCompatAevalIffTgtData x ∧ Ξ.Specialises E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [memFieldRange_5, hHspecHrank])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.Point E, p.SrcCompatAevalIffTgtData x :=
        LogForms.Point.existsPoint (ω := ω) hρ (fun i => by
          have := hmem x hx _ (show aeval memFieldRange_4 (map (algebraMap k E) (ρ i)) = 0 by
            rw [aeval_map_algebraMap]; exact hCharPIdentity.2.2 i)
          simpa [aeval_map_algebraMap] using this) ⟨o, hEmptyIdentity, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (LogForms.Point.aevalEqZero_5 powerSeriesCoeff_13 hp hCharPIdentity.2.1 hxo).2 (hmem x hx), hxo⟩
    choose! pt hptImpl using hex
    have hinj : Set.InjOn pt Z := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := hptImpl x hx
      obtain ⟨hpy, -, hyo⟩ := hptImpl y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.existsAlgebraMapRange hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have hmemH : ∀ x ∈ Z, pt x - P ∈ H := fun x hx => by
      have h := (hptImpl x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite Z := hZImpl.to_subtype
    exact Infinite.of_injective (fun x : Z => (⟨pt x - P, hmemH x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    intro i
    obtain ⟨e', heImpl⟩ := hσ i
    have := (hb : Ξ.Specialises E (P + b)) (map (algebraMap F E) (σ i)) e' (heImpl.map _)
      (by rw [aeval_map_algebraMap]; exact hAevalIdentity_101 i)
    rwa [aeval_map_algebraMap] at this

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
