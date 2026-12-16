import P.PointedCurveHeights.FamilyHeightBounds.FieldHf
import P.PointedCurveHeights.FamilyHeightBounds.Points
import P.PointedCurveHeights.FamilyHeightBounds.PointedFamilyHasHeight

noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry IntermediateField NodalFamilyLemmas SmoothCurve.FamilyHeightBounds SmoothCurve.FamilyHeightBounds.ToLinearMapSmulEqZModAddRightData

namespace AlgEquivOfTranscendentalXDivisorTheory
variable {E : Type} [Field E] [NumberField E]

theorem isOfFinOrderEqValuationIdentity (b : DualDualConditionExpansionData) {C : SmoothCurve E} (g : C.genus = 0) {W} (w : CharZeroDerivationCondition (C := C) W) (y : Fin 3 → C.Point)
    (hy : Function.Injective y) : ∃ v, Transcendental E v ∧ E⟮v⟯ = ⊤ ∧
      ∀ k, (W (y k).valuationLtOne_4).valuation (aevalIdentity_8 v k) < 1 := by
  obtain ⟨u, f, hu, pole, -⟩ : ∃ (u : C.field) (f : Polynomial E), E⟮u⟯ = ⊤ ∧ u ∉ localRing (y 2).valuationLtOne_4 ∧ _ :=
    ((b.topFilter E).1 ⟨C, y 2, ∅, by simp, by simp⟩).1.1 g
  replace pole := mt (w.mem _ _).2 pole
  have ne : ∀ j k, W (y j).valuationLtOne_4 = W (y k).valuationLtOne_4 → j = k := fun j k e => hy (w.centre _ _ (w.inj e))
  have val : ∀ k ≠ 2, ∃ a, (W (y k).valuationLtOne_4).valuation (u - algebraMap E _ a) < 1 := fun k hk => by
    have m : u ∈ W (y k).valuationLtOne_4 := by_contra fun n =>
      hk (ne _ _ (isomorphicImpl (topIdentity_56 hu) (w.base _) (w.base _) (valuationLtOne_20 n) (valuationLtOne_20 pole)))
    obtain ⟨a, ha⟩ := existsBasicOpen (p := (y k).1) ((w.mem _ _).2 m)
    have m' := (w.mem _ _).2 (sub_mem m (w.base _ a))
    exact ⟨a, (w.valuationStrictBound_2 m').2 fun h =>
      (((b.restrictInProof_2 C.X).1 _).2.2 _ m').1 h (((b.restrictInProof_5 E C).2.2 (y k) u a).1 ha)⟩
  obtain ⟨α, hα⟩ := val 0 (by decide)
  obtain ⟨β, hβ⟩ := val 1 (by decide)
  have n : β - α ≠ 0 := fun e => by
    obtain rfl := sub_eq_zero.1 e
    exact absurd (ne _ _ (isomorphicImpl (algebraMapEqTop hu β) (w.base _) (w.base _) hα hβ)) (by decide)
  have n' : algebraMap E C.field (β - α) ≠ 0 := (map_ne_zero _).2 n
  obtain ⟨v, hvImpl⟩ : ∃ v, v = (u - algebraMap E _ α) / algebraMap E _ (β - α) := ⟨_, rfl⟩
  have e : u = algebraMap E _ (β - α) * v + algebraMap E _ α := by
    rw [hvImpl, mul_div_cancel₀ _ n', sub_add_cancel]
  have hPoleIdentity : v ∉ W (y 2).valuationLtOne_4 := fun h => pole (e ▸ add_mem (mul_mem (w.base _ _) h) (w.base _ _))
  refine ⟨v, fun h => ?_, ?_, fun k => ?_⟩
  · obtain ⟨c, rfl⟩ := b.dimensionInProof_14 E C v h
    exact hPoleIdentity (w.base _ _)
  · rw [eq_top_iff, ← hu, adjoin_simple_le_iff, e]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E v))
      (IntermediateField.algebraMap_mem _ _)
  · fin_cases k
    · change (W (y 0).valuationLtOne_4).valuation v < 1
      rwa [hvImpl, map_div₀, algebraMapEqC (w.base _) n, div_one]
    · change (W (y 1).valuationLtOne_4).valuation (v - 1) < 1
      rwa [hvImpl, div_sub_one n', map_div₀, algebraMapEqC (w.base _) n, div_one, map_sub (algebraMap E _), sub_sub, add_sub_cancel]
    · exact valuationLtOne_20 hPoleIdentity

theorem isomorphicImpl_2 {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] {u : K} {v : L}
    (submoduleInProof_36 : Transcendental F u) (fderivEqAdd : Transcendental F v) (hu : F⟮u⟯ = ⊤) (hvImpl : F⟮v⟯ = ⊤) :
    ∃ e : K ≃ₐ[F] L, e u = v := by
  let a := ((RatFunc.algEquivOfTranscendental u submoduleInProof_36).trans (equivOfEq hu)).trans topEquiv
  let c := ((RatFunc.algEquivOfTranscendental v fderivEqAdd).trans (equivOfEq hvImpl)).trans topEquiv
  have ha : a RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u submoduleInProof_36
  have hc : c RatFunc.X = v := RatFunc.algEquivOfTranscendental_X v fderivEqAdd
  exact ⟨a.symm.trans c, by rw [← hc, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq a).2 ha.symm]⟩

theorem topEqAlg (b : DualDualConditionExpansionData) (c : SupportMonomialCondition) {C C' : SmoothCurve E} (g : C.genus = 0) (g' : C'.genus = 0)
    (y : Fin 3 → C.Point) (y' : Fin 3 → C'.Point) (hy : Function.Injective y) (hy' : Function.Injective y') :
    ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom ∧ ∀ k, (y k).1 ≫ f.hom = (y' k).1 := by
  obtain ⟨W, w⟩ := ToLinearMapSmulEqZModAddRightData.valuationSubringFunctionField b.toPowersChainRestrictData C
  obtain ⟨W', w'⟩ := ToLinearMapSmulEqZModAddRightData.valuationSubringFunctionField b.toPowersChainRestrictData C'
  obtain ⟨v, t, top, h⟩ := isOfFinOrderEqValuationIdentity b g w y hy
  obtain ⟨v', t', top', h'⟩ := isOfFinOrderEqValuationIdentity b g' w' y' hy'
  obtain ⟨e, rfl⟩ := isomorphicImpl_2 t' t top' top
  obtain ⟨f, h₁, h₂⟩ := c E C C' e
  refine ⟨f, h₁, fun k => h₂ _ _ fun a => ?_⟩
  have eq : e (aevalIdentity_8 v' k) = aevalIdentity_8 (e v') k := by fin_cases k <;> simp [aevalIdentity_8]
  have : (W (y k).valuationLtOne_4).comap (e : C'.field →+* C.field) = W' (y' k).valuationLtOne_4 := by
    refine isomorphicImpl (aevalIdentityEqTop top' k) (fun a => ?_) (w'.base _) ?_ (h' k)
    · change e (algebraMap E _ a) ∈ W _
      rw [e.commutes]
      exact w.base _ _
    · rcases eq_or_ne (aevalIdentity_8 v' k) 0 with z | z
      · rw [z, map_zero]
        exact one_pos
      · rw [← inv_inv (aevalIdentity_8 v' k)]
        refine valuationLtOne_20 fun m => valuationLtOne_97 (u := e (aevalIdentity_8 v' k)⁻¹) (by simpa using z) m ?_
        rw [map_inv₀ e, inv_inv, eq]
        exact h k
  rw [w.mem, w'.mem, ← this]
  rfl

theorem change (b : DualDualConditionExpansionData) (c : SupportMonomialCondition) {F : Type} [Field F] [NumberField F] [Algebra F E] {C₀ : SmoothCurve F}
    {C : SmoothCurve E} (g₀ : C₀.genus = 0) (g : C.genus = 0) (y₀ : Fin 3 → C₀.Point) (y : Fin 3 → C.Point)
    (hy₀ : Function.Injective y₀) (hy : Function.Injective y) : ∃ p : C.X ⟶ C₀.X, IsPullbackSpecCondition p ∧
      p ⁻¹' (Set.range fun k => (y₀ k).valuationLtOne_4) = Set.range fun k => (y k).valuationLtOne_4 := by
  obtain ⟨⟨C', p, hp⟩, H⟩ := b.arithmeticSmoothCurve F E C₀
  obtain ⟨g', e, he, -⟩ := H C' p hp
  obtain ⟨W, w⟩ := ToLinearMapSmulEqZModAddRightData.valuationSubringFunctionField b.toPowersChainRestrictData C₀
  have polynomialInProof : ∀ x, p (e x).valuationLtOne_4 = x.valuationLtOne_4 := fun x => (he x).ge rfl
  obtain ⟨f, h₁, h₂⟩ := topEqAlg b c g (g'.trans g₀) y (e ∘ y₀) hy fun j k h =>
    hy₀ (w.centre _ _ (by rw [← polynomialInProof, ← polynomialInProof (y₀ k)]; exact congrArg (fun x : C'.Point => p x.valuationLtOne_4) h))
  have h₃ : ∀ k, f.hom (y k).valuationLtOne_4 = (e (y₀ k)).valuationLtOne_4 := fun k =>
    congrArg (fun q : Spec (.of E) ⟶ C'.X => q (IsLocalRing.closedPoint E)) (h₂ k)
  refine ⟨f.hom ≫ p, ?_, Set.ext fun x => exists_congr fun k => ⟨fun h => ?_, ?_⟩⟩
  · have : IsPullback f.hom C.hom C'.hom (𝟙 _) := .of_horiz_isIso ⟨by rw [h₁, Category.comp_id]⟩
    simpa [IsPullbackSpecCondition] using this.paste_horiz hp
  · refine f.hom.isOpenEmbedding.injective ((h₃ k).trans (Eq.symm ((he (y₀ k)).le ?_)))
    exact h.symm
  · rintro rfl
    exact ((congrArg p (h₃ k)).trans (polynomialInProof _)).symm

end AlgEquivOfTranscendentalXDivisorTheory

theorem reduceLogBound_2 (b : DualDualConditionExpansionData) (c : SupportMonomialCondition) (split : SplittingProperties) (rootIff_2 : FunctionFieldValuationBoundCondition_2) : PsiFibre := by
  classical
  obtain ⟨Φ, s, reduceInProof, logBound_13, presImpl, H⟩ := rootIff_2
  obtain ⟨P₀, σ₀, t, i, g₀, hi, hz, -⟩ := H 2 (by norm_num) (by norm_num)
  have g₁ := (((b.arithmeticSmoothCurve _ _ P₀.C).2 _ _ σ₀.change).1).trans g₀
  have key : ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), ∃ w, P.C.genus = 0 → P.degree = 3 →
      Φ.HasHeight s ![1] 1 3 P w := fun F _ _ P => by
    by_cases h : P.C.genus = 0 ∧ P.degree = 3
    swap
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    obtain ⟨E, _, _, _, -, -, hσ⟩ := (split F P F).2
    rw [h.2] at hσ
    obtain ⟨σ⟩ := hσ
    obtain ⟨p, hp, hy⟩ := AlgEquivOfTranscendentalXDivisorTheory.change b c g₁ ((((b.arithmeticSmoothCurve _ _ P.C).2 _ _ σ.change).1).trans h.1) σ₀.y σ.y
      σ₀.injective σ.injective
    obtain ⟨u, h₁, h₂⟩ := presImpl ((σ.x.1 ≫ p ≫ i) (IsLocalRing.closedPoint E))
    obtain ⟨a, ha⟩ := (b.restrictInProof_60 _ E _ _ _).1.2 ⟨_, h₁⟩
    obtain ⟨a', ha'⟩ := (b.restrictInProof_60 _ E _ _ _).1.2 ⟨_, h₂⟩
    refine ⟨_, fun _ _ => ⟨E, _, inferInstance, _, σ, _, p ≫ i, a, a', hp.paste_horiz hi, ?_, ha, ha', rfl⟩⟩
    rw [σ.divisor, ← hy, ← σ₀.divisor, ← hz]
    rfl
  choose h hh using key
  exact ⟨h, Φ, _, _, s, ![1], 1, 0, reduceInProof, logBound_13, one_pos, presImpl, fun F _ _ P h₁ h₂ => ⟨_, hh F P h₁ h₂, by simp⟩⟩

theorem locInProof_42 (b : PowersChainRestrictData) (S : NodalFamilyLemmas.BirationalData) (split : SplittingProperties) : PsiFibre :=
  reduceLogBound_2 (locInProof_2 S b) (hfHg (locInProof_2 S b)) split (rootIff_10 b S)

end Arithmetic.SmoothCurve
