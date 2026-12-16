import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.DotProductAddDifferentiableOn

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization Matrix SubgroupRingAutMatrixActionData

namespace ComputableCondition_5

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {Y : SubgroupRingAutMatrixActionData g' k' Γ}
  {φ : Hom Y X}

theorem latticeReal (hφ : φ.IsometrySymRealActionData) {q : ℕ} {F : V (Fin g) → ℂ}
    (hF : ActionCondition X.Ω X.lattice q F) : ActionCondition Y.Ω Y.lattice q (F ∘ φ.real) := by
  obtain ⟨N, hN⟩ := φ.linear
  refine ⟨?_, fun l hl => funext fun a => ?_⟩
  · have h := OpensDifferentiableAtToMulData.inlMemInr Y.pNeEval (α := Unit) (W := fun _ => X.Ω) (fun _ => X.pNeEval) (l := fun _ => (q : ℝ))
      (G := fun _ => F) (fun _ => hF.1) (fun _ => φ.real) (fun _ => N) (fun _ a => hN a) (k := (q : ℝ))
      (fun a b => by simp [hφ.isometry a b])
    convert h using 1
    funext a
    simp
  · have e := congrFun (hF.2 _ (φ.lattice l hl)) (φ.real a)
    simp only [algebraicIndependentEqZero, Function.comp_apply, map_add] at e ⊢
    rw [← hφ.isometry (existsEncArr l) a, φ.hRealIdentity]
    exact e

theorem actionInProof_12 {σ : Γ} {n : ℕ} {a a' : ZmultiplesCarrier (Fin g')} (h : MatrixAlgCondition (Y.action σ) n a a') :
    MatrixAlgCondition (X.action σ) n (φ.mvPolynomialDistinct a) (φ.mvPolynomialDistinct a') := by
  unfold MatrixAlgCondition
  rw [← map_smul, ← map_smul]
  exact φ.action σ _ _ h

theorem actionReal {σ : Γ} {F F' : V (Fin g) → ℂ} (h : ActionCondition_2 σ.1 (X.action σ) F F') :
    ActionCondition_2 σ.1 (Y.action σ) (F ∘ φ.real) (F' ∘ φ.real) := by
  intro a
  obtain ⟨n, n₀, hn⟩ := h (φ.mvPolynomialDistinct a)
  refine ⟨n, n₀, fun a' m => ?_⟩
  simp only [Function.comp_apply, φ.hRealIdentity]
  exact hn _ (actionInProof_12 m)

theorem realInProof_24 (hφ : φ.IsometrySymRealActionData) {σ : Γ} {b b' : V (Fin g')} (h : Y.ArithmeticAbelianHeightsCondition_4 σ b b') :
    X.ArithmeticAbelianHeightsCondition_4 σ (φ.real b) (φ.real b') := by
  intro r r₀ hr
  obtain ⟨κ, infinitePlaceInProof, hκ⟩ := h r r₀ hr
  exact ⟨κ, infinitePlaceInProof, fun F F' hF hF' c =>
    hκ _ _ (latticeReal hφ hF) (latticeReal hφ hF') (actionReal c)⟩

private theorem symIdentity_51 (x : V (Fin g')) (i : Fin g') :
    sym (existsEncArr ((Pi.single i 1, 0) : ZmultiplesCarrier (Fin g'))) x = x.2 i := by
  simp [sym, existsEncArr, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

private theorem symIdentity_54 (x : V (Fin g')) (i : Fin g') :
    sym (existsEncArr ((0, Pi.single i 1) : ZmultiplesCarrier (Fin g'))) x = -x.1 i := by
  simp [sym, existsEncArr, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

theorem xMemAddSubgroup_3 (hφ : φ.IsometrySymRealActionData) {x : V (Fin g')} (h : φ.real x ∈ X.addSubgroupInProof_3) :
    x ∈ Y.addSubgroupInProof_3 := by
  obtain ⟨l, hl, e⟩ := (SubgroupRingAutMatrixActionData.latticeIff (X := X)).1 h
  have key (a : ZmultiplesCarrier (Fin g')) : sym (existsEncArr a) x = subIsSymm (φ.mvPolynomialDistinct a) l := by
    rw [← hφ.isometry, φ.hRealIdentity, ← e, symIdentity_9]
  obtain ⟨m, hm⟩ : ∃ m : ZmultiplesCarrier (Fin g'), existsEncArr m = x := by
    refine ⟨(fun i => -subIsSymm (φ.mvPolynomialDistinct (0, Pi.single i 1)) l, fun i => subIsSymm (φ.mvPolynomialDistinct (Pi.single i 1, 0)) l), ?_⟩
    ext i
    · simp only [existsEncArr, Rat.cast_neg]
      rw [← key, symIdentity_54, neg_neg]
    · simp only [existsEncArr]
      rw [← key, symIdentity_51]
  refine (SubgroupRingAutMatrixActionData.latticeIff (X := Y)).2 ⟨m, hφ.reflects m ?_, hm⟩
  have : existsEncArr (φ.mvPolynomialDistinct m) = existsEncArr l := by rw [← φ.hRealIdentity, hm, e]
  rw [injectiveInProof_33 this]
  exact hl

theorem realIff (ex : RealConditionCondition) (un : AddSubgroupActionCondition) (hφ : φ.IsometrySymRealActionData) {b : V (Fin g')} :
    X.ArithmeticAbelianHeightsCondition_2 (φ.real b) ↔ Y.ArithmeticAbelianHeightsCondition_2 b := by
  refine ⟨fun h σ => ?_, fun h σ => realInProof_24 hφ (h σ)⟩
  obtain ⟨b', hb'⟩ := ex _ _ _ Y σ b
  have hX : φ.real b - φ.real b' ∈ X.addSubgroupInProof_3 :=
    ((un _ _ _ X σ).1 _ _ _ _ (realInProof_24 hφ hb') (by rw [sub_self]; exact zero_mem _)).1 (h σ)
  have hY : b - b' ∈ Y.addSubgroupInProof_3 := xMemAddSubgroup_3 hφ (by rwa [map_sub])
  exact ((un _ _ _ Y σ).1 _ _ _ _ hb' (by rw [sub_self]; exact zero_mem _)).2 hY

theorem realGt (hφ : φ.IsometrySymRealActionData) {r : ℕ} {ι : Type} {F : ι → V (Fin g) → ℂ}
    (h : X.NeZeroEvenEvenActionData r F) : Y.NeZeroEvenEvenActionData r fun l => F l ∘ φ.real := by
  obtain ⟨r₀, erImpl, form, H, hH, comapBound⟩ := h
  refine ⟨r₀, erImpl, fun l => latticeReal hφ (form l), ⟨H, hH, fun σ hσ => ?_⟩⟩
  obtain ⟨d, d₀, hd⟩ := comapBound σ hσ
  exact ⟨d, d₀, fun l => actionReal (hd l)⟩

theorem realIff_2 {ι : Type} {F : ι → V (Fin g) → ℂ} {b : V (Fin g')} {η : ℝ} :
    FilterAtTopCondition_4 (fun l => F l ∘ φ.real) b η ↔ FilterAtTopCondition_4 F (φ.real b) η := by
  simp only [FilterAtTopCondition_4, Function.comp_apply, map_nsmul]

theorem realIff_3 (natDegreeEqQ : EvenValuationIdentityCondition) (powIdentity_6 : IndexAddSubgroupCondition) (hφ : φ.IsometrySymRealActionData) (i₀ : Γ.index ≠ 0)
    {b : V (Fin g')} (hb : Y.ArithmeticAbelianHeightsCondition_2 b) (η : ℝ) : X.FilterAtTopCondition (φ.real b) η ↔ Y.FilterAtTopCondition b η := by
  refine ⟨fun h => ?_, fun h => ⟨h.1, fun r ι _ F hF => realIff_2.1 (h.2 r ι _ (realGt hφ hF))⟩⟩
  obtain ⟨rat, zero, -⟩ := natDegreeEqQ _ _ _ X 2 two_ne_zero even_two
  refine (powIdentity_6 _ _ _ Y b η hb).1 2 (toLexInProof (Fin g) 2) (fun l => valuationIdentity_18 2 X.Ω l ∘ φ.real) i₀
    (realGt hφ rat) (fun x => zero (φ.real x)) ?_
  exact realIff_2.2 (h.2 2 _ _ rat)

end ComputableCondition_5

theorem computableCondition : RealConditionCondition → AddSubgroupActionCondition → EvenValuationIdentityCondition → IndexAddSubgroupCondition → ComputableCondition_5 := by
  intro ex un natDegreeEqQ powIdentity_6 g k Γ X g' k' Y φ b hφ
  exact ⟨ComputableCondition_5.realIff ex un hφ, fun i₀ hb η => ComputableCondition_5.realIff_3 natDegreeEqQ powIdentity_6 hφ i₀ hb η⟩

end ExplicitAbelianVarieties.ThetaHeights
