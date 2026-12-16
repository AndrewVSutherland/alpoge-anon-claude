import P.EffectiveAbelianVarieties.ThetaNullHeights.ArithmeticAbelianHeights

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open ThetaCharacteristics.K ExplicitAbelianVarieties Matrix Complex MvPolynomial Arithmetic.AbelianHeights EquivPermCondition_5

theorem hevenNe : EquivPermCondition_5 := by
  intro g M hM h₄ T
  obtain ⟨s, l, hs, heven⟩ := existsPhaseSym T hM.ne' h₄
  have h₂ : 2 ∣ M := dvd_trans (by norm_num) h₄
  let f : EvenCarrier g M → EvenCarrier g M := fun e =>
    ⟨s.map e.1, (evenIff hM h₂ _).2 (heven _ ((evenIff hM h₂ _).1 e.2))⟩
  have hinj : Function.Injective s.map := Finite.injective_iff_surjective.2 s.surjective
  have hf : Function.Bijective f :=
    Finite.injective_iff_bijective.1 fun e e' k => Subtype.ext (hinj (congrArg Subtype.val k))
  refine ⟨s, Equiv.ofBijective f hf, fun e => rfl, fun Ω W κ mvPowerSeriesPderiv hW h => ?_⟩
  obtain ⟨A, hdetImpl, hA⟩ := h.2.1
  exact ⟨A, hdetImpl, funext fun b => by rw [Pi.smul_apply, smul_eq_mul]; exact nullIdentity_3 hs h mvPowerSeriesPderiv hW b,
    fun e j => prodCexpEqPhase hs h mvPowerSeriesPderiv hW hA e j,
    fun c P => evalCexpIdentity mvPowerSeriesPderiv hW c (s.map c.1, s.map c.2) A _ (prodCexpEqPhase_2 hs h mvPowerSeriesPderiv hW hA c) P⟩

end Arithmetic.AbelianHeights.ThetaNullHeight
