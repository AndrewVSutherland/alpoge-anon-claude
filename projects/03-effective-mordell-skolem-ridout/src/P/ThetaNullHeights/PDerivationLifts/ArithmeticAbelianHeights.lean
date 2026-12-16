module

public import P.ThetaNullHeights.PDerivationLifts.InfiniteConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

private theorem uEqV_6 {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) :
    u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

private theorem algebraMapIdentity_494 (hJImpl : PrimeCharPCondition_72) (hP : PrimeCharPCondition_88) {p : ℕ}
    [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒮 : UltrafilterTendstoTendstoCharZero k} {𝒜 : GenIndexLocRedData 𝒮}
    {P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red} (hD : 𝒜.GenCoordCondition p P) (l : 𝒮.RankFuncCarrier)
    {A : Type} [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A)
    (hδ : MapAddDepMapMulLeftEqAddData p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c)
    (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)) (f f' : 𝒮.Frame) :
    algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.valueImpl x δ f (P l f)) =
      algebraMap A (Localization.Away c)
        (x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.valueImpl x δ f' (P l f')) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).subgroupGtArithmeticAction.injective p
  have := (𝒜.loc a).formallySmoothBase
  have hyx : y.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) =
      (algebraMap A (Localization.Away c)).comp x := RingHom.ext hy
  obtain ⟨δ', hLe_2, fIdentity⟩ := hJImpl p 𝒮.Base (𝒜.loc a).carrierInProof_5 (Localization.Away c)
    (y.comp (𝒜.loc a).subgroupGtArithmeticAction.base) 1 (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).hBaseEqCoord, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, frameDim, ϖ, hδ₀, hF, hComputable_3⟩ := hD.2 a
  have key := hP p _ _ _ _ _ _ _ _ _ _ _ _ _ (𝒜.loc a).subgroupGtArithmeticAction (𝒜.loc a).funcDualNumber _ _ _ _
    ((𝒜.loc a).partDerivative f) ((𝒜.loc a).partDerivative f') δ₀ (frameDim f) (frameDim f') (ϖ f) (ϖ f') y δ' l.1 l.2
    (𝒜.loc a).formForms hδ₀ (hF f) (hF f') hLe_2
  rw [← hComputable_3, ← hComputable_3, eval₂_map, eval₂_map, hyx] at key
  simp only [(𝒜.loc a).hBaseEqCoord, hy, fIdentity] at key
  simpa only [map_mul, map_pow, UltrafilterTendstoTendstoCharZero.valueImpl, eval₂_comp_left, Function.comp_def] using key

theorem arithmeticAbelianHeights_217 : ArithmeticAbelianHeightsCondition_355 := by
  intro hJImpl hP p _ k _ _ 𝒮 𝒜 P hD l A _ x δ ⟨s, hs, hc⟩ hδ f f'
  refine uEqV_6 hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact algebraMapIdentity_494 hJImpl hP hD l x δ hδ c a y hy f f'

end Arithmetic.AbelianHeights.PDerivationLifts
