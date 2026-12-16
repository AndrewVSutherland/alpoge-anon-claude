module

public import P.ThetaNullHeights.PDerivationLifts.InfiniteConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [Infinite k] {𝒮 : UltrafilterTendstoTendstoCharZero k}
  (𝒜 : GenIndexLocRedData 𝒮)

private theorem resIdentity_48 (hu : PrimeCharPCondition_136) (hvImpl : PrimeCharPCondition_17)
    {a : 𝒜.Index} {Pa : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord (𝒜.Loc a)}
    {P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒜.Gen} (ha : (𝒜.loc a).FrameDimCondition_5 p Pa)
    (hP : 𝒜.gen.FrameDimCondition_5 p P) (l : 𝒮.RankFuncCarrier) (f : 𝒮.Frame) :
    map (𝒜.res a).mvPolynomialInProof_36 (Pa l f) = P l f := by
  have : Nontrivial (𝒜.Loc a) := (𝒜.res a).mvPolynomialInProof_36.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  have : CharP 𝒜.gen.Total p := charP_of_injective_algebraMap 𝒜.gen.subgroupGtArithmeticAction.injective p
  obtain ⟨hGen_5, frameDim, ϖ, hAddStrictBound_2, hϖ, hPa⟩ := ha
  have hbase : 𝒜.gen.subgroupGtArithmeticAction.base.comp (𝒜.res a).onBase =
      (𝒜.res a).mvPolynomialInProof_36.comp (𝒜.loc a).subgroupGtArithmeticAction.base :=
    RingHom.ext (𝒜.res a).toOnBaseAlgebraMapRedOnFunData.baseIdentity_2
  rw [hu p k 𝒮 𝒜.Gen 𝒜.gen P l f (map (𝒜.res a).mvPolynomialInProof_36 (Pa l f)) 1 hP (𝒜.isUnitGen f)
    fun δ formsInProof_11 hδ valuationAlgebraMap_7 => ?_, C_1, one_mul]
  have := hvImpl p 𝒮.dim 𝒮.order 𝒮.maxMaxCandidateOrder 𝒮.rank 𝒮.EtaleCoordinates (𝒜.loc a).carrierInProof_5 (𝒜.loc a).Lift
    (𝒜.Loc a) (𝒜.loc a).Total 𝒜.gen.carrierInProof_5 𝒜.gen.Lift 𝒜.Gen 𝒜.gen.Total 𝒮.Func 𝒮.SubfieldWittVectorCondition
    𝒮.Coord (𝒜.loc a).subgroupGtArithmeticAction 𝒜.gen.subgroupGtArithmeticAction (𝒜.res a).toOnFunMatrixMatrixOnFunData (𝒜.loc a).funcDualNumber 𝒜.gen.funcDualNumber 1 1
    _ _ ((𝒜.loc a).partDerivative f) hGen_5 (frameDim f) (ϖ f) (fun b => δ ((𝒜.res a).onBase b)) formsInProof_11 l.1 l.2
    𝒜.gen.formForms (𝒜.res a).compatible hAddStrictBound_2 (hϖ f) (hbase ▸ hδ.comp (𝒜.res a).onBase)
    (valuationAlgebraMap_7.comapSubmodule (𝒜.res a).toOnBaseAlgebraMapRedOnFunData)
  simp only [(𝒜.res a).hOnBaseEqAlgebraMap, (𝒜.res a).hMatrixEqAlgebraMap, (𝒜.loc a).hBaseEqCoord,
    (𝒜.res a).hMvPolynomialEqCoord, one_pow, one_mul] at this
  rw [eval_map, hPa, this, one_mul]

theorem genGen : AbcRelativeFixedDegreeCondition := by
  intro he hu hvImpl p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := he p k 𝒮 𝒜.Gen 𝒜.gen
  have hloc : ∀ a, ∃ Pa, (𝒜.loc a).FrameDimCondition_5 p Pa := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).mvPolynomialInProof_36.domain_nontrivial
    he p k 𝒮 _ (𝒜.loc a)
  choose Pa ha using hloc
  have hmapImpl a := resIdentity_48 𝒜 hu hvImpl (ha a) hP
  have hrange l f : P l f ∈ Set.range (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => 𝒜.univLeAdd z fun a => by
      rw [← hmapImpl a l f] at hz
      obtain ⟨w, -, hw⟩ := coe_coeffs_map _ _ hz
      exact ⟨w, hw⟩
  choose Q hQ using hrange
  refine ⟨Q, by simpa only [hQ] using hP, fun a => ?_⟩
  have hcomp : (𝒜.res a).mvPolynomialInProof_36.comp ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) = 𝒜.gen.coord :=
    RingHom.ext (𝒜.res a).hMvPolynomialEqCoord
  have hQa l f : map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (Q l f) = Pa a l f :=
    map_injective _ (𝒜.res a).injectiveMvPolynomial_2 (by rw [map_map, hcomp, hQ, hmapImpl])
  simpa only [hQa] using ha a

end Arithmetic.AbelianHeights.PDerivationLifts
