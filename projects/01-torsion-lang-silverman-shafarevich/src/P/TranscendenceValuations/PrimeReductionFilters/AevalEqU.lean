import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.PrimeReductionFilters.MonMkQ
import P.TranscendenceValuations.PrimeReductionFilters.ValRevRev

set_option autoImplicit false
namespace UniformBounds
theorem aevalEqU : CharZeroIsAlgClosedCondition := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c E V K ρ J fVImpl r hJBound_3 MvPolynomialCardCondition_5 ch cl ld
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨h2, h3, h4, h5, h6Impl⟩ := subgroupRingAut.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((UniformBoundedness.ReductionModP.J.differentialEqAevalAeval f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨F, n, a, b⟩ := subgroupRingAut.aevalEqU c.lin h2 h3 (fun a => D (.inl a)) h4 h5 h6Impl fVImpl r hJBound_3 MvPolynomialCardCondition_5 ch cl ((subgroupRingAut.lead c.lin).1 ld)
  exact ⟨F, n, a, fun i => ⟨(b i).1, (b i).2.1, (b i).2.2.1, ⟨(b i).2.2.2.1.1, (subgroupRingAut.lead c.lin).2 (b i).2.2.2.1.2⟩, (b i).2.2.2.2⟩⟩
end UniformBounds
