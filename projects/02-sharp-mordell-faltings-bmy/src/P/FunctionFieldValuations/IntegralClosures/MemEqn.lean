import P.FunctionFieldValuations.IntegralClosures.EqnToSubringSubringAevalAevalData

namespace Arithmetic.FunctionFieldValuations
open BivariateRatTheory

theorem memEqn (h : AdjoinIdentityContractData) : ComputableIrreducibleCondition := by
  intro K L _ _ _ _ _ _ W hW f m Q ν b hb hr hN
  have := basicInProof L h hW
  obtain ⟨z, a, G, p, c⟩ := existsAddBoundIdealMembership ν hb hr hN
  exact ⟨⟨f, z, G, p, none⟩, rfl, ⟨c.mem, c.subringLeGen, fun _ e => logHeightLeFinrank_4 ν.tr (basicRat b) (c.genLeDetLog ν.tr e)⟩,
    c.eqn.monic, c.eqn.degree, (c.eqn.ker G).2 dvd_rfl, c.eqn.top,
    fun i j => ⟨subringIffCoeff.1 c.eqn.mem i j, subringIffCoeff.1 c.hmem i j⟩, c.evalIffFilter⟩

end Arithmetic.FunctionFieldValuations
