import P.SiegelModularVarieties.PureShimuraAssembly.TopLie

theorem PureShimuraProof.elimInProof_109 (h : DedekindZetaIsArithFrobAtTheory_2.KeepCondition) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.ContainsSpecialLinearCondition S := PureShimuraProof.topSubgroupTop ⟨h.valuationSubringValuation, h.ch⟩ S
theorem PureShimuraProof.evalMemMul (h : DedekindZetaIsArithFrobAtTheory_2.KeepCondition) : ∃ S, PureShimura.ContainsSpecialLinearCondition S :=
  Nonempty.elim (PureShimuraProof.subgroupSubalgebraSubring ⟨h.valuationSubringValuation, h.ch⟩) fun S => ⟨S, PureShimuraProof.elimInProof_109 h S⟩
