import P.PureShimuraBounds.CanonicalModels.ExplicitConstantsFormCondition
import P.PureShimuraVarieties.PolydiscPointCounting.SubringMonomialBase

theorem PureShimuraBounds.J.subringMonomial (lv : PureShimura.F.CanonicalHeightsImpl) {F : ℕ → ℕ} (h : CanonicalModels.ModelSpecCondition_3 F) : AppendBijTheory.ValCondition_3 F := fun D R s => ⟨(h D R s).1, fun B b M m l p q =>
  let ⟨w, r, η, a, c, d, e⟩ := (h D R s).2 B b M m l p q
  ⟨w, r, η, a, c, ⟨d.1.2.2.2.1, PureShimuraBounds.AppendBijTheory.mvPolynomialSubmodule_6 lv d.1⟩, e⟩⟩
