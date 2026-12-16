import P.ShafarevichVarieties.HypersurfaceFiniteness.CompactnessRegSpecialise
import P.ShafarevichVarieties.LocalTrivialisations.Submodule

namespace ProjectiveVarieties

theorem nNeValuation : TorsionImpl := fun a ha => (compactnessRegSpecialise ha (submoduleInProof_194 a ha)).1

theorem projectiveVarietiesSzpiroCondition : SzpiroCondition := nNeValuation 1 one_pos

theorem submoduleInProof_496 (a : ℕ) (ha : 0 < a) : MvPolynomialIdealCondition_3 a 0 := (compactnessRegSpecialise ha (submoduleInProof_194 a ha)).2

end ProjectiveVarieties
