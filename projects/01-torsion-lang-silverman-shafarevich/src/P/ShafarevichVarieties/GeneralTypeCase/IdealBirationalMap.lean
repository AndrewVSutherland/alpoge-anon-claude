import P.ShafarevichVarieties.GeneralTypeCase.ArithmeticPointsLogHeightData
import P.ShafarevichVarieties.GeneralTypeCase.EvalEqFderiv
import P.ShafarevichVarieties.GeneralTypeCase.PowMemIdeal

noncomputable section

open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.BirationalCase ProjectiveVarieties.FieldCase ProjectiveVarieties.GeneralTypeCase UniformBoundedness.ReductionModP.J

namespace ProjectiveVarieties.G

theorem idealBirationalMap : EffectiveChartAtData → IdealBirationalCondition := by
  intro _ N K _ 𝓘 T h
  classical
  have ex : ∀ J : Ideal (AddSubmonoidSubmoduleCarrier N K), ∃ J', (∃ I ∈ 𝓘, Birational K I J) → J' ∈ 𝓘 ∧ Birational K J' J := fun J => by
    by_cases q : ∃ I ∈ 𝓘, Birational K I J
    · exact q.imp fun _ k _ => k
    · exact ⟨J, fun k => (q k).elim⟩
  choose c hc using ex
  refine ⟨T.image c, Finset.card_image_le, fun I m => ?_⟩
  obtain ⟨J, t, b⟩ := h I m
  obtain ⟨k, R₂, _, _, y, y', g, g'⟩ := hc J ⟨I, m, b⟩
  obtain ⟨R, _, _, x, x', f, f'⟩ := b
  obtain ⟨φ⟩ := B.LatticeSubmoduleCondition_2.topEqAlg f' g'
  rw [AdjoinMapCompAevalTheory.powMemIdeal] at f g
  exact ⟨c J, Finset.mem_image_of_mem c t, k, R₂, _, _, _, y, AdjoinMapCompAevalTheory.valuationStrictBound φ f, g⟩

end ProjectiveVarieties.G
