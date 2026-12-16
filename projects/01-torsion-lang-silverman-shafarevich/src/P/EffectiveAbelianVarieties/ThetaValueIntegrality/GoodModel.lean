import P.EffectiveAbelianVarieties.ThetaValueIntegrality.NumberFieldCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.GoodIsAlgebraicNe
import P.EffectiveAbelianVarieties.EtaleCoordinates.LawIsLocalRing
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ComapSubmodule
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ProperSmooth
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.ContInfinitePlace
import P.EffectiveAbelianVarieties.ThetaValueHeights.ContRetract
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.GeneratesInProofMono
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.CoverLaw
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.GeometricallyConnected

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory

theorem goodModel : NumberFieldCondition_29 := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => powOneAlgebraMap K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) := goodIsAlgebraicNe hr lawIsLocalRing lawAlgebraMap properSmooth
    (basisSuccPredEqOfPos hr.two_le) (contRetract hr.two_le) contInfinitePlace
    (contNeZero hr.two_le) coverLaw K A w
  obtain ⟨E⟩ : Nonempty (RankMatrixCondition w) := (AllData.isMaximalIdeal w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, geometricallyConnected φ, ⟨φ⟩⟩

end ExplicitAbelianVarieties
