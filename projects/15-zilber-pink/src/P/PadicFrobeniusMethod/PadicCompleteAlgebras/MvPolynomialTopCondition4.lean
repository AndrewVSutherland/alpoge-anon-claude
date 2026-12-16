import P.PadicFrobeniusMethod.PadicCompleteAlgebras.SubsemiringDepAevalIffCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ConstantCoeffPowerSeries
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix MvPowerSeries PadicFrobenius
open Lie (IsUnitCondition)
def MvPolynomialTopCondition_120 : Prop := ConstantCoeffCondition_2 (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : HasDerivAtCondition _ m R) (a' : HasDerivAtCondition _ m R') (U V : PadEtaleLamMvPolynomialMvPowerData p e.W m) N
  (I : subringInProof_21 p e.H e.μ e.toRingHomSubtype (4 * N + 1) a U) (I' : subringInProof_21 p e.H e.μ e.toRingHomSubtype (4 * N + 1) a V) π, ∀ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* SubmoduleSystemMatrixCondition 1 e.W) (F : V.S →+* r.O), a.SubringLamCondition p e.H e.μ ⊤ → a'.SubringLamCondition p e.H e.μ ⊤ → a'.subringInProof_5 p → I.SubalgebraAbsoluteValueCondition I' π →
    IsUnitCondition e.H.L g → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ g → (∀ d, MvPowerSeriesLiftCondition e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → repEqZero p e.H a' I'.c.φ y G' →
    CommuteIsHomogeneousCondition I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → baseVarInProof r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      submoduleInProof_12 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
end PureShimura.PadicEtaleCharts
