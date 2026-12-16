module
public import P.ThetaIntegralModels.JacobianMinorPatches.IntegerNatural

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

def OpenDenCondition_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (i : F.Open) (E : Fin g → F.carrierInProof_4) (h : R), h ≠ 0 → F.den i * F.minor E ∣ h →
      ∃ π : GenData F (localizationAwayMap K h), π.base = E

def ArithmeticAbelianHeightsCondition_219 : Prop :=
  InjectiveAlgebraMapCondition → SubmonoidIsLocalizationCondition → SubmonoidIsLocalizationCondition_3 → SubmonoidIsLocalizationCondition_4 → SubmonoidIsLocalizationCondition_5 →
    SubmonoidIsLocalizationCondition_7 → SubmonoidIsLocalizationCondition_6 → LinearOrderIdealCondition → OpenDenCondition_2

def OpenRedCondition_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (k : Type) [Field k] (ρ : F.NumberFieldFinrankCondition k) (i : F.Open) (h : R) (L : Type) [Field L]
    [Algebra ρ.Red L] [IsFractionRing ρ.Red L] [Algebra (localizationAwayMap K h) L], h ≠ 0 → F.den i ∣ h →
    (∀ r, algebraMap (localizationAwayMap K h) L (algebraMap R _ r) = algebraMap ρ.Red L (ρ.red r)) →
      ChartMembershipChartCondition (localizationAwayMap K h) L F.coord

def ArithmeticAbelianHeightsCondition_305 : Prop := InjectiveAlgebraMapCondition → SubmonoidIsLocalizationCondition → OpenRedCondition_2

def OpenDenCondition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (i : F.Open), ∃ m : ℕ, F.den i ^ m ∈ Ideal.span (Set.range F.minor)

def ArithmeticAbelianHeightsCondition_259 : Prop := InjectiveAlgebraMapCondition → OpenDenCondition

def RedIsFractionRingCondition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (k : Type) [Field k] (ρ : F.NumberFieldFinrankCondition k) (L : Type) [Field L] [Algebra ρ.Red L]
    [IsFractionRing ρ.Red L] (z : L), (∀ i E, ρ.red (F.minor E) ≠ 0 → ∃ (n : ℕ) (w : ρ.Red),
      algebraMap ρ.Red L (ρ.red (F.den i * F.minor E)) ^ n * z = algebraMap ρ.Red L w) →
      ∃ w, algebraMap ρ.Red L w = z

def ArithmeticAbelianHeightsCondition_232 : Prop := OpenDenCondition → RedIsFractionRingCondition

def ArithmeticAbelianHeightsCondition_411 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : GenData F B), OriginOrderCondition F B T → ∃ 𝒟 : OrderCoordCarrier F B T, π.BaseAlgebraMapCondition 𝒟

def ArithmeticAbelianHeightsCondition_374 : Prop :=
  ChartAdjoinCondition → ArithmeticAbelianHeightsCondition_179 → IsUnitMinorCondition → IsPushoutLinearOrderCondition → ArithmeticAbelianHeightsCondition_411

def OrderCarrierCondition_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : GenData F B) (𝒟 : OrderCoordCarrier F B T), OriginOrderCondition F B T → π.BaseAlgebraMapCondition 𝒟 →
      ∃ μ : OrderCarrier 𝒟, π.FuncCoordCondition μ

def OrderCarrierArithmeticCondition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : GenData F B) (𝒟 : OrderCoordCarrier F B T) (μ : OrderCarrier 𝒟), OriginOrderCondition F B T →
    π.BaseAlgebraMapCondition 𝒟 → π.FuncCoordCondition μ → μ.ArithmeticCondition

def ArithmeticAbelianHeightsCondition_308 : Prop := InjectiveAlgebraMapCondition_2 → OrderCarrierArithmeticCondition

def IteratedPreimageCoordCondition_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : GenData F B) (𝒟 : OrderCoordCarrier F B T) (μ : OrderCarrier 𝒟),
    π.BaseAlgebraMapCondition 𝒟 → π.FuncCoordCondition μ → ∀ (s : iteratedPreimage B F.coord F.order)
      (z : 𝒟.specialisesLeLogHeight F.order), (z : T ⊗[B] submoduleLeSum B F.coord) =
        (1 : T) ⊗ₜ[B] iteratedPreimage_2 B F.coord F.origin F.order s → ∀ E j l,
      μ.form (E, j, l) (𝒟.formsInProof z) = algebraMap B T (π.form l
        ⟨_, π.denCoord.fieldMemIteratedPreimage F.valueNeZero_16 E j F.origin s.2⟩)

def ArithmeticAbelianHeightsCondition_269 : Prop := InjectiveAlgebraMapCondition_2 → IteratedPreimageCoordCondition_2

def RankConditionInProof : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : GenData F B) (𝒟 : OrderCoordCarrier F B T) (μ : OrderCarrier 𝒟), OriginOrderCondition F B T →
    π.BaseAlgebraMapCondition 𝒟 → π.FuncCoordCondition μ → μ.IsAlgClosedPrimeCondition F.rank

def RankConditionCondition_3 : Prop := IteratedPreimageCoordCondition_2 → RankConditionInProof

def OrderCarrierCondition_3 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : GenData F B) (𝒟 : OrderCoordCarrier F B T) (μ : OrderCarrier 𝒟), OriginOrderCondition F B T →
    π.BaseAlgebraMapCondition 𝒟 → π.FuncCoordCondition μ → ∀ (A : Type) [Field A] (x : T →+* A),
      (F.supportLeLog : A) ≠ 0 → (∃ e : 𝒟.chartImpl 𝒟.origin →+* A, ∀ w, e (algebraMap _ _ w) = x w) ∧
        ∃ β : Fin F.rank → Fin F.order → F.carrierInProof_3,
          LinearIndependent A fun b => μ.finrankEqLogHeight x (𝒟.formsInProof (μ.func (β b)))

def ArithmeticAbelianHeightsCondition_342 : Prop := IteratedPreimageCoordCondition_2 → ChartAlgebraMapCondition → OrderCarrierCondition_3

end Arithmetic.AbelianHeights.MinorPatches
