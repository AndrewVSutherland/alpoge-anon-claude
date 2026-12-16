module
public import P.ThetaIntegralModels.JacobianMinorPatches.LinearOrderChartCondition
public import P.ThetaIntegralModels.JacobianMinorPatches.SubmonoidIsLocalizationCondition
public import P.ThetaIntegralModels.JacobianMinorPatches.AlgebraMapCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

structure GenData (F : OpenFrameMemberRedData R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K] where
  base : Fin g → F.carrierInProof_4
  denCoord : DerivDerivationVolumeMinorData B F.carrierInProof_4 g F.coord
  deriv_eq : ∀ j f, denCoord.deriv j f = F.deriv j f
  hDenCoordIdentity_2 : denCoord.carrierInProof_2 = F.carrierInProof_2
  matrixIdentity_147 : denCoord.volume = F.volume
  evalIdentity_15 : ∀ E, denCoord.minor E = algebraMap R B (F.minor E)
  isUnitDenCoord : IsUnit (denCoord.minor base)
  injective : Function.Injective (algebraMap B K)
  smooth : ∀ c, Algebra.Smooth B (chartImpl B F.coord c)
  faithful : ∀ c, denCoord.ChartDerivCondition c
  submoduleIdentity : MvPolynomialAevalCondition_11 B F.coord
  evalEqZero_6 : ∀ (T : Type) [CommRing T] [Algebra B T] (q m : ℕ), F.order ≤ m →
    LinearMapMulLeftCondition (idealMvPolynomial_18 B T F.coord) q m
  rank_le : Module.rank B (iteratedPreimage B F.coord F.order) ≤ (F.rank + 1 : ℕ)
  form : F.SubfieldWittVectorCondition → iteratedPreimage B F.coord (F.order + 2) →ₗ[B] B
  hFormEqAlgebraMap : ∀ l γ, form l ⟨depInProof_12 F.coord γ, depMemIteratedPreimage _ _ _⟩ =
    algebraMap R B (F.mvPolynomialIteratedPreimage l γ)
  hIteratedPreimageEqForm : ∃ s : F.SubfieldWittVectorCondition → iteratedPreimage B F.coord (F.order + 2), ∀ t, t = ∑ l, form l t • s l
  independent : ∀ (A : Type) [Field A] (x : B →+* A), (F.supportLeLog : A) ≠ 0 →
    ∃ β : Fin F.rank → Fin F.order → F.carrierInProof_3,
      LinearIndependent A fun b (l : (Fin g → F.carrierInProof_4) × Fin g × F.SubfieldWittVectorCondition) => x (form l.2.2
        ⟨_, denCoord.fieldMemIteratedPreimage F.valueNeZero_16 l.1 l.2.1 F.origin
          (depMemIteratedPreimage _ F.coord (β b))⟩)
  exists_point : ∀ (A : Type) [Field A] (x : B →+* A),
    ∃ e : chartImpl B F.coord F.origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  formallySmoothInProof_2 : Algebra.FormallySmooth ℤ B
  formallySmoothBase : Algebra.FormallySmooth R B
  partDerivative : ∀ f, PartDerivationExpandOnFunData ℤ (fun i => algebraMap R B (F.frame f i))
    (algebraMap R B (F.jacobian f))

variable (F : OpenFrameMemberRedData R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
  [CommRing T] [Algebra B T]

abbrev OrderCoordCarrier : Type := BaseRedAlgebraMapOnFunData g F.order (F.order + 2) F.carrierInProof_3 B (submoduleLeSum B F.coord) T
  (T ⊗[B] submoduleLeSum B F.coord)

abbrev OriginOrderCondition : Prop := IsSmoothIsSaturatedCondition B T F.valueNeZero_16 F.origin F.order

abbrev coordInProof_4 : F.carrierInProof_3 → (T ⊗[B] submoduleLeSum B F.coord)ˣ :=
  unitsTensorProduct B T F.valueNeZero_16 F.origin

abbrev iteratedPreimageCoord (m : ℕ) : T ⊗[B] iteratedPreimage B F.coord m →ₗ[T] T ⊗[B] submoduleLeSum B F.coord :=
  (iteratedPreimage_2 B F.coord F.origin m).baseChange T

variable {F B T}

abbrev OrderCarrier (𝒟 : OrderCoordCarrier F B T) : Type :=
  𝒟.FuncFormFormsOnFunData (Fin F.order → F.carrierInProof_3) ((Fin g → F.carrierInProof_4) × Fin g × F.SubfieldWittVectorCondition)

namespace GenData

variable (π : GenData F B)

def expBound (i : Fin g) : B := arithmeticAbelianHeights_10 (π.denCoord.minor π.base) i

def aevalEqZero_4 (E : Fin g → F.carrierInProof_4) (j i : Fin g) : B :=
  π.denCoord.minor (Function.update E j (π.base i)) * π.expBound i

def BaseAlgebraMapCondition (𝒟 : OrderCoordCarrier F B T) : Prop :=
  𝒟.base = algebraMap B T ∧ (∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v) ∧
    𝒟.liftedAlgebraHsurj = subalgebraInProof_24 B (valInvSubtype B F.valueNeZero_16 F.origin) ∧
    𝒟.chartImpl = subalgebraInProof_24 T (coordInProof_4 F B T) ∧
    (∀ c, 𝒟.pole c = ((coordInProof_4 F B T c)⁻¹ : (T ⊗[B] submoduleLeSum B F.coord)ˣ)) ∧
    𝒟.origin = F.origin ∧ ∀ i (v : submoduleLeSum B F.coord),
      algebraMap B K (π.expBound i) * (𝒟.derivationInProof_7 i v : K) = π.denCoord.field π.base i v

def FuncCoordCondition {𝒟 : OrderCoordCarrier F B T} (μ : OrderCarrier 𝒟) : Prop :=
  (∀ β, (μ.func β : T ⊗[B] submoduleLeSum B F.coord) = ∏ i, (coordInProof_4 F B T (β i) : T ⊗[B] _)) ∧
    ∀ E j l (ω : 𝒟.formsImpl) (t : T ⊗[B] iteratedPreimage B F.coord (F.order + 2)),
      algebraMap B T (π.denCoord.minor π.base) • iteratedPreimageCoord F B T _ t =
        ∑ i, algebraMap B T (π.aevalEqZero_4 E j i) • (ω : Fin g → T ⊗[B] submoduleLeSum B F.coord) i →
      μ.form (E, j, l) ω = algebraTensorModuleRid B T (π.form l) t

end GenData

def ScaleAlgebraMapCondition_2 {𝒟 : OrderCoordCarrier F B T} (Γ : 𝒟.DegreeAlgebraMapMemAlgebraMapOnFun) : Prop :=
  (∀ (d : ℤ) b, b ∈ Γ.integerInProof_6 d ↔ F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b) ∧
    ∀ (d : ℤ) (v : submoduleLeSum B F.coord), v ∈ Γ.degree d ↔ F.scale v = 2 ^ d * (v : K)

variable (F) in
def integerNatural (i : Fin g) : ℤ :=
  if (i : ℕ) = 0 then F.integerInProof_2 + (g - 1 : ℤ) * F.naturalInProof_5 else -F.naturalInProof_5

end Arithmetic.AbelianHeights.MinorPatches
