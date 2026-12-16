module
public import P.ThetaIntegralModels.JacobianMinorPatches.IntegerNatural

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {B T B' T' : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']

def CoordOnFunCondition (π : GenData F B) (π' : GenData F B') {𝒟 : OrderCoordCarrier F B T}
    {onBaseInProof : OrderCoordCarrier F B' T'} (φ : 𝒟.OnBaseAlgebraMapRedOnFunData onBaseInProof) : Prop :=
  (∀ v : submoduleLeSum B F.coord, (φ.hMap_67 v : K) = v) ∧
    (∀ t (v : submoduleLeSum B F.coord), φ.onFun (t ⊗ₜ v) = φ.mvPolynomialInProof_36 t ⊗ₜ φ.hMap_67 v) ∧ ∀ b i,
      algebraMap B' T' (π'.expBound b * φ.onBase (π.denCoord.minor π.base)) * φ.matrix b i =
        algebraMap B' T' (φ.onBase (π.aevalEqZero_4 π'.base b i))

def ArithmeticAbelianHeightsCondition_108 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : GenData F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : GenData F B') (𝒟 : OrderCoordCarrier F B T) (onBaseInProof : OrderCoordCarrier F B' T')
    (β : B →ₐ[R] B') (j : T →+* T'), (∀ b, algebraMap B' K (β b) = algebraMap B K b) →
    (∀ b, j (algebraMap B T b) = algebraMap B' T' (β b)) → π.BaseAlgebraMapCondition 𝒟 → π'.BaseAlgebraMapCondition onBaseInProof →
      ∃ φ : 𝒟.OnBaseAlgebraMapRedOnFunData onBaseInProof, φ.onBase = β ∧ φ.mvPolynomialInProof_36 = j ∧ CoordOnFunCondition π π' φ

def ArithmeticAbelianHeightsCondition_370 : Prop := InjectiveAlgebraMapCondition_2 → AlgebraMapCondition_24 → ChartAdjoinCondition → ArithmeticAbelianHeightsCondition_108

def ArithmeticAbelianHeightsCondition_161 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : GenData F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : GenData F B') (𝒟 : OrderCoordCarrier F B T) (onBaseInProof : OrderCoordCarrier F B' T')
    (μ : OrderCarrier 𝒟) (μ' : OrderCarrier onBaseInProof) (φ : 𝒟.OnBaseAlgebraMapRedOnFunData onBaseInProof), OriginOrderCondition F B T →
    π.BaseAlgebraMapCondition 𝒟 → π'.BaseAlgebraMapCondition onBaseInProof → π.FuncCoordCondition μ → π'.FuncCoordCondition μ' →
    (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) → CoordOnFunCondition π π' φ →
      μ.OnFunFuncCondition μ' φ.toOnFunMatrixMatrixOnFunData 1 1

def ArithmeticAbelianHeightsCondition_325 : Prop := InjectiveAlgebraMapCondition_2 → ArithmeticAbelianHeightsCondition_161

def ArithmeticAbelianHeightsCondition_112 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
    (π : GenData F B)
    (B' T' : Type) [CommRing B'] [Algebra R B'] [Algebra B' K] [CommRing T'] [Algebra B' T']
    (π' : GenData F B') (𝒟 : OrderCoordCarrier F B T) (onBaseInProof : OrderCoordCarrier F B' T')
    (φ : 𝒟.OnBaseAlgebraMapRedOnFunData onBaseInProof), 0 < g → (∀ r, φ.onBase (algebraMap R B r) = algebraMap R B' r) →
    CoordOnFunCondition π π' φ → φ.matrix.det = 1

def ArithmeticAbelianHeightsCondition_254 : Prop := InjectiveAlgebraMapCondition_2 → ArithmeticAbelianHeightsCondition_112

def ScaleAlgebraMapCondition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : GenData F B),
    (∀ E, F.scale (algebraMap R K (F.minor E)) =
      2 ^ (F.integerInProof_2 + g * F.naturalInProof_5) * algebraMap R K (F.minor E)) ∧
    ∀ E j f, F.scale (π.denCoord.field E j f) =
      2 ^ (F.integerInProof_2 + (g - 1) * F.naturalInProof_5) * π.denCoord.field E j (F.scale f)

def CharZeroIsLocalizationCondition_3 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : OpenFrameMemberRedData R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h →
    AddSubgroup.closure
      (⋃ d : ℤ, {b : B | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b}) = ⊤ ∧
    AddSubgroup.closure (⋃ d : ℤ, {v : submoduleLeSum B F.coord | F.scale v = 2 ^ d * (v : K)}) = ⊤ ∧
    ∀ c (v : submoduleLeSum B F.coord), (v : K) ∈ chartImpl B F.coord c → v ∈ AddSubgroup.closure
      ((⋃ d : ℤ, {v : submoduleLeSum B F.coord | F.scale v = 2 ^ d * (v : K)}) ∩
        {v | (v : K) ∈ chartImpl B F.coord c})

def CharZeroIsLocalizationCondition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : OpenFrameMemberRedData R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : GenData F B) (𝒟 : OrderCoordCarrier F B T)
    (h : R) [IsLocalization.Away h B] (e : ℕ),
    F.scale (algebraMap R K h) = 2 ^ e * algebraMap R K h → π.BaseAlgebraMapCondition 𝒟 →
      ∃ Γ : 𝒟.DegreeAlgebraMapMemAlgebraMapOnFun, ScaleAlgebraMapCondition_2 Γ

theorem coordOrigin (h₁ : CharZeroIsLocalizationCondition_3) (h₂ : CharZeroInjectiveCondition) (h₃ : ChartAdjoinCondition) :
    CharZeroIsLocalizationCondition := by
  intro R K _ _ _ _ g F B T _ _ _ _ _ _ π 𝒟 h _ e he hs
  obtain ⟨g₁, g₂, g₃⟩ := h₁ R K g F B h e he
  have hc := (h₃ B K _ F.coord F.valueNeZero_16 F.origin).1
  refine ⟨⟨fun d => {b | F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b},
    fun d => {v | F.scale v = 2 ^ d * (v : K)}, fun _ _ hb => hb, g₁, g₂, fun c v hvImpl => ?_,
    h₂ _ K (submoduleLeSum B F.coord).val.toRingHom F.scale Subtype.val_injective g₂⟩,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  rw [hs.2.2.1] at hvImpl ⊢
  exact AddSubgroup.closure_mono (Set.inter_subset_inter_right _ fun w hw => (hc c w).2 hw)
    (g₃ c v ((hc c v).1 hvImpl))

def CoordScaleCondition {𝒟 : OrderCoordCarrier F B T} (t : Tˣ) (φ : 𝒟.OnFunMatrixMatrixOnFunData 𝒟) : Prop :=
  (∀ (d : ℤ) (r : T) (v : submoduleLeSum B F.coord), F.scale v = 2 ^ d * (v : K) →
    φ.onFun (r ⊗ₜ v) = (((t ^ d : Tˣ) : T) * φ.mvPolynomialInProof_36 r) ⊗ₜ v) ∧
    φ.matrix = Matrix.diagonal fun i => ((t ^ (-integerNatural F i) : Tˣ) : T)

def CharZeroIsLocalizationCondition_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] (g : ℕ)
    (F : OpenFrameMemberRedData R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : GenData F B) (𝒟 : OrderCoordCarrier F B T)
    (h : R) [IsLocalization.Away h B] (Γ : 𝒟.DegreeAlgebraMapMemAlgebraMapOnFun) (t : Tˣ) (σ : T →+* T),
    π.BaseAlgebraMapCondition 𝒟 → ScaleAlgebraMapCondition_2 Γ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap B T (algebraMap R B r)) = (t : T) ^ d * algebraMap B T (algebraMap R B r)) →
      ∃ φ : 𝒟.OnFunMatrixMatrixOnFunData 𝒟, φ.mvPolynomialInProof_36 = σ ∧ CoordScaleCondition t φ

def ArithmeticAbelianHeightsCondition_390 : Prop := ScaleAlgebraMapCondition → AlgebraMapCondition_24 → CharZeroIsLocalizationCondition_2

def OrderCarrierCondition : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : OpenFrameMemberRedData R K g)
    (B T : Type) [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] [CommRing T]
    [Algebra B T] (π : GenData F B) (𝒟 : OrderCoordCarrier F B T) (μ : OrderCarrier 𝒟) (t : Tˣ)
    (φ : 𝒟.OnFunMatrixMatrixOnFunData 𝒟), 0 < g → OriginOrderCondition F B T → π.BaseAlgebraMapCondition 𝒟 → π.FuncCoordCondition μ →
    (∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      φ.mvPolynomialInProof_36 (algebraMap B T (algebraMap R B r)) =
        (t : T) ^ d * algebraMap B T (algebraMap R B r)) → CoordScaleCondition t φ →
      μ.OnFunFuncCondition μ φ 1 ((t ^ (F.monicConditionFactorial + F.integerInProof_2 + (g - 1 : ℤ) * F.naturalInProof_5) :
        Tˣ) : T) ∧ φ.matrix.det = ((t ^ (-F.integerInProof_2 : ℤ) : Tˣ) : T)

def ArithmeticAbelianHeightsCondition_337 : Prop := ScaleAlgebraMapCondition → OrderCarrierCondition

end Arithmetic.AbelianHeights.MinorPatches
