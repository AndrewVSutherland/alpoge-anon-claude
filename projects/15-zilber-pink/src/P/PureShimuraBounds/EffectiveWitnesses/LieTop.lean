import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraVarieties.RootsAndWeights.StarLie
import P.PureShimuraVarieties.RootsAndWeights.LieStarRingAut
import P.PureShimuraVarieties.LieLattices.ContainsSpecialLinear
import P.PureShimuraVarieties.LieLattices.ContainsSpecialLinear2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds
open PureShimura Matrix MvPolynomial
open PureShimura.Lie (IntermediateFieldMatrixSubmoduleData FiniteDimensionalStarCondition RankMatrixCondition matrixInProof_65 TwoNegCondition_2 TwoNegCondition)
open PureShimura.Top (dualNumber submoduleInProof_22 KInProof InjInjectivePadicValNatData)
open PureShimura.W (aevalIff_2 matrixInProof_6 IsStarProjectionCondition PrimeMatrixCondition)
open PureShimura.InvariantKernel (matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition MatrixRankEvalDistinctSpanData CardSubMembershipCondition)
abbrev Sc := ℕ → ℕ
abbrev valuationSubringArithmeticAction := ℂ ≃+* ℂ
abbrev ElimZeroCondition (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def SubmoduleCompletionCondition_14 (X : Sc → Prop) : Prop := ∀ F, submoduleCompletion F → X (casesZero F)

section
variable (R : ℕ) {n : ℕ}
def submoduleInProof_32 {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, IsAlgebraicSubringCondition R (x i)
def subringInProof_5 {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, IsAlgebraicSubringCondition R (M i j)
def submoduleInProof_25 (L : LieLattice n) : Prop := ContainsSpecialLinearImpl R ∧ MatrixDerivationCondition L R
def SubringCoeffCondition (U : CoeffConstantZeroCondition n) : Prop := U ≤ Submodule.span ℚ {x ∈ U | submoduleInProof_32 R x}
def SubringMonoCondition (E : dualNumber) : Prop := E ≤ IntermediateField.adjoin ℚ {z ∈ E | IsAlgebraicSubringCondition R z}
def submoduleAddSubmonoid {L : LieLattice n} {J E r U} {A : ElimZeroCondition r} (P : IntermediateFieldMatrixSubmoduleData L J E A U) : Prop := SubringMonoCondition R E ∧ ∀ i, submoduleInProof_32 R (P.e i) ∧ submoduleInProof_32 R (P.f i)
def SubmoduleSystemMatrixCondition {L : LieLattice n} {J E} {ι : Type} [Fintype ι] [DecidableEq ι] (Q : LT.M.InlCondition L J E ι) : Prop :=
  Fintype.card ι ≤ R ∧ submoduleInProof_32 R Q.h ∧ ∀ k, subringInProof_5 R (Q.ρ (Pi.single k 1))
variable (D : Dt)
def SubmoduleTopCondition_4 (E : dualNumber) (P : submoduleInProof_22 D E → Prop) : Prop := mvPowerSeries_3 D R ∧ SubringMonoCondition R E ∧ ∃ p : submoduleInProof_22 D E, P p ∧ ∀ j, submoduleAddSubmonoid R (p.P j)
def SubmoduleForAllDataCondition (U₀ : CoeffConstantZeroCondition D.n) : Prop := SubringCoeffCondition R U₀ ∧ Top.SubfieldWittVectorCondition D U₀ ∧ ∃ E, SubmoduleTopCondition_4 R D E submoduleInProof_22.ForAllDataInProof ∧
  ∃ r ≤ R, r.Prime ∧ 3 < r ∧ InjInjectivePadicValNatData r (Module.finrank ℚ U₀) E
def MatrixLieCondition_3 : Prop := mvPowerSeries_3 D R ∧ ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : ElimZeroCondition r) (P : IntermediateFieldMatrixSubmoduleData D.L J E A ⊤), FiniteDimensionalStarCondition E ∧ P.FullImpl ∧ Aᵀ = A ∧ 2 ≤ r ∧ submoduleAddSubmonoid R P
def MatrixContainsSpecialLinearCondition_2 (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) : Prop := mvPowerSeries_3 D R ∧ matrixInProof_3.ContainsSpecialLinearImpl D c 𝔱 ∧ SubringCoeffCondition R 𝔱 ∧ submoduleInProof_32 R c
def CutOutInWeightSubmoduleCondition (y : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) : Prop := InvariantKernel.CutOutInWeightImpl D y t ∧ MatrixLieCondition_3 R D ∧ submoduleInProof_32 R y ∧ ∀ i, subalgebraInProof_3 R (t i)
def ArgCondition_2 (t : FlipCondition D.n ℚ) (H : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : MatrixMvPolynomialCondition D.n ℝ) : Prop := MatrixRankEvalDistinctSpanData D t H φ c ∧ mvPowerSeries_3 H R ∧ subalgebraInProof_3 R φ ∧ submoduleInProof_32 R c
variable {D} {m k : ℕ} (ρ : Fin D.n → FlipCondition m ℚ) (ψ a : FlipCondition m ℚ)
def SubmonoidSubalgebraCondition (y : MatrixMvPolynomialCondition D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : FlipCondition m ℚ) : Prop := InvariantKernel.submonoidInProof_5 ρ ψ a y φ e ∧ subalgebraInProof_3 R e ∧
  ∃ Ψ : FlipCondition m (MvPolynomial (Fin m × Fin m) ℚ), (∀ i j, matrixInProof_9 R (Ψ i j)) ∧ ∀ g G : FlipCondition m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * matrixInProof_8 ψ * g = matrixInProof_8 ψ → g * (1 - matrixInProof_8 e) = 1 - matrixInProof_8 e → (∀ c ∈ CommuteIsHomogeneousCondition ρ a φ, matrixInProof_8 e * c * matrixInProof_8 e * g = g * (matrixInProof_8 e * c * matrixInProof_8 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {matrixInProof_8 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * matrixInProof_8 e = g * matrixInProof_8 e ∧
      Gᵀ * matrixInProof_8 ψ * G = matrixInProof_8 ψ ∧ (∀ c ∈ CommuteIsHomogeneousCondition ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * matrixZModIdentity ρ x = matrixZModIdentity ρ x' * G) ∧
      ∀ x, ∃ x', G * matrixZModIdentity ρ (matrixInProof_8 φ *ᵥ x) = matrixZModIdentity ρ (matrixInProof_8 φ *ᵥ x') * G
structure SubalgebraSubringLieData (y : MatrixMvPolynomialCondition D.n ℝ) (z : FlipCondition m ℝ) (t : Fin 2 → FlipCondition D.n ℚ) (e : Fin 2 → FlipCondition m ℚ) : Prop where
  existsMvPolynomialIdeal : CardSubMembershipCondition ρ ψ a y z t e ∧ CutOutInWeightSubmoduleCondition R D y t
  sz : m ≤ R ∧ (∀ i, subalgebraInProof_3 R (ρ i)) ∧ subalgebraInProof_3 R ψ ∧ subalgebraInProof_3 R a ∧ subringInProof_5 R z ∧ ∀ i, subalgebraInProof_3 R (e i)
  sub : ∀ i, ∃ H φ c y' t', ArgCondition_2 R D (t i) H φ c ∧ CutOutInWeightSubmoduleCondition R H y' t' ∧ ∀ j, ∃ H' φ' c' e', ArgCondition_2 R H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ CommuteIsHomogeneousCondition ρ a φ, b * matrixInProof_8 e' = matrixInProof_8 e' * b) ∧ SubmonoidSubalgebraCondition R ρ ψ a (aevalIff_2 φ y' + c) (φ * φ') e'
variable (D)
def addSubgroupInProof_2 (y : MatrixMvPolynomialCondition D.n ℝ) (t : Fin 2 → FlipCondition D.n ℚ) : Prop := ∃ m ρ ψ a z e, SubalgebraSubringLieData (m := m) R ρ ψ a y z t e
def PlaceValuationIdentityCondition : Prop := ∃ y t, addSubgroupInProof_2 R D y t
end
variable (F : Sc)

def CardCondition_2 : Prop := ∀ R (σ τ : Type) [Fintype σ] (M : Matrix τ σ ℂ) (b : τ → ℂ) (E : dualNumber), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → subringInProof_5 R M → submoduleInProof_32 R b →
  ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ submoduleInProof_32 (F R) y ∧ ∀ j, y j ∈ E}) ∧
    ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ submoduleInProof_32 (F R) y ∧ ∀ j, y j ∈ E) ∧
  ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ submoduleInProof_32 (F R) y
def SSImpl : Prop := ∀ (D : Dt) R (U V : CoeffConstantZeroCondition D.n), submoduleInProof_25 R D.L → (integralBound U ≤ Submodule.span ℂ {x ∈ integralBound U | submoduleInProof_32 R x} → SubringCoeffCondition (F R) U) ∧
  ((∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → SubringCoeffCondition (F R) U) ∧ (∀ y, D.FiniteDimensionalStarCondition y → submoduleInProof_32 R y → SubringCoeffCondition (F R) (D.subDep y)) ∧ (SubringCoeffCondition R U → (SubringCoeffCondition R V → SubringCoeffCondition (F R) (U ⊓ V)) ∧
    SubringCoeffCondition (F R) (D.cenImpl U) ∧ SubringCoeffCondition (F R) (D.aevalEqPolynomial U) ∧ (∀ N, D.MatrixSubmoduleCondition U N → ∃ N' ≤ F R, D.MatrixSubmoduleCondition U N') ∧ (∀ y, D.IntegralIdentityLogCondition U y → U ≤ D.cenImpl U → submoduleInProof_32 (F R) y) ∧
    ∃ (m : ℕ) (φ : Matrix (Fin D.n) (Fin m) ℤ), φ.rank = m ∧ subringInProof_5 (F R) φ ∧ ∀ x, zeroLocusGt x ∈ U ↔ ∃ y, x = φ *ᵥ y)
def MvPolynomialCardCondition : Prop := ∀ (D : Dt) R k N (j : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] FlipCondition k ℂ) (v : Fin N → MatrixMvPolynomialCondition D.n ℚ), ContainsSpecialLinearImpl R → k ≤ R → N ≤ R → Function.Injective j →
  (∀ x y, j (ad D.L ℚ x *ᵥ y) = j x * j y - j y * j x) → ⊤ ≤ Submodule.span ℚ (Set.range v) → (∀ a, subringInProof_5 R (j (v a))) →
  let Λ := Submodule.span ℤ (Set.range v)
  ∃ (D' : Dt) (β : _) (β' : _), D'.subsemiringDep D β ∧ D.subsemiringDep D' β' ∧ β * β' = 1 ∧ aevalIff_2 β D'.y₀ = D.y₀ ∧ submoduleInProof_25 (F R) D'.L ∧
    (∀ x, subringInProof_5 R (j x) → submoduleInProof_32 (F R) (β' *ᵥ x)) ∧ (∀ i, subringInProof_5 (F R) (j (β *ᵥ Pi.single i 1))) ∧
    ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → ∀ x, x ∈ Λ ↔ ∃ z, x = β *ᵥ zeroLocusGt z)
def BaseVarSubMembershipCondition : Prop := ∀ (D D' : Dt) β J E r (A : ElimZeroCondition r) U (P : IntermediateFieldMatrixSubmoduleData D.L J E A U), D.subsemiringDep D' β →
  ∃ P' : IntermediateFieldMatrixSubmoduleData D'.L (aevalIff_2 β J) E A (U.map β.mulVecLin), P'.μ = P.μ ∧ (P.FullImpl → P'.FullImpl) ∧ ∀ i, P'.e i = matrixInProof_8 β *ᵥ P.e i ∧ P'.f i = matrixInProof_8 β *ᵥ P.f i

def MvPolynomialMulIdentityCondition : Prop := ∀ (D : Dt) R J E r (A : ElimZeroCondition r) U (P : IntermediateFieldMatrixSubmoduleData D.L J E A U), submoduleInProof_25 R D.L → J ∈ D.X → FiniteDimensionalStarCondition E → submoduleAddSubmonoid R P →
  r ≤ D.n ∧ submoduleInProof_32 (F R) P.c ∧ SubringCoeffCondition (F R) U ∧ (J ∈ submoduleInProof_2 U → submoduleInProof_32 (F R) J)
def PrimrecSubringCondition : Prop := ∀ (D : Dt) R J E r (A : ElimZeroCondition r) U (P : IntermediateFieldMatrixSubmoduleData D.L J E A U) 𝔱 E₀, submoduleInProof_25 R D.L → D.IntegralIdentityLogCondition 𝔱 J → D.cenImpl 𝔱 = 𝔱 → SubringCoeffCondition R 𝔱 → SubringMonoCondition R E₀ →
  (∀ a ∈ 𝔱, ∀ i, ∃ l ∈ E₀, ad D.L ℂ (comapIdentity (isAdicCompleteIdeal a)) *ᵥ P.e i = l • P.e i) →
  ∃ P' : IntermediateFieldMatrixSubmoduleData D.L J E₀ A U, submoduleAddSubmonoid (F R) P' ∧ P'.μ = P.μ ∧ ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i
def ValuationSubringTranscendental : Prop := ∀ (D : Dt) R, mvPowerSeries_3 D R → Top.CastAddCondition D → (∃ 𝔱, MatrixContainsSpecialLinearCondition_2 (F R) D D.y₀ 𝔱) ∧ (∀ 𝔱, matrixInProof_3.ContainsSpecialLinearImpl D D.y₀ 𝔱 → MatrixContainsSpecialLinearCondition_2 (F R) D D.y₀ 𝔱) ∧
  (∃ E, SubmoduleTopCondition_4 (F R) D E submoduleInProof_22.ForAllDataInProof) ∧ ∀ E (p : submoduleInProof_22 D E), p.ForAllDataInProof → 0 < D.n → SubmoduleTopCondition_4 (F R) D E submoduleInProof_22.ForAllDataInProof
def IsAlgClosedDenCondition : Prop := ∀ (D : Dt) R, mvPowerSeries_3 D R → elimCard (F R) (· ∈ D.X)
def TorsionPointsIsOfFinAddOrder : Prop := ∀ (D : Dt) R (O : Set (MatrixMvPolynomialCondition D.n ℝ)), mvPowerSeries_3 D R → IsOpen O → elimCard R (· ∈ O) → (O ∩ D.X).Nonempty →
  ∃ y ∈ O, ∃ 𝔱, D.IntegralIdentityLogCondition 𝔱 y ∧ D.cenImpl 𝔱 = 𝔱 ∧ SubringCoeffCondition (F R) 𝔱 ∧ submoduleInProof_32 (F R) y
def PtsCondition : Prop := ∀ (D : Dt) R, mvPowerSeries_3 D R → Lie.SubmoduleColIdentityCondition D.L → ∃ J ∈ D.X, ∃ E r A, FiniteDimensionalStarCondition E ∧ ∃ P : IntermediateFieldMatrixSubmoduleData D.L J E (r := r) A ⊤,
  (∀ σ, TwoNegCondition_2 A (P.μ σ)) ∧ submoduleAddSubmonoid (F R) P ∧ submoduleInProof_32 (F R) J
def UniformBoundsCondition (Q : ∀ (D : Dt) (E : dualNumber) {r : ℕ} (A : ElimZeroCondition r), IntermediateFieldMatrixSubmoduleData D.L D.y₀ E A ⊤ → ℕ → Prop) : Prop :=
  ∀ (D : Dt) E r (A : ElimZeroCondition r) (P : IntermediateFieldMatrixSubmoduleData D.L D.y₀ E A ⊤) R, mvPowerSeries_3 D R → FiniteDimensionalStarCondition E → submoduleAddSubmonoid R P → Q D E A P R
def SubringPullCondition_2 : Prop := UniformBoundsCondition fun D E _ A P R => P.FullImpl → ∀ (σ₀ : valuationSubringArithmeticAction) i, ∃ J ∈ D.X, ∃ P' : IntermediateFieldMatrixSubmoduleData D.L J E A ⊤, P'.FullImpl ∧ submoduleAddSubmonoid (F R) P' ∧ submoduleInProof_32 (F R) J ∧
  (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧ ∀ σ, ¬ LT.A.valuationSubringInProof E σ σ₀ → P'.μ σ = P.μ σ
def IsAlgClosedCharZeroCondition_3 : Prop := UniformBoundsCondition fun D E r A P R => P.FullImpl → ∀ μ : valuationSubringArithmeticAction → Fin r → ℤ, (∀ σ, TwoNegCondition A (P.μ σ) (μ σ)) →
  (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) → ∃ J ∈ D.X, ∃ P' : IntermediateFieldMatrixSubmoduleData D.L J E A ⊤, P'.FullImpl ∧ P'.μ = μ ∧ submoduleAddSubmonoid (F R) P' ∧ submoduleInProof_32 (F R) J
def SubgroupMvPolynomialCondition_2 : Prop := ∀ F, submoduleCompletion F → SubringPullCondition_2 F → IsAlgClosedCharZeroCondition_3 (mvPolynomialPolynomial (casesZero F))
def PtsMatrixCondition : Prop := UniformBoundsCondition fun D E' _ A P' R => ∀ E, FiniteDimensionalStarCondition E → E' ≤ E → SubringMonoCondition R E → ∃ (D' : Dt) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), mvPowerSeries_3 D' (F R) ∧
  subringInProof_5 (F R) φ ∧ RankMatrixCondition D'.L D.L φ ∧ D'.y₀ = matrixInProof_65 φ *ᵥ D.y₀ ∧
  (⊤ ≤ Submodule.span ℚ {v | ∃ ω ∈ W.TrdegOverCondition_2 D', ∃ x, v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
  ∃ P : IntermediateFieldMatrixSubmoduleData D'.L D'.y₀ E A ⊤, P.FullImpl ∧ P.μ = P'.μ ∧ submoduleAddSubmonoid (F R) P
def LieRangeCondition : Prop := UniformBoundsCondition fun D E r A P R => Lie.Ab A (Set.range P.μ) → ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ Q : LT.M.InlCondition D.L D.y₀ E s, SubmoduleSystemMatrixCondition (F R) Q
def LieFullCondition : Prop := UniformBoundsCondition fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, KInProof D D' α 0 ∧ subalgebraInProof_3 (F R) α ∧ SubmoduleTopCondition_4 (F R) D' E fun _ => True
def SubringCharZeroCondition : Prop := UniformBoundsCondition fun D _ _ A P R => D.y₀ = 0 ∨ Lie.Ab A (Set.range P.μ) → ∃ g ≤ F R, ∃ m ≤ F R, ∃ c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m,
  (∀ i, subalgebraInProof_3 (F R) (c.ρ i)) ∧ (∀ i, subalgebraInProof_3 (F R) (c.z i)) ∧ submoduleInProof_32 (F R) c.t

def GeneralTypeIsAlgebraicCondition : Prop := ∀ (D H : Dt) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, submoduleInProof_25 R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → SubringCoeffCondition R (LinearMap.range φ.mulVecLin) → submoduleInProof_32 R y → ad D.L ℝ (y - aevalIff_2 φ H.y₀) * matrixInProof_4 φ = 0 →
  ∃ (H' : Dt) (β : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.subsemiringDep H β ∧ aevalIff_2 β H'.y₀ = H.y₀ ∧ mvPowerSeries_3 H' (F R) ∧ subringInProof_5 (F R) φ' ∧
    φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, zeroLocusGt x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def MatrixLieCondition : Prop := ∀ (D : Dt) R, mvPowerSeries_3 D R → ∃ m ≤ F R, ∃ (H : Fin m → Dt) (π : ∀ j, Matrix (Fin (H j).n) (Fin D.n) ℚ),
  (∀ j, Lie.SubmoduleColIdentityCondition (H j).L ∧ (H j).y₀ ≠ 0 ∧ D.Hom (H j) (π j) ∧ (π j).rank = (H j).n ∧ mvPowerSeries_3 (H j) (F R) ∧ subalgebraInProof_3 (F R) (π j)) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0
def UpdateFielCondition : Prop := ∀ R m (H : Fin m → Dt), ContainsSpecialLinearImpl R → m ≤ R → (∀ j, mvPowerSeries_3 (H j) R) → ∃ (D : Dt) (ι : ∀ j, Matrix (Fin D.n) (Fin (H j).n) ℚ),
  mvPowerSeries_3 D (F R) ∧ (∀ j, subalgebraInProof_3 (F R) (ι j)) ∧ D.y₀ = ∑ j, matrixInProof_4 (ι j) *ᵥ (H j).y₀ ∧
  (∀ j x, ι j * ad (H j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, MatrixMvPolynomialCondition (H j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, MatrixMvPolynomialCondition (H j).n ℝ, ∑ j, matrixInProof_4 (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (H j).X) ∧
  ∀ E, FiniteDimensionalStarCondition E → (∀ j, ∃ p : submoduleInProof_22 (H j) E, p.ForAllDataInProof) → ∃ p : submoduleInProof_22 D E, p.ForAllDataInProof
def NumberFieldFinrankCondition_2 : Prop := ∀ R (s : Finset dualNumber) n, ContainsSpecialLinearImpl R → n ≤ R → (∀ E ∈ s, FiniteDimensionalStarCondition E ∧ SubringMonoCondition R E) → ∃ r ≤ F R, ∃ E, r.Prime ∧ 3 < r ∧ FiniteDimensionalStarCondition E ∧ SubringMonoCondition (F R) E ∧
  InjInjectivePadicValNatData r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def MatrixSubmoduleCondition_3 : Prop := ∀ (D : Dt) R, mvPowerSeries_3 D R → ∃ D' α z U₀, KInProof D D' α z ∧ SubmoduleForAllDataCondition (F R) D' U₀ ∧ subalgebraInProof_3 (F R) α ∧ submoduleInProof_32 (F R) z ∧
  ∀ y ∈ D.X, matrixInProof_4 α *ᵥ y + z ∈ submoduleInProof_2 U₀
def LiePtsConditionCondition : Prop := ∀ F, submoduleCompletion F → MvPolynomialMulIdentityCondition F → ValuationSubringTranscendental F → PtsCondition F → IsAlgClosedCharZeroCondition_3 F → PtsMatrixCondition F → LieFullCondition F → GeneralTypeIsAlgebraicCondition F → MatrixLieCondition F → UpdateFielCondition F → NumberFieldFinrankCondition_2 F → MatrixSubmoduleCondition_3 (casesZero F)
def PtsFullCondition : Prop := ∀ (D : Dt) R, IsStarProjectionCondition D → InvariantKernel.ContainsSpecialLinearImpl D → MatrixLieCondition_3 R D → ∃ y t m ϱ ψ a z e, SubalgebraSubringLieData (D := D) (m := m) (F R) ϱ ψ a y z t e ∧
  (matrixInProof_6 ψ * NormedSpace.exp ((Real.pi / 2) • MinusculeWeights.padicAlgCl_2 ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ IsAlgebraicSubringCondition (F R) q ∧ ∀ i, ∀ y ∈ D.X, aevalIff_2 (t i) y = y →
    ∀ v ∈ D.pp y, aevalIff_2 (t i) v = v → ((∑ k, v k • matrixInProof_6 (ϱ k)) ^ 2 * matrixInProof_6 (e i)).trace = q * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v)
def MatrixLinearMapCondition : Prop := ∀ (D₁ : Dt) R, mvPowerSeries_3 D₁ R → IsStarProjectionCondition D₁ → (¬ ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D₁.L D₁.y₀ g m)) →
  ∃ (D : Dt) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ), ∃ X ≤ F R, SubmoduleForAllDataCondition (F R) D (LinearMap.range ι.mulVecLin) ∧ PlaceValuationIdentityCondition (F R) D ∧ PrimeMatrixCondition D₁ D ι 1 X ∧ subalgebraInProof_3 (F R) ι
def SubmoduleCompletionPtsCondition : Prop := ∀ F, submoduleCompletion F → PtsCondition F → IsAlgClosedCharZeroCondition_3 F → PtsMatrixCondition F → NumberFieldFinrankCondition_2 F → PtsFullCondition F → MatrixLinearMapCondition (casesZero F)
def TopPrimeCondition : Prop := ∀ R D U₀, SubmoduleForAllDataCondition R D U₀ → ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ submoduleInProof_2 U₀ → MulFinTwoEtaFinTwoTheory.subringInProof_5 D r₀ y

def matrixInProof_72 : Prop := ∀ D c 𝔱 R, MatrixContainsSpecialLinearCondition_2 R D c 𝔱 → (∀ U, matrixInProof_3.ValuationPrimesFinrankCondition c 𝔱 U → SubringCoeffCondition (F R) U) ∧ {U | matrixInProof_3.ValuationPrimesFinrankCondition c 𝔱 U}.ncard ≤ F R ∧
  ∃ e : Module.Basis (Fin D.n) ℂ (MatrixMvPolynomialCondition D.n ℂ), (∀ i, submoduleInProof_32 (F R) (e i)) ∧ ∀ i, (∀ h ∈ integralBound 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧
    ∀ g : FlipCondition D.n ℂ, (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ integralBound 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
end PureShimuraBounds.ComplexityBounds
