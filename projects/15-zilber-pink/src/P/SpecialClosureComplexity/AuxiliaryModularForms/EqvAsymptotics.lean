import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.IsAlgebraicSubringCondition_2
open Matrix Complex Filter Topology Asymptotics
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv subringInProof ValuationLamCondition MatrixTranslateIsSymmPhaseCases)
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition SubmoduleMvPolynomialCondition PowLePowRightOneLeTwoCondition CardCondition Le KeepKeepData RankMatrixCondition ZsImpl EtaleCoordinates)
open InvariantKernel (PlaceValuationIdentityCondition)
open E (snocLast DualCondition)
open SpecialClosureComplexity (submoduleInProof_31 ArithmeticActionCastGtCondition MatrixZModCondition AtTopHQCondition CardConditionLogCondition)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

def submoduleSubmodule_2 : Prop := ∀ p (v : MatrixSubmoduleArithmeticAction p) (k : snocLast) (ι κ : Type) [Fintype κ] (s : Finset ι) (a : ι → ℂ) (b : ι → κ → ℂ) (w : ℕ)
  (B H T : ℝ), FiniteDimensional ℚ k → 0 ≤ B → 0 ≤ H → (∀ i ∈ s, a i ≠ 0 ∧ Le B w (a i) (b i) ∧ CardCondition H (b i)) →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ k, σ z = z) → ∃ i ∈ s, v.ν (σ (a i)) ≤ (⨆ j, v.ν (σ (b i j))) ^ w * (p : ℝ) ^ (-T)) →
    T ≤ 2 * Module.finrank ℚ k * s.card * (B + w * H)
def UnivAlgebraicNumbersCondition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ), W.Int X Set.univ k a b →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ AlgebraicNumbersImpl, σ z = z) → ∀ x ∈ X, ∃ x' ∈ X, ∃ s : ℂ, σ ∘ b x = s • b x' ∧ σ (a x) = s ^ k * a x') →
    ∃ (d : ℕ) (B : ℝ), 0 < d ∧ SubmoduleMvPolynomialCondition X B k (fun x => d * a x) b
def AnalyticAtFderivCondition_6 : Prop := (∀ (D : Dt) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) f, ∀ v ∈ c.Ω, ∀ m,
    ValuationLamCondition D f (c.pt v) m ↔ (fun w => f (c.pt w)) =O[𝓝 v] fun w => ‖w - v‖ ^ m) ∧
  ∀ N (φ : (Fin N → ℂ) → ℂ) v m, AnalyticAt ℂ φ v → (φ =O[𝓝 v] (fun w => ‖w - v‖ ^ (m + 1)) ↔
    φ v = 0 ∧ ∀ a, (fun w => fderiv ℂ φ w (Pi.single a 1)) =O[𝓝 v] fun w => ‖w - v‖ ^ m)

def submoduleDep_5 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y y' u (N m w : ℕ) (ι : Type) (F F' : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < N → 3 ∣ N →
  σ (C.ζ 3) = C.ζ 3 → C.SrcTgtCoreConditionToRData σ y y' u → (∀ i, D.subringInProof_4 N w (F i) ∧ D.subringInProof_4 N w (F' i)) → (∀ x ∈ D.X, ∃ i, F i x ≠ 0) →
  (∀ x x', C.CoreConditionGeneralPosition σ u N x x' → IdealIndRenameBindData (fun i => σ (F i x)) fun i => F' i x') → ∀ i, ValuationLamCondition D (F i) y m → ValuationLamCondition D (F' i) y' m
def MvPolynomialSubmoduleCondition_3 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) N k, 0 < N → 3 ∣ N → mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k → ∃ r, 0 < r ∧ ∀ σ y y' u κ B f,
  σ (C.ζ 3) = C.ζ 3 → C.SrcTgtCoreConditionToRData σ y y' u → D.subringInProof_4 N (k * (r * κ)) f → (∀ x ∈ D.X, Le B (r * κ) (f x) (C.θ 3 x)) →
    ∃ f', D.subringInProof_4 N (k * (r * κ)) f' ∧ ∀ x x', C.CoreConditionGeneralPosition σ u N x x' →
      ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ f' x' = s ^ (r * κ) * σ (f x)
def ValuationSubringIsHomogeneous_2 : Prop := ∀ (D : Dt) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) N k w n B (ψ : Fin n → MatrixMvPolynomialCondition D.n ℝ → ℂ),
  (∀ i, D.subringInProof_4 N k fun x => θ x i) → (∀ i, D.OpensDifferentiableAtToMulData (ψ i) ∧ SubmoduleMvPolynomialCondition D.X B w (ψ i) θ) → ∀ r, 0 < r → ∃ (e : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < e ∧
    D.subringInProof_4 N (k * (r * (e * n * w))) f ∧ ∀ x ∈ D.X, Le (r * (e * n * B)) (r * (e * n * w)) (f x) (θ x) ∧
      (f x = 0 → ∃ γ ∈ D.subMembership N, ∃ i, ψ i (arithmeticAction γ x) = 0) ∧
      ∀ m, (∀ γ ∈ D.subMembership N, ∃ i, ValuationLamCondition D (ψ i) (arithmeticAction γ x) m) → ValuationLamCondition D f x (r * (e * m))
def submoduleResidueField (D : Dt) (p E N : ℕ) : Set (FlipCondition D.n ℚ) := {g | D.Hom D g ∧ (∃ j, p ^ j ≤ E ∧ MvPolynomialIsHomogeneousCondition_2 (p ^ j) g) ∧ Eqv p N g 1}
def SubringNumberFieldCondition : Prop := ∀ (D : Dt) (p E N : ℕ), p.Prime → N.Coprime p →
  (∀ g ∈ submoduleResidueField D p E N, ∀ γ ∈ D.subMembership 3, isAlgebraicIff γ.1 * g * isAlgebraicIff γ⁻¹.1 ∈ submoduleResidueField D p E N ∧ (γ ∈ D.subMembership N → isAlgebraicIff γ.1 * g ∈ submoduleResidueField D p E N)) ∧
  ∃ s : Finset (FlipCondition D.n ℚ), s.card ≤ E ^ (2 * D.n ^ 2) ∧ ↑s ⊆ submoduleResidueField D p E N ∧
    ∀ g ∈ submoduleResidueField D p E N, ∃ γ ∈ D.subMembership N, ∃ g₀ ∈ s, g = isAlgebraicIff γ.1 * g₀
def PtsCardCarrierCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y u (p E N : ℕ), p.Prime → subringInProof p N → C.SrcTgtCoreConditionToRData σ y y u →
  ∀ g' ∈ submoduleResidueField D p E N, ∃ g ∈ submoduleResidueField D p E N, C.CoreConditionGeneralPosition σ u N (aevalIff_2 g y) (aevalIff_2 g' y)

variable (S : EvenAevalIdentityValuationData)
def SubringSubalgebraCondition_6 : Prop := ∀ D, PlaceValuationIdentityCondition D → ∃ c : ℕ, ∀ (X B : ℝ) N k x y p (v : MatrixSubmoduleArithmeticAction p) (E n w m : ℕ) (ψ : Fin n → MatrixMvPolynomialCondition D.n ℝ → ℂ), subringInProof p N →
  (S.C D).subalgebraInProof k x → (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y X → (Module.finrank ℚ k + E : ℝ) ≤ X → 0 ≤ B →
  MatrixTranslateIsSymmPhaseCases (S.C D) v E N x y → (∀ i, D.OpensDifferentiableAtToMulData (ψ i) ∧ SubmoduleMvPolynomialCondition D.X B w (ψ i) ((S.C D).θ 3)) →
  (∀ γ ∈ D.subMembership 3, ∀ u u₀, DualCondition (S.C D) k y u → DualCondition (S.C D) k x u₀ → expSym N (u N * γ.1) (u₀ N) →
    ∃ i, ValuationLamCondition D (ψ i) (arithmeticAction γ x) m) → n * (w + B) * (X + 2) ^ c < m → ∃ g ∈ submoduleResidueField D p E N, ∃ i, ψ i (aevalIff_2 g y) = 0
def SubmoduleSubmoduleSubmoduleDep : Prop := submoduleSubmodule_2 → submoduleDep_5 → MvPolynomialSubmoduleCondition_3 → ValuationSubringIsHomogeneous_2 → SubringNumberFieldCondition → PtsCardCarrierCondition → CardConditionLogCondition S → SubringSubalgebraCondition_6 S

def PbImpl {D₀ D : Dt} {infinitePlaceInProof κ : Type} [Fintype infinitePlaceInProof] (θ : MatrixMvPolynomialCondition D₀.n ℝ → infinitePlaceInProof → ℂ) (z : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (α : submoduleInProof_31 D₀ D) (w w' : ℕ)
    (B : ℝ) : Prop := D₀.Hom D α ∧ 0 < w ∧ 0 < w' ∧ 0 ≤ B ∧ ∃ j, D₀.OpensDifferentiableAtToMulData j ∧ (∀ x ∈ D₀.X, j x ≠ 0) ∧
  ∀ i, SubmoduleMvPolynomialCondition D₀.X B w' (fun x => j x * z (aevalIff_2 α x) i ^ w) θ
def MatrixPullCondition : Prop := ∀ (D₀ D : Dt) (infinitePlaceInProof κ : Type) [Fintype infinitePlaceInProof] [Fintype κ] (θ : _ → infinitePlaceInProof → ℂ) (z : _ → κ → ℂ) (α : submoduleInProof_31 D₀ D) w w' B,
  PbImpl θ z α w w' B → (∀ x ∈ D₀.X, ∀ η, 0 ≤ η → z (aevalIff_2 α x) ≠ 0 → CardCondition η (θ x) → CardCondition (B + w' * η) (z (aevalIff_2 α x))) ∧
    ∀ k B' F, D.OpensDifferentiableAtToMulData F → SubmoduleMvPolynomialCondition D.X B' k F z → ∃ ψ, D₀.OpensDifferentiableAtToMulData ψ ∧ SubmoduleMvPolynomialCondition D₀.X (w * B' + k * B) (k * w') ψ θ ∧
      ∀ x ∈ D₀.X, (ψ x = 0 → F (aevalIff_2 α x) = 0) ∧ ∀ m, ValuationLamCondition D F (aevalIff_2 α x) m → ValuationLamCondition D₀ ψ x m
def AlgImpl {D : Dt} (C : D.BaseBaseIsAlgebraicYData) : Prop := ∃ y ∈ D.X, ∃ η, CardCondition η (C.θ 3 y)
def IsHomogeneousEvalCondition_5 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) r w (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) Δ, AlgImpl C → RankMatrixCondition D 3 w z Δ → ZsImpl D 3 w (C.θ 3) z →
  ∃ (ρ : ℂ) (d k : ℕ) (B : ℝ), ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ KeepKeepData D.X B d k w (fun x => ρ • z x) (C.θ 3)
def AlgEtaleCoordinatesCondition : Prop := ∀ D₀, PlaceValuationIdentityCondition D₀ → AlgImpl (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X →
  ∃ (r w : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), RankMatrixCondition D 3 w z ((X + 2) ^ c) ∧ ZsImpl D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, EtaleCoordinates D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, PrimeMatrixCondition D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      PbImpl ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def EqvCondition_2 : Prop := InvariantKernel.SpanCondition → IsHomogeneousEvalCondition_5 → MatrixPullCondition → InvariantKernel.EtaleCoordinatesCondition S → AlgEtaleCoordinatesCondition S ∧ CardConditionLogCondition S

def CardCondition_4 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Dt) Γ M Z Ξ, D.n ≤ n → MatrixZModCondition D Γ M → AtTopHQCondition D Γ Z Ξ → ∀ j k : ℕ, (Z + 2) ^ c * (j + 1) ≤ k →
  ∃ f : Fin (Ξ.card * j ^ complexDimension D.L D.y₀) → MatrixMvPolynomialCondition D.n ℝ → ℂ, (∀ i, ArithmeticActionCastGtCondition D Γ k (f i)) ∧
    ∀ a : _ → ℂ, (∀ y ∈ Ξ, ValuationLamCondition D (fun x => ∑ i, a i * f i x) y k) → a = 0

end PureShimura.IsAlgebraicSubringCondition_2
