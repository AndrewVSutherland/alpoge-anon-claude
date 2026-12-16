import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.Eqn
import P.PureShimuraBounds.CanonicalModels.ValSpan
import P.PureShimuraVarieties.PolydiscPointCounting.MatrixCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.EigenspaceFlat
import P.PureShimuraVarieties.HermitianSymmetricDomains.HasSubstOfConstantCoeffZeroLeOrderMul

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_11
open Matrix MvPolynomial PureShimura PureShimura.Dt PureShimura.H ValInvImpTheory
open PureShimura.HeckeWronskians hiding IsAlgebraicSubringCondition
open PureShimuraBounds.H (Le)
open PureShimuraBounds.CanonicalModels (subgroupEquiv_3 expAevalIdentity TotalDegreeMatrixCondition)
open SiegelModularVarieties.IntegralClosureBounds (MonicNatDegreeCondition_2 mvPolynomialInProof_8)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (detEqFromCols)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6)
open scoped IntermediateField
abbrev adjoinFiniteDimensional := PureShimura.N.LeOrderSmulMonomialOneEqTheory.mvPowerSeries_3
def FractionRingMvPolynomialCarrier (R : ℕ) : snocLast := .adjoin ℚ {z | IsAlgebraicSubringCondition R z}
def MatrixLogIsOfFinAddOrderCondition (K : snocLast) (R : ℕ) : Prop := FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ R ∧
  ∃ d ≤ R, 0 < d ∧ ∀ z ∈ K, z ∈ Submodule.span ℚ {ω | adjoinFiniteDimensional K d ω}

def ContainsSpecialLinearIsGalois : Prop := ∀ R, ContainsSpecialLinearImpl R → MatrixLogIsOfFinAddOrderCondition (FractionRingMvPolynomialCarrier R) (A 9 R) ∧ IsGalois ℚ (FractionRingMvPolynomialCarrier R) ∧ (∀ z, IsAlgebraicSubringCondition R z → adjoinFiniteDimensional (FractionRingMvPolynomialCarrier R) (R + 1).factorial z) ∧
  ∃ θ, IsAlgebraicSubringCondition (A 1 R) θ ∧ IsIntegral ℤ θ ∧ ℚ⟮θ⟯ = FractionRingMvPolynomialCarrier R
def MvPolynomialCardCondition_6 : Prop := ∀ R (f : Polynomial ℤ), ContainsSpecialLinearImpl R → f.natDegree ≤ R → (∀ i, |f.coeff i| ≤ R) → f.Monic → 0 < f.natDegree →
  Le R 30 (valuationLePow fun h : PolynomialMonicCondition_5 ∧ f.Monic ∧ 0 < f.natDegree ∧ (f.map (Int.castRingHom ℚ)).Separable => h.1 f h.2.1 h.2.2.1 h.2.2.2)
def MatrixConditionMvPolynomialCondition : Prop := MatrixCondition_27 fun Ω _ _ N submoduleInProof_30 => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → Ω) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ) (K : snocLast) (R d : ℕ), ContainsSpecialLinearImpl R → MatrixLogIsOfFinAddOrderCondition K R → Fintype.card ι + n + N ≤ R →
  0 < d → d ≤ R → (P.totalDegree ≤ R ∧ ∀ t r, (Q t r).totalDegree ≤ R) → (∀ ν, adjoinFiniteDimensional K d (P.coeff ν) ∧ ∀ t r, adjoinFiniteDimensional K d ((Q t r).coeff ν)) →
  adjoinFiniteDimensional K d l → (∀ a, adjoinFiniteDimensional K d (Λ a) ∧ ∀ r, adjoinFiniteDimensional K d (submoduleInProof_30.supportMemIdeal [a] (G (b r)))) → (∀ t, adjoinFiniteDimensional K d (submoduleInProof_30.ev (G t))) → submoduleInProof_30.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * submoduleInProof_30.d a (G t) = ∑ r, aeval G (Q t r) * submoduleInProof_30.d a (G (b r))) →
  (∀ w r, submoduleInProof_30.supportMemIdeal w (G (b' r)) = l * (w.map Λ).prod * submoduleInProof_30.supportMemIdeal w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : FlipCondition n ℂ) - of fun r s => submoduleInProof_30.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  Le R 40 fun c => ∀ M, PureShimura.N.TotalDegreeCondition K (submoduleInProof_30.matrixNeZero G M) (2 ^ (M + 2) ^ c)
def MatrixConditionIsDomainCondition : Prop := MatrixCondition_27 fun Ω _ _ N submoduleInProof_30 => IsDomain Ω → submoduleInProof_30.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → Ω) (I : Fin (N + 1) → κ) R, ContainsSpecialLinearImpl R →
  Fintype.card κ + N ≤ R → submoduleInProof_30.ev (submoduleInProof_30.matrixMvPolynomial (φ ∘ I)).det ≠ 0 → (∀ a, ∃ e ≤ R, ∃ P : MvPolynomial (Option (Fin (N + 1))) ℂ, P ≠ 0 ∧
    P.IsHomogeneous e ∧ aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  Le R 30 fun c => ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → submoduleInProof_30.Flat (c * e) (aeval φ P) → aeval φ P = 0
def FiniteDimensionalMatrixCondition : Prop := ∀ R K r, ContainsSpecialLinearImpl R → MatrixLogIsOfFinAddOrderCondition K R → r ≤ R → Le R 30 (valuationLePow fun h : PureShimura.HeckeWronskians.FiniteDimensionalMatrixCondition ∧ FiniteDimensional ℚ K => h.1 K r h.2)
def ElimCardSubCondition : Prop := ∀ R K N k, ContainsSpecialLinearImpl R → N + k ≤ R → Le R 30 (valuationLePow fun h : PureShimura.HeckeWronskians.ElimCardSubCondition => h K N k)

def MatrixDimCondition : Prop := ∀ (R N : ℕ) (J W : FlipCondition (N + 1) ℂ) (T : FlipCondition N ℂ), ContainsSpecialLinearImpl R → N < R → (∀ i j, IsAlgebraicSubringCondition R (J i j)) → (∀ i, IsAlgebraicSubringCondition R (W i 0)) → W.det ≠ 0 →
  J * W = W * detEqFromCols 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : FlipCondition N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, IsAlgebraicSubringCondition (A 30 R) (Λ a)) ∧ ∀ i j, IsAlgebraicSubringCondition (A 30 R) ((W * detEqFromCols 1 0 P) i j)
def addSubgroupLam {κ : Type} (Z : (κ → ℂ) → Prop) : Prop := ∀ p, Z p → ∀ s : ℂ, s ≠ 0 → Z (s • p)
def MvPolynomialCardCondition : Prop := ∀ (κ τ : Type) [Fintype κ] [Fintype τ] (Z : (κ → ℂ) → Prop) (u : τ → κ) R, ContainsSpecialLinearImpl R → Fintype.card κ + Fintype.card τ ≤ R →
  ElimCardValuationSubringCondition R Z → addSubgroupLam Z → (∃ P ≠ 0, ∀ p, Z p → eval (p ∘ u) P = 0) → Le R 20 fun e => ∃ P ≠ 0, P.IsHomogeneous e ∧ ∀ p, Z p → eval (p ∘ u) P = 0
def ContainsSpecialLinearCardCondition_38 : Prop := ∀ (σ : Type) [Fintype σ] (𝓕 : Set ((σ → ℂ) → ℂ)) (g : (σ → ℂ) → ℂ) R, ContainsSpecialLinearImpl R → Fintype.card σ ≤ R →
  (∀ f ∈ insert g 𝓕, addSubmonoidInProof ℂ R f) → (∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) →
  ∀ O : ValuationSubring ℂ, O.valuation ((A 9 R).factorial : ℂ) = 1 → ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) →
    O.valuation (g x) < 1
def AevalIsDomainCondition {Ω ι : Type} [CommRing Ω] [Algebra ℂ Ω] {N : ℕ} (submoduleInProof_30 : PureShimura.HeckeWronskians.elimCard Ω N) (G : ι → Ω) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := submoduleInProof_30.ev (aeval G P) = 1 ∧ ∀ t, aeval G P * G t = ∑ r, aeval G (Q t r) * G (b r) ∧
  ∀ a, aeval G P * submoduleInProof_30.d a (G t) = ∑ r, aeval G (Q t r) * submoduleInProof_30.d a (G (b r))
def MatrixConditionSubmoduleCondition : Prop := MatrixCondition_27 fun Ω _ _ N submoduleInProof_30 => IsDomain Ω → ∀ (ι : Type) [Fintype ι] (G : ι → Ω) (b : Fin (N + 1) → ι) (Z : (ι → ℂ) → Prop) R j P Q,
  ContainsSpecialLinearImpl R → Fintype.card ι + N + j < R → ElimCardValuationSubringCondition R Z → addSubgroupLam Z →
  (∀ e (f : MvPolynomial ι ℂ), f.IsHomogeneous e → (aeval G f = 0 ↔ ∀ p, Z p → eval p f = 0)) → (submoduleInProof_30.matrixMvPolynomial (G ∘ b)).det ≠ 0 →
  (∀ t, ∃ e, ∃ f : MvPolynomial (Option (Fin (N + 1))) ℂ, f ≠ 0 ∧ f.IsHomogeneous e ∧ aeval (fun o : Option _ => G (o.elim t b)) f = 0) →
  (∀ t, IsAlgebraicSubringCondition R (submoduleInProof_30.ev (G t))) → (P.IsHomogeneous j ∧ ∀ t r, (Q t r).IsHomogeneous j) → AevalIsDomainCondition submoduleInProof_30 G b P Q →
  ∃ P' Q', (matrixInProof_9 (A 40 R) P' ∧ ∀ t r, matrixInProof_9 (A 40 R) (Q' t r)) ∧ AevalIsDomainCondition submoduleInProof_30 G b P' Q'

def matrixInProof_16 {n : ℕ} (K : snocLast) (q : ℕ) (α g : FlipCondition n ℚ) : Prop := ∀ v (μ : ℂ), idealEqFinrank α *ᵥ v = μ • v → ∃ l, adjoinFiniteDimensional K q l ∧ idealEqFinrank g *ᵥ v = l • v
def valuationSubringPrime (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) := valuationLePow fun h : SubsemiringDepEndCondition ∧ D.FiniteDimensionalStarCondition y => h.1 D y h.2
def ValuationSubringPrimeCondition_9 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (K : snocLast) (α : FlipCondition D.n ℚ) (N₀ c : ℕ) : Prop := ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, Dd D q g ∧ (valuationStrictBound D g y = y ∧ matrixInProof_16 K q α g) ∧ ∀ i j,
      O.valuation ((idealEqFinrank g * (D.natDegreeNeEval_2 y).map σ : FlipCondition D.n ℂ) i j) < 1 ∧ ((1 - (D.natDegreeNeEval_2 y).map σ) * idealEqFinrank g⁻¹ : FlipCondition D.n ℂ) i j ∈ O
def SubringComapIdentityCondition : Prop := ∀ D R y N₀, mvPowerSeries_3 D R → subgroupEquiv_3 D R y → 0 < N₀ → N₀ ≤ R → ∃ α, (Le R 80 fun q => 0 < q ∧ Dd D q α) ∧ subalgebraInProof_3 (A 80 R) α ∧
  valuationSubringPrime D y α ∧ Le R 80 (ValuationSubringPrimeCondition_9 D y (FractionRingMvPolynomialCarrier R) α N₀)
def SubringPullCondition : Prop := ∀ D R, ∀ y ∈ D.X, mvPowerSeries_3 D R → SubMembershipSubgroupCondition D 3 R → MvPolynomialMatrixCondition ℝ R y → Le R 60 fun N₀ => ∃ Δ,
  evalGt_3 (fun h : PureShimura.H.SubringPullCondition ∧ y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (D.natDegreeNeEval_2 y i j) => h.1 D y h.2.1 h.2.2) N₀ Δ

def MatrixSubmoduleMvPolynomialCondition {κ : Type} (D : Dt) (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (p : κ → ℂ) : Prop := ∃ x ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ p = s • θ x
section
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (c : MatrixIsOpenConvexIsConnectedData D) (k R : ℕ)
def matrixSubmodule (z : ℂ) : Prop := z ≠ 0 ∧ ∀ I : Fin (c.N + 1) → _, ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous ((c.N + 1) * k + 1) ∧
  (∀ ν, IsAlgebraicSubringCondition R (Q.coeff ν)) ∧ ∀ x ∈ D.X, z * AdelicGaloisAction.pderivDivisibility c (polynomialMvPolynomial C ∘ I) x ^ k = eval (C.θ 3 x) Q
def uLiftPlace (y : MatrixMvPolynomialCondition D.n ℝ) (α : FlipCondition D.n ℚ) : Prop := ∃ M k', 0 < M ∧ 3 ∣ M ∧ mvPolynomialInProof_2.submoduleInProof_3 D M (C.θ M) k' ∧ k' + C.r M ≤ R ∧
  (∀ i, D.subringInProof_4 M k (sNeMass α k (polynomialMvPolynomial C i))) ∧ ElimCardValuationSubringCondition R (MatrixSubmoduleMvPolynomialCondition D (C.θ M)) ∧ expAevalIdentity R (C.θ M y) ∧ expAevalIdentity R (C.θ 3 y) ∧ ∀ i,
    TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition R) k (C.θ M) (fun x j => polynomialMvPolynomial C i x ^ (k' - 1) * polynomialMvPolynomial C j x) ∧
    TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition R) k (C.θ M) fun x j => polynomialMvPolynomial C i x ^ (k' - 1) * sNeMass α k (polynomialMvPolynomial C j) x
structure JzImpl (ζ z : ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (α : FlipCondition D.n ℚ) : Prop where
  sd : mvPowerSeries_3 D R ∧ subgroupEquiv_3 D R y ∧ subalgebraInProof_3 R α ∧ c.N + k + C.r 3 ≤ R
  subInProof_6 : EvalBallCondition C c k ζ z ∧ matrixSubmodule C c k R z
  finrankEqProd : valuationSubringPrime D y α
  pyImpl : uLiftPlace C k R y α
end
def MeasurableConditionSubsemiringDep : Prop := MvPolynomialSubmoduleCondition_7 fun _ C c k => ∀ R z ζ, matrixSubmodule C c k R z → IsIntegralSubgroupCondition C ζ → FractionRingMvPolynomialCarrier R ≤ ℚ⟮ζ⟯ → EvalBallCondition C c k ζ z
def SubalgebraIsDomainCondition : Prop := MvPolynomialSubmoduleCondition_7 fun D C c k => ∀ R ζ z y α, JzImpl C c k R ζ z y α → ∃ (Ω : Type) (_ : CommRing Ω) (_ : Algebra ℂ Ω) (submoduleInProof_30 : PureShimura.HeckeWronskians.elimCard Ω c.N)
  (τ : subalgebraInProof_6 D →ₐ[ℂ] Ω) (e : Ω) (K : snocLast) (c₀ : ℕ) (t : Fin (C.r 3) → subalgebraInProof_6 D), IsDomain Ω ∧ submoduleInProof_30.Loc ∧ e ≠ 0 ∧ (MatrixLogIsOfFinAddOrderCondition K (A 250 R) ∧ c₀ ≤ A 250 R) ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = polynomialMvPolynomial C i) ∧ (∃ I, submoduleInProof_30.ev (submoduleInProof_30.matrixMvPolynomial ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → PureShimura.N.TotalDegreeCondition K (submoduleInProof_30.matrixNeZero (fun i => e * τ (t i)) M ∪ submoduleInProof_30.matrixNeZero (fun f : {f : subalgebraInProof_6 D // ∃ g a, SubalgebraEndFilterRelData D q g ∧ (valuationStrictBound D g y = y ∧
    matrixInProof_16 (FractionRingMvPolynomialCarrier R) q α g) ∧ f.1 = z • bbImpl C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def PlaceGenusCondition : Prop := MvPolynomialSubmoduleCondition_7 fun D C c k => ∀ R ζ z y α, JzImpl C c k R ζ z y α → ElimCardValuationSubringCondition R (MatrixSubmoduleMvPolynomialCondition D (C.θ 3)) → Le R 320 fun c₀ => ∀ q, 0 < q →
  ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧ MonicNatDegreeCondition_2 p ((q + 2) ^ c₀) ∧ IsHomogeneousIsNoetherianRing ((c.N + 1) * k + 1) p ∧ ∀ g, Dd D q g →
    (valuationStrictBound D g y = y ∧ matrixInProof_16 (FractionRingMvPolynomialCarrier R) q α g) → ∀ a, ∀ x ∈ D.X, p.eval₂ (mvPolynomialInProof_8 (C.θ 3 x)) (n * (z * bbImpl C c k g a x)) = 0
variable (F : ℕ → ℕ)
def SqrtAlgCondition {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (R : ℕ) : Prop := mvPowerSeries_3 D R ∧ SubMembershipSubgroupCondition D 3 R ∧ IsAlgebraicSubringCondition R (C.ζ 3) ∧ ElimCardValuationSubringCondition R (MatrixSubmoduleMvPolynomialCondition D (C.θ 3)) ∧ ∃ c k z y,
  mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k ∧ c.N + k + C.r 3 ≤ R ∧ matrixSubmodule C c k R z ∧ subgroupEquiv_3 D R y ∧
    ∀ B ≥ R, ∀ q ≤ B, ∀ α, 0 < q → Dd D q α → subalgebraInProof_3 B α → uLiftPlace C k (F B) y α
def MatrixCondition_3 : Prop := ∀ F, submoduleCompletion F → ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) R, SqrtAlgCondition F C R → PureShimuraBounds.H.CanonicalHeightsCondition_2 (casesZero F R) C
def SubmoduleCompletionExplicitCondition_2 : Prop := ∀ F, submoduleCompletion F → ∀ S, ExplicitInequalitiesImpl F S → SiegelSetBounds.FiniteDimensionalStarCondition F → AppendBijTheory.ValCondition_3 F → AppendBijTheory.FiniteDimensionalFinrankCondition_2 F S → AppendBijTheory.MatrixSingleSubalgebraCondition F S → CanonicalModels.SubringValCondition_3 (casesZero F) →
  ∀ D R, mvPowerSeries_3 D R → SqrtAlgCondition (casesZero^[3] F) (S.C D) (casesZero^[3] F R)
def PtsTailGtCondition : Prop := ∀ F (D : Dt) (C : D.BaseBaseIsAlgebraicYData) R k, SqrtAlgCondition F C R → (∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) →
  ∃ ζ, IsAlgebraicSubringCondition (A 1 R) ζ ∧ valuationLePow (fun h : PureShimura.H.PtsTailGtCondition ∧ ∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i => h.1 D C k h.2) ζ
end PureShimuraBounds.submoduleInProof_11
