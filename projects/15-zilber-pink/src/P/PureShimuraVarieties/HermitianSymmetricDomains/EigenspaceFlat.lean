import P.SiegelThetaBounds.ThetaMapImages.ValuationValuationSubring
import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeWronskians
open Matrix Complex MvPolynomial PureShimura.Dt PureShimura.H
open SiegelModularVarieties.IntegralClosureBounds (MonicNatDegreeCondition_2 mvPolynomialInProof_8)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (detEqFromCols)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6)
open PureShimura.N (TotalDegreeCondition)
open PureShimura.AdelicGaloisAction (pderivDivisibility HdImpl)

structure elimCard (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) where
  d : Fin N → Derivation ℂ A A
  ev : A →ₐ[ℂ] ℂ
namespace elimCard
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : elimCard A N)
def supportMemIdeal : List (Fin N) → A → ℂ
  | [], f => R.ev f
  | a :: w, f => supportMemIdeal w (R.d a f)
def matrixNeZero {ι : Type} (G : ι → A) (M : ℕ) : Set ℂ := {z | ∃ t w, w.length ≤ M ∧ z = R.supportMemIdeal w (G t)}
def Flat (M : ℕ) (f : A) : Prop := ∀ w, w.length ≤ M → R.supportMemIdeal w f = 0
def matrixMvPolynomial (f : Fin (N + 1) → A) : Matrix (Fin (N + 1)) (Fin (N + 1)) A := of fun i => Fin.cons (f i) fun p => R.d p (f i)
def Loc : Prop := ∀ a, R.ev a ≠ 0 → IsUnit a
def Sub (ψ : A →ₐ[ℂ] A) (T : FlipCondition N ℂ) : Prop := ∀ x, R.ev (ψ x) = R.ev x ∧ ∀ a, R.d a (ψ x) = ∑ b, T b a • ψ (R.d b x)
end elimCard
def MatrixCondition_27 (P : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ), elimCard A N → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) (R : elimCard A N), P A N R
abbrev IsAlgebraicSubringCondition (z : ℂ) : Prop := IsAlgebraic ℚ z
def IsHomogeneousIsNoetherianRing {σ S : Type} [CommRing S] (j : ℕ) (p : Polynomial (MvPolynomial σ S)) : Prop :=
  ∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e))

def MatrixConditionMvPolynomialCondition : Prop := MatrixCondition_27 fun A _ _ N R => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → A) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ), (∀ ν, IsAlgebraicSubringCondition (P.coeff ν) ∧ ∀ t r, IsAlgebraicSubringCondition ((Q t r).coeff ν)) → IsAlgebraicSubringCondition l →
  (∀ a, IsAlgebraicSubringCondition (Λ a) ∧ ∀ r, IsAlgebraicSubringCondition (R.supportMemIdeal [a] (G (b r)))) → (∀ t, IsAlgebraicSubringCondition (R.ev (G t))) → R.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * R.d a (G t) = ∑ r, aeval G (Q t r) * R.d a (G (b r))) →
  (∀ w r, R.supportMemIdeal w (G (b' r)) = l * (w.map Λ).prod * R.supportMemIdeal w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : FlipCondition n ℂ) - of fun r s => R.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  ∃ (K : snocLast) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, TotalDegreeCondition K (R.matrixNeZero G M) (2 ^ (M + 2) ^ c)
def MatrixConditionIsDomainCondition : Prop := MatrixCondition_27 fun A _ _ N R => IsDomain A → R.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → A) (I : Fin (N + 1) → κ),
  R.ev (R.matrixMvPolynomial (φ ∘ I)).det ≠ 0 → (∀ a, ∃ (e : ℕ) (P : MvPolynomial (Option (Fin (N + 1))) ℂ), P ≠ 0 ∧ P.IsHomogeneous e ∧
    aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  ∃ c : ℕ, ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → R.Flat (c * e) (aeval φ P) → aeval φ P = 0
def FiniteDimensionalMatrixCondition : Prop := ∀ (K : snocLast) (r : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ, MatrixCondition_27 fun A _ _ _ R => ∀ (ι : Type) (t : Fin r → A) (f : ι → A)
  (j d M H : ℕ) (p : Polynomial (MvPolynomial (Fin r) ℂ)), TotalDegreeCondition K (R.matrixNeZero t M ∪ R.matrixNeZero f M) (2 ^ H) → p.Monic → p.natDegree ≤ d →
  IsHomogeneousIsNoetherianRing j p → (∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) → ∃ (n : ℕ) (p' : Polynomial (MvPolynomial (Fin r) ℤ)), 0 < n ∧
    MonicNatDegreeCondition_2 p' ((M + H + j + d + 2) ^ c) ∧ p'.natDegree ≤ c * d ∧ IsHomogeneousIsNoetherianRing j p' ∧
    ∀ a, R.Flat M (p'.eval₂ (eval₂Hom (Int.castRingHom A) t) (n * f a))
def ElimCardSubCondition : Prop := ∀ (K : snocLast) (N k : ℕ), ∃ c : ℕ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (R : elimCard A N) (κ ι : Type) (φ : κ → A)
  (ψ : ι → A →ₐ[ℂ] A) (T : ι → FlipCondition N ℂ) (z : ℂ) (M H : ℕ), (∀ g, R.Sub (ψ g) (T g)) →
  TotalDegreeCondition K (R.matrixNeZero φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}) (2 ^ H) →
  TotalDegreeCondition K (R.matrixNeZero φ M ∪ R.matrixNeZero (fun p : ι × (Fin (N + 1) → κ) × Fin (N + 1) × κ => z •
    ((R.matrixMvPolynomial (Function.update (φ ∘ p.2.1) p.2.2.1 ((T p.1).det ^ k • ψ p.1 (φ p.2.2.2)))).det * (R.matrixMvPolynomial (φ ∘ p.2.1)).det ^ (k - 1))) M)
      (2 ^ (M + H + 2) ^ c)
def MatrixDimCondition : Prop := ∀ (N : ℕ) (J W : FlipCondition (N + 1) ℂ) (T : FlipCondition N ℂ), (∀ i j, IsAlgebraicSubringCondition (J i j)) → (∀ i, IsAlgebraicSubringCondition (W i 0)) → W.det ≠ 0 →
  J * W = W * detEqFromCols 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : FlipCondition N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, IsAlgebraicSubringCondition (Λ a)) ∧ ∀ i j, IsAlgebraicSubringCondition ((W * detEqFromCols 1 0 P) i j)

abbrev idealEqFinrank {n : ℕ} (α : FlipCondition n ℚ) : FlipCondition n ℂ := α.map Rat.cast
def Dd (D : Dt) (q : ℕ) (α : FlipCondition D.n ℚ) : Prop := SubalgebraEndFilterRelData D q α ∧ SubalgebraEndFilterRelData D q α⁻¹ ∧ ∀ a, (∀ x ∈ D.X, HdImpl D x a) → α *ᵥ a = a
def SubringComapIdentityCondition : Prop := ∀ (D : Dt) y, D.FiniteDimensionalStarCondition y → (∀ i j, IsAlgebraicSubringCondition (D.natDegreeNeEval_2 y i j)) ∧ ∀ N₀ : ℕ, 0 < N₀ → ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, Dd D q g ∧ valuationStrictBound D g y = y ∧ ∀ i j,
      O.valuation ((idealEqFinrank g * (D.natDegreeNeEval_2 y).map σ : FlipCondition D.n ℂ) i j) < 1 ∧ ((1 - (D.natDegreeNeEval_2 y).map σ) * idealEqFinrank g⁻¹ : FlipCondition D.n ℂ) i j ∈ O
def SubsemiringDepEndCondition : Prop := ∀ (D : Dt) y, D.FiniteDimensionalStarCondition y → ∃ g, D.subsemiringDep D g ∧ valuationStrictBound D g y = y ∧ ⨆ μ, Module.End.eigenspace (idealEqFinrank g).mulVecLin μ = ⊤ ∧
  ∃ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 < γ ∧ ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → idealEqFinrank g *ᵥ v = μ • v → O.valuation μ = γ

def KernelIsMarkovKernelCondition : Prop := ∀ (D : Dt) (q : ℕ), 0 < q → ∃ T : Finset (FlipCondition D.n ℚ), T.card ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧ (∀ t ∈ T, Dd D q t) ∧
  ∀ α, Dd D q α → (∃ t ∈ T, ∃ δ ∈ D.subMembership 3, α = algebraMapIffMul δ * t) ∧ ∀ γ ∈ D.subMembership 3, Dd D q (α * algebraMapIffMul γ)
def SubsemiringDepSubmoduleCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ x x' u y y' v α β q, C.SrcTgtCoreConditionToRData σ x x' u → C.SrcTgtCoreConditionToRData σ y y' v → SrcSubMembershipConstSrcData u v α β → D.subsemiringDep D β →
  Dd D q α → Dd D q β
variable {D : Dt}
structure submoduleInProof_23 (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ) (l q j Y : ℕ) (𝒜 : Set (FlipCondition D.n ℚ)) {m : ℕ} (b : FlipCondition D.n ℚ → Fin m → MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop where
  natDegreeBound : 0 < q ∧ l ∣ q ∧ (3 * q ^ 3) ^ D.n ^ 2 ≤ Y
  den : ∀ α ∈ 𝒜, Dd D q α ∧ ∀ a, b α a ∈ D.castGtDet
  matrixEqExp : ∀ α ∈ 𝒜, ∀ γ ∈ D.subMembership 3, α * algebraMapIffMul γ ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b (algebraMapIffMul γ * α) a x = b α a x ∧
    ∀ i, b α a (arithmeticAction γ x) * C.θ 3 x i ^ j = b (α * algebraMapIffMul γ) a x * C.θ 3 (arithmeticAction γ x) i ^ j
  overSpec : ∀ σ x x' u, σ ζ = ζ → C.SrcTgtCoreConditionToRData σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ y y' v, C.SrcTgtCoreConditionToRData σ y y' v ∧ SrcSubMembershipConstSrcData u v α β) ∧
    ∀ i a, σ (b α a x / C.θ 3 x i ^ j) = b β a x' / C.θ 3 x' i ^ j
  small : ∃ p, MonicNatDegreeCondition_2 p Y ∧ ∀ α ∈ 𝒜, ∀ i, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (mvPolynomialInProof_8 (SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i x)) (b α a x / C.θ 3 x i ^ j) = 0
  sep : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b α a x = b β a x) → ∃ δ ∈ D.subMembership 3, β = algebraMapIffMul δ * α
  core : ∀ w : FlipCondition D.n ℤ, IsCoprime w.det q → (∀ a, expSym q (w * ad D.L ℤ a) (ad D.L ℤ (w *ᵥ a) * w)) →
    (∀ a, (∀ x ∈ D.X, HdImpl D x (zeroLocusGt a)) → ∀ i, (q : ℤ) ∣ (w *ᵥ a - a) i) → (∀ α ∈ 𝒜, ∃ s, α * countableAlgebraicNumbers w = countableAlgebraicNumbers s * α) → expSym l w 1
def SubmoduleCondition_38 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) ζ l q j Y 𝒜 m (b : _ → Fin m → _), submoduleInProof_23 C ζ l q j Y 𝒜 b → Nonempty (Ls C ζ m l Y)

def sNeMass (α : FlipCondition D.n ℚ) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (x : MatrixMvPolynomialCondition D.n ℝ) : ℂ := f (valuationStrictBound D α x) / D.castGt (idealEqFinrank α) x ^ k
def ElimCardSubalgebraCondition : Prop := ∀ (D : Dt) (c : MatrixIsOpenConvexIsConnectedData D), ∀ y ∈ D.X, ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : elimCard A c.N) (τ : subalgebraInProof_6 D →ₐ[ℂ] A)
  (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ) (G : Matrix (Fin c.N) (Fin D.n) ℂ), IsDomain A ∧ R.Loc ∧ G * B = 1 ∧ B * G = D.pm y ∧
  R.ev e ≠ 0 ∧ (∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)) ∧
  (∀ k (f : Fin (c.N + 1) → subalgebraInProof_6 D) (w : subalgebraInProof_6 D), w.1 = pderivDivisibility c (fun i => (f i).1) →
    e ^ ((c.N + 1) * k + 1) * τ w = (R.matrixMvPolynomial fun i => e ^ k * τ (f i)).det) ∧
  ∀ g, D.subsemiringDep D g → valuationStrictBound D g y = y → ∃ ψ, R.Sub ψ (G * idealEqFinrank g * B) ∧
    ∀ k (f f' : subalgebraInProof_6 D), f'.1 = sNeMass g k f.1 → e ^ k * τ f' = (G * idealEqFinrank g * B).det ^ k • ψ (e ^ k * τ f)
def SubmoduleMvPolynomialCondition_2 : Prop := ∀ (D : Dt) (M k j : ℕ) (κ : Type) (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (S : Finset (D.X → ℂ)), mvPolynomialInProof_2.submoduleInProof_3 D M θ k →
  (∀ f ∈ S, ∃ F ∈ D.castGtDet, f = D.X.restrict F ∧ ∀ γ ∈ D.subMembership M, D.X.restrict (AutomorphicForms.idealInProof D γ (k * j) F) ∈ S) →
  ∃ p : Polynomial (MvPolynomial κ ℂ), p.Monic ∧ p.natDegree = S.card ∧ IsHomogeneousIsNoetherianRing j p ∧
    ∀ (x : D.X) (Y : ℂ), p.eval₂ (eval (θ x)) Y = ∏ f ∈ S, (Y - f x)
section
variable (C : D.BaseBaseIsAlgebraicYData) (c : MatrixIsOpenConvexIsConnectedData D) (k : ℕ)
abbrev toLexInProof := (Fin (c.N + 1) → Fin (C.r 3)) × Fin (c.N + 1) × Fin (C.r 3)
def polynomialMvPolynomial (i : Fin (C.r 3)) (x : MatrixMvPolynomialCondition D.n ℝ) : ℂ := C.θ 3 x i
def bbImpl (α : FlipCondition D.n ℚ) (a : toLexInProof C c) (x : MatrixMvPolynomialCondition D.n ℝ) : ℂ :=
  pderivDivisibility c (Function.update (polynomialMvPolynomial C ∘ a.1) a.2.1 (sNeMass α k (polynomialMvPolynomial C a.2.2))) x * pderivDivisibility c (polynomialMvPolynomial C ∘ a.1) x ^ (k - 1)
def EvalBallCondition (ζ z : ℂ) : Prop := IsIntegralSubgroupCondition C ζ ∧ z ≠ 0 ∧ ∀ σ u α β M, σ ζ = ζ → D.subsemiringDep D α → D.subsemiringDep D β → 0 < M →
  (∀ x x', C.CoreConditionGeneralPosition σ u M x x' → ∃ v, C.SrcTgtCoreConditionToRData σ (valuationStrictBound D α x) (valuationStrictBound D β x') v) → ∀ x x', C.CoreConditionGeneralPosition σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧
    (∀ i, polynomialMvPolynomial C i x' = s * σ (polynomialMvPolynomial C i x) ∧ sNeMass β k (polynomialMvPolynomial C i) x' = s * σ (sNeMass α k (polynomialMvPolynomial C i) x)) ∧
    ∀ a, z * bbImpl C c k β a x' = s ^ ((c.N + 1) * k + 1) * σ (z * bbImpl C c k α a x)
end
def MvPolynomialSubmoduleCondition_7 (P : ∀ (D : Dt) (_ : D.BaseBaseIsAlgebraicYData) (_ : MatrixIsOpenConvexIsConnectedData D), ℕ → Prop) : Prop := ∀ D C c k, mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k → P D C c k
def MeasurableConditionSubsemiringDep : Prop := MvPolynomialSubmoduleCondition_7 fun _ C c k => ∃ ζ z, EvalBallCondition C c k ζ z
def MeasurableCondition_2 : Prop := MvPolynomialSubmoduleCondition_7 fun D C c k => ∀ α, D.subsemiringDep D α → ∀ a, bbImpl C c k α a ∈ D.castGtDet ∧ ∀ γ ∈ D.subMembership 3, ∀ x ∈ D.X,
  bbImpl C c k (algebraMapIffMul γ * α) a x = bbImpl C c k α a x ∧ bbImpl C c k (α * algebraMapIffMul γ) a x = AutomorphicForms.idealInProof D γ (k * ((c.N + 1) * k + 1)) (bbImpl C c k α a) x
def PolynomialNatDegreeCondition : Prop := MvPolynomialSubmoduleCondition_7 fun D C c k => ∀ q α β, Dd D q α → Dd D q β → ∀ x ∈ D.X, (∀ a, bbImpl C c k α a x = bbImpl C c k β a x) →
  ∃ δ ∈ D.subMembership 3, β = algebraMapIffMul δ * α
def SubalgebraIsDomainCondition : Prop := MvPolynomialSubmoduleCondition_7 fun D C c k => ∀ ζ z y, EvalBallCondition C c k ζ z → D.FiniteDimensionalStarCondition y → ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : elimCard A c.N)
  (τ : subalgebraInProof_6 D →ₐ[ℂ] A) (e : A) (K : snocLast) (c₀ : ℕ) (t : Fin (C.r 3) → subalgebraInProof_6 D), IsDomain A ∧ R.Loc ∧ e ≠ 0 ∧ FiniteDimensional ℚ K ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = polynomialMvPolynomial C i) ∧ (∃ I, R.ev (R.matrixMvPolynomial ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → TotalDegreeCondition K (R.matrixNeZero (fun i => e * τ (t i)) M ∪ R.matrixNeZero (fun f : {f : subalgebraInProof_6 D // ∃ g a, SubalgebraEndFilterRelData D q g ∧ valuationStrictBound D g y = y ∧
    f.1 = z • bbImpl C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def PlaceGenusCondition : Prop := MvPolynomialSubmoduleCondition_7 fun D C c k => ∀ ζ z y, EvalBallCondition C c k ζ z → D.FiniteDimensionalStarCondition y → ∃ c₀ : ℕ, ∀ q, 0 < q → ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧
  MonicNatDegreeCondition_2 p ((q + 2) ^ c₀) ∧ IsHomogeneousIsNoetherianRing ((c.N + 1) * k + 1) p ∧ ∀ g, Dd D q g → valuationStrictBound D g y = y → ∀ a, ∀ x ∈ D.X,
    p.eval₂ (mvPolynomialInProof_8 (C.θ 3 x)) (n * (z * bbImpl C c k g a x)) = 0
def CanonicalHeightsSubringCondition_3 : Prop := N.EqvSymCondition → F.CanonicalHeightsImpl → F.LieSubmoduleCondition → F.SubringLinearIndependentCondition → AutomorphicForms.SubalgebraCastGtCondition → AutomorphicForms.BasisAevalIdentityCondition → MatrixConditionIsDomainCondition → FiniteDimensionalMatrixCondition → KernelIsMarkovKernelCondition → SubmoduleMvPolynomialCondition_2 → MeasurableCondition_2 → SubalgebraIsDomainCondition → PlaceGenusCondition
def DetConditionSubIffCondition : Prop := F.CanonicalHeightsImpl → F.LieClosureCondition → MonodromyFramework.BasisDifferentiableCondition → AutomorphicForms.BasisAevalIdentityCondition → AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.submoduleInProof_14 → AdelicGaloisAction.YPairCondition → SubringPullCondition → SubringComapIdentityCondition → KernelIsMarkovKernelCondition → SubsemiringDepSubmoduleCondition → SubmoduleCondition_38 → MeasurableConditionSubsemiringDep → MeasurableCondition_2 → PolynomialNatDegreeCondition → PlaceGenusCondition →
  ∀ S, SubmoduleSubringCondition S
end PureShimura.HeckeWronskians
