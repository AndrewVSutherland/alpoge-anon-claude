import P.PureShimuraVarieties.LieLattices.UY2

set_option autoImplicit false
noncomputable section
namespace PureShimura.GradedRingModels
open Matrix MvPolynomial
open scoped Classical

abbrev AlgebraicNumbersImpl := algebraicClosure ℚ ℂ
def MvPolynomialIsHomogeneousCondition {X : Type} [MulAction ℂˣ X] (j : ℕ) (f : X → ℂ) : Prop := ∀ (s : ℂˣ) x, f (s • x) = s.1 ^ j * f x
structure subgroupInProof where
  X : Type
  [sc : MulAction ℂˣ X]
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [alg : Algebra AlgebraicNumbersImpl R]
  [idealEqLog : IsIntegrallyClosed R]
  ev : X → R →ₐ[AlgebraicNumbersImpl] ℂ
  grImpl : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, MvPolynomialIsHomogeneousCondition j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  ind : ∀ s : Set R, LinearIndepOn AlgebraicNumbersImpl id s → LinearIndepOn ℂ (fun f x => ev x f) s
  Ω : Type
  [detIdentity_2 : Field Ω]
  [matInProof_21 : Algebra R Ω]
  [mvPolynomialEqEval : IsFractionRing R Ω]
  F : Type
  [submoduleZMod_2 : Field F]
  φ : F →+* Ω
  rangeIff : ∀ a, a ∈ φ.range ↔ ∃ (j : ℕ) (f g : R), MvPolynomialIsHomogeneousCondition j (ev · f) ∧ MvPolynomialIsHomogeneousCondition j (ev · g) ∧ a = algebraMap R Ω f / algebraMap R Ω g
  G : Type
  [grp : Group G]
  [act : MulAction G X]
  mvPolynomialNeAeval : ∀ (g : G) (s : ℂˣ) (x : X), g • s • x = s • g • x
  ρ : G →* (R ≃ₐ[AlgebraicNumbersImpl] R)
  algebraicNumbersIdentity : ∀ g f x, ev (g • x) (ρ g f) = ev x f
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
  idealMembership_2 : ∀ f, ∃ A ∈ Op, ∀ g ∈ A, ρ g f = f
  n : ℕ
  k : ℕ
  kpos : 0 < k
  d : Module.Basis (Fin n) F (Derivation ℤ F F)
  ν : R
  hNeInProof_2 : ν ≠ 0 ∧ MvPolynomialIsHomogeneousCondition 1 (ev · ν)
  h : Fˣ
attribute [instance] subgroupInProof.sc subgroupInProof.ring subgroupInProof.dom subgroupInProof.alg subgroupInProof.idealEqLog subgroupInProof.detIdentity_2 subgroupInProof.matInProof_21 subgroupInProof.mvPolynomialEqEval subgroupInProof.submoduleZMod_2 subgroupInProof.grp subgroupInProof.act
namespace subgroupInProof
variable (T : subgroupInProof)
abbrev ι : T.R →+* T.Ω := algebraMap _ _
abbrev matrixInProof_16 (j : ℕ) (f : T.R) : Prop := MvPolynomialIsHomogeneousCondition j (T.ev · f)
def integralIdentity (t : Fin T.n → T.F) : T.Ω := T.ι T.ν * T.φ (T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k)
def ext (Φ : T.R ≃+* T.R) : T.Ω ≃+* T.Ω := IsFractionRing.ringEquivOfRingEquiv Φ
def AlgebraicNumbersAlgebraMapCondition (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) : Prop := (∀ (a : AlgebraicNumbersImpl) x, T.ev x (Φ (algebraMap AlgebraicNumbersImpl _ a)) = σ a) ∧
  (∀ j f, T.matrixInProof_16 j f → T.matrixInProof_16 j (Φ f)) ∧ ∀ t t' : Fin T.n → T.F, (∀ b, T.φ (t' b) = T.ext Φ (T.φ (t b))) → T.integralIdentity t' = T.ext Φ (T.integralIdentity t)
def EvalIsCompactCondition : Prop := ∀ g, T.AlgebraicNumbersAlgebraMapCondition (.refl ℂ) (T.ρ g).toRingEquiv
def aevalEqU (A : Subgroup T.G) : Set T.R := {f | ∀ g ∈ A, T.ρ g f = f}
def SubgroupEquivSubmoduleCondition (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) (A : Subgroup T.G) (x x' : T.X) : Prop := ∀ f ∈ T.aevalEqU A, T.ev x' (Φ f) = σ (T.ev x f)
def SubringDerivationMvPowerSeriesData (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (τ : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries (Fin T.n) ℂ) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev x f) ∧ τ t₀ = .C (T.ev x t₀) ∧ ∀ b, τ (t b) = .C (T.ev x (t b)) + .X b
structure AlgebraicNumbersMatrixIntermediate where
  κ : Type
  [fin : Fintype κ]
  z : κ → T.R
  z1Impl : ∀ i, T.matrixInProof_16 1 (z i)
  Γ : Subgroup T.G
  op : Γ ∈ T.Op ∧ ∀ A ∈ T.Op, A.relIndex Γ ≠ 0
  full : ∀ f, f ∈ T.aevalEqU Γ ↔ f ∈ Algebra.adjoin AlgebraicNumbersImpl (Set.range z)
  free : ∀ g ∈ Γ, ∀ (x : T.X) (s : ℂˣ), g • x = s • x → g = 1
  sep : ∀ A ∈ T.Op, A ≤ Γ → ∀ x x', T.SubgroupEquivSubmoduleCondition (.refl ℂ) (.refl _) A x x' → ∃ g ∈ A, x' = g • x
  e : ℕ
  χ : Finset (κ →₀ ℕ)
  hDegreeEqE : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  pts : ∀ w : κ → ℂ, (∃ x, w = fun i => T.ev x (z i)) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ AlgebraicNumbersImpl, aeval z P = 0 → aeval w P = 0
  J : (Fin (T.n + 1) → κ) → T.R
  jac : ∀ I (t : Fin T.n → T.F), (∀ b, T.φ (t b) = T.ι (z (I b.succ)) / T.ι (z (I 0))) →
    T.ι (J I) = T.ι (z (I 0)) ^ (T.k * (T.n + 1)) * T.integralIdentity t
  matrixMorGt : ∀ I, J I ∈ T.aevalEqU Γ
  imm : ∀ x, ∃ I, T.ev x (z (I 0) * J I) ≠ 0 ∧ ∃! τ, T.SubringDerivationMvPowerSeriesData x (z (I 0)) (fun b => z (I b.succ)) τ
attribute [instance] AlgebraicNumbersMatrixIntermediate.fin
variable {T} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ)
def AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero (c : m.κ →₀ ℕ) : T.R := c.prod fun i j => m.z i ^ j
def coeffEqSupport (T : subgroupInProof) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring T.R :=
  ((V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap AlgebraicNumbersImpl ℂ)).map (algebraMap AlgebraicNumbersImpl T.R)
def AlgebraicNumbersMatrixIntermediate.A : Subring T.R := .closure ((T.coeffEqSupport V K : Set T.R) ∪ Set.range m.z)
def AlgebraicNumbersMatrixIntermediate.DifferentiableExpCondition_2 : Prop := ∀ i, ∃ (N : ℕ) (a : (m.κ →₀ ℕ) → m.A V ⊤), m.z i ^ N = ∑ c ∈ m.χ, (a c).1 * m.optionEquivLeftEqZero c
def AlgebraicNumbersMatrixIntermediate.aevalIdentity_2 : Ideal (m.A V K) := .span {a | ∃ b : AlgebraicNumbersImpl, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap AlgebraicNumbersImpl T.R b}
def AlgebraicNumbersMatrixIntermediate.B (A : Subgroup T.G) : Subring T.R := .closure {f | f ∈ T.aevalEqU A ∧ IsIntegral (m.A V ⊤) f}
def AlgebraicNumbersMatrixIntermediate.Pt (x : T.X) : Prop := (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, V.valuation (T.ev x (m.optionEquivLeftEqZero c)) = 1
def AlgebraicNumbersMatrixIntermediate.expSym (A : Subgroup T.G) (x x' : T.X) : Prop := m.Pt V x ∧ m.Pt V x' ∧ ∀ f ∈ m.B V A, V.valuation (T.ev x f - T.ev x' f) < 1
def AlgebraicNumbersMatrixIntermediate.Et (A : Subgroup T.G) : Prop := ∃ l : m.A V ⊤ ≤ m.B V A, ∀ c ∈ m.χ, ∀ a : m.A V ⊤, a.1 = m.optionEquivLeftEqZero c →
  (Localization.awayMap (Subring.inclusion l) a).Etale ∧ (Localization.awayMap (Subring.inclusion l) a).Finite
def AlgebraicNumbersMatrixIntermediate.valuationInProof (w : ValuationSubring T.Ω) : Prop := ∀ a : m.A V ⊤, T.ι a.1 ∈ w ∧ (w.valuation (T.ι a.1) < 1 ↔ a ∈ m.aevalIdentity_2 V ⊤)
def AlgebraicNumbersMatrixIntermediate.submoduleInProof_43 : Prop := FiniteDimensional ℚ K ∧ ∀ s : Set T.R, s ⊆ m.A ⊤ K → LinearIndepOn (T.coeffEqSupport ⊤ K) id s → LinearIndepOn AlgebraicNumbersImpl id s
def AlgebraicNumbersMatrixIntermediate.RationalPointInProof (x : T.X) : Prop := ∀ i, T.ev x (m.z i) ∈ K
structure AlgebraicNumbersMatrixIntermediate.ValuationCondition (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ) (p : ℕ) : Prop where
  existsMvPolynomialTotalDegree : V.valuation p < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V
  adjoinMembership_2 : (m.aevalIdentity_2 V ⊤).IsPrime
  smImpl : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.coeffEqSupport V K' ≤ m.A V K'), a.1 = m.optionEquivLeftEqZero c →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth
  gen : (∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K), m.optionEquivLeftEqZero c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)
  aevalIdentity_3 : ∃ x, m.Pt V x
  etaleLam : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.coeffEqSupport V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
    a.1 = m.optionEquivLeftEqZero c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale
  adjoinIffSubmodule : ∃ S, LinearIndepOn AlgebraicNumbersImpl id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.coeffEqSupport V K') S
  mvPolynomialMemP : let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    let A₀ := Subring.closure ((T.coeffEqSupport V K : Set T.R) ∪ Set.range x)
    AlgebraicIndependent AlgebraicNumbersImpl x ∧ (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤,
      D.1 = Polynomial.aeval (∑ i, s i • m.z i) (minpoly A₀ (∑ i, s i • m.z i)).derivative →
        D ∉ m.aevalIdentity_2 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {∑ i, s i • m.z i}
def PrimeValuationSubringCondition (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def AlgebraicNumbersMatrixIntermediate.subsemiringDep (m' : T.AlgebraicNumbersMatrixIntermediate) (g : T.G) : Prop := (∀ f, T.ρ g f ∈ m'.B V ⊥ ↔ f ∈ m.B V ⊥) ∧ ∀ x, m'.Pt V (g • x) ↔ m.Pt V x
def AlgebraicNumbersMatrixIntermediate.SubgroupEquivBoxPminData (m' : T.AlgebraicNumbersMatrixIntermediate) (p : ℕ) (g : T.G) (x : T.X) (w : ℤ) : Prop :=
  m.Pt V x ∧ ∃ s : ℂˣ, V.valuation s.1 = V.valuation p ^ (-w) ∧ m'.Pt V (s • g • x)
end subgroupInProof

structure SubgroupMatRangeMatData (T : subgroupInProof) (D : Dt) where
  pr : T.X → MatrixMvPolynomialCondition D.n ℝ
  mat : T.G →* FlipCondition D.n ℚ
  im : Set.range pr = D.X ∧ ∀ x x', pr x = pr x' ↔ ∃ s : ℂˣ, x' = s • x
  inj : Function.Injective mat ∧ ∀ α, α ∈ Set.range mat ↔ ∃ d, matrixInProof_3.DenEqvCondition D D d α
  eqv : ∀ g x, pr (g • x) = matrixInProof_3.algebraicIndependentEqZero (mat g) (pr x)
  op : ∀ A, A ∈ T.Op ↔ ∃ M, 0 < M ∧ ∀ g, ∀ γ ∈ D.subMembership M, mat g = matrixInProof_3.isAlgebraicIff γ.1 → g ∈ A
  can : T.EvalIsCompactCondition ∧ T.n = complexDimension D.L D.y₀
  sec : MatrixMvPolynomialCondition D.n ℝ → T.X
  sc : ∀ y ∈ D.X, pr (sec y) = y ∧ ∀ g, ∃ s : ℂˣ, sec (matrixInProof_3.algebraicIndependentEqZero (mat g) y) = s • g • sec y ∧ s.1 = D.castGt (matrixInProof_3.idealEqFinrank (mat g)) y ^ T.k
  isHomogeneousIdentity : ∀ M j (f : MatrixMvPolynomialCondition D.n ℝ → ℂ), 0 < M → (D.subringInProof_4 M (T.k * j) f ↔ ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R), (∀ i, T.matrixInProof_16 j (g i) ∧
    ∀ a, ∀ γ ∈ D.subMembership M, mat a = matrixInProof_3.isAlgebraicIff γ.1 → T.ρ a (g i) = g i) ∧ ∀ y ∈ D.X, f y = ∑ i, c i * T.ev (sec y) (g i))
structure Is {T : subgroupInProof} {D D' : Dt} (o : SubgroupMatRangeMatData T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.BaseBaseIsAlgebraicYData) (M : ℕ) (m : T.AlgebraicNumbersMatrixIntermediate) : Prop where
  subMembership : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D'.subMembership M, α * o.mat g = matrixInProof_3.isAlgebraicIff γ.1 * α
  aevalIdentity_18 : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → Fin (C.r M))), (∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ M (matrixInProof_3.algebraicIndependentEqZero α (o.pr x)) (e i j)) ∧
    (∀ A ∈ C.𝒯 M, A.card ≤ m.e) ∧ ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, e i j = l
  dimEqDim : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u, σ ζ = ζ → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) 1 → ∃ Φ, T.AlgebraicNumbersAlgebraMapCondition σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.subMembership N, α * o.mat g = matrixInProof_3.isAlgebraicIff γ.1 * α → g ∈ A) → ∀ x x' v,
      C.SrcTgtCoreConditionToRData σ (matrixInProof_3.algebraicIndependentEqZero α (o.pr x)) (matrixInProof_3.algebraicIndependentEqZero α (o.pr x')) v → expSym (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.SubgroupEquivSubmoduleCondition σ Φ A x (s • x')
def MatrixMatrixCondition_3 : Prop := ∀ (D : Dt) (l : ℕ) (D' : Fin l → Dt) (C : ∀ i, (D' i).BaseBaseIsAlgebraicYData) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ),
  0 < l → (∀ i, (∃ d, matrixInProof_3.DenEqvCondition D (D' i) d (α i)) ∧ 0 < M i ∧ 3 ∣ M i) → ∃ (T : subgroupInProof) (o : SubgroupMatRangeMatData T D), ∀ i, ∃ m, Is o (α i) (C i) (M i) m

open subgroupInProof
def SubgroupSubmoduleCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate), ∃ K₀ π s, m.submoduleInProof_43 K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
  m.submoduleInProof_43 K ∧ PrimeValuationSubringCondition fun p V => m.ValuationCondition V K π s p
def SubgroupPrimeCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) V K π s (p : ℕ), p.Prime → m.submoduleInProof_43 K → m.ValuationCondition V K π s p → ∀ A ∈ T.Op, A ≤ m.Γ →
  (A.subgroupOf m.Γ).Normal → (¬ p ∣ A.relIndex m.Γ ∨ ∃ x I τ, m.Pt V x ∧ m.RationalPointInProof AlgebraicNumbersImpl x ∧ V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧
    T.SubringDerivationMvPowerSeriesData x (m.z (I 0)) (fun b => m.z (I b.succ)) τ ∧ ∀ f ∈ m.B V A, ∀ a, MvPowerSeries.coeff a (τ f) ∈ V) → m.Et V A
def SubgroupPrimeCondition_3 : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate) V K π s π' s' (p : ℕ) g, T.EvalIsCompactCondition → p.Prime → m.submoduleInProof_43 K → m'.submoduleInProof_43 K → m.ValuationCondition V K π s p →
  m'.ValuationCondition V K π' s' p → ∀ A ∈ T.Op, A ≤ m.Γ → A.map (MulAut.conj g).toMonoidHom ≤ m'.Γ → m.Et V A →
    m'.Et V (A.map (MulAut.conj g).toMonoidHom) → (∀ x, (∃ s : ℂˣ, m.Pt V (s • x)) ↔ ∃ s : ℂˣ, m'.Pt V (s • g • x)) → m.subsemiringDep V m' g
def ClosureIsPreconnectedCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) V K π s (p : ℕ), p.Prime → m.submoduleInProof_43 K → m.ValuationCondition V K π s p → m.DifferentiableExpCondition_2 V → ∀ A ∈ T.Op, A ≤ m.Γ →
  m.Et V A → ∀ w w', m.valuationInProof V w → m.valuationInProof V w' → ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → w'.valuation (T.ι f) < 1

end PureShimura.GradedRingModels
