import P.SiegelModularVarieties.TangentSpaceHeights.IdealValuationSubringCondition
import P.SiegelThetaBounds.IntegralClosureBounds.StabIndep

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open Matrix Complex SiegelModularVarieties OptimalSubvarieties Filter Topology
open MvPolynomial (aeval)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht logDiscr_2 submoduleInProof_3 PrimrecConstCondition tendstoGtAtTop_2 derivLogDeriv hasDerivAtGtEval)
open OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open MixedSiegelBounds.H (MatrixPosDefCondition_4 comapIdentity)

def MetricBallCondition {γ ν : Type} [Fintype ν] (Y : ℕ) (κ : γ → ℂ) (x v : ν → ℂ) : Prop := ∃ y : ℂ → ν → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧
  HasDerivAt y v 0 ∧ ∀ f, subringInProof_5 Y f → aeval (Sum.elim κ x) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim κ (y s)) f = 0
def fderivEqZero {ι σ F : Type} [Field F] (y : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) (s : σ) (j : ι) : F :=
  -aeval (y ∘ elimIdentity_3 I j) (MvPolynomial.pderiv (some s) (P j)) / aeval (y ∘ elimIdentity_3 I j) (MvPolynomial.pderiv none (P j))
def SubfieldSubringCondition : Prop := ∀ (ι σ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F] (Y Z : ℕ) (z : ι → F) (I : σ → ι) P,
  HasDerivAtCondition Y Z z I P → ContainsSpecialLinearImpl Y → Fintype.card ι ≤ Y → iteratedTower 20 Y ≤ Z → ∃ q : Set (MvPolynomial ι ℤ), (∀ f ∈ q, aeval z f = 0) ∧
    (∀ f, subringInProof_5 Y f → aeval z f = 0 → f ∈ q) ∧ (∀ 𝒟, (∀ j, natDegreeBound MvPolynomial.X 𝒟 (MvPolynomial.rename (elimIdentity_3 I j) (P j)) ∈ q) →
      ∀ f ∈ q, natDegreeBound MvPolynomial.X 𝒟 f ∈ q) ∧ ∀ s, ∀ f ∈ q, ∃ f' ∈ q, ∀ (K : Type) [Field K] (y : ι → K),
      (∀ j, aeval (y ∘ elimIdentity_3 I j) (MvPolynomial.pderiv none (P j)) ≠ 0) →
        aeval y f' = (∏ j, aeval (y ∘ elimIdentity_3 I j) (MvPolynomial.pderiv none (P j))) * natDegreeBound y (fderivEqZero y I P s) f
def MvPolynomialElimCondition_3 : Prop := ∀ (γ ν : Type) [Fintype γ] [Fintype ν] (k : snocLast) (X Y : ℕ) (κ : γ → k) (x : ν → k),
  mvPolynomialInProof_2 X Y (Sum.elim κ x) → ∀ v ∈ submoduleInProof_86 (iteratedTower 4 X) κ x, MetricBallCondition Y (comapIdentity κ) (comapIdentity x) (comapIdentity v)
def MvPolynomialMvPolynomialCondition_7 : Prop := ∀ (ι : Type) [Fintype ι] (k : snocLast) (X Y : ℕ) (z : ι → k) (𝒟 : ι → MvPolynomial ι ℤ) (c : ℂ), mvPolynomialInProof_2 X Y z →
  (∀ j, subringInProof_5 Y (𝒟 j)) → (fun j => aeval z (𝒟 j)) ∈ submoduleInProof_186 (iteratedTower 4 X) z → ∀ y : ℂ → ι → ℂ, y 0 = comapIdentity z →
  (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt y (fun j => c * aeval (y s) (𝒟 j)) s) →
    ∀ f, subringInProof_5 Y f → aeval z f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (y s) f = 0
variable {g r M : ℕ}
def ElimMvPolynomialCondition_2 (N : ℕ) (T : Pt (g + r)) (c₀ : Ox r → toLexInProof g M) : Prop := ∀ v : elimAddCases g r M → ℂ,
  MetricBallCondition N (fun o : Option (toLexInProof g M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (matrixIdentity_3 M (c₀ none) (rankLeMinpoly T)))
    (fun p => OptimalSubvarieties.co M T p / OptimalSubvarieties.co M T (p.1, c₀ p.1)) v →
  ∃ Δ : Pt (g + r), Δ.IsSymm ∧ rankLeMinpoly Δ = 0 ∧ ∀ p, v p = derivLogDeriv M (rankLeMinpoly T) (c₀ p.1) (valueNonpos T p.1) (valueNonpos Δ p.1) p.2
def SubringNumberFieldCondition_7 : Prop := ∀ g M, subringInProof 7 g M → ∀ r R, repEqTop g r M R → ∀ T ∈ detEqUniv g r, ∀ c₀ : Ox r → toLexInProof g M,
  (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → ElimMvPolynomialCondition_2 (E 10 R) T c₀
def FinrankAbsoluteValueCondition {ν : Type} {k : snocLast} [NumberField k] (W : Submodule k (ν → k)) (x : ν → k) (supportLeLog : ValuationSubring ℂ → Prop)
    (Y : ℝ) : Prop := ∀ (τ : Type) [Fintype τ] (ρ a n : ℕ) (d : Fin ρ → ν → k) (logLeNatAbs : ν → Bool) (t : τ → k) (y y' : k),
  0 < a → ρ = Module.finrank k W → (∀ i, d i ∈ W) → y' ≠ 0 →
  (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, logLeNatAbs j = true → x j ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
      (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ supportLeLog O → v (x j) = 1) ∧ ∀ E R, submoduleInProof_103 v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
      IntermediateFieldBaseSubmoduleSum v (castHomEqIffEq logLeNatAbs x d) (maxAbsoluteValue v logLeNatAbs x) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) → decreasingByInProof (y / y') ≤ a * Y + n * (ht t + 1)

abbrev expSym (M : ℕ) (T : Pt (g + r)) := {c : Ox r → toLexInProof g M // ∀ o, OptimalSubvarieties.co M T (o, c o) ≠ 0}
instance (T : Pt (g + r)) : Fintype (expSym M T) := Fintype.ofFinite _
structure EncArrTopEncData (g r M : ℕ) (k : snocLast) (X α : Type) where
  T : Pt (g + r)
  c₀ : expSym M T
  e : X → Ox r → ℤ
  𝒟 : toLexInProof g M → toLexInProof g M → toLexInProof g M → MvPolynomialMulIdentityCondition g M
  W : toLexInProof g M → MvPolynomialMulIdentityCondition g M
  a : α → k
  ζ : k
  u : toLexInProof g M → k
  x : expSym M T × (elimAddCases g r M ⊕ X) → k
  A : Ox r → toLexInProof g M → toLexInProof g M → k
  supportLeLog : ValuationSubring ℂ → Prop
namespace EncArrTopEncData
variable {k : snocLast} {X α : Type} [Fintype X] [Fintype α] (D : EncArrTopEncData g r M k X α)
abbrev expSymElim := expSym M D.T × (elimAddCases g r M ⊕ X)
abbrev Φ := expSym M D.T × X
def AlgebraicClosureMvPolynomialCarrier : α ⊕ Option (Fin 4 × toLexInProof g M) → k := Sum.elim D.a (mvPowerSeriesDegree D.ζ D.u 0 0)
def submoduleInProof (v : D.expSymElim → k) (p : elimAddCases g r M) : k := ∑ c, D.A p.1 p.2 c * v (D.c₀, .inl (p.1, c))
def rangeIdentity_3 (v : D.expSymElim → k) (j : D.Φ) : k := (D.x (j.1, .inr j.2))⁻¹ * v (j.1, .inr j.2)
def adjugateEqDet (δ : D.expSymElim → k) (φ : D.Φ → k) (c : expSym M D.T) (χ : X) : k := φ (c, χ) - ∑ o, D.e χ o *
  aeval (mvPowerSeriesDegree D.ζ D.u (fun b => D.submoduleInProof δ (o, b)) fun b => D.x (c, .inl (o, b))) (D.W (c.1 o))
def Tn (v : D.expSymElim → k) (Δ : Pt (g + r)) : Prop := Δ.IsSymm ∧ rankLeMinpoly Δ = 0 ∧ ∀ c : expSym M D.T,
  (∀ p, (v (c, .inl p) : ℂ) = derivLogDeriv M (rankLeMinpoly D.T) (c.1 p.1) (valueNonpos D.T p.1) (valueNonpos Δ p.1) p.2) ∧
  ∀ χ, (D.rangeIdentity_3 v (c, χ) : ℂ) = ∑ o, D.e χ o * pImpl M D.T Δ (c.1 o) o 0 0
def SubmoduleUnivCondition (v : AbsoluteValue k ℝ) (c : expSym M D.T) : Prop := ∀ p, v (D.x (c, .inl p)) ≤ 1
structure SubringLamCondition (N : ℕ) : Prop where
  factorialBound : ContainsSpecialLinearImpl N
  card : 2 * Fintype.card D.expSymElim + Fintype.card (α ⊕ CanonicalHeightsSubMembership g r M X) ≤ N
  mem : D.T ∈ detEqUniv g r
  ζ : (D.ζ : ℂ) = ThetaGaloisOrbits.mvPolynomialInProof_7 M
  u : ∀ c, (D.u c : ℂ) = matrixIdentity_3 M (D.c₀.1 none) (rankLeMinpoly D.T) c
  x : ∀ c j, (D.x (c, j) : ℂ) = genIdentity c.1 D.e D.T j
  jt : mvPolynomialWittVector_2 (rankLeMinpoly D.T) (D.c₀.1 none) D.𝒟 D.W
  sq : ∀ c, MatrixPosDefCondition_4 N (D.W c) ∧ ∀ a b, MatrixPosDefCondition_4 N (D.𝒟 c a b)
  e : ∀ χ, ∑ o, D.e χ o = 0 ∧ ∀ o, (D.e χ o).natAbs ≤ N
  cons : ∃ (n : ℤ) (s : Finset (PrimrecConstCondition r)) (b : PrimrecConstCondition r → X), n ≠ 0 ∧ n.natAbs ≤ N ∧
    ∀ χ o, n * D.e χ o = ∑ μ ∈ s, D.e χ (some μ) * D.e (b μ) o
  A : ∀ o w b, derivLogDeriv M (rankLeMinpoly D.T) (D.c₀.1 none) 0 w b = ∑ c, D.A o b c * derivLogDeriv M (rankLeMinpoly D.T) (D.c₀.1 o) (valueNonpos D.T o) w c
  tan : ElimMvPolynomialCondition_2 N D.T D.c₀.1
  om : ∀ (v : AbsoluteValue k ℝ) E c o, submoduleInProof_103 v E → v 2⁻¹ ≤ E → (∀ b, v (D.u b) ≤ E ∧ v (D.u b)⁻¹ ≤ E) → D.SubmoduleUnivCondition v c →
    ∃ A : toLexInProof g M → toLexInProof g M → k, (∀ a b, v (A a b) ≤ E ^ N) ∧
      ∀ w b, derivLogDeriv M (rankLeMinpoly D.T) (D.c₀.1 none) 0 w b = ∑ a, A b a * derivLogDeriv M (rankLeMinpoly D.T) (c.1 o) (valueNonpos D.T o) w a
  tor : ∀ (v : AbsoluteValue k ℝ) c χ (O : ValuationSubring ℂ), D.SubmoduleUnivCondition v c → (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ D.supportLeLog O →
    v (D.x (c, .inr χ)) = 1
  par : ∀ (Δ : Pt (g + r)) (S : Pt r), Δ.IsSymm → rankLeMinpoly Δ = 0 → S.IsSymm →
    (∀ f, subringInProof_5 N f → aeval (Sum.elim (comapIdentity D.a) (genIdentity D.c₀.1 D.e D.T)) f = 0 →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (comapIdentity D.a) (genIdentity D.c₀.1 D.e (constantCoeffEqAlgebraMap D.T Δ S s))) f = 0) →
    ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), genIdentity D.c₀.1 D.e (constantCoeffEqAlgebraMap D.T Δ S s) j = genIdentity D.c₀.1 D.e D.T j
end EncArrTopEncData
def subringInProof_3 (P : ∀ {g r M : ℕ} {k : snocLast} [NumberField k] {X α γ : Type} [Fintype X] [Fintype α] [Fintype γ],
    EncArrTopEncData g r M k X α → ℕ → (γ → k) → Prop) : Prop := ∀ g r M (k : snocLast) [NumberField k] (X α γ : Type) [Fintype X] [Fintype α]
  [Fintype γ] (D : EncArrTopEncData g r M k X α) N (κ : γ → k), D.SubringLamCondition N → Set.range D.AlgebraicClosureMvPolynomialCarrier ⊆ Set.range κ → P D N κ
def SubringMvPolynomialCondition_4 : Prop := subringInProof_3 fun D N κ => ∀ X Y, N ≤ X → mvPolynomialInProof_2 X Y (Sum.elim κ D.x) → ∀ v ∈ submoduleInProof_86 (iteratedTower 4 X) κ D.x, ∃ Δ, D.Tn v Δ
def SubringCardCondition_3 : Prop := subringInProof_3 fun {_ _ _ k} _ {_ _ γ} _ _ _ D N κ => ∀ (γ' : Type) [Fintype γ'] (κ' : γ' → k) Y δ Δ φ, N ≤ Y →
  Fintype.card γ ≤ Y → δ ∈ submoduleInProof_86 Y κ D.x → D.Tn δ Δ → Set.range κ ∪ Set.range (D.submoduleInProof δ) ⊆ Set.range κ' →
  Sum.elim (0 : D.expSymElim → k) φ ∈ submoduleInProof_86 (iteratedTower 9 Y) κ' (Sum.elim D.x (D.rangeIdentity_3 δ)) →
    (fun j : D.expSymElim => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2) ∈ submoduleInProof_86 Y κ D.x
def SubringRangeCondition : Prop := subringInProof_3 fun {_ r M _} _ {_ _ _} _ _ _ D N κ => ∀ δ Δ φ, D.Tn δ Δ → Set.range (D.submoduleInProof δ) ⊆ Set.range κ →
  Sum.elim δ φ ∈ submoduleInProof_86 (iteratedTower 9 N) κ (Sum.elim D.x (D.rangeIdentity_3 δ)) → ∃ S : Pt r, S.IsSymm ∧ ∀ c χ, (D.adjugateEqDet δ φ c χ : ℂ) =
    ∑ o, D.e χ o * (hasDerivAtGtEval M (rankLeMinpoly D.T) (D.c₀.1 none) 0 (valueNonpos Δ o) + 2 * Real.pi * I * (2 * atTopElim S o))
def SubfieldAddSubmonoidCondition : Prop := subringInProof_3 fun D N κ => ∀ X Y δ Δ φ, iteratedTower 9 N ≤ X → mvPolynomialInProof_2 X Y (Sum.elim κ (Sum.elim D.x (D.rangeIdentity_3 δ))) → D.Tn δ Δ →
  Set.range (D.submoduleInProof δ) ∪ Set.range (D.adjugateEqDet δ φ D.c₀) ⊆ Set.range κ →
  Sum.elim δ φ ∈ submoduleInProof_86 (iteratedTower 4 X) κ (Sum.elim D.x (D.rangeIdentity_3 δ)) → δ = 0
def EncArrTopEncData.MvPolynomialMemEvalIsPrimeData {k : snocLast} {X α : Type} (D : EncArrTopEncData g r M k X α) {ρ : ℕ} (d : Fin ρ → D.expSymElim → k) : Prop :=
  ∃ I : Fin ρ → elimAddCases g r M, (Matrix.of fun j i => D.submoduleInProof (d i) (I j)) = 1
def ArtinLSeriesImpl : Prop := subringInProof_3 fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.expSymElim → k)) (Y : ℝ), W ≠ ⊥ →
  (∀ v ∈ W, ∃ Δ, D.Tn v Δ) → FinrankAbsoluteValueCondition W D.x D.supportLeLog Y → ht κ + 1 ≤ Y →
  (∃ δ ∈ W, δ ≠ 0 ∧ D.submoduleInProof δ = 0 ∧ D.adjugateEqDet δ 0 D.c₀ = 0 ∧ ht (D.rangeIdentity_3 δ) ≤ iteratedTower 9 N * Y) ∨ ∃ (ρ : ℕ) (d : Fin (ρ + 1) → D.expSymElim → k),
    ρ + 1 = Module.finrank k W ∧ (∀ i, d i ∈ W) ∧ D.MvPolynomialMemEvalIsPrimeData d ∧ ht (D.submoduleInProof (d 0)) ≤ iteratedTower 9 N * Y
def AddSubgroupRowCondition : Prop := subringInProof_3 fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.expSymElim ⊕ D.Φ → k)) (Y : ℝ) ρ
  (d : Fin (ρ + 1) → D.expSymElim → k) (φ : Fin (ρ + 1) → D.Φ → k), ρ + 1 = Module.finrank k W →
  (∀ i, Sum.elim (d i) (φ i) ∈ W ∧ ∃ Δ, D.Tn (d i) Δ) → D.MvPolynomialMemEvalIsPrimeData d → Set.range (D.submoduleInProof (d 0)) ⊆ Set.range κ →
  (∀ c, D.adjugateEqDet (d 0) (φ 0) c = D.adjugateEqDet (d 0) (φ 0) D.c₀) → FinrankAbsoluteValueCondition W (Sum.elim D.x (D.rangeIdentity_3 (d 0))) D.supportLeLog Y → ht κ + 1 ≤ Y →
    ht (D.adjugateEqDet (d 0) (φ 0) D.c₀) ≤ iteratedTower 9 N * Y
def SubringPullCondition : Prop := subringInProof_3 fun {_ _ _ k} _ {_ _ _} _ _ _ D N _ => ∀ t, submoduleInProof_3 k D.supportLeLog t →
  ht D.x ≤ E 3 N * (ht D.AlgebraicClosureMvPolynomialCarrier + (logDiscr_2 k + t + Module.finrank ℚ k))
def HImageDisjointAckConditionCondition : Prop := SubringPullCondition → SubringConditionMvPolynomial_2

end MixedSiegelBounds.ThetaHeightBounds
