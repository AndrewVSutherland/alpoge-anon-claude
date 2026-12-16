import P.PadicFrobeniusMethod.LocalFrobeniusData.SubalgebraForAllDataCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicPlaces
open Matrix Filter Topology
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)

abbrev valuationSubringArithmeticAction := ℂ ≃+* ℂ
structure mvPolynomialInProof_6 (p : ℕ) [Fact p.Prime] where
  v : MatrixSubmoduleArithmeticAction p
  K : Subfield ℂ
  W : Subring ℂ
  j : ℚ_[p] →+* ℂ
  hW : ∀ a, a ∈ W ↔ a ∈ K ∧ v.ν a ≤ 1
  hj : ∀ a, j a ∈ K ∧ v.ν (j a) = ‖a‖
  tendstoGtCompletion : ∀ x : ℕ → ℂ, Tendsto (fun i => v.ν (x (i + 1) - x i)) atTop (𝓝 0) →
    ∃ a, Tendsto (fun i => v.ν (x i - a)) atTop (𝓝 0) ∧ ((∀ i, x i ∈ K) → a ∈ K)
  existsMvPolynomialTotalDegree : (∀ a ∈ K, v.ν a < 1 → v.ν a ≤ (p : ℝ)⁻¹) ∧ ∀ a, v.ν a ≤ 1 → ∃ b ∈ K, v.ν (a - b) < 1
  den : ∀ a (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ v.ν (a - b) < ε
  traceEqSum : ∀ a, v.σ a ∈ K ↔ a ∈ K
variable {p n : ℕ} [Fact p.Prime] (u : mvPolynomialInProof_6 p)
def mvPolynomialInProof_6.G (b : Finset ℂ) : Set valuationSubringArithmeticAction := {σ | (∀ a, u.v.ν (σ a) = u.v.ν a) ∧ (∀ a ∈ u.K, σ a = a) ∧ ∀ a ∈ b, σ a = a}
def mvPolynomialInProof_6.IsAlgebraicSubringCondition (b : Finset ℂ) : Prop := ∀ a ∈ b, IsAlgebraic u.K a
def subsemiringMvPolynomial (G : Set valuationSubringArithmeticAction) (IsAlgebraicSubringCondition : Finset ℂ → Prop) (ρ : valuationSubringArithmeticAction → FlipCondition n ℤ_[p]) : Prop := ρ 1 = 1 ∧ (∀ σ ∈ G, ∀ τ ∈ G, ρ (σ * τ) = ρ σ * ρ τ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ b, IsAlgebraicSubringCondition b ∧ ∀ σ ∈ G, (∀ a ∈ b, σ a = a) → ∀ i i', ‖(ρ σ - 1) i i'‖ < ε
def mvPolynomialInProof_6.InlCondition (b : Finset ℂ) (ρ : valuationSubringArithmeticAction → FlipCondition n ℤ_[p]) : Prop := u.IsAlgebraicSubringCondition b ∧ subsemiringMvPolynomial (u.G b) u.IsAlgebraicSubringCondition ρ
def evalEqFderivGt (A : FlipCondition n ℤ_[p]) : FlipCondition n ℚ_[p] := A.map (↑)
abbrev addSubmonoidInProof (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin n × Fin n) R
def ev {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (Q : addSubmonoidInProof n ℚ_[p]) (A : FlipCondition n R) : R := MvPolynomial.eval₂ j (fun i => A i.1 i.2) Q
def factorialContainsSpecialLinear (j : ℚ_[p] →+* ℂ) (Q : addSubmonoidInProof n ℚ_[p]) (Θ : FlipCondition n ℂ) : Prop := ∀ N, Polynomial.X ^ N ∣ ev (Polynomial.C.comp j) Q
  (∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C))
def ApprSubringCondition (σ : valuationSubringArithmeticAction) (z : ℤ_[p]ˣ) : Prop := ∀ (i : ℕ) (ζ : ℂ), ζ ^ p ^ i = 1 → σ ζ = ζ ^ z.1.appr i
def PrimeOverCondition (O : Subring ℂ) (s : O →+* ℂ) (G G' : Set valuationSubringArithmeticAction) (ρ ρ' : valuationSubringArithmeticAction → FlipCondition n ℤ_[p]) : Prop := ∀ σ ∈ G, ∀ σ' ∈ G',
  (∀ a a' : O, σ a = a' → σ' (s a) = s a') → ρ' σ' = ρ σ
structure MetricBallCondition (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) : Prop where
  inj : Function.Injective e
  alg : ∀ a : ℂ, IsAlgebraic e.range a
  int : ∀ a, a ∈ O ↔ IsIntegral e.range a
def starStarMulEq {A : Type} [CommRing A] (e : A →+* ℂ) : Set valuationSubringArithmeticAction := {σ | ∀ f, σ (e f) = e f}
def MvPolynomialAevalCondition_7 (e : PowerSeries u.W →+* ℂ) (u' : mvPolynomialInProof_6 p) (s : ℂ →+* ℂ) : Prop :=
  ∀ f, s (e f) ∈ u'.W ∧ (u'.v.ν (s (e f)) < 1 ↔ (p : PowerSeries u.W) ∣ f)
structure MatrixMatrixCondition_2 (S : mvPolynomialInProof_6 p → (valuationSubringArithmeticAction → FlipCondition n ℤ_[p]) → FlipCondition n ℂ) : Prop where
  valuationIdentity_10 : ∀ (u : mvPolynomialInProof_6 p) b ρ ρ' (h : FlipCondition n ℚ_[p]), u.InlCondition b ρ → u.InlCondition b ρ' → (∀ σ ∈ u.G b, h * evalEqFderivGt (ρ σ) = evalEqFderivGt (ρ' σ) * h) →
    h.map u.j * S u ρ = S u ρ' * h.map u.j
  nat : ∀ (u u' : mvPolynomialInProof_6 p) (s : ℂ →+* ℂ) b b' ρ ρ', (∀ a, u'.v.ν (s a) = u.v.ν a) → (∀ a ∈ u.K, s a ∈ u'.K) → u.InlCondition b ρ →
    u'.InlCondition b' ρ' → PrimeOverCondition ⊤ (s.comp (Subring.subtype ⊤)) (u.G b) (u'.G b') ρ ρ' → S u' ρ' = (S u ρ).map s
  continuousOnGtFderiv_2 : ∀ (u : mvPolynomialInProof_6 p) b ρ, u.InlCondition b ρ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ ρ', u.InlCondition b ρ' →
    (∀ σ ∈ u.G b, ∀ i i', ‖(ρ' σ - ρ σ) i i'‖ < η) → ∀ i i', u.v.ν ((S u ρ' - S u ρ) i i') < ε
  loc : ∀ (u : mvPolynomialInProof_6 p) b ρ Q, u.InlCondition b ρ → (∀ σ ∈ u.G b, ev (RingHom.id _) Q (evalEqFderivGt (ρ σ)) = 0) → factorialContainsSpecialLinear u.j Q (S u ρ)
  cyc : ∀ (u : mvPolynomialInProof_6 p) b ρ (w : Fin n → ℤ), u.InlCondition b ρ → (∀ σ ∈ u.G b, ∀ z : ℤ_[p]ˣ, ApprSubringCondition σ z → ρ σ = diagonal fun i => (z ^ w i).1) →
    S u ρ = diagonal fun i => (w i : ℂ)
  constantCoeffEqAlgebraMap : ∀ (u : mvPolynomialInProof_6 p) (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (s₀ : O →+* ℂ) ρ ρ₀ (Q : addSubmonoidInProof n ℚ_[p]), MetricBallCondition u e O → subsemiringMvPolynomial (starStarMulEq e) (fun _ => True) ρ →
    (∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) → (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ starStarMulEq e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1) →
    (∀ f (a : O), a.1 = e f → s₀ a = (PowerSeries.constantCoeff f : u.W).1) → u.InlCondition ∅ ρ₀ → PrimeOverCondition O s₀ (starStarMulEq e) (u.G ∅) ρ ρ₀ →
    (∀ (u' : mvPolynomialInProof_6 p) (s : ℂ →+* ℂ) ρ', MvPolynomialAevalCondition_7 u e u' s → u'.InlCondition ∅ ρ' → PrimeOverCondition ⊤ (s.comp (Subring.subtype ⊤)) (starStarMulEq e) (u'.G ∅) ρ ρ' → ev u'.j Q (S u' ρ') = 0) →
    ev u.j Q (S u ρ₀) = 0
def PrimeMvPolynomialCondition_10 : Prop := ∀ (p n : ℕ) [Fact p.Prime], 2 < p → ∃ S, MatrixMatrixCondition_2 (p := p) (n := n) S
def PrimeMvPolynomialCondition_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : mvPolynomialInProof_6 p) (a : ℂ), 2 < p → ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧
  (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)

def IsAlgebraicInlIdentityCondition (D : Dt) (Q : MvPolynomial (Fin D.n) ℚ) : Prop := ∀ x : MatrixMvPolynomialCondition D.n ℚ,
  ∑ i, MvPolynomial.pderiv i Q * ((ad D.L ℚ x).map MvPolynomial.C *ᵥ MvPolynomial.X) i = 0
def intermediateFieldMatrix {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (σ : valuationSubringArithmeticAction) (y y' : MatrixMvPolynomialCondition D.n ℝ) (a : FlipCondition D.n ℤ_[p]) : Prop := ∃ w, C.SrcTgtCoreConditionToRData σ y y' w ∧
  ∀ j i i', (p : ℤ_[p]) ^ j ∣ a i i' - (w (p ^ j) i i' : ℤ_[p])
def IsAlgClosedCharZeroCondition_7 (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∀ y k, (S.C D).subalgebraInProof k y → ∀ r : ℕ, 0 < r → ∃ (p : ℕ) (_ : Fact p.Prime) (j : ℚ_[p] →+* ℂ)
  (θ : MatrixMvPolynomialCondition D.n ℂ) (ε : ℤˣ), ¬ p ∣ r ∧ (∀ Q, IsAlgebraicInlIdentityCondition D Q → MvPolynomial.aeval θ Q = MvPolynomial.aeval (ε • Complex.I • comapIdentity D.y₀) Q) ∧
    ∀ (k' : Top.dualNumber) (Q : addSubmonoidInProof D.n ℚ_[p]), FiniteDimensional ℚ k' →
      (∀ σ a, (∀ z ∈ k', σ z = z) → intermediateFieldMatrix (S.C D) σ y y a → ev (RingHom.id _) Q (evalEqFderivGt a) = 0) → factorialContainsSpecialLinear j Q (ad D.L ℂ θ)

end PureShimura.PadicPlaces
