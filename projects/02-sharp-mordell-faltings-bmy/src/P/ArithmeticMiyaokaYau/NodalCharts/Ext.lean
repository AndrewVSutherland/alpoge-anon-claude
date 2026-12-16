import P.ArithmeticMiyaokaYau.NodalCharts.Local
import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition4
import P.TranscendenceValuations.ErgodicHeights.Height

noncomputable section

namespace Arithmetic.Parshin

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting MvPolynomial
open scoped Classical

def ht {ι : Type} [Finite ι] (a : ι → AlgebraicClosureCarrier) : ℝ := heightImpl fun o : Option ι => o.elim 1 a

abbrev up {E : Type} [Field E] [Algebra E AlgebraicClosureCarrier] (a : E) : AlgebraicClosureCarrier := algebraMap E AlgebraicClosureCarrier a

def subalgebraInProof (E : Type) [Field E] [Algebra E AlgebraicClosureCarrier] (a : AlgebraicClosureCarrier) : Prop := ∃ c : E, up c = a

structure Ext (E : Type) [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] where
  inf : InfinitePlace E → AbsoluteValue AlgebraicClosureCarrier ℝ
  fin : FinitePlace E → AbsoluteValue AlgebraicClosureCarrier ℝ
  inf_eq : ∀ v (a : E), inf v (up a) = v a
  evalEqZero_10 : ∀ v (a : E), fin v (up a) = v a

def Ext.disjointUnionImpl {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] (T : Ext E) (φ : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ) : ℝ :=
  ∑ v, v.mult * φ (T.inf v) + ∑ᶠ v, φ (T.fin v)

structure ComputableIrreducibleCondition (F K : Type) [Field F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] (n : ℕ) where
  ρ : (AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) →* (K ≃+* K)
  z : Fin 2 → K
  G : MvPolynomial (Fin 2) AlgebraicClosureCarrier
  heightConjectureIffRoot : ∀ γ c, ρ γ (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K (γ c)
  fix : ∀ γ i, ρ γ (z i) = z i
  finsuppEqAdd : SmoothCurve.CoeffConditionCondition n z G
  rat : ∀ m, subalgebraInProof F (G.coeff m)

variable {F K : Type} [Field F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ} (C : ComputableIrreducibleCondition F K n)

def ComputableIrreducibleCondition.H : ℝ := ht fun m : C.G.support => C.G.coeff m

def ComputableIrreducibleCondition.RationalPointInProof (E : Type) [Field E] [Algebra E AlgebraicClosureCarrier] (φ : K) : Prop := ∀ γ, (∀ a : E, γ (up a) = up a) → C.ρ γ φ = φ

def toNNRealIdentity (n₀ n₁ : ℕ) : Finset ℕ := {2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1}

def IndexMatrixCondition {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier) : Prop :=
  n' + r = s ∧ LinearIndependent AlgebraicClosureCarrier u ∧ LinearIndependent AlgebraicClosureCarrier (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

section

variable (g n₀ n₁ N₀ m : ℕ) (X : Frame AlgebraicClosureCarrier K) {s : ℕ} (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K)

def natDegreeEqDet {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (w : ℕ)
    (f : Fin r → K) (Q : Fin r → PlaceImpl k K) : ℝ :=
  v (Matrix.of fun i j => (Q j).val (f i)).det * ∏ j, (⨅ l, v ((Q j).val X.x - b l)) ^ w

structure MatrixDerivationCondition [NumberField F] (A₀ : ℝ) : Prop where
  branch : AnalyticOnNhdSubfieldCondition X b
  card : asIdealEqP X + s ≤ N₀
  ne : ∀ i, b i ≠ 0
  intermediateFieldAlgebraicNumbers : ∀ (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) i, ∃ j, γ (b i) = b j
  rat : C.RationalPointInProof F X.x ∧ ∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (e w j)
  height : ht b ≤ A₀ * (C.H + 1)
  isOpenMemTarget : ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (A₀ * (C.H + 1)) ∧ ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ,
    IsNonarchimedean v → v (N₀.factorial : AlgebraicClosureCarrier) = 1 → ∀ w ∈ toNNRealIdentity n₀ n₁, CondSuccCondition v X b w (e w) (-Real.log (v M))

def NumberFieldGenusCondition_3 {r : ℕ} (u : Fin r → Fin s → AlgebraicClosureCarrier) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span AlgebraicClosureCarrier (.range f) = X.R m 0 → ∃ Z : Finset AlgebraicClosureCarrier, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E AlgebraicClosureCarrier] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ), (∀ a ∈ Z, subalgebraInProof E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ toNNRealIdentity n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → PlaceImpl AlgebraicClosureCarrier K, (∀ j, (Q j).oneLeFinrank 0 X.x) →
    Real.exp (l v) * natDegreeEqDet v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * valuationEqOne_2 (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * valuationEqOne_2 (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : AlgebraicClosureCarrier) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ),
    0 ≤ θ ∧ MonicCondition (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) ν u 0 θ ∧
    (2 * g - 2) * (θ + valuationEqOne_2 (T.fin v) b u r - valuationEqOne_2 (T.fin v) b u 1) + 3 * ν * rankLeMinpoly (T.fin v) (up (q ν)) ≤ y (T.fin v)) →
    T.disjointUnionImpl l ≤ m * (m - 1) / 2 * T.disjointUnionImpl y + finrank ℚ E * (A + ε * h)

end

def DimCondition : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (C : ComputableIrreducibleCondition F K n), genusImpl AlgebraicClosureCarrier K = g →
    ∃ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K), MatrixDerivationCondition C g n₀ n₁ N₀ X b e A₀ ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → AlgebraicClosureCarrier), IndexMatrixCondition p b u → ∀ ε > 0,
        NumberFieldGenusCondition_3 g n₀ n₁ N₀ m X b e u ε (A₀ * (C.H + 1) + A m s n' p ε)

section

variable (X : Frame AlgebraicClosureCarrier K)

def AlgebraMapIntermediateFieldCondition (V : ValuationSubring K) (v : AbsoluteValue AlgebraicClosureCarrier ℝ) : Prop := ∀ a, algebraMap AlgebraicClosureCarrier K a ∈ V ↔ v a ≤ 1

def ArithmeticCondition_73 (A : Set K) (w : ℕ) (φ : K) : Prop := ∃ c ∈ A, ∃ u, φ = c * (X.D u / u) ^ w

def DimSubmoduleCondition [NumberField F] (g : ℕ) (l : FinitePlace F) (ν : ℕ) : Prop := ∃ (G : ∀ w, Fin (dim g w) → K)
  (T : Finset (Set K)), (∀ w ≥ 2, Submodule.span AlgebraicClosureCarrier (.range (G w)) = X.R w 0 ∧ ∀ j, C.RationalPointInProof F (G w j)) ∧
  ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → AlgebraicClosureCarrier) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, AlgebraMapIntermediateFieldCondition V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, AlgebraMapIntermediateFieldCondition V v → ∃ θ, θ ≠ 0 ∧ ArithmeticCondition_73 X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.RationalPointInProof F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap AlgebraicClosureCarrier K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → ArithmeticCondition_73 X V.nonunits 2 (G 2 j))

def FramePolynomialCondition (σ : AlgebraicClosureCarrier →+* ℂ) (m : ℕ) (φ : K) : Prop := ∀ (Y : Frame AlgebraicClosureCarrier K) (d p : Polynomial AlgebraicClosureCarrier) (i : ℕ),
  C.RationalPointInProof F Y.x → 0 < i → Polynomial.aeval (AdjoinSimple.gen AlgebraicClosureCarrier Y.x) p =
    Algebra.trace AlgebraicClosureCarrier⟮Y.x⟯ K ((φ * (Y.D X.x * Polynomial.aeval Y.x d) ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖d.eval₂ σ T‖ ^ 2) ≤ 1

end

def NumberFieldWeierstrassCurveCondition_5 : Prop := ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ,
  ∀ (F E K : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] [Field K]
    [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (C : ComputableIrreducibleCondition F K n) (X : Frame AlgebraicClosureCarrier K) (r : FinitePlace F →₀ ℕ) (N : ℕ) (s : Fin N → K)
    (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
    subalgebraInProof F ≤ subalgebraInProof E → finrank ℚ F ≤ d → genusImpl AlgebraicClosureCarrier K = g → C.RationalPointInProof F X.x →
    (∀ l, 2 * g - 2 ≤ r l ∨ ∃ ν, DimSubmoduleCondition C X g l ν ∧ 3 * ν ≤ r l) → (∀ j, C.RationalPointInProof E (s j)) → LinearIndependent AlgebraicClosureCarrier s →
    Submodule.span AlgebraicClosureCarrier (.range s) = X.R m 0 →
    (∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : AlgebraicClosureCarrier →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) → FramePolynomialCondition C X σ m (∑ j, up (γ v i j) • s j)) →
    (∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue AlgebraicClosureCarrier ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
      AlgebraMapIntermediateFieldCondition V v' → ArithmeticCondition_73 X V m (∑ j, up (γ' v i j) • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
      ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤
        finrank ℚ E * (m ^ 2 / 2 * ((r.sum (fun l k => k * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) +
          (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) / finrank ℚ F + ε * C.H) + A)

end Arithmetic.Parshin
