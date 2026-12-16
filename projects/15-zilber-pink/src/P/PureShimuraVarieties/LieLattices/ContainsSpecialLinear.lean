import P.PureShimuraVarieties.ProjectiveEmbeddings.PtsTailGtCondition
import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.ShimuraDatumOperations.PullCondition
import P.PureShimuraVarieties.LieLattices.LieTop

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix MvPolynomial

structure valuationSubringInProof (p : ℕ) where
  V : ValuationSubring ℂ
  lt : V.valuation p < 1
variable {p : ℕ} (v : valuationSubringInProof p) {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
def valuationSubringInProof.ValuationValuationSubringCondition (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x ^ p) < 1
def valuationSubringInProof.IsAlgebraicValuationCondition (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x) < 1
abbrev isAlgebraicIff {n : ℕ} (A : FlipCondition n ℤ) : FlipCondition n ℚ := A.map Int.cast
abbrev idealEqFinrank {n : ℕ} (A : FlipCondition n ℚ) : FlipCondition n ℂ := A.map Rat.cast
def algebraicIndependentEqZero {D' : Dt} (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : MatrixMvPolynomialCondition D'.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def DenEqvCondition (D D' : Dt) (d : ℕ) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := 0 < d ∧ D.Hom D' α ∧ ∃ β, D'.Hom D β ∧
  β * α = 1 ∧ α * β = 1 ∧ ∀ i j, (d * α i j).den = 1 ∧ (d * β j i).den = 1
def Eqv {n : ℕ} (l M : ℕ) (α β : FlipCondition n ℚ) : Prop := ∃ (k : ℕ) (A : FlipCondition n ℤ), (l : ℚ) ^ k • (α - β) = (M : ℚ) • isAlgebraicIff A
def subalgebraMvPolynomial (D : Dt) (j : ℕ) (α β : FlipCondition D.n ℚ) : Prop := ∀ x : MatrixMvPolynomialCondition D.n ℂ, (∀ i, x i ∈ v.V) → (∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0) →
  ∀ i, ∃ w ∈ v.V, (idealEqFinrank (α - β) *ᵥ x) i = p ^ j * w
def mvPolynomialInProof_3 (D : Dt) (M j : ℕ) : Set (memPts D.n) := {γ | γ ∈ D.subMembership M ∧ subalgebraMvPolynomial v D j (isAlgebraicIff γ.1) 1}
def HasDerivAtCondition (i : Fin (C.r 3)) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ C.θ 3 y i ≠ 0 ∧ (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧
  ∃ T ∈ C.𝒯 3, ∀ j ∈ T, v.V.valuation (C.θ 3 y j / C.θ 3 y i) = 1
def MvPolynomialIsHomogeneousCondition_4 (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ i, HasDerivAtCondition v C i y
def Bd (M : ℕ) (i : Fin (C.r 3)) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := (∀ y, HasDerivAtCondition v C i y → f y ∈ v.V) ∧
  ∀ y₀ ∈ D.X, C.θ 3 y₀ i ≠ 0 → ∃ (k : ℕ) (P Q : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous k ∧ Q.IsHomogeneous k ∧
    eval (C.θ M y₀) Q ≠ 0 ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → f y * eval (C.θ M y) Q = eval (C.θ M y) P
def submoduleAddSubmonoid (M j : ℕ) (y y' : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ i, HasDerivAtCondition v C i y ∧ HasDerivAtCondition v C i y' ∧ ∀ f, Bd v C (M * p ^ j) i f →
  (∀ γ ∈ mvPolynomialInProof_3 v D M j, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → f (arithmeticAction γ x) = f x) → v.V.valuation (f y - f y') < 1
def subfieldInProof_2 (h : MvPolynomial (Fin (C.r 3)) v.V) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  ∃ i, HasDerivAtCondition v C i y ∧ v.V.valuation (aeval (fun j => C.θ 3 y j / C.θ 3 y i) h) = 1
def lamInProof (M j : ℕ) : Prop := ∀ y y', submoduleAddSubmonoid v C 3 0 y y' → (∃ γ ∈ D.subMembership 3, submoduleAddSubmonoid v C M j (arithmeticAction γ y) y') ∧
  ∀ γ ∈ D.subMembership 3, submoduleAddSubmonoid v C M j (arithmeticAction γ y) y → γ ∈ mvPolynomialInProof_3 v D M j
def IntermediateFieldIsAlgebraic {D' : Dt} (C' : D'.BaseBaseIsAlgebraicYData) (M j d : ℕ) : Prop :=
  ∀ α y y', DenEqvCondition D D' d α → submoduleAddSubmonoid v C (M * d ^ 2) j y y' → submoduleAddSubmonoid v C' M j (algebraicIndependentEqZero α y) (algebraicIndependentEqZero α y')
def ValuationSubringIdealCondition (M j : ℕ) : Prop := ∀ (k : IntermediateField ℚ ℂ) σ y u, (∀ i i', C.θ 3 y i / C.θ 3 y i' ∈ k) →
  (∀ x ∈ v.V, IsAlgebraic k x → v.V.valuation (σ x - x) < 1) → MvPolynomialIsHomogeneousCondition_4 v C y → C.SrcTgtCoreConditionToRData σ y y u →
  expSym M (u M) 1 ∧ subalgebraMvPolynomial v D j (isAlgebraicIff (u (p ^ j))) 1
def ActValidCondition (n p : ℕ) : Set ℕ := {M | 0 < M ∧ ∀ l, l.Prime → l ∣ M → ¬ p ∣ l * Nat.card (GL (Fin n) (ZMod l))}
def PrimeValuationSubringCondition_2 (S : EvenAevalIdentityValuationData) : Prop := ∀ D D' : Dt, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ → ∀ v : valuationSubringInProof p,
  (∀ M ∈ ActValidCondition D.n p, lamInProof v (S.C D) (3 * M) 0 ∧ ∀ d ∈ ActValidCondition D.n p, IntermediateFieldIsAlgebraic v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, DenEqvCondition D D' d α → MvPolynomialIsHomogeneousCondition_4 v (S.C D) y → MvPolynomialIsHomogeneousCondition_4 v (S.C D') (algebraicIndependentEqZero α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → MvPolynomialIsHomogeneousCondition_4 v (S.C D) y

def ValuationPrimesFinrankCondition (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 U : CoeffConstantZeroCondition D.n) : Prop := D.valuationPrimes U c ∧ (∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) ∧
  Module.finrank ℚ U = 3 * Module.finrank ℚ ↥(U ⊓ 𝔱) ∧ ∀ x ∈ U, IsNilpotent (ad D.L ℚ x) → x = 0
def ContainsSpecialLinearImpl (D : Dt) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) : Prop := D.IntegralIdentityLogCondition 𝔱 c ∧ (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧
  D.pp c ≤ ⨆ U, ⨆ _ : ValuationPrimesFinrankCondition c 𝔱 U, submoduleInProof_2 U
def NumberFieldFinrankCondition_2 : Prop := ∀ D, Top.CastAddCondition D → ∃ 𝔱, ContainsSpecialLinearImpl D D.y₀ 𝔱
def ContainsSpecialLinearElimCard_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (ι : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L),
  (∀ (τ : L →+* ℂ) a, τ (ι a : L) = starRingEnd ℂ (τ a)) → (∃ a, ι a ≠ a) → ∀ m : ℕ, 0 < m →
  ∃ (N₀ : ℕ) (f : Polynomial ℤ), 0 < N₀ ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (f.map (Int.castRingHom (ZMod p))).Splits →
    ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal → (p : NumberField.RingOfIntegers L) ∈ P →
      ∃ a, a * ι a = p ^ 2 ∧ (m : NumberField.RingOfIntegers L) ∣ a - p ∧
        Ideal.span {a} * P.map ι = Ideal.span {(p : NumberField.RingOfIntegers L)} * P
def DimFinrankCondition (𝔱 : CoeffConstantZeroCondition D.n) (m : ℕ) (h : MatrixMvPolynomialCondition D.n ℂ) (δ : FlipCondition D.n ℚ) : Prop := (∃ j, DenEqvCondition D D (p ^ j) δ) ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧
  Eqv p m δ 1 ∧ ∀ (x : MatrixMvPolynomialCondition D.n ℂ) (k : ℤ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = (k : ℂ) • x → idealEqFinrank δ *ᵥ x = l • x →
    v.V.valuation l = v.V.valuation p ^ k
def OverValuationCondition_2 (r m : ℕ) (c : MatrixMvPolynomialCondition D.n ℝ) (U : CoeffConstantZeroCondition D.n) : Prop := ∀ (k : ℕ) (h h' : MvPolynomial (Fin (C.r 3)) v.V),
  h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y ∈ D.submoduleSubmodule U c, subfieldInProof_2 v C h y) → (∃ y ∈ D.submoduleSubmodule U c, subfieldInProof_2 v C h' y) →
  ∃ j α, DenEqvCondition D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
    (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ subfieldInProof_2 v C (h * h') (algebraicIndependentEqZero α c)
def frameInProof (α : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ σ y' u, v.ValuationValuationSubringCondition σ → C.SrcTgtCoreConditionToRData σ y y' u → ∀ M j : ℕ, M.Coprime p →
  ∃ γ ∈ D.subMembership 3, submoduleAddSubmonoid v C (3 * M) j (arithmeticAction γ (algebraicIndependentEqZero α y)) y' ∧ Eqv p (3 * M) (isAlgebraicIff γ.1 * α) (isAlgebraicIff (u (3 * M))) ∧
    subalgebraMvPolynomial v D j (isAlgebraicIff γ.1 * α) (isAlgebraicIff (u (p ^ j)))
structure ArithmeticCondition (r m : ℕ) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) (δ : FlipCondition D.n ℚ) : Prop where
  mulEqPow_2 : DimFinrankCondition v 𝔱 m (Complex.I • comapIdentity c) δ
  mvPolynomialEqLam : ∀ h ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ))),
    (∀ (x : MatrixMvPolynomialCondition D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', DimFinrankCondition v 𝔱 m h δ'
  fix : ∀ σ, v.ValuationValuationSubringCondition σ ∨ v.IsAlgebraicValuationCondition σ → σ (C.ζ 3) = C.ζ 3 ∧ ∃ u, C.SrcTgtCoreConditionToRData σ c c u
  dense : OverValuationCondition_2 v C r m c ⊤ ∧ ∀ U, ValuationPrimesFinrankCondition c 𝔱 U → OverValuationCondition_2 v C r m c U ∧ ∀ y ∈ D.submoduleSubmodule U c, MvPolynomialIsHomogeneousCondition_4 v C y
  towerImpl : ∀ M j : ℕ, M.Coprime p → lamInProof v C (3 * M) j ∧ ValuationSubringIdealCondition v C M j ∧ ∀ d : ℕ, d.Coprime p → IntermediateFieldIsAlgebraic v C C (3 * M) j d
  idealIdentity_2 : frameInProof v C δ c ∧ ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ subfieldInProof_2 v C h c ∧
    ∀ y, subfieldInProof_2 v C h y → ∃ γ ∈ D.subMembership 3, frameInProof v C (δ * isAlgebraicIff γ.1) y
  spanEqTop : ∀ σ u (π : ℂ), v.IsAlgebraicValuationCondition σ → C.SrcTgtCoreConditionToRData σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
    ((idealEqFinrank (isAlgebraicIff (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.natDegreeNeEval_2 c)) i j) < 1

structure DepTauCardDepData where
  N : ℕ
  L : LieLattice N
  w : Fin N → Fin 3
  grImpl : ∀ a b c, L.c a c b ≠ 0 → (w c : ℕ) + 1 = w a + w b
  m : ℕ
  low : Fin m ≃ {a // w a = 0}
variable [Fact p.Prime] (s : DepTauCardDepData)
def FrameMatrixCondition {R : Type} [CommRing R] (k : R) (G : FlipCondition s.N R) : Prop := ∀ x, k • (G * ad s.L R x) = ad s.L R (G *ᵥ x) * G
def Frame (y : MatrixMvPolynomialCondition D.n ℝ) (E : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := E.rank = s.N ∧
  (∀ x, E * ad D.L ℂ x = ad s.L ℂ (E *ᵥ x) * E) ∧ (∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.ofRealIdentity_2 y' *ᵥ x = 0) ∧
    (E * D.natDegreeNeEval_2 y).rank = s.m ∧ ∀ a, (s.w a ≠ 2 → E a ᵥ* D.natDegreeNeEval_2 y = 0) ∧ (s.w a = 0 → E a ᵥ* D.pm y = E a)
structure EtaleCoordinates (M : ℕ) where
  R : Type
  [ring : CommRing R]
  tendstoGtCompletion : IsAdicComplete (Ideal.span {(p : R)}) R
  aevalMemSubmodule_2 : IsRegular (p : R)
  t : Fin s.m → R
  etaleLam : ∃ f : MvPolynomial (Fin s.m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → MatrixMvPolynomialCondition s.N R
  evalEqZero_7 : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  flipCondition : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  subringInProof_3 : (R →+* v.V) → MatrixMvPolynomialCondition D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  ex : ∀ x x' y E, subringInProof_3 x y E → (∀ c, (∀ i, d i c = 0) → x' c = x c) → ∃ y' E', subringInProof_3 x' y' E'
  fr : ∀ x y E, subringInProof_3 x y E → MvPolynomialIsHomogeneousCondition_4 v C y ∧ Frame s y E ∧ ∀ y' E', subringInProof_3 x y' E' ↔
    ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  metricStrictBound : ∀ x y E, subringInProof_3 x y E → ∀ y', submoduleAddSubmonoid v C M 0 y y' ↔
    ∃! x', (∃ E', subringInProof_3 x' y' E') ∧ ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
attribute [instance] EtaleCoordinates.ring
variable {v C s} {M M' : ℕ} (a : EtaleCoordinates v C s M) (b : EtaleCoordinates v C s M')
def Flat (η : b.R →+* a.R) (G : FlipCondition s.N a.R) : Prop := ∀ i,
  G.map (a.d i) + G * ad s.L a.R (a.A i) = ad s.L a.R (∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) * G
def RelativeInequalityAt (k : ℕ) (η : b.R →+* a.R) (G : FlipCondition s.N a.R) (α : FlipCondition D.n ℚ) (x : a.R →+* v.V) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  ∃ E E', a.subringInProof_3 x y E ∧ b.subringInProof_3 (x.comp η) (algebraicIndependentEqZero α y) E' ∧ (k : ℂ) • (E' * idealEqFinrank α) = G.map (fun f => (x f : ℂ)) * E
def Lift (φ : a.R →+* a.R) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : a.R)}
def polynomialInProof_2 (φ : a.R →+* a.R) (G : FlipCondition s.N a.R) : Prop := Flat a a φ G ∧ FrameMatrixCondition s (p : a.R) G ∧
  ∃ g : GL (Fin s.N) a.R, G = diagonal (fun c => (p : a.R) ^ (2 - s.w c : ℕ)) * g.1
def AddSubgroupMonoEqZeroOfNegEqZeroOf {R : Type} [CommRing R] (G : FlipCondition s.N R) : Prop := ∀ c c', s.w c < s.w c' → G c c' = 0
def Over (η : b.R →+* a.R) (c : GL (Fin s.N) a.R) (α : FlipCondition D.n ℚ) : Prop := Flat a b η c.1 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf c.1 ∧ FrameMatrixCondition s 1 c.1 ∧
  ∀ x y E, a.subringInProof_3 x y E → RelativeInequalityAt a b 1 η c.1 α x y
def supportMemIdeal : List (Fin s.m) → FlipCondition s.N a.R
  | [] => 1
  | i :: l => (supportMemIdeal l).map (a.d i) + supportMemIdeal l * ad s.L a.R (a.A i)
def matrixNeNatAbs (I : Fin s.m → ℕ) : List (Fin s.m) := (List.finRange s.m).flatMap fun i => List.replicate (I i) i
def OverSpecOpensData (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x y E, a.subringInProof_3 x y E → HasDerivAtCondition v C i y ∧ ∀ j, (x (f j) : ℂ) = C.θ 3 y j / C.θ 3 y i
def subalgebraInProof_69 (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop := ∃ R₀ : Subring a.R, (∀ j, f j ∈ R₀) ∧
  (∀ j, a.t j ∈ R₀ ∧ ∀ c, a.A j c ∈ R₀) ∧ (∀ h, ∃ h₀ ∈ R₀, (p : a.R) ∣ h - h₀) ∧ ∀ x y E w, a.subringInProof_3 x y E → D.MetricBallCondition w → w 0 = y →
    ∃ (ξ : ℂ → a.R → ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), (∀ h, ξ 0 h = x h) ∧ F 0 = E ∧ ∀ᶠ z in nhds (0 : ℂ),
      Frame s (w z) (F z) ∧ (∀ j, ξ z (f j) = C.θ 3 (w z) j / C.θ 3 (w z) i) ∧
      (∀ h ∈ R₀, (∀ j, a.d j h ∈ R₀) ∧ HasDerivAt (ξ · h) (∑ j, deriv (ξ · (a.t j)) z * ξ z (a.d j h)) z ∧
        ∀ h' ∈ R₀, ξ z (h + h') = ξ z h + ξ z h' ∧ ξ z (h * h') = ξ z h * ξ z h') ∧ ∀ c k, HasDerivAt (F · c k)
          ((ad s.L ℂ (∑ j, deriv (ξ · (a.t j)) z • fun c' => ξ z (a.A j c')) * F z) c k) z
variable (v C s)
structure EtaleCoordinatesAllSubringLiftData (δ : FlipCondition D.n ℚ) (𝒜 : ∀ M, Set (EtaleCoordinates v C s M))
    (Φ : ∀ {M} (a : EtaleCoordinates v C s M), (a.R →+* a.R) → FlipCondition s.N a.R) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.subringInProof_3 x y E
  cover : ∀ M y, M.Coprime p → MvPolynomialIsHomogeneousCondition_4 v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.subringInProof_3 x y E
  subringEqOver : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → DenEqvCondition D D d α → y ∈ D.X → b.subringInProof_3 x' (algebraicIndependentEqZero α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.subringInProof_3 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → DenEqvCondition D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.subringInProof_3 x y E) ∧ ∀ φ, Lift a φ → polynomialInProof_2 a φ (Φ a φ)
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → AddSubgroupMonoEqZeroOfNegEqZeroOf (Φ a φ) → ∀ x y E, a.subringInProof_3 x y E →
    ∃ γ ∈ D.subMembership 3, frameInProof v C (δ * isAlgebraicIff γ.1) y ∧ RelativeInequalityAt a a p φ (Φ a φ) (δ * isAlgebraicIff γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.subringInProof_3 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.subringInProof_3 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf (Φ b φ')
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ subtypeInProof_4 u₀, v.ValuationValuationSubringCondition σ ∨ v.IsAlgebraicValuationCondition σ → (∀ x, (σ' x : ℂ) = σ x) → C.SrcTgtCoreConditionToRData σ y₀ subtypeInProof_4 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.subringInProof_3 x y E → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) (u₀ M) → ∃ E', b.subringInProof_3 ((σ'.comp x).comp ι.toRingHom) y' E'
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, OverSpecOpensData a i f ∧ subalgebraInProof_69 a i f ∧ ∀ g, Bd v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.subringInProof_3 x y E → g y = (∑ l, c l * x (h l) : v.V)
  constantCoeffEqAlgebraMap : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, OverSpecOpensData a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' finiteIndexInProof, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp finiteIndexInProof η = ξ ∧ RingHom.comp finiteIndexInProof η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  subtypeDistinct : ∃ k : ℕ, ∀ M j α, DenEqvCondition D D (p ^ j) α → ∀ a ∈ 𝒜 M, ∀ i f, OverSpecOpensData a i f →
    ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B) (subringInProof_3 : (B →+* v.V) → MatrixMvPolynomialCondition D.n ℝ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧
      (∀ x y E, a.subringInProof_3 x y E → ∃ x', RingHom.comp x' ι = x ∧ subringInProof_3 x' y) ∧
      (∀ x' y, subringInProof_3 x' y → ∀ l, (x' (g l) : ℂ) * (D.castGt (idealEqFinrank α) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (algebraicIndependentEqZero α y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  idealMembership : ∀ M, ∀ a ∈ 𝒜 M, ∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : FlipCondition s.N a.R,
    p ^ (c + (∑ i, I i) / e) • supportMemIdeal a (matrixNeNatAbs I) = (∏ i, (I i).factorial) • Q
  aevalIdentity_6 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : FlipCondition s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (supportMemIdeal a (matrixNeNatAbs I)).map φ) * Φ a φ =
        p ^ k • Q
def CharZeroCardCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : DepTauCardDepData) (r N₀ : ℕ) (f : Polynomial ℤ), r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : valuationSubringInProof p, (∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, ArithmeticCondition v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, EtaleCoordinatesAllSubringLiftData v (S.C D) s δ 𝒜 Φ))
def IsIntegralComapCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D D' α z c 𝔱, Top.KInProof D D' α z → ContainsSpecialLinearImpl D' c 𝔱 → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ →
  ∀ v : valuationSubringInProof p, ∀ M ∈ ActValidCondition D'.n p, ValuationSubringIdealCondition v (S.C D) M 0
def YUConditionSubgroupZModCondition_2 : Prop := CharZeroFamCondition_2 ∧ TorCondition ∧ CharZeroFamCondition ∧ LieValuationPrimesCondition_2 ∧ YUCondition ∧ CoreConditionSpanInsertCondition ∧ IsDomainFiniteTypeCondition ∧ H.TotalDegreeIdealCondition ∧ H.PtsTailGtCondition ∧
  AdelicGaloisAction.divisorsImageImage ∧ AdelicGaloisAction.submoduleInProof_14 ∧ AdelicGaloisAction.PairSubalgebraCondition ∧ AdelicGaloisAction.PtsFullCondition ∧ AdelicGaloisAction.MvPolynomialSubgroupCondition ∧ AdelicGaloisAction.SubmoduleSubmoduleSubmoduleCondition ∧ AdelicGaloisAction.SubalgebraSubmoduleSubmodule ∧ AutomorphicForms.IdealMvPolynomialCondition_30
def SubmoduleMatrixCondition_20 : Prop := YUConditionSubgroupZModCondition_2 → ∀ S, PrimeValuationSubringCondition_2 S
def InfDistCondition_6 : Prop := YUConditionSubgroupZModCondition_2 → ∀ S, PrimeValuationSubringCondition_2 S → ContainsSpecialLinearElimCard_2
def submoduleMatrix_65 : Prop := YUConditionSubgroupZModCondition_2 → ContainsSpecialLinearElimCard_2 → ∀ S, PrimeValuationSubringCondition_2 S → CharZeroCardCondition S
def MatrixCondition_32 : Prop := YUConditionSubgroupZModCondition_2 → ∀ S, PrimeValuationSubringCondition_2 S → CharZeroCardCondition S → IsIntegralComapCondition S

end PureShimura.matrixInProof_3
