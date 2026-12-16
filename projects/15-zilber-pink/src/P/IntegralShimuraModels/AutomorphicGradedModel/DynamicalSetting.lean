import P.IntegralShimuraModels.HeckeFrobenius.MvPowerSeriesValuation
import P.IntegralShimuraModels.MaximalSpecialFiniteness.MatCommute

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ValuationPrimesFinrankCondition ContainsSpecialLinearImpl isAlgebraicIff idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition submoduleAddSubmonoid Bd subfieldInProof_2 ValuationSubringIdealCondition lamInProof IntermediateFieldIsAlgebraic OverValuationCondition_2 SubmoduleSubmoduleValuationCondition SubMembershipCoprimeRedUData)

abbrev dualNumber := IntermediateField ℚ ℂ
def InjInjectivePadicValNatData (K : dualNumber) (V : ValuationSubring ℂ) (p : ℕ) : Prop := ∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1
def expAevalIdentity (P : ∀ p, valuationSubringInProof p → Prop) : Prop := PrimeValuationSubringCondition fun p V => ∀ h, P p ⟨V, h⟩
def FiniteDimensionalValuationSubring (P : ∀ p, valuationSubringInProof p → Prop) : Prop := ∃ K : dualNumber, FiniteDimensional ℚ K ∧ expAevalIdentity fun p v => InjInjectivePadicValNatData K v.V p → P p v
variable {p : ℕ} (v : valuationSubringInProof p) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n)
def ValuationAlgebraMapCondition (M j : ℕ) (α β : FlipCondition D.n ℚ) : Prop := Eqv p M α β ∧ subalgebraMvPolynomial v D j α β
def unpairPair (q : ℕ) (δ : FlipCondition D.n ℚ) (M j : ℕ) : Prop := ∀ σ u, IsAlgebraicCoeffCondition v.V q σ → C.SrcTgtCoreConditionToRData σ c c u → ValuationAlgebraMapCondition v M j δ (isAlgebraicIff (u (M * p ^ j)))
def subringInProof_17 : Prop := ∀ σ u (π : ℂ), IsAlgebraicCoeffCondition v.V 1 σ → C.SrcTgtCoreConditionToRData σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
  ((idealEqFinrank (isAlgebraicIff (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.natDegreeNeEval_2 c)) i j) < 1
abbrev PrimrecPrimrecRelCondition (δ : FlipCondition D.n ℚ) : Prop := DimFinrankCondition v 𝔱 3 (Complex.I • comapIdentity c) δ
def UnpairPairCoprimeCondition : Prop := (expAevalIdentity fun p v => ∀ M ∈ ActValidCondition D.n p, unpairPair v C c 1 1 M 0) ∧
  FiniteDimensionalValuationSubring fun p v => ∀ M j : ℕ, M.Coprime p → unpairPair v C c 1 1 M j ∧ ∀ δ, PrimrecPrimrecRelCondition v c 𝔱 δ → unpairPair v C c p δ M j
def valuationSubringInProof_8 : Prop := UnpairPairCoprimeCondition C c 𝔱 ∧ FiniteDimensionalValuationSubring fun _ v => subringInProof_17 v C c
def Cc (h : MatrixMvPolynomialCondition D.n ℂ) : Prop := h ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ))) ∧
  ∀ (x : MatrixMvPolynomialCondition D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k
def EqvCenCondition (D : Dt) (r M : ℕ) (α : FlipCondition D.n ℚ) : Prop := (∃ j, DenEqvCondition D D (r ^ j) α) ∧ Eqv r M α 1
def CenMatrixCondition (r M : ℕ) (U : CoeffConstantZeroCondition D.n) (α : FlipCondition D.n ℚ) : Prop := EqvCenCondition D r M α ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ ∀ a ∈ D.cenImpl U, α *ᵥ a = a
structure IntermediateFieldSubmoduleMatrixData (U : CoeffConstantZeroCondition D.n) (D₁ : Dt) (differentiableAtInProof_34 : CoeffConstantZeroCondition D₁.n) (φ : Matrix (Fin D.n) (Fin D₁.n) ℤ) (z : MatrixMvPolynomialCondition D.n ℝ) : Prop where
  one : One D₁ differentiableAtInProof_34 ∧ ContainsSpecialLinearImpl D c 𝔱 ∧ ValuationPrimesFinrankCondition c 𝔱 U
  natDegreeEqQ : Top.KInProof D₁ D (φ.map Int.cast) z ∧ Function.Injective φ.mulVec ∧ ∀ x, zeroLocusGt x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁
  pt : c = φ.map Int.cast *ᵥ D₁.y₀ + z ∧ D.submoduleSubmodule U c = (φ.map Int.cast *ᵥ · + z) '' D₁.X
  tor : differentiableAtInProof_34.map (φ.map Int.cast).mulVecLin = U ⊓ 𝔱
variable {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate)
def SubalgebraCondition_5 (M j : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ mvPolynomialInProof_3 v D M j, o.mat g = isAlgebraicIff γ.1
def ClosedAppSubAppData (M : ℕ) (σ : ℂ ≃+* ℂ) (u : ℕ → FlipCondition D.n ℤ) (Ψ : T.R ≃+* T.R) : Prop := T.AlgebraicNumbersAlgebraMapCondition σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧
  ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D.subMembership N, o.mat g = isAlgebraicIff γ.1 → g ∈ A) → ∀ x x' w,
    C.SrcTgtCoreConditionToRData σ (o.pr x) (o.pr x') w → expSym (M * N) (w (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.SubgroupEquivSubmoduleCondition σ Ψ A x (s • x')
def IndexMatrixCondition_2 (A : Subgroup T.G) (O : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop := ∀ x, m.Pt v.V x → o.pr x ∈ O → ∃ j, ∃ f ∈ m.B v.V A, T.matrixInProof_16 j f ∧
  v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.Pt v.V x' → m.RationalPointInProof AlgebraicNumbersImpl x' → v.V.valuation (T.ev x' f) = 1 → o.pr x' ∈ O
def submoduleInProof_6 (I : toLexInProof m) (U : CoeffConstantZeroCondition D.n) : Set (Fin (T.n + 1) → ℂ) := insert (fun b => T.ev (o.sec c) (m.z (I b)))
  {ξ | ∃ w, D.MetricBallCondition w ∧ w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, w t ∈ D.submoduleSubmodule U c) ∧ ξ = fun b => deriv (fun t => T.ev (o.sec (w t)) (m.z (I b))) 0}
def IsTranscendenceBasisSubringCondition (P : ∀ (D : Dt) (_ : D.BaseBaseIsAlgebraicYData) (_ : ℕ) (T : subgroupInProof), SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → Prop) : Prop :=
  ∀ D C M T o m, 0 < M → 3 ∣ M → Is o 1 C M m → P D C M T o m
def submoduleCompletion (P : FlipCondition D.n ℚ → Prop) (Δ : Subgroup T.G) : Prop := ∀ g, g ∈ Δ ↔ P (o.mat g)
def MatrixSubmoduleCondition (M r : ℕ) : Prop := FiniteDimensionalValuationSubring fun _ v => ∀ Δ x, submoduleCompletion o (EqvCenCondition D r M) Δ → o.pr x = c → m.Pt v.V x → MvPolynomialIsHomogeneousCondition_2 m v.V Δ x
def MatRationalPointCondition : Prop := FiniteDimensionalValuationSubring fun p v => ∀ δ x I τ, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) → o.pr x = c → m.RationalPointInProof AlgebraicNumbersImpl x → OverValuationCondition m v.V x I τ → ∃ s Φ,
  endInProof m v.V p s δ Φ x I τ ∧ ∀ w, submoduleInProof_3 m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.matrixInProof_16 j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → subringInProof_3 m v.V w (m.Γ ⊓ cjImpl δ m.Γ) y → m.Pt v.V (s • δ • y) ∧ subringPadicAlgCl m v.V Φ (m.Γ ⊓ cjImpl δ m.Γ) y

def TorsionPointsIsOfFinAddOrder : Prop := ∀ D c 𝔱 m, ContainsSpecialLinearImpl D c 𝔱 → 0 < m → FiniteDimensionalValuationSubring fun _ v => ∀ h, Cc 𝔱 h → ∃ δ, DimFinrankCondition v 𝔱 m h δ
def DynamicalSettingImpl : Prop := ValuationSubringIsTranscendenc fun D _ _ M _ o m => FiniteDimensionalValuationSubring fun r _ => MatrixSubmoduleCondition D.y₀ o m M r
def ValuationSubringPrimeCondition : Prop := IsTranscendenceBasisSubringCondition fun D C M _ o m => ∀ c 𝔱 r, ContainsSpecialLinearImpl D c 𝔱 → valuationSubringInProof_8 C c 𝔱 → r.Prime → ¬ r ∣ M → MatrixSubmoduleCondition c o m M r → MatRationalPointCondition c 𝔱 o m
def ExpSymMatCondition : Prop := IsTranscendenceBasisSubringCondition fun _ C M T o m => ∀ σ y y' u Ψ g g', C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) 1 → ClosedAppSubAppData C o m M σ u Ψ →
  SrcSubMembershipConstSrcData u u (o.mat g) (o.mat g') → ∀ i, Ψ (T.ρ g⁻¹ (m.z i)) = T.ρ g'⁻¹ (m.z i)
def ElimMvPolynomialCondition : Prop := IsTranscendenceBasisSubringCondition fun D C M T o m => (∀ y, D.FiniteDimensionalStarCondition y → ∃ x, o.pr x = y ∧ m.RationalPointInProof AlgebraicNumbersImpl x) ∧ expAevalIdentity fun p v => TwoFamGenSymData m v.V p ∧
  (∀ x, MvPolynomialIsHomogeneousCondition_4 v C (o.pr x) ↔ ∃ t : ℂˣ, m.Pt v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → IndexMatrixCondition_2 v o m m.Γ {y | subfieldInProof_2 v C h y}) ∧
  (M = 3 → (∀ y y', submoduleAddSubmonoid v C 3 0 y y' ↔ ∃ i, HasDerivAtCondition v C i y ∧ HasDerivAtCondition v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.matrixInProof_16 j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.Pt v.V x → (subfieldInProof_2 v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → SubalgebraCondition_5 v o (M * N) j A → m.Et v.V A → lamInProof v C (M * N) j ∧
    (∀ x x', submoduleAddSubmonoid v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.expSym v.V A (t • x) (t' • x')) ∧
    ∀ i f, Bd v C (3 * N) i f → IndexMatrixCondition_2 v o m A {y | HasDerivAtCondition v C i y ∧ v.V.valuation (f y) = 1}

def ContainsSpecialLinearExistsSingle : Prop := (∀ K : dualNumber, FiniteDimensional ℚ K → expAevalIdentity fun p v => ∀ σ, IsAlgebraicCoeffCondition v.V 1 σ ∨ (InjInjectivePadicValNatData K v.V p ∧ IsAlgebraicCoeffCondition v.V p σ) → ∀ a ∈ K, σ a = a) ∧
  ∀ P, FiniteDimensionalValuationSubring P → ∀ N, 0 < N → ∃ (r : ℕ) (w : valuationSubringInProof r), r.Prime ∧ ¬ r ∣ N ∧ P r w
def SubringExistsSingleCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) c M, D.FiniteDimensionalStarCondition c → 0 < M → 3 ∣ M → ∃ K : dualNumber, FiniteDimensional ℚ K ∧ ∀ σ : ℂ ≃+* ℂ,
  (∀ a ∈ K, σ a = a) → σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.SrcTgtCoreConditionToRData σ c c u) ∧ ∀ u, C.SrcTgtCoreConditionToRData σ c c u → expSym M (u M) 1
def matrixInProof_72 : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → D.FiniteDimensionalStarCondition c ∧ {U | ValuationPrimesFinrankCondition c 𝔱 U}.Finite ∧ ∃ e : Module.Basis (Fin D.n) ℂ (MatrixMvPolynomialCondition D.n ℂ),
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ ∀ i, (∀ h ∈ integralBound 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : FlipCondition D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ integralBound 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def ContainsSpecialLinearComapIdentity : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → Cc 𝔱 (Complex.I • comapIdentity c) ∧ ∀ p (v : valuationSubringInProof p) m h h' δ δ', p.Prime → p ≠ 3 → Cc 𝔱 h → Cc 𝔱 h' →
  DimFinrankCondition v 𝔱 m h δ → DimFinrankCondition v 𝔱 m h' δ' → DimFinrankCondition v 𝔱 m (h + h') (δ * δ') ∧ (3 ∣ m → h = h' → δ = δ')
def SubringRangeCastCondition : Prop := ∀ (D : Dt) d α (Λ : Set (memPts D.n)), DenEqvCondition D D d α → Λ ⊆ D.subMembership 3 → (∀ a, (∀ y ∈ D.X, AdelicGaloisAction.HdImpl D y a) → α *ᵥ a = a) →
  (∀ y ∈ D.X, ∃ γ ∈ Λ, algebraicIndependentEqZero α y = arithmeticAction γ y) → ∃ γ ∈ Λ, α = isAlgebraicIff γ.1
def SubmoduleCompletionCoprimeCondition : Prop := IsTranscendenceBasisSubringCondition fun D _ M T o m => (∀ r N U, ∃ Δ Δ', submoduleCompletion o (EqvCenCondition D r N) Δ ∧ submoduleCompletion o (CenMatrixCondition r N U) Δ') ∧ (expAevalIdentity fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, SubalgebraCondition_5 v o (M * N) j A ∧ subringInProof m A ∧ (j = 0 → N ∈ ActValidCondition D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → DenEqvCondition D D d (o.mat η) → SubalgebraCondition_5 v o (M * N * d ^ 2) j A' → A' ≤ cjImpl η A) ∧
  ∀ c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → expAevalIdentity fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → SubalgebraCondition_5 v o (M * N) j A → PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.aevalEqU A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def ExpSymCoprimeCondition : Prop := IsTranscendenceBasisSubringCondition fun _ C M T o m => expAevalIdentity fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) 1 → ClosedAppSubAppData C o m M σ u Ψ →
  N.Coprime p → SubalgebraCondition_5 v o (M * N) j A → (∀ f, Ψ f ∈ T.aevalEqU A ↔ f ∈ T.aevalEqU A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.aevalEqU A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → ValuationAlgebraMapCondition v N j (isAlgebraicIff (u (N * p ^ j)) * o.mat d) (o.mat d' * isAlgebraicIff (u (N * p ^ j)))
def numberFieldHeight (M e N j : ℕ) (δ : FlipCondition D.n ℚ) (u : ℕ → FlipCondition D.n ℤ) : Prop := ∀ γ ∈ D.subMembership M, ∃ d d' : memPts D.n, d⁻¹ * γ ^ e ∈ mvPolynomialInProof_3 v D N j ∧
  algebraMapIffMul d' * δ = δ * algebraMapIffMul d ∧ ValuationAlgebraMapCondition v N j (isAlgebraicIff (u (N * p ^ j)) * algebraMapIffMul d) (algebraMapIffMul d' * isAlgebraicIff (u (N * p ^ j)))
def SubringValuationPrimesCondition : Prop := ∀ (D : Dt) M e, 0 < M → 3 ∣ M → 0 < e → D.valuationPrimes ⊤ D.y₀ → ∃ N₀, 0 < N₀ ∧ ∀ p (v : valuationSubringInProof p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → DenEqvCondition D D (p ^ i) δ → Eqv p 3 δ 1 → p ≠ 3 → AdelicGaloisAction.Wf D u u' → (∀ z : FlipCondition D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → expSym N (u N * z) (z * u N)) → (∀ N, 0 < N → numberFieldHeight v M e (N * N₁) 0 δ u → Eqv p N δ (isAlgebraicIff (u N))) ∧
    ((∀ j, numberFieldHeight v M e 1 j δ u) → ∀ j, subalgebraMvPolynomial v D j δ (isAlgebraicIff (u (p ^ j))))
def OneSubgroupZModCondition : Prop := ∀ D 𝔱, One D 𝔱 → FiniteDimensionalValuationSubring fun p _ => ∀ u u' j, AdelicGaloisAction.Wf D u u' → (∀ a ∈ 𝔱, AdelicGaloisAction.SubmoduleParSubalgebraMatrixBindData u a a) → ∃ (d : ℕ) (θ : FlipCondition D.n ℚ) (B : FlipCondition D.n ℤ),
  d.Coprime p ∧ DenEqvCondition D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - isAlgebraicIff (u (p ^ j))) = (p ^ j : ℚ) • isAlgebraicIff B
def SubalgebraCastCondition : Prop := ∀ D c 𝔱 U, ContainsSpecialLinearImpl D c 𝔱 → ValuationPrimesFinrankCondition c 𝔱 U → ∃ D₁ differentiableAtInProof_34 φ z, IntermediateFieldSubmoduleMatrixData c 𝔱 U D₁ differentiableAtInProof_34 φ z
def FiniteDimensionalValuationSubring_2 : Prop := ∀ (K : dualNumber) (N : ℕ), FiniteDimensional ℚ K → 0 < N → ∃ L : dualNumber, FiniteDimensional ℚ L ∧ ∀ b : ℂ, b ^ 2 ∈ K →
  (∀ O : ValuationSubring ℂ, O.valuation N = 1 → ∃ a ∈ K, O.valuation b = O.valuation a) → b ∈ L
def NumberFieldHeightCondition : Prop := ∀ D c 𝔱 U D₁ differentiableAtInProof_34 φ z r, IntermediateFieldSubmoduleMatrixData (D := D) c 𝔱 U D₁ differentiableAtInProof_34 φ z → r.Prime → r ≠ 3 → ∃ (L : dualNumber) (d : ℕ), FiniteDimensional ℚ L ∧
  0 < d ∧ ∀ α₁, EqvCenCondition D₁ r 3 α₁ → ∃ g ∈ Algebra.adjoin ℂ (ad D.L ℂ '' integralBound U), (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) ∧ g.det ≠ 0 ∧
    (∀ a ∈ integralBound (D.cenImpl U), g *ᵥ a = a) ∧ g * φ.map (Int.cast : ℤ → ℂ) = φ.map (Int.cast : ℤ → ℂ) * idealEqFinrank α₁ ∧
    ∀ i j, g i j ∈ L ∧ ∃ k : ℕ, IsIntegral ℤ (r ^ k * d * g i j) ∧ IsIntegral ℤ (r ^ k * d * g⁻¹ i j)
def PtsMatrixCondition : Prop := ∀ D c 𝔱 U D₁ differentiableAtInProof_34 φ z r M, IntermediateFieldSubmoduleMatrixData (D := D) c 𝔱 U D₁ differentiableAtInProof_34 φ z → r.Prime → r ≠ 3 → 0 < M → ∃ S : Set (FlipCondition D₁.n ℚ), S.Finite ∧
  ∀ α₁, EqvCenCondition D₁ r 3 α₁ → ∃ t ∈ S, EqvCenCondition D₁ r 3 t ∧ ∃ α, CenMatrixCondition r M U α ∧ α * φ.map (Int.cast : ℤ → ℚ) * t = φ.map (Int.cast : ℤ → ℚ) * α₁

def OneSubringCondition : Prop := ∀ D (C : D.BaseBaseIsAlgebraicYData) 𝔱, One D 𝔱 → UnpairPairCoprimeCondition C D.y₀ 𝔱
def SubgroupZModModelCondition_3 : Prop := AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.ExpSymSubgroupCondition → MatrixMatrixCondition_3 → MBImpl.ForAllDataIsLocalRingCondition → FinrankValuationConditionCondition → ValuationSubringAevalCondition → PolynomialSubringCondition → logHeightDistinct → ProConditionFamCondition → StarCastGtCondition → TopCanonicalHeightsCondition → TorsionPointsIsOfFinAddOrder → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → ContainsSpecialLinearComapIdentity →
  SubmoduleCompletionCoprimeCondition → ExpSymCoprimeCondition → SubringValuationPrimesCondition → OneSubringCondition
def OneSubringCondition_2 : Prop := ∀ D (C : D.BaseBaseIsAlgebraicYData) 𝔱, One D 𝔱 → FiniteDimensionalValuationSubring fun _ v => subringInProof_17 v C D.y₀
def CanonicalHeightsSubgroupZMod_2 : Prop := F.CanonicalHeightsImpl → AdelicGaloisAction.modelInProof_2 → YUCondition → CoreConditionSpanInsertCondition → MatrixMatrixCondition_3 → MBImpl.SubgroupSubsemiringDepCondition → FinrankValuationConditionCondition → ValuationSubringAevalCondition → PolynomialSubringCondition → SubringMvPolynomialCondition_4 → logHeightDistinct → RationalPointAlgebraicNumbers → SubringIsDomainCondition → ProConditionFamCondition → StarCastGtCondition → MatrixDimCondition → ValuationSubringPrimeCondition_3 →
  CardRangeCondition → TorsionPointsIsOfFinAddOrder → ExpSymMatCondition → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → ContainsSpecialLinearComapIdentity → SubmoduleCompletionCoprimeCondition → OneSubgroupZModCondition → OneSubringCondition → OneSubringCondition_2
def MeasurableSpaceMeasureCondition_2 : Prop := ∀ D (C : D.BaseBaseIsAlgebraicYData) c 𝔱, Nonempty EvenAevalIdentityValuationData → ContainsSpecialLinearImpl D c 𝔱 → valuationSubringInProof_8 C c 𝔱
def MatrixSubgroupZModCondition : Prop := matrixInProof_3.YUConditionSubgroupZModCondition_2 → F.LieSubmoduleCondition → AdelicGaloisAction.TorsionValuationSubringCondition → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → ContainsSpecialLinearComapIdentity → SubalgebraCastCondition → OneSubringCondition → OneSubringCondition_2 → MeasurableSpaceMeasureCondition_2

def SubgroupExtCondition_2 : Prop := IsTranscendenceBasisSubringCondition fun D _ _ _ o m => ∃ (T' : subgroupInProof) (m' : T'.AlgebraicNumbersMatrixIntermediate) (e : Ext m m'), T'.EvalIsCompactCondition ∧ ∀ (j : ℕ) (F : T'.X → ℂ), MvPolynomialIsHomogeneousCondition j F →
  ((∃ f, ∀ y, T'.ev y f = F y) ↔ D.OpensDifferentiableAtToMulData (fun y => F (e.x.symm (o.sec y))) ∧ ∃ P : Polynomial T'.R, P.Monic ∧
    ∀ y, P.eval₂ (T'.ev y : T'.R →+* ℂ) (F y) = 0)
def SubalgebraTopCondition : Prop := IsTranscendenceBasisSubringCondition fun D _ _ T o _ => IsTranscendenceBasisSubringCondition fun D₁ _ _ _ o₁ m₁ => ∀ α z, Top.KInProof D₁ D α z → ∃ (T' : subgroupInProof) (m' : T'.AlgebraicNumbersMatrixIntermediate) (e : Ext m₁ m')
  (L : matrixInProof_25 T T'), T'.EvalIsCompactCondition ∧ (∀ y, o.pr (L.l y) = matrixInProof_4 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.matrixInProof_16 j f → D₁.OpensDifferentiableAtToMulData fun y => T'.ev (e.x.symm (o₁.sec y)) f
def ContainsSpecialLinearSecCondition : Prop := IsTranscendenceBasisSubringCondition fun D _ _ T o m => ∀ c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → ∀ a ∈ m.χ, ∀ I, T.ev (o.sec c) (prodMemF m a I) ≠ 0 →
  Submodule.span ℂ (⋃ U, ⋃ _ : ValuationPrimesFinrankCondition c 𝔱 U, submoduleInProof_6 c o m I U) = ⊤
def CoprimeSubalgebraConditionCondition_2 : Prop := IsTranscendenceBasisSubringCondition fun D C M _ o m => expAevalIdentity fun p v => (∀ d α y, DenEqvCondition D D d α → MvPolynomialIsHomogeneousCondition_4 v C y → MvPolynomialIsHomogeneousCondition_4 v C (algebraicIndependentEqZero α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ ActValidCondition D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → SubalgebraCondition_5 v o (M * N) 0 A → m.Et v.V A) → ∀ η, DenEqvCondition D D d (o.mat η) → intermediateFieldAlgebraicClosure m v.V (.zpowers η)
def ElimSubmoduleCondition (M r : ℕ) (U : CoeffConstantZeroCondition D.n) : Prop := ∀ x, o.pr x = c → m.RationalPointInProof AlgebraicNumbersImpl x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ b, ξ b ∈ AlgebraicNumbersImpl) ∧ submoduleInProof_6 c o m I U ⊆ Submodule.span ℂ W ∧ FiniteDimensionalValuationSubring fun _ v => (∀ y ∈ D.submoduleSubmodule U c, MvPolynomialIsHomogeneousCondition_4 v C y) ∧
    ∀ Δ j j', submoduleCompletion o (CenMatrixCondition r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.matrixInProof_16 j f → T.matrixInProof_16 j' f' →
      (∀ y I τ, OverValuationCondition m v.V y I τ → subringInProof_21 v.V (τ f) ∧ subringInProof_21 v.V (τ f')) → AevalNormCondition v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.Pt v.V y → o.pr y ∈ D.submoduleSubmodule U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, OverValuationCondition m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
def DerivationSubringCondition (P : ∀ (D : Dt) (_ : D.BaseBaseIsAlgebraicYData) (_ : MatrixMvPolynomialCondition D.n ℝ) (_ : CoeffConstantZeroCondition D.n) (_ : ℕ) (T : subgroupInProof), SubgroupMatRangeMatData T D → T.AlgebraicNumbersMatrixIntermediate → Prop) : Prop :=
  ∀ S : EvenAevalIdentityValuationData, matrixInProof_3.PrimeValuationSubringCondition_2 S → ∀ D c 𝔱 M T o m, ContainsSpecialLinearImpl D c 𝔱 → 0 < M → 3 ∣ M → Is o 1 (S.C D) M m → P D (S.C D) c 𝔱 M T o m
def CoprimeCondition : Prop := DerivationSubringCondition fun _ C c 𝔱 M _ o m => FiniteDimensionalValuationSubring fun r _ => ∀ U, ValuationPrimesFinrankCondition c 𝔱 U → ElimSubmoduleCondition C c o m M r U
def FullConditionDynamicalSetting : Prop := MatrixMatrixCondition_3 → MBImpl.AlgSubfieldCondition → MBImpl.FullCondition_2 → FinrankValuationConditionCondition → U0Impl → GeneralTypeIsAlgebraicCondition → ValuationSubringAevalCondition → PolynomialSubringCondition → UltrafilterFilterCondition → RationalPointAlgebraicNumbers → SubmoduleValuationCondition → ValuationRationalPointCondition_2 → MvPolynomialSubgroupCondition → SubgroupExtCondition → DynamicalSettingImpl → ElimMvPolynomialCondition → matrixInProof_72 → SubmoduleCompletionCoprimeCondition → SubalgebraCastCondition →
  PtsMatrixCondition → SubalgebraTopCondition → CoprimeSubalgebraConditionCondition_2 → CoprimeCondition
def CoprimeSubalgebraConditionCondition_3 : Prop := DerivationSubringCondition fun _ _ c _ M _ o m => FiniteDimensionalValuationSubring fun r _ => MatrixSubmoduleCondition c o m M r
def FullConditionMatrixCondition_3 : Prop := MBImpl.FullCondition_2 → FinrankValuationConditionCondition → GeneralTypeIsAlgebraicCondition → ValuationSubringAevalCondition → MatrixSubringCondition_4 → ElimMvPolynomialCondition → matrixInProof_72 → SubmoduleCompletionCoprimeCondition → ContainsSpecialLinearSecCondition → CoprimeSubalgebraConditionCondition_2 → CoprimeCondition → CoprimeSubalgebraConditionCondition_3
def CoprimeSubalgebraConditionCondition : Prop := DerivationSubringCondition fun _ _ _ _ M _ o m => FiniteDimensionalValuationSubring fun p v => ∀ (N : ℕ) j A, N.Coprime p → SubalgebraCondition_5 v o (M * N) j A → m.Et v.V A
def FullConditionMatrixCondition_2 : Prop := MBImpl.FullCondition_2 → ValuationSubringAevalCondition → StarCastGtCondition → TorsionPointsIsOfFinAddOrder → ValuationSubringPrimeCondition → ElimMvPolynomialCondition → ContainsSpecialLinearExistsSingle → matrixInProof_72 → ContainsSpecialLinearComapIdentity → SubmoduleCompletionCoprimeCondition → MeasurableSpaceMeasureCondition_2 → CoprimeSubalgebraConditionCondition_3 → CoprimeSubalgebraConditionCondition

def MatrixContainsSpecialLinearCondition_8 (P : ∀ (D : Dt), D.BaseBaseIsAlgebraicYData → MatrixMvPolynomialCondition D.n ℝ → CoeffConstantZeroCondition D.n → Prop) : Prop := ∀ S : EvenAevalIdentityValuationData, matrixInProof_3.PrimeValuationSubringCondition_2 S → ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → P D (S.C D) c 𝔱
def SubmoduleMeasureCondition : Prop := MatrixContainsSpecialLinearCondition_8 fun D C c 𝔱 => ∀ m, 0 < m → FiniteDimensionalValuationSubring fun r _ => FiniteDimensionalValuationSubring fun p v => (OverValuationCondition_2 v C r (3 * m) c ⊤ ∧ ∀ U, ValuationPrimesFinrankCondition c 𝔱 U →
  OverValuationCondition_2 v C r (3 * m) c U ∧ ∀ y ∈ D.submoduleSubmodule U c, MvPolynomialIsHomogeneousCondition_4 v C y) ∧ ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ ValuationPrimesFinrankCondition c 𝔱 U → SubmoduleSubmoduleValuationCondition v C r (3 * m) (3 * M) c U
def SubalgebraPrimeCondition_4 : Prop := MatrixMatrixCondition_3 → MBImpl.FullCondition_2 → SubringIsDomainCondition → IsIntegralMatrixCondition → ValuationRationalPointCondition_2 → ElimMvPolynomialCondition → matrixInProof_72 → SubmoduleCompletionCoprimeCondition → CoprimeSubalgebraConditionCondition_2 → CoprimeCondition → CoprimeSubalgebraConditionCondition_3 → CoprimeSubalgebraConditionCondition → SubmoduleMeasureCondition
def CoprimeLamCondition : Prop := MatrixContainsSpecialLinearCondition_8 fun D C _ _ => (expAevalIdentity fun p v => ∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v C M 0) ∧ FiniteDimensionalValuationSubring fun p v => ∀ M j : ℕ, M.Coprime p →
  lamInProof v C (3 * M) j ∧ ValuationSubringIdealCondition v C M j ∧ ∀ d : ℕ, d.Coprime p → IntermediateFieldIsAlgebraic v C C (3 * M) j d
def SubgroupZModModelCondition_6 : Prop := AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.ExpSymSubgroupCondition → MatrixMatrixCondition_3 → MBImpl.ForAllDataIsLocalRingCondition → MBImpl.FullCondition_2 → FinrankValuationConditionCondition → ValuationSubringAevalCondition → IsIntegralMatrixCondition → SubmoduleValuationCondition → ValuationSubringCondition_5 → AddSubgroupMatrixCondition_4 → ElimMvPolynomialCondition → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → SubmoduleCompletionCoprimeCondition → ExpSymCoprimeCondition → MeasurableSpaceMeasureCondition_2 →
  CoprimeSubalgebraConditionCondition_2 → CoprimeSubalgebraConditionCondition → CoprimeLamCondition
def MatSubmoduleCondition_2 : Prop := DerivationSubringCondition fun _ C c 𝔱 M T o m => M = 3 → FiniteDimensionalValuationSubring fun p v => ∀ s δ Φ x I τ w y, PrimrecPrimrecRelCondition v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → endInProof m v.V p s δ Φ x I τ → submoduleInProof_3 m v.V τ w → m.Pt v.V y → (∀ γ ∈ m.Γ, subringInProof_3 m v.V w (m.Γ ⊓ cjImpl δ m.Γ) (γ • y) →
    m.Pt v.V (s • δ • γ • y) ∧ subringPadicAlgCl m v.V Φ (m.Γ ⊓ cjImpl δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, subringInProof_3 m v.V w (m.Γ ⊓ cjImpl δ m.Γ) (γ • y) ∧
      matrixInProof_3.frameInProof v C (o.mat (δ * γ)) (o.pr y)
def SubgroupZModModelCondition_4 : Prop := AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.ExpSymSubgroupCondition → FinrankValuationConditionCondition → GeneralTypeIsAlgebraicCondition → ValuationSubringAevalCondition → IsIntegralMatrixCondition → ValuationSubringCondition_5 → AddSubgroupMatrixCondition_4 → ElimMvPolynomialCondition → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → SubmoduleCompletionCoprimeCondition → ExpSymCoprimeCondition → MeasurableSpaceMeasureCondition_2 → CoprimeSubalgebraConditionCondition → MatSubmoduleCondition_2
def ValuationConditionLieCondition : Prop := MatrixContainsSpecialLinearCondition_8 fun D C c 𝔱 => ∀ m, 0 < m → (expAevalIdentity fun p v => ∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v C M 0) ∧
  FiniteDimensionalValuationSubring fun r _ => FiniteDimensionalValuationSubring fun _ v => ∃ δ, SubMembershipCoprimeRedUData v C r (3 * m) c 𝔱 δ
def CardConditionSubmonoidEndCondition : Prop := AdelicGaloisAction.modelInProof_2 → MatrixMatrixCondition_3 → MBImpl.FullCondition_2 → FinrankValuationConditionCondition → GeneralTypeIsAlgebraicCondition → ValuationSubringAevalCondition → SubmoduleValuationCondition → TorsionPointsIsOfFinAddOrder → ValuationSubringPrimeCondition → ElimMvPolynomialCondition → ContainsSpecialLinearExistsSingle → SubringExistsSingleCondition → matrixInProof_72 → ContainsSpecialLinearComapIdentity → MeasurableSpaceMeasureCondition_2 → CoprimeSubalgebraConditionCondition_3 → SubmoduleMeasureCondition → CoprimeLamCondition → MatSubmoduleCondition_2 → ValuationConditionLieCondition
def MatrixCondition_32 : Prop := matrixInProof_3.YUConditionSubgroupZModCondition_2 → F.LieSubmoduleCondition → AdelicGaloisAction.TorsionValuationSubringCondition → MatrixMatrixCondition_3 → MBImpl.AlgSubfieldCondition → MvPolynomialSubgroupCondition → CharZeroMatrixCondition_2 → SubgroupExtCondition → ElimMvPolynomialCondition → SubalgebraTopCondition → CoprimeLamCondition → ∀ S, matrixInProof_3.PrimeValuationSubringCondition_2 S → matrixInProof_3.IsIntegralComapCondition S

end PureShimura.HeckeFrobenius
