import P.PureShimuraVarieties.LieLattices.AtTopIsCompact
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints
open Matrix Complex Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)

section
variable (D : Dt)
abbrev DerivationMatrixCondition := MatrixMvPolynomialCondition D.n ℝ → ℂ
def idealInProof (g : FlipCondition D.n ℝ) (k : ℕ) (f : DerivationMatrixCondition D) : DerivationMatrixCondition D := fun y => f (g *ᵥ y) / D.castGt (g.map ofReal) y ^ k
def inrGt (k : ℕ) (x : MatrixMvPolynomialCondition D.n ℝ) (f : DerivationMatrixCondition D) : DerivationMatrixCondition D := fun y =>
  deriv (fun t : ℝ => idealInProof D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def supportMemIdeal (k : ℕ) (w : List (MatrixMvPolynomialCondition D.n ℂ)) (f : DerivationMatrixCondition D) : DerivationMatrixCondition D :=
  w.foldr (fun x f y => inrGt D k (re ∘ x) f y + I * inrGt D k (im ∘ x) f y) f
def AnalyticAtCondition_2 (f : DerivationMatrixCondition D) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure numberFieldHeight where
  σ : ℂ ≃+* ℂ
  y : MatrixMvPolynomialCondition D.n ℝ
  y' : MatrixMvPolynomialCondition D.n ℝ
  h : FlipCondition D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.IsUnitCondition D h ∧ s ≠ 0 ∧ D.natDegreeNeEval_2 y' * h * (D.natDegreeNeEval_2 y).map σ = h * (D.natDegreeNeEval_2 y).map σ
def SubsemiringDepSubringCondition (g : FlipCondition D.n ℚ) : Prop := D.subsemiringDep D g ∧ ∀ x, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0) → g *ᵥ x = x
def CardMonoCondition (k : ℕ) (f : DerivationMatrixCondition D) : Prop := f ∈ D.castGtDet ∧ ((fun γ (y : D.X) => AutomorphicForms.idealInProof D γ k f y) '' D.subMembership 3).Finite
def SubmoduleSpanCondition_4 (e : FlipCondition D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
def AnalyticOnNhdBallMapsToKroneckerData (α : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) (x : MatrixMvPolynomialCondition D.n ℚ) : Prop := SubsemiringDepSubringCondition D α ∧ D.FiniteDimensionalStarCondition y ∧ matrixInProof_4 α *ᵥ y = y ∧ x ∈ D.subDep y ∧
  Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x}
def submonoidInProof : Submonoid (FlipCondition D.n ℚ) := Submonoid.closure {α | ∃ y x, AnalyticOnNhdBallMapsToKroneckerData D α y x}
variable {D}
def numberFieldHeight.J (c : numberFieldHeight D) (k : ℕ) (f f' : DerivationMatrixCondition D) : Prop := AnalyticAtCondition_2 D f c.y ∧ AnalyticAtCondition_2 D f' c.y' ∧ ∀ w : List (MatrixMvPolynomialCondition D.n ℚ),
  c.σ (supportMemIdeal D k (w.map fun x => comapIdentity (isAdicCompleteIdeal x)) f c.y) = c.s ^ k * supportMemIdeal D k (w.map fun x => c.h *ᵥ comapIdentity (isAdicCompleteIdeal x)) f' c.y'
def numberFieldHeight.idealInProof_4 (c : numberFieldHeight D) {κ : Type} (k : ℕ) (θ θ' : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop := ∀ i, c.J k (θ · i) (θ' · i)
def BsImpl (M k : ℕ) {r : ℕ} (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop := (∃ 𝒯, D.Base M θ 𝒯 ∧ ∀ T ∈ 𝒯, T.card = 1) ∧
   0 < k ∧ (∀ i, D.subringInProof_4 M k (θ · i)) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∀ j f, D.subringInProof_4 M (k * j) f →
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
end
def finrankEqProd : Filter (ℂ ≃+* ℂ) := 𝓟 {σ | ∀ z, IsAlgebraic ℚ z → σ z = z} ⊓ ⨅ z, comap (fun σ => σ z) (𝓝 z)
def subringInProof_3 (P : ∀ {D : Dt} (_ : ℕ) {r : ℕ}, (MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) → Prop) : Prop := ∀ (D : Dt) k r θ, BsImpl (D := D) 3 k θ → @P D k r θ

def FCondition : Prop := ∀ (D : Dt) (c : numberFieldHeight D), (∀ k f f' f'', c.J k f f' → (c.J k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'')) ∧
  (∀ k l f f' g g' a, c.J k f f' → c.J l g g' → c.J (k + l) (f * g) (f' * g') ∧ (k = l → c.J k (a • f + g) (c.σ a • f' + g'))) ∧
  c.J 0 1 1 ∧ (∃ d : numberFieldHeight D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ ∀ k f f', c.J k f f' ↔ d.J k f' f) ∧
  (∀ d : numberFieldHeight D, d.y = c.y' → ∃ e : numberFieldHeight D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    ∀ k f f' f'', c.J k f f' → d.J k f' f'' → e.J k f f'') ∧ ∀ g, AutomorphicForms.StarCastGtCondition D g → ∃ d : numberFieldHeight D, d.σ = .refl ℂ ∧ d.y = c.y ∧
    d.y' = g *ᵥ c.y ∧ d.h = g.map ofReal ∧ ∀ k f, AnalyticAtCondition_2 D f d.y' → d.J k (idealInProof D g k f) f
def BSImpl : Prop := ∀ (D : Dt) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, BsImpl (D := D) M (k * j) (r := r) θ
def IsAlgebraicSubringCondition_2 : Prop := ∀ D : Dt, ∃ e, SubmoduleSpanCondition_4 D e ∧ (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ g, AutomorphicForms.StarCastGtCondition D g → g * e = e * g) ∧
  ∀ U, D.valuationPrimes U D.y₀ → D.submoduleSubmodule U D.y₀ = D.X → (∀ x ∈ U, e *ᵥ isAdicCompleteIdeal x = 0 → x = 0) ∧
    ∀ a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) → e * a = 0
def IsAlgebraicSubmonoidCondition : Prop := ∀ (D : Dt) y, D.FiniteDimensionalStarCondition y → (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ T ≤ submonoidInProof D, (∀ g ∈ T, g⁻¹ ∈ T ∧ matrixInProof_4 g *ᵥ y = y) ∧
  IsPreconnected (closure (matrixInProof_4 '' (T : Set (FlipCondition D.n ℚ)))) ∧
  (∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (matrixInProof_4 '' (T : Set (FlipCondition D.n ℚ)))) ∧
  ∀ V < D.subDep y, ∀ O ∈ 𝓝 (1 : FlipCondition D.n ℝ), ∃ α ∈ T, ∃ x ∉ V, AnalyticOnNhdBallMapsToKroneckerData D α y x ∧ matrixInProof_4 α ∈ O
def SubmoduleAdjoinCondition : Prop := ∀ D : Dt, ∃ H ≤ submonoidInProof D, (∀ g ∈ H, g⁻¹ ∈ H ∧ ∀ a, SubsemiringDepSubringCondition D a → a * g * a⁻¹ ∈ H) ∧
  (∀ y ∈ D.X, ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (matrixInProof_4 '' H)) ∧
  (∀ y, D.FiniteDimensionalStarCondition y → ∀ V < D.subDep y, ∀ O ∈ 𝓝 (1 : FlipCondition D.n ℝ), ∃ α ∈ H, ∃ x ∉ V, AnalyticOnNhdBallMapsToKroneckerData D α y x ∧ matrixInProof_4 α ∈ O) ∧
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (f : H →* A), ∀ O ∈ 𝓝 (1 : FlipCondition D.n ℝ),
    Set.range f ⊆ Submodule.span K (f '' {g | matrixInProof_4 g.1 ∈ O})
def CharZeroIsAlgClosedCondition : Prop := ∀ (D : Dt), ∀ c ∈ D.X, ∀ t : ℝ, exp (t * I) ≠ 1 → ∃ O ∈ 𝓝[D.X] c, ∀ O' ∈ 𝓝[D.X] c,
  ∀ᶠ g in 𝓝 (NormedSpace.exp (ad D.L ℝ (t • c))), N.IsUnitCondition D g → ∃ p ∈ O', g *ᵥ p = p ∧ ∀ q ∈ O, g *ᵥ q = q → q = p
def IntermediateFieldAdjoinCondition : Prop := ∀ (D : Dt) M, 0 < M → (D.subMembership M).FG
def NumberFieldSubfieldCondition : Prop := ∀ n (γ : memPts n) d, 0 < d → expSym 3 γ.1 1 → algebraMapIffMul γ ∈ Algebra.adjoin ℚ {algebraMapIffMul γ ^ d}
def SubsemiringDepMatrixCondition_4 : Prop := ∀ (D : Dt) e (c : numberFieldHeight D) (Γ : Subgroup (memPts D.n)), SubmoduleSpanCondition_4 D e → c.σ = .refl ℂ →
  c.h * e.map ofReal = e.map ofReal * c.h → Γ.relIndex (D.subMembership 3) ≠ 0 →
  (∀ γ ∈ Γ ⊓ D.subMembership 3, ∃ β ∈ D.subMembership 3, e.map ofReal * AutomorphicForms.adjoinEqA D γ * c.h = e.map ofReal * c.h * AutomorphicForms.adjoinEqA D β) →
  ∃ a, SubsemiringDepSubringCondition D a ∧ (e * matrixInProof_4 a).map ofReal = e.map ofReal * c.h ∧ matrixInProof_4 a *ᵥ c.y = c.y'
def ratFuncAlgebraicClosure : Prop := subringInProof_3 fun {D} k {r} θ => ∀ j f, (CardMonoCondition D (k * j) f → ∀ g, SubsemiringDepSubringCondition D g → CardMonoCondition D (k * j) (idealInProof D (matrixInProof_4 g) (k * j) f)) ∧
  (CardMonoCondition D (k * j) f ↔ (∀ y ∈ D.X, AnalyticAtCondition_2 D f y) ∧ ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin r) ℂ),
    (∀ i, (P i).IsHomogeneous (j * (d - i))) ∧ ∀ y ∈ D.X, f y ^ d + ∑ i, MvPolynomial.eval (θ y) (P i) * f y ^ (i : ℕ) = 0) ∧
  ∀ Γ ≤ D.subMembership 3, Γ.relIndex (D.subMembership 3) ≠ 0 → ∀ y ∈ D.X, ∃ j f, f ∈ D.castGtDet ∧ ∀ γ ∈ D.subMembership 3,
    (γ ∈ Γ → ∀ x ∈ D.X, AutomorphicForms.idealInProof D γ (k * j) f x = f x) ∧ (AutomorphicForms.idealInProof D γ (k * j) f y = f y → γ ∈ Γ)
def IsCompactSpanBoundCondition : Prop := subringInProof_3 fun {D} k {_} θ => ∀ c : numberFieldHeight D, (∀ j f, CardMonoCondition D (k * j) f → ∃ f', c.J (k * j) f f') ∧
  ∀ θ', c.idealInProof_4 k θ θ' → ∀ᶠ x in 𝓝[D.X] c.y', ∃ d : numberFieldHeight D, d.σ = c.σ ∧ d.y' = x ∧ (c.σ = .refl ℂ → d.h = c.h) ∧ d.idealInProof_4 k θ θ'
def MatrixAnalyticOnNhdCondition : Prop := subringInProof_3 fun {D} k {_} θ => ∀ e (c d : numberFieldHeight D) θ', SubmoduleSpanCondition_4 D e → (∀ i j, c.σ (e i j) = e i j) → c.idealInProof_4 k θ θ' →
  c.h * e.map ofReal = e.map ofReal * c.h ∧ (d.σ = c.σ → d.y' = c.y' → d.idealInProof_4 k θ θ' → ∃ β ∈ D.subMembership 3, d.y = arithmeticAction β c.y ∧
    c.h * e.map ofReal = d.h * AutomorphicForms.adjoinEqA D β * e.map ofReal ∧ ∀ j f f', d.J (k * j) f f' ↔ c.J (k * j) (AutomorphicForms.idealInProof D β (k * j) f) f')
def SubringMatrixCondition_3 : Prop := subringInProof_3 fun {D} k {_} θ => ∀ (c : numberFieldHeight D) θ' (S : Set (MatrixMvPolynomialCondition D.n ℝ)) (ι : Type) [Fintype ι] j (f : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ),
  (∀ x ∈ S, S ∈ 𝓝[D.X] x ∧ ∃ d : numberFieldHeight D, d.σ = c.σ ∧ d.y' = x ∧ d.idealInProof_4 k θ θ') → ContractibleSpace S → c.y' ∈ S → c.idealInProof_4 k θ θ' →
  (∀ i, CardMonoCondition D (k * j) (f · i)) → ∃ f', c.idealInProof_4 (k * j) f f' ∧ ∀ x ∈ S, ∃ d : numberFieldHeight D, d.σ = c.σ ∧ d.y' = x ∧ d.idealInProof_4 k θ θ' ∧ d.idealInProof_4 (k * j) f f'
def IsAlgClosedCharZeroCondition_4 : Prop := subringInProof_3 fun {D} k {_} θ => ∀ p, D.FiniteDimensionalStarCondition p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] j (f : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ)
  (𝒢 : Set (FlipCondition D.n ℚ)), (∀ i, CardMonoCondition D (k * j) (f · i)) → 𝒢.Finite → (∀ g ∈ 𝒢, SubsemiringDepSubringCondition D g ∧ matrixInProof_4 g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite → (∀ q ∈ Q, D.FiniteDimensionalStarCondition q) →
  ∀ᶠ σ in finrankEqProd, ∃ (c : numberFieldHeight D) (θ' : _) (f' : _), c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.idealInProof_4 k θ θ' ∧ c.idealInProof_4 (k * j) f f' ∧
    (∀ x ∈ U, ∃ d : numberFieldHeight D, d.σ = σ ∧ d.y' = x ∧ (x ∈ Q → d.y = x) ∧ d.idealInProof_4 k θ θ' ∧ d.idealInProof_4 (k * j) f f') ∧
    ∀ g ∈ 𝒢, ∀ i, c.J (k * j) (idealInProof D (matrixInProof_4 g) (k * j) (f · i)) (idealInProof D (matrixInProof_4 g) (k * j) (f' · i))
def fromBlocksIdentity (D : Dt) (c : MatrixMvPolynomialCondition D.n ℝ) (r : ℝ) : Set (MatrixMvPolynomialCondition D.n ℝ) := {y ∈ D.X | ((D.summableGtExp c)⁻¹ * D.summableGtExp y).trace < r}
def ContractibleSpaceIsPreconnected : Prop := ∀ (D : Dt), ∀ c ∈ D.X, (∀ r, D.n < r → ContractibleSpace (fromBlocksIdentity D c r)) ∧ ContractibleSpace D.X ∧
  (∀ c' ∈ D.X, ∀ r, IsPreconnected (fromBlocksIdentity D c r ∩ fromBlocksIdentity D c' r)) ∧ ∀ U ∈ 𝓝[D.X] c, ∃ r₀ l : ℝ, D.n < r₀ ∧ 1 < l ∧ fromBlocksIdentity D c r₀ ⊆ U ∧
    ∃ 𝒜 : Set (FlipCondition D.n ℚ), 𝒜.Finite ∧ 1 ∈ 𝒜 ∧ (∀ a ∈ 𝒜, SubsemiringDepSubringCondition D a ∧ matrixInProof_4 a *ᵥ c ∈ fromBlocksIdentity D c r₀) ∧
      ∀ r ≥ r₀, fromBlocksIdentity D c (l * r) ⊆ ⋃ a ∈ 𝒜, (matrixInProof_4 a).mulVec '' fromBlocksIdentity D c r
def PtsMatrixCondition : Prop := subringInProof_3 fun {D} k {_} _ => ∀ M j r η, 0 < M → 3 ∣ M → BsImpl (D := D) M (k * j) (r := r) η →
  ∀ Q : Set (MatrixMvPolynomialCondition D.n ℝ), Q.Finite → (∀ q ∈ Q, D.FiniteDimensionalStarCondition q) → ∀ᶠ σ in finrankEqProd, ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x ∈ D.X, ∃ c : numberFieldHeight D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ c.idealInProof_4 (k * j) η fun y => A *ᵥ η y
def MvPolynomialSubgroupCondition_10 : Prop := ∀ z : ℂ, (∀ᶠ σ in finrankEqProd, σ z = z) → IsAlgebraic ℚ z
def AlgImpl {D : Dt} {r : ℕ} (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop := ∀ y, D.FiniteDimensionalStarCondition y → ∀ i j, IsAlgebraic ℚ (θ y i / θ y j)
def valuationSubringOver : Prop := ∀ (D : Dt) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, BsImpl (D := D) M (k * j) (r := r) θ ∧ AlgImpl θ
def idealInProof_17 : Prop := subringInProof_3 fun {D} k {_} θ => AlgImpl θ → ∀ N j r' η, 0 < N → 3 ∣ N → BsImpl (D := D) N (k * j) (r := r') η → AlgImpl η →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ y ∈ D.X, ∃ (c : numberFieldHeight D) (t : ℂ), c.σ = σ ∧ c.y = y ∧ c.idealInProof_4 k θ θ ∧
    ∀ γ ∈ D.subMembership 3, ∀ i, c.J (k * j) (AutomorphicForms.idealInProof D γ (k * j) (η · i)) (t • AutomorphicForms.idealInProof D γ (k * j) (η · i))
structure subgroupInProof (D : Dt) (e : FlipCondition D.n ℝ) (ν : ℕ → FlipCondition D.n ℚ → FlipCondition D.n ℚ) : Prop where
  mem : ∀ N g, SubsemiringDepSubringCondition D g → SubsemiringDepSubringCondition D (ν N g) ∧ ∀ N', 0 < N' → 3 ∣ N → N ∣ N' → ∃ β ∈ D.subMembership N, ν N' g = algebraMapIffMul β * ν N g
  mul : ∀ N g g', 0 < N → 3 ∣ N → SubsemiringDepSubringCondition D g → SubsemiringDepSubringCondition D g' → ∃ N', 0 < N' ∧ N ∣ N' ∧ ∀ N'', 0 < N'' → N' ∣ N'' →
    ∃ β ∈ D.subMembership N, ν N (g * g') = algebraMapIffMul β * ν N g * ν N'' g'
  int : ∀ N, 0 < N → 3 ∣ N → ∀ γ ∈ D.subMembership 3, (∃ β ∈ D.subMembership 3, ν N (algebraMapIffMul γ) = algebraMapIffMul β) ∧
    ∃ β ∈ D.subMembership 3, ∃ β' ∈ D.subMembership N, ν N (algebraMapIffMul β) = algebraMapIffMul (β' * γ)
  normLeN : ∀ δ, ∀ p ∈ D.X, SubsemiringDepSubringCondition D δ → matrixInProof_4 δ *ᵥ p = p → ∃ δ' h, SubsemiringDepSubringCondition D δ' ∧ N.IsUnitCondition D h ∧ h * e.map ofReal = e.map ofReal * h ∧
    (e * matrixInProof_4 δ').map ofReal * h = h * (e * matrixInProof_4 δ).map ofReal ∧ ∀ N, 0 < N → 3 ∣ N → ∃ κ ∈ D.subMembership 3, ∃ β ∈ D.subMembership N,
      ν N δ = algebraMapIffMul (β * κ) * δ' * algebraMapIffMul κ⁻¹
def YPairCondition : Prop := subringInProof_3 fun {D} k {_} θ => ∀ e (c : numberFieldHeight D), SubmoduleSpanCondition_4 D e → (∀ i j, c.σ (e i j) = e i j) → c.idealInProof_4 k θ θ →
  (∀ y ∈ D.X, (∃ d : numberFieldHeight D, d.σ = c.σ ∧ d.y = y ∧ d.idealInProof_4 k θ θ) ∧ ∃ d : numberFieldHeight D, d.σ = c.σ ∧ d.y' = y ∧ d.idealInProof_4 k θ θ) →
  ∃ ν, subgroupInProof D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → SubsemiringDepSubringCondition D g → CardMonoCondition D (k * j) f → D.subringInProof_4 N (k * j) f' → c.J (k * j) f f' →
    c.J (k * j) (idealInProof D (matrixInProof_4 g) (k * j) f) (idealInProof D (matrixInProof_4 (ν N g)) (k * j) f')
def lieInProof : Prop := ∀ (D : Dt) e, SubmoduleSpanCondition_4 D e → ∃ N₀, 0 < N₀ ∧ ∀ M ν, 0 < M → 3 ∣ M → subgroupInProof D e ν →
  (∀ γ ∈ D.subMembership 3, ∃ β ∈ D.subMembership (N₀ * M), ν (N₀ * M) (algebraMapIffMul γ) = algebraMapIffMul (β * γ)) → ∃ u : ℕ → FlipCondition D.n ℤ, expSym M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, expSym N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ isAdicCompleteIdeal (zeroLocusGt a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : FlipCondition D.n ℤ, expSym N (v * u N) 1) ∧
      ∀ γ ∈ D.subMembership 3, ∀ β : memPts D.n, 3 ∣ N → ν N (algebraMapIffMul γ) = algebraMapIffMul β → expSym N (u N * γ.1) (β.1 * u N)
def CanonicalHeightsFConditionCondition : Prop := F.CanonicalHeightsImpl → F.C2Impl → TorCondition → FCondition → IsAlgebraicSubringCondition_2 → ratFuncAlgebraicClosure → MatrixAnalyticOnNhdCondition → SubringMatrixCondition_3 → ContractibleSpaceIsPreconnected → valuationSubringOver → idealInProof_17 → YPairCondition → lieInProof →
  ∀ D : Dt, Nonempty D.BaseBaseIsAlgebraicYData

end PureShimura.GaloisActionOnPoints
