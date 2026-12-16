import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections
open Matrix MvPolynomial Filter Topology Complex
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is AlgebraicNumbersImpl)
open matrixInProof_3 (DepTauCardDepData Frame idealEqFinrank)
open GaloisActionOnPoints (HasDerivAtCondition AnalyticAtCondition_2)

structure IdealMembershipIsOpenIsCompactData {D : Dt} (K : HasDerivAtCondition D) where
  M : Type
  [detIdentity_2 : Field M]
  [alg : Algebra ℂ M]
  O : MatrixMvPolynomialCondition D.n ℝ → Subalgebra ℂ M
  val : MatrixMvPolynomialCondition D.n ℝ → M → ℂ
  ξ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Derivation ℂ M M
  v : Fin K.N → M
  colIdentity : ∀ x z a, ξ x (ξ z a) - ξ z (ξ x a) = -ξ (ad D.L ℂ x *ᵥ z) a
  ch : ∀ x a, ξ x a = ∑ p, ξ x (v p) * ξ (K.Bᵀ p) a
  nodeInProof : ∀ x, let Z := ad D.L M (K.B.map (algebraMap ℂ M) *ᵥ v)
    (fun p => ξ x (v p)) = K.A.map (algebraMap ℂ M) *ᵥ ((1 - Z + (2 : M)⁻¹ • Z ^ 2) *ᵥ (algebraMap ℂ M ∘ x))
  hom : ∀ y ∈ D.X, (∃ ε : O y →ₐ[ℂ] ℂ, ∀ a, ε a = val y a) ∧ (∀ p, v p ∈ O y ∧ val y (v p) = K.cd y p) ∧
    (∀ a, ∃ b ∈ O y, b ≠ 0 ∧ b * a ∈ O y) ∧ ∀ a ∈ O y, (val y a ≠ 0 → a⁻¹ ∈ O y) ∧ (∀ x, ξ x a ∈ O y) ∧
      (∀ᶠ x in 𝓝[D.X] y, a ∈ O x) ∧ AnalyticAtCondition_2 D (val · a) y ∧ ((val · a) =ᶠ[𝓝[D.X] y] 0 → a = 0) ∧
      ∀ w, fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (ξ (K.B *ᵥ w) a)
  pull : ∀ g, AutomorphicForms.StarCastGtCondition D g → ∃ π : M ≃ₐ[ℂ] M, ∀ a, (∀ x, ξ x (π a) = π (ξ (g.map ofReal *ᵥ x) a)) ∧
    ∀ y ∈ D.X, (π a ∈ O y ↔ a ∈ O (g *ᵥ y)) ∧ (π a ∈ O y → val y (π a) = val (g *ᵥ y) a)
  isHomogeneousEqEval : ∀ f ∈ D.castGtDet, ∀ g ∈ D.castGtDet, ∃ a, ∀ y ∈ D.X, g y ≠ 0 → a ∈ O y ∧ val y a * g y = f y
  vEqZero : ∀ N k, 0 < N → 3 ∣ N → 0 < k → ∀ y ∈ D.X, ∀ a ∈ O y,
    (∀ γ ∈ D.subMembership N, ∀ x ∈ D.X, a ∈ O x → a ∈ O (arithmeticAction γ x) → val (arithmeticAction γ x) a = val x a) → ∃ j f g, D.subringInProof_4 N (k * j) f ∧
      D.subringInProof_4 N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ O x → val x a * g x = f x
attribute [instance] IdealMembershipIsOpenIsCompactData.detIdentity_2 IdealMembershipIsOpenIsCompactData.alg
def CutOutInWeightContainsSpecial (D : Dt) (x : MatrixMvPolynomialCondition D.n ℂ) : Prop := ∀ y ∈ D.X, D.ofRealIdentity_2 y *ᵥ x = 0
section
variable {D : Dt} {K : HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K) {n N : ℕ}
def IdealMembershipIsOpenIsCompactData.SubalgebraAbsoluteValueCondition (g : FlipCondition D.n ℚ) (π : μ.M ≃ₐ[ℂ] μ.M) : Prop := ∀ a, (∀ x, μ.ξ x (π a) = π (μ.ξ (idealEqFinrank g *ᵥ x) a)) ∧
  ∀ y ∈ D.X, (π a ∈ μ.O y ↔ a ∈ μ.O (matrixInProof_4 g *ᵥ y)) ∧ (π a ∈ μ.O y → μ.val y (π a) = μ.val (matrixInProof_4 g *ᵥ y) a)
variable (n) in
structure LstSubgroupCondition where
  t : Fin n → μ.M
  δ : Fin n → Derivation ℂ μ.M μ.M
  dt : ∀ i j, δ i (t j) = if i = j then 1 else 0
  ch : ∀ x a, μ.ξ x a = ∑ b, μ.ξ x (t b) * δ b a
  sp : ∀ b a, δ b a = ∑ p, δ b (μ.v p) * μ.ξ (K.Bᵀ p) a
variable {μ} (c : LstSubgroupCondition μ n)
def LstSubgroupCondition.CoeffEvalCondition (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := y ∈ D.X ∧ ∀ b, c.t b ∈ μ.O y ∧ ∀ a ∈ μ.O y, c.δ b a ∈ μ.O y
def LstSubgroupCondition.row (w : List (Fin n)) (b : Fin n) : MatrixMvPolynomialCondition D.n μ.M := fun k => w.foldr (c.δ · ·) (μ.ξ (Pi.single k 1) (c.t b))
def LstSubgroupCondition.ValuationNatAbsCondition (y : MatrixMvPolynomialCondition D.n ℝ) (k : ℕ) (x : MatrixMvPolynomialCondition D.n ℂ) : Prop := ∀ w b, w.length ≤ k → (μ.val y ∘ c.row w b) ⬝ᵥ x = 0
structure Real {A : Type} [CommRing A] (P : RangeIsAlgClosedCondition A N n) (φ : A →+* μ.M) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  co : ∀ b, φ (P.t b) = c.t b ∧ (∀ a, φ (P.d b a) = c.δ b (φ a)) ∧ (φ ∘ P.l b) ᵥ* 𝓔 = c.row [] b ∧
    𝓔.map (c.δ b) = (P.Γ b).map φ * 𝓔
  lie : 𝓔.rank = N ∧ ∀ x, 𝓔 * ad D.L μ.M x = P.ad φ (𝓔 *ᵥ x) * 𝓔
def EvalIdentityCastNeZeroCondition {A : Type} [CommRing A] (τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A) (φ : A →+* μ.M)
    (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (E₀ : Matrix (Fin N) (Fin D.n) ℂ) : Prop :=
  ∀ Q ∈ 𝒬, constantCoeffEqAdd φ 𝓔 (τ Q) = constantCoeffEqAdd (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M)) Q
variable (μ) {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate)
structure FrameCastCondition (ψ : T.F →+* μ.M) : Prop where
  val : ∀ x a z, Val ⊥ x a z ↔ ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z
  finSuccEquivGtScalarColumnImage : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F), LinearIndependent AlgebraicNumbersImpl z → ∑ i, z i • ψ (a i) = 0 → a = 0
  pull : ∀ g π, PbImpl g π → ∃ π', μ.SubalgebraAbsoluteValueCondition (o.mat g) π' ∧ ∀ a, ψ (π a) = π' (ψ a)
  inv : ∀ x, ∀ a ∈ μ.O (o.pr x), (∀ γ ∈ m.Γ, ∀ π, μ.SubalgebraAbsoluteValueCondition (o.mat γ) π → π a = a) →
    let S := Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}); ∃ g ∈ S, μ.val (o.pr x) g ≠ 0 ∧ a * g ∈ S
  co : ∀ n (a : subalgebraInProof_5 m n), ∃ c : LstSubgroupCondition μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.subalgebraInProof x → c.CoeffEvalCondition (o.pr x)
  cm : ∀ x, D.FiniteDimensionalStarCondition (o.pr x) → AlgImpl x
  subMembership : ∀ γ ∈ m.Γ, ∃ β ∈ D.subMembership 3, o.mat γ = algebraMapIffMul β
end
def FInProof (D : Dt) (s : DepTauCardDepData) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop :=
  s.m = complexDimension D.L D.y₀ ∧ Frame s D.y₀ E₀ ∧ E₀ * (-I • D.ofRealIdentity_2 D.y₀) = matrixMembership s ℂ * E₀
def IsTranscendenceBasisSubringCondition (Q : ∀ {D : Dt} {K : HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K) {n : ℕ}, LstSubgroupCondition μ n → Prop) : Prop := ∀ D K μ n c, @Q D K μ n c
def ValuationSubringCondition_4 (Q : ∀ {T : subgroupInProof} {D : Dt} (_ : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) {K : HasDerivAtCondition D} (μ : IdealMembershipIsOpenIsCompactData K) (_ : T.F →+* μ.M) {n : ℕ} (_ : subalgebraInProof_5 m n),
    LstSubgroupCondition μ n → T.X → Subring T.F → Prop) : Prop := ∀ T D o m K μ ψ n (a : subalgebraInProof_5 m n) (c : LstSubgroupCondition μ n) x L, FrameCastCondition μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) → (∀ x, a.subalgebraInProof x → c.CoeffEvalCondition (o.pr x)) → a.subalgebraInProof x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → @Q T D o m K μ ψ n a c x L

def SubmonoidConditionCondition : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D), Nonempty (IdealMembershipIsOpenIsCompactData K)
def SubsemiringDepSubmoduleCondition : Prop := SubalgebraEndCondition fun {_ D} o m => ∀ (K : HasDerivAtCondition D) (μ : IdealMembershipIsOpenIsCompactData K), ∃ ψ, FrameCastCondition μ o m ψ
def SubmonoidCondition : Prop := ∀ (D : Dt) x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) ∨ (∀ y ∈ D.X, D.natDegreeNeEval_2 y *ᵥ x = 0) → CutOutInWeightContainsSpecial D x
def SubmoduleFiniteDimensionalCondition : Prop := IsTranscendenceBasisSubringCondition fun {_ _} μ {n} c => (∀ i j a, c.δ i (c.δ j a) = c.δ j (c.δ i a)) ∧ ∀ n' (c' : LstSubgroupCondition μ n') (B : Subring μ.M),
  (∀ i, (∀ a ∈ B, c.δ i a ∈ B) ∧ ∀ j, c.δ i (c'.t j) ∈ B ∧ c'.δ j (c.t i) ∈ B) → ∀ k (w : Fin k → Fin n') b,
    c'.row (List.ofFn w) b - ∑ u : Fin k → Fin n, ∑ a, ((∏ j, c'.δ (w j) (c.t (u j))) * c.δ a (c'.t b)) • c.row (List.ofFn u) a ∈
      Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a}
def MvPolynomialSpanBoundCondition : Prop := IsTranscendenceBasisSubringCondition fun {D _} μ {_} c => (∀ x, CutOutInWeightContainsSpecial D x → ∀ w b, c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) ∧ ∀ y, c.CoeffEvalCondition y →
  (∀ x, (c.ValuationNatAbsCondition y 0 x ↔ D.pm y *ᵥ x = 0) ∧ (c.ValuationNatAbsCondition y 1 x ↔ CutOutInWeightContainsSpecial D (x - D.natDegreeNeEval_2 y *ᵥ x)) ∧ (c.ValuationNatAbsCondition y 2 x ↔ CutOutInWeightContainsSpecial D x)) ∧
    ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ comapIdentity y = if i = b then -I else 0
def SubringIsAlgebraicCondition_2 : Prop := IsTranscendenceBasisSubringCondition fun {D _} μ {n} c => ∀ y (B : Subring μ.M), D.FiniteDimensionalStarCondition y → c.CoeffEvalCondition y →
  (∀ a ∈ B, a ∈ μ.O y ∧ IsAlgebraic ℚ (μ.val y a) ∧ (μ.val y a ≠ 0 → a⁻¹ ∈ B) ∧ ∀ i, c.δ i a ∈ B) →
  (∀ α, D.subsemiringDep D α → matrixInProof_4 α *ᵥ y = y → ∃ π, μ.SubalgebraAbsoluteValueCondition α π ∧ ∀ b, π (c.t b) ∈ B) → ∃ (Ξ : Matrix (Fin D.n) (Fin n) ℂ)
    (G : Matrix (Fin n) (Fin D.n) ℂ), Ξ * G = D.pm y ∧ ∀ w b a, IsAlgebraic ℚ (((μ.val y ∘ c.row w b) ᵥ* Ξ) a)
def AlgebraMapFintCondition : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D) (μ : IdealMembershipIsOpenIsCompactData K) (r : MatrixMvPolynomialCondition D.n μ.M), (∀ x, CutOutInWeightContainsSpecial D x → r ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) →
  ∀ y ∈ D.X, (∀ k, r k ∈ μ.O y) → (∀ᶠ x in 𝓝[D.X] y, D.FiniteDimensionalStarCondition x → (μ.val x ∘ r) ᵥ* D.pm x = 0) → r = 0
def MvPolynomialAnalyticOnNhdCondition : Prop := ValuationSubringCondition_4 fun {_ _} _ _ {_} _ ψ {n} _ c _ L => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → ℂ) (f : ι → κ → L)
  (w : κ → List (Fin n)) (b : κ → Fin n), LinearIndependent AlgebraicNumbersImpl z → ∑ i, z i • ∑ j, ψ (f i j) • c.row (w j) (b j) = 0 →
    ∀ i, ∑ j, ψ (f i j) • c.row (w j) (b j) = 0
def NumberFieldMulVecCondition : Prop := ValuationSubringCondition_4 fun {_ D} o _ {_} μ ψ {n} _ c x L => ∀ s E₀, FInProof D s E₀ → ∃ (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n)
  (r : List (Fin n) → Fin n → MatrixMvPolynomialCondition s.N L), ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧ ∀ u a,
    c.row u a = (fun i => ψ (r u a i)) ᵥ* (of fun i => c.row (w i) (b i)) ∧ ∀ i, u.length < (w i).length → r u a i = 0
def SubfieldSubringCondition : Prop := ValuationSubringCondition_4 fun {_ D} _ _ {_} _ ψ {n} a c _ L => ∀ s E₀, FInProof D s E₀ → ∃ (P : RangeIsAlgClosedCondition L s.N n), ∃ 𝓔,
  P.SubringLamCondition ∧ a.SrcCompatAevalIffTgtData P ∧ Real c P (ψ.comp L.subtype) 𝓔
def SubringMatrixConditionCondition : Prop := ∀ D : Dt, ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l), ∃ ν 𝒬 E₀, submoduleInProof_7 s H ν 𝒬 ∧ FInProof D s E₀
def DerivationSubringCondition (Q : ∀ (D : Dt) (s : DepTauCardDepData) {l : ℕ}, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l → Finset (MvPolynomial (Fin s.N) ℤ) → Matrix (Fin s.N) (Fin D.n) ℂ → Prop) :
    Prop := ∀ D s l H ν 𝒬 E₀, submoduleInProof_7 s H ν 𝒬 → FInProof D s E₀ → @Q D s l H 𝒬 E₀
def SubsemiringDepCoprimeCondition : Prop := DerivationSubringCondition fun D _ {_} _ 𝒬 E₀ => ∀ γ ∈ D.subMembership 3, ∀ Q ∈ 𝒬,
  constantCoeffEqAdd (Int.castRingHom ℂ) (E₀ * AutomorphicForms.adjoinEqA D γ) Q = constantCoeffEqAdd (Int.castRingHom ℂ) E₀ Q
def SubringAddSubgroupCondition : Prop := DerivationSubringCondition fun D s {_} H 𝒬 E₀ => ∀ (K : HasDerivAtCondition D) (μ : IdealMembershipIsOpenIsCompactData K) (c : LstSubgroupCondition μ s.m) (A : Type) [CommRing A] (P : RangeIsAlgClosedCondition A s.N s.m) φ 𝓔 y
  (ε : A →+* ℂ), P.SubringLamCondition → Real c P φ 𝓔 → c.CoeffEvalCondition y → (∀ a, φ a ∈ μ.O y ∧ μ.val y (φ a) = ε a) → (∀ i k, 𝓔 i k ∈ μ.O y) ∧
    (∃ g, ∃ k ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), matrixSubmoduleZMod P ε g ∧ g * 𝓔.map (μ.val y) = k * E₀) ∧ ∀ g, matrixSubmoduleZMod P ε g →
      Frame s y (g * 𝓔.map (μ.val y)) ∧ (EvalIdentityCastNeZeroCondition P.τ φ 𝓔 𝒬 E₀ →
        (subsemiringDep P 𝒬 ε g ↔ ∃ k ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), g * 𝓔.map (μ.val y) = k * E₀))
def ContinuousUncurryCondition : Prop := DerivationSubringCondition fun D s {_} _ 𝒬 E₀ => ∀ T (o : SubgroupMatRangeMatData T D) m (K : HasDerivAtCondition D) (μ : IdealMembershipIsOpenIsCompactData K) ψ (a : subalgebraInProof_5 m s.m) (c : LstSubgroupCondition μ s.m) x
  (L : Subring T.F) (P : RangeIsAlgClosedCondition L s.N s.m) 𝓔, FrameCastCondition μ o m ψ → (∀ x, a.subalgebraInProof x → c.CoeffEvalCondition (o.pr x)) → a.subalgebraInProof x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → P.SubringLamCondition → Real c P (ψ.comp L.subtype) 𝓔 → ∃ τ, EvalIdentityCastNeZeroCondition τ (ψ.comp L.subtype) 𝓔 𝒬 E₀
def SubalgebraSubringCondition_2 : Prop := ∀ T D (o : SubgroupMatRangeMatData T D) m (K : HasDerivAtCondition D) (μ : IdealMembershipIsOpenIsCompactData K) ψ N n (a a' : subalgebraInProof_5 m n) (c c' : LstSubgroupCondition μ n) (A A' : Subring T.F)
  (P : RangeIsAlgClosedCondition A N n) (P' : RangeIsAlgClosedCondition A' N n) 𝓔 matrixInProof_988 g π π', FrameCastCondition μ o m ψ → P.SubringLamCondition → P'.SubringLamCondition → a.SrcCompatAevalIffTgtData P → a'.SrcCompatAevalIffTgtData P' →
    (∀ b f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → Real c P (ψ.comp A.subtype) 𝓔 →
    Real c' P' (ψ.comp A'.subtype) matrixInProof_988 → PbImpl g π → μ.SubalgebraAbsoluteValueCondition (o.mat g) π' → (∀ f, ψ (π f) = π' (ψ f)) → ∃ e,
      P.EncPrimrecCondition A.subtype P' (π.comp A'.subtype) a.d e ∧ matrixInProof_988.map π' * (idealEqFinrank (o.mat g)).map (algebraMap ℂ μ.M) = e.map ψ * 𝓔
def SubgroupZModCondition_6 : Prop := GaloisActionOnPoints.AnalyticAtIsLinearMapCondition → AdelicGaloisAction.NumberFieldSubfieldCondition_2 → MvPolynomialTopCondition → ModelSequenceOfBlowupsCondition_2 → ContainsSpecialLinearSubmodule → FiniteDimensionalFinrankCondition_2 → SubgroupSubalgebraCondition_2 → FamIsAlgClosedCondition → SubmonoidConditionCondition → SubsemiringDepSubmoduleCondition → SubfieldSubringCondition → SubringMatrixConditionCondition → SubringAddSubgroupCondition → ContinuousUncurryCondition → SubalgebraSubringCondition_2 → spanSubmoduleZMod

end PureShimura.IntegralLieConnections
