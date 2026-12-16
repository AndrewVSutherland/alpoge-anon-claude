import P.IntegralShimuraModels.IntegralExpansions.MvPowerSeriesValuation

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicModel
open Matrix MvPolynomial PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open SiegelModularVarieties (IdealIndRenameBindData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero isAlgebraicIff idealEqFinrank)

structure MvPolynomialTotalDegreeCondition_5 where
  Y : Type
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [idealEqLog : IsIntegrallyClosed H]
  ev : Y → H →ₐ[ℂ] ℂ
  cm : Set Y
  den : ∀ f, (∀ y ∈ cm, ev y f = 0) → f = 0
  n : ℕ
  d : Fin n → Derivation ℂ H H
  G : Type
  [grp : Group G]
  [act : MulAction G Y]
  π : G →* (H ≃ₐ[ℂ] H)
  hEqInProof_14 : ∀ g f y, ev (g • y) (π g f) = ev y f
  hMem_13 : ∀ g : G, ∀ y ∈ cm, g • y ∈ cm
  j : G → H
  ch : ∀ g, ∃ A : Matrix (Fin n) (Fin n) H, A.det = j g ∧ ∀ f p, d p (π g f) = ∑ q, A p q * π g (d q f)
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
attribute [instance] MvPolynomialTotalDegreeCondition_5.ring MvPolynomialTotalDegreeCondition_5.dom MvPolynomialTotalDegreeCondition_5.alg MvPolynomialTotalDegreeCondition_5.idealEqLog MvPolynomialTotalDegreeCondition_5.grp MvPolynomialTotalDegreeCondition_5.act
namespace MvPolynomialTotalDegreeCondition_5
variable (a : MvPolynomialTotalDegreeCondition_5)
def subringInProof_4 (A : Subgroup a.G) (w : ℕ) (f : a.H) : Prop := ∀ g ∈ A, a.j g ^ w * a.π g f = f
def pderivDivisibility (f : Fin (a.n + 1) → a.H) : a.H :=
  (Matrix.of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H).det
structure BsImpl (Γ : Subgroup a.G) (w : ℕ) {κ : Type} (θ : κ → a.H) : Prop where
  op : Γ ∈ a.Op ∧ 0 < w
  full : ∀ i f, a.subringInProof_4 Γ (w * i) f ↔ ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous i ∧ f = aeval θ P
  alg : ∀ y ∈ a.cm, ∀ i l, a.ev y (θ i) / a.ev y (θ l) ∈ AlgebraicNumbersImpl
  mvPolynomialEqEval_3 : ∀ I, ∃ Q : MvPolynomial κ AlgebraicNumbersImpl, Q.IsHomogeneous ((a.n + 1) * w + 1) ∧ a.pderivDivisibility (θ ∘ I) ^ w = aeval θ (map (algebraMap AlgebraicNumbersImpl ℂ) Q)
  wz : ∀ y, ∃ I, a.ev y (θ (I 0) * a.pderivDivisibility (θ ∘ I)) ≠ 0
def AtTopCondition_4 (k : ℕ) : Prop := (∃ (Γ : _) (w r e : ℕ) (θ : Fin r → a.H), a.BsImpl Γ w θ ∧ k = w * (e + 1)) ∧ ∀ A ∈ a.Op,
  (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → a.H), a.BsImpl Γ w θ) ∧ ∀ w (f : Option (Fin (a.n + 1)) → a.H), (∀ o, a.subringInProof_4 A w (f o)) →
    ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0
structure FiniteDimensionalCardInjAckData (Γ : Subgroup a.G) (w : ℕ) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) : Prop
    extends a.BsImpl Γ w θ where
  idx : ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  psImpl : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.subringInProof_4 A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  model : SiegelModularVarieties.F.ModelInProof Set.univ (fun y i => a.ev y (θ i)) 𝒯
structure intermediateFieldMatrix (σ : ℂ ≃+* ℂ) (Γ : ℕ → Subgroup a.G) (ℛ : ℕ → a.Y → a.Y → Prop) : Prop where
  cof : ∀ A ∈ a.Op, ∃ N, 0 < N ∧ Γ N ≤ A
  tot : ∀ N, 0 < N → (∀ y, ∃ y', ℛ N y y') ∧ (∀ y', ∃ y, ℛ N y y') ∧
    ∀ y y', ℛ N y y' → (y ∈ a.cm ↔ y' ∈ a.cm) ∧ ∀ L, L ∣ N → ℛ L y y'
  lin : ∀ N, 0 < N → ∃ (w r : ℕ) (θ : Fin r → a.H) (B : Matrix (Fin r) (Fin r) ℂ), a.BsImpl (Γ N) w θ ∧ B.det ≠ 0 ∧
    ∀ y y', ℛ N y y' → IdealIndRenameBindData (fun i => σ (a.ev y (θ i))) (B *ᵥ fun i => a.ev y' (θ i))
structure SubmoduleParSubalgebraMatrixBindData (T : subgroupInProof) where
  pt : ℂˣ × a.Y ≃ T.X
  g : a.G ≃* T.G
  sc : ∀ (s t : ℂˣ) y, s • pt (t, y) = pt (s * t, y)
  act : ∀ γ y, ∃ s : ℂˣ, pt (1, γ • y) = s • g γ • pt (1, y) ∧ s.1 = a.ev (γ • y) (a.j γ) ^ T.k
  op : ∀ A, A ∈ T.Op ↔ A.comap g.toMonoidHom ∈ a.Op
  can : T.EvalIsCompactCondition ∧ T.n = a.n
  differentiableAtGtTop : ∀ b, ∃ f, ∀ y, a.ev y f = T.ev (pt (1, y)) b
  isHomogeneousIdentity : ∀ A ∈ a.Op, ∀ i f, a.subringInProof_4 A (T.k * i) f → ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R),
    (∀ e, T.matrixInProof_16 i (b e) ∧ ∀ γ ∈ A, T.ρ (g γ) (b e) = b e) ∧ ∀ y, a.ev y f = ∑ e, c e * T.ev (pt (1, y)) (b e)
  minpolyIdentity : ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e, a.FiniteDimensionalCardInjAckData Γ w θ 𝒯 → T.k = w * (e + 1) →
    ∃ (m : T.AlgebraicNumbersMatrixIntermediate) (ε : m.κ ≃ (Fin (e + 1) → κ)), (∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ) ∧
      (∀ y i, T.ev (pt (1, y)) (m.z i) = ∏ l, a.ev y (θ (ε i l))) ∧ (∀ A ∈ 𝒯, A.card ≤ m.e) ∧
      (∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l) ∧
      ∃ E : Finset AlgebraicNumbersImpl, ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.intermediateFieldMatrix σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
        (∀ y y', ℛ 1 y y' → IdealIndRenameBindData (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.AlgebraicNumbersAlgebraMapCondition σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
          ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
            ∃ s : ℂˣ, T.SubgroupEquivSubmoduleCondition σ Φ A (pt (t, y)) (s • pt (t', y'))
end MvPolynomialTotalDegreeCondition_5
def SubmoduleLamCondition : Prop := ∀ (a : MvPolynomialTotalDegreeCondition_5) (k : ℕ), a.AtTopCondition_4 k → ∃ T : subgroupInProof, T.k = k ∧ Nonempty (a.SubmoduleParSubalgebraMatrixBindData T)
def IsOpenIsPreconnectedCondition : Prop := ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (f b : (Fin n → ℂ) → ℂ), IsOpen Ω → IsPreconnected Ω → AnalyticOnNhd ℂ f Ω →
  AnalyticOnNhd ℂ b Ω → (∃ v ∈ Ω, b v ≠ 0) → (∀ v ∈ Ω, ∃ C : ℝ, ∀ᶠ u in nhds v, ‖f u‖ ≤ C * ‖b u‖) →
    ∃ h, AnalyticOnNhd ℂ h Ω ∧ ∀ v ∈ Ω, f v = b v * h v
def CharZeroIsAlgClosedCondition_3 : Prop := ∀ (D D' : Dt) d α, DenEqvCondition D D' d α → ∃ j ∈ D.castGtDet, j⁻¹ ∈ D.castGtDet ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ (D = D' → α ≍ (1 : FlipCondition D.n ℚ) → j = 1) ∧
  (∀ f ∈ D'.castGtDet, (fun y => f (algebraicIndependentEqZero α y)) ∈ D.castGtDet) ∧ (∀ g g', D.subsemiringDep D g → D'.subsemiringDep D' g' → α * g = g' * α → ∀ y ∈ D.X,
    D'.castGt (idealEqFinrank g') (algebraicIndependentEqZero α y) * j y = j (algebraicIndependentEqZero g y) * D.castGt (idealEqFinrank g) y) ∧ ∀ (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (c' : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ),
      s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.castGtDet) → ∀ y ∈ D.X, AdelicGaloisAction.pderivDivisibility c (fun i x => f i (algebraicIndependentEqZero α x)) y * j y = s * AdelicGaloisAction.pderivDivisibility c' (f ∘ Fin.cast e) (algebraicIndependentEqZero α y)
def SubgroupMvPolynomialCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M, 0 < M → 3 ∣ M → ∃ (T : subgroupInProof) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate), Is o 1 C M m ∧
  mvPolynomialInProof_2.submoduleInProof_3 D M (C.θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin (C.r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * C.θ M y (ε i)
def DomCondition : Prop := SubmoduleLamCondition → IsOpenIsPreconnectedCondition → CharZeroIsAlgClosedCondition_3 → MatrixMatrixCondition_3 ∧ SubgroupMvPolynomialCondition

def ValuationRationalPointCondition : Prop := IntegralExpansions.SubmoduleCharZeroCondition fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.Et V A → ∀ h ∈ m.A V ⊤, (∃ x, m.Pt V x ∧ V.valuation (T.ev x h) = 1) →
  ∀ (l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.aevalEqU A) →
    (∀ x, m.Pt V x → m.RationalPointInProof AlgebraicNumbersImpl x → V.valuation (T.ev x h) = 1 → ∑ i, a i * T.ev x (f i) ∈ V) → ∀ c ∈ m.χ,
      ∃ (N r : ℕ) (a' : Fin r → V) (b : Fin r → m.B V A), ∀ x,
        T.ev x (m.optionEquivLeftEqZero c) ^ N * ∑ i, a i * T.ev x (f i) = ∑ i, (a' i).1 * T.ev x (b i).1
def DimRangeCondition : Prop := ∀ (T : subgroupInProof) (D D' : Dt) (o : SubgroupMatRangeMatData T D) α (C : D'.BaseBaseIsAlgebraicYData) M₀ m M w, (∃ d, DenEqvCondition D D' d α) → 0 < M₀ → 3 ∣ M₀ → Is o α C M₀ m →
  0 < M → 3 ∣ M → mvPolynomialInProof_2.submoduleInProof_3 D' M (C.θ M) w → ∀ A : Subgroup T.G, (∀ g, g ∈ A ↔ ∃ γ ∈ D'.subMembership M, α * o.mat g = isAlgebraicIff γ.1 * α) →
    ∃ (b : (Fin T.k → Fin (C.r M)) → T.R) (s : T.X → ℂ),
    (∀ I, T.matrixInProof_16 w (b I) ∧ b I ∈ T.aevalEqU A ∧ ∀ x, s x ≠ 0 ∧ T.ev x (b I) = s x * ∏ l, C.θ M (algebraicIndependentEqZero α (o.pr x)) (I l)) ∧
    ∀ j, ∀ f ∈ T.aevalEqU A, T.matrixInProof_16 (w * j) f → ∃ P : MvPolynomial _ AlgebraicNumbersImpl, P.IsHomogeneous j ∧ f = aeval b P

end PureShimura.AutomorphicModel
