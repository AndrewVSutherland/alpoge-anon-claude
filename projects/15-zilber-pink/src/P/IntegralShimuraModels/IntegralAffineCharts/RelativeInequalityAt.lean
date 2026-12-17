import P.IntegralShimuraModels.EtaleCompletions.AlgebraicNumbers2
import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt
import P.IntegralShimuraModels.AutomorphicGradedModel.DomMvPowerSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix MvPolynomial NumberField Filter Topology PureShimura.matrixInProof_3
open IntegralLieConnections (RangeIsAlgClosedCondition matrixSubmoduleZMod subsemiringDep addSubgroupLam)
open Subring (inclusion closure)

abbrev dualNumber := IntermediateField ℚ ℂ
def submoduleMatrix_2 (K : dualNumber) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ K, σ a = a
def PrimesPminLogPminData (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M
def intermediateFieldMatrix {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (σ : ℂ ≃+* ℂ) (M : ℕ) : Prop := ∃ y y' u, C.SrcTgtCoreConditionToRData σ y y' u ∧ expSym M (u M) 1
structure DetIdentityAlgAlgebraicNumbersToData (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (s : DepTauCardDepData) (K : dualNumber) where
  F : Type
  [detIdentity_2 : Field F]
  [alg : Algebra AlgebraicNumbersImpl F]
  L : MatrixMvPolynomialCondition D.n ℝ → Subring F
  ev : ∀ y, L y →+* ℂ
  π : FlipCondition D.n ℚ → F ≃ₐ[AlgebraicNumbersImpl] F
  k : ℕ
  ζ : FlipCondition D.n ℚ → Fin (C.r 3) → F
  κ : 𝓞 K →+* F
  n : ℕ
  i : Fin n → Fin (C.r 3)
  U : Fin n → MvPolynomial (Fin (C.r 3)) (𝓞 K)
  S : Fin n → Subring F
  P : ∀ j, RangeIsAlgClosedCondition (S j) s.N s.m
  d : Fin n → Fin s.m → Derivation ℤ F F
  𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  E : Fin n → MatrixMvPolynomialCondition D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  c : Fin n → Fin n → FlipCondition D.n ℚ → FlipCondition s.N F
attribute [instance] DetIdentityAlgAlgebraicNumbersToData.detIdentity_2 DetIdentityAlgAlgebraicNumbersToData.alg
namespace DetIdentityAlgAlgebraicNumbersToData
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} (W : DetIdentityAlgAlgebraicNumbersToData D C s K)
def subringInProof_10 (y : MatrixMvPolynomialCondition D.n ℝ) (a : W.F) (z : ℂ) : Prop := y ∈ D.X ∧ ∃ h : a ∈ W.L y, W.ev y ⟨a, h⟩ = z
def Pt {S : Subring W.F} (y : MatrixMvPolynomialCondition D.n ℝ) (ε : S →+* ℂ) : Prop := ∀ a : S, W.subringInProof_10 y a (ε a)
def f (i l : Fin (C.r 3)) : W.F := W.ζ 1 l / W.ζ 1 i
def subringInProof (M : ℕ) : Subring W.F := ⨅ γ ∈ D.subMembership M, RingHom.eqLocus (W.π (isAlgebraicIff γ.1) : W.F →+* W.F) (.id _)
def Z (O : Subring ℂ) (i : Fin (C.r 3)) : Subring W.F := coeffEqSupport W.F O ⊔ closure (Set.range (W.f i))
def toSubringIff (S : Subring W.F) : Subring W.F := (integralClosure S W.F).toSubring
def B (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) : Subring W.F := W.subringInProof M ⊓ W.toSubringIff (W.Z O i)
def h (i : Fin (C.r 3)) (j' : Fin W.n) (α : FlipCondition D.n ℚ) : W.F := eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) (W.U j')
def pS (α : FlipCondition D.n ℚ) (S : Subring W.F) : Subring W.F := S.map (W.π α : W.F →+* W.F)
def Et (O : Subring ℂ) (M : ℕ) : Prop := ∀ j, ∃ l : W.S j ⊔ coeffEqSupport W.F O ≤ W.S j ⊔ W.B O M (W.i j), (inclusion l).Etale ∧ (inclusion l).Finite
def numberFieldHeight (σ : ℂ ≃+* ℂ) (M : ℕ) (u₀ : FlipCondition D.n ℤ) (a a' : W.F) : Prop :=
  ∀ y y' u z, C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) u₀ → W.subringInProof_10 y a z → W.subringInProof_10 y' a' (σ z)
structure ClosedAppSubAppData (σ : ℂ ≃+* ℂ) (u₀ : ℕ → FlipCondition D.n ℤ) (Ψ : W.F ≃+* W.F) : Prop where
  cs : ∀ c c' : AlgebraicNumbersImpl, c'.1 = σ c → Ψ (algebraMap _ _ c) = algebraMap _ _ c'
  fx : ∀ i l, Ψ (W.f i l) = W.f i l
  lv : ∀ M, PrimesPminLogPminData M → ∀ a, (Ψ a ∈ W.subringInProof M ↔ a ∈ W.subringInProof M) ∧ (a ∈ W.subringInProof M → W.numberFieldHeight σ M (u₀ M) a (Ψ a))
  hk : ∀ d α β x x' u, DenEqvCondition D D d α → DenEqvCondition D D d β → C.SrcTgtCoreConditionToRData σ x x' u → SrcSubMembershipConstSrcData u₀ u α β → ∀ i l, Ψ (W.ζ α l / W.ζ 1 i) = W.ζ β l / W.ζ 1 i
variable {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (N : ℕ)
structure FinFiniteDimensionalAlgebraicData : Prop where
  fin : FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K ∧ 0 < N ∧ ∀ (a : 𝓞 K) (c : AlgebraicNumbersImpl), c.1 = (a : K) → W.κ a = algebraMap _ _ c
  loc : ∀ y ∈ D.X, (∀ c : AlgebraicNumbersImpl, W.subringInProof_10 y (algebraMap _ _ c) c) ∧ ∀ a : W.L y, W.ev y a ≠ 0 → a.1⁻¹ ∈ W.L y
  den : ∀ A : Finset W.F, ∃ y ∈ D.X, ∀ a ∈ A, ∃ z, W.subringInProof_10 y a z ∧ (z = 0 → a = 0)
  pull : ∀ d α, DenEqvCondition D D d α → ∀ y ∈ D.X, ∀ a z, W.subringInProof_10 y (W.π α a) z ↔ W.subringInProof_10 (algebraicIndependentEqZero α y) a z
  val : ∀ d α, DenEqvCondition D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.toSubringIff (W.Z ⊤ i) ∧ ∀ y ∈ D.X, D.castGt (idealEqFinrank α) y ≠ 0 ∧ (C.θ 3 y i ≠ 0 →
    W.subringInProof_10 y (W.ζ α l / W.ζ 1 i) (C.θ 3 (algebraicIndependentEqZero α y) l / (D.castGt (idealEqFinrank α) y ^ W.k * C.θ 3 y i)) ∧ W.subringInProof_10 y (W.f i l) (C.θ 3 y l / C.θ 3 y i))
  castGtDistinct : ∀ d α d' β, DenEqvCondition D D d α → DenEqvCondition D D d' β → (∀ i l, W.π α (W.ζ β l / W.ζ 1 i) = W.ζ (β * α) l / W.ζ α i) ∧
    ∀ γ ∈ D.subMembership 3, W.ζ (isAlgebraicIff γ.1 * α) = W.ζ α
  maxIdentity : ∀ a, ∃ M, PrimesPminLogPminData M ∧ a ∈ W.subringInProof M
  reg : ∀ y ∈ D.X, ∀ i, C.θ 3 y i ≠ 0 ↔ W.ζ 1 i ≠ 0 ∧ W.toSubringIff (W.Z ⊤ i) ≤ W.L y
  pts : ∀ M i (ε : W.B ⊤ M i →+* ℂ), PrimesPminLogPminData M → (∀ a (c : AlgebraicNumbersImpl), a.1 = algebraMap _ _ c → ε a = c) → W.ζ 1 i ≠ 0 →
    (∃ T ∈ C.𝒯 3, ∀ l ∈ T, ∀ a, a.1 = W.f i l → ε a ≠ 0) → ∃ y, W.Pt y ε
  sep : ∀ M i (ε : W.B ⊤ M i →+* ℂ) y y', PrimesPminLogPminData M → W.ζ 1 i ≠ 0 → W.Pt y ε → W.Pt y' ε → ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y
  free : ∀ γ ∈ D.subMembership 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
  idealEqLog : ∀ i, W.B ⊤ 3 i ≤ W.Z ⊤ i
  act : ∀ σ y y' u, submoduleMatrix_2 K σ → C.SrcTgtCoreConditionToRData σ y y' u → ∃ Ψ, W.ClosedAppSubAppData σ u Ψ
  valuationEqMinpoly : ∀ M, PrimesPminLogPminData M → W.Et ⊤ M
  gen : ∀ j, W.S j = closure (Set.range W.κ ∪ Set.range (W.f (W.i j)) ∪ {(N : W.F)⁻¹, (W.h (W.i j) j 1)⁻¹}) ∧ W.h (W.i j) j 1 ≠ 0 ∧
    (∃ e, (W.U j).IsHomogeneous e) ∧ ∃ T ∈ C.𝒯 3, X (W.i j) * ∏ l ∈ T, X l ∣ W.U j
  evalEqFderiv : ∀ T ∈ C.𝒯 3, ∀ i, W.ζ 1 i ≠ 0 → ∃ (a n : ℕ) (b : Fin W.n → _),
    (N : W.F) ^ a * (∏ l ∈ T, W.f i l) ^ n = ∑ j, eval₂ W.κ (W.f i) (b j * W.U j)
  idealMembership_2 : ∀ M, PrimesPminLogPminData M → ∀ a ∈ W.subringInProof M, ∃ A : Finset AlgebraicNumbersImpl, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → intermediateFieldMatrix C σ M ∧ W.numberFieldHeight σ M 1 a a
  etaleLam : ∀ j, SubmoduleSubalgebraMonoConditionData (W.P j).t ∧ (W.P j).SubringLamCondition ∧ IntegralLieConnections.subfieldInProof_2 s (W.S j) ∧ (∀ b a, ((W.P j).d b a).1 = W.d j b a) ∧
    ∀ κ' : 𝓞 K →+* W.S j, (∀ a, (κ' a).1 = W.κ a) → (eval₂Hom κ' (W.P j).t).Etale
  mvPolynomialIff_4 : ∀ j (p e : ℕ), p.Prime → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : W.S j →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (R : Type) (_ : CommRing R) (ι : W.S j →+* R) (g : FlipCondition s.N R) (y : R →+* k),
      ι.Etale ∧ subsemiringDep (W.P j) W.𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
  fr : ∀ j y (ε : W.S j →+* ℂ), W.Pt y ε → (∃ g, subsemiringDep (W.P j) W.𝒬 ε g) ∧ (∀ g, subsemiringDep (W.P j) W.𝒬 ε g → Frame s y (g * W.E j y) ∧
    ∃ k ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), g * W.E j y = k * W.E₀) ∧ ∀ γ ∈ D.subMembership 3, W.E j (PureShimura.arithmeticAction γ y) * γ.1.map (Int.cast : ℤ → ℂ) = W.E j y
  constantCoeffEqAlgebraMap : ∀ j y (ε₀ : W.S j →+* ℂ) w, W.Pt y ε₀ → D.MetricBallCondition w → w 0 = y → ∃ ε : ℂ → W.S j →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), W.Pt (w z) (ε z) ∧
    (∀ a, DifferentiableAt ℂ (ε · a) z) ∧ ∀ i k, HasDerivAt (fun z => W.E j (w z) i k)
      (((∑ b, deriv (ε · ((W.P j).t b)) z • ((W.P j).Γ b).map (ε z)) * W.E j (w z)) i k) z
  hk : ∀ j j' d α, DenEqvCondition D D d α → (W.P j).EncPrimrecCondition (W.S j).subtype (W.P j') ((W.π α : W.F →+* W.F).comp (W.S j').subtype) (W.d j) (W.c j j' α) ∧
    ∀ y ∈ D.X, W.S j ≤ W.L y → W.S j' ≤ W.L (algebraicIndependentEqZero α y) → ∃ c₀ : FlipCondition s.N ℂ, (∀ a b, W.subringInProof_10 y (W.c j j' α a b) (c₀ a b)) ∧
      W.E j' (algebraicIndependentEqZero α y) * idealEqFinrank α = c₀ * W.E j y
def SubmoduleIndepCondition (O : Subring ℂ) (d : ℕ) : Prop := W.Et O (3 * d ^ 2) ∧ ∀ α, DenEqvCondition D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.toSubringIff (W.Z O i)
def PrimeValuationSubringCondition_4 : Prop := ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ v : valuationSubringInProof p, ∀ d ∈ ActValidCondition D.n p, W.SubmoduleIndepCondition v.V.toSubring d
variable {p : ℕ} (v : valuationSubringInProof p)
structure PrimeSubgroupEquivEtaleLamToData : Prop where
  pr : p.Prime ∧ ¬ p ∣ 3 * N ∧ subgroupEquiv_3 p v.V ∧ ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V
  etaleLam : ∀ M, PrimesPminLogPminData M → M.Coprime p → W.Et v.V.toSubring M
  iso : ∀ d : ℕ, d.Coprime p → W.SubmoduleIndepCondition v.V.toSubring d
  idealEqLog : ∀ i, W.B v.V.toSubring 3 i ≤ W.Z v.V.toSubring i
  valuationLePow : ∀ d α y, DenEqvCondition D D d α → MvPolynomialIsHomogeneousCondition_4 v C y → MvPolynomialIsHomogeneousCondition_4 v C (algebraicIndependentEqZero α y)
  evalGt_4 : ∀ M i, PrimesPminLogPminData M → ∀ b ∈ W.B v.V.toSubring M i, ∃ g, Bd v C M i g ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → W.subringInProof_10 y b (g y)
  evalGt_3 : ∀ M j g, PrimesPminLogPminData M → M.Coprime p → Bd v C M (W.i j) g → ∃ (n : ℕ) (a : Fin n → v.V) (b : Fin n → ↥(W.S j ⊔ W.B v.V.toSubring M (W.i j))),
    ∀ y ε, W.Pt y ε → g y = ∑ l, a l * ε (b l)
  valuationLtOne_6 : ∀ σ M, subalgebraInProof v.V σ → PrimesPminLogPminData M → M.Coprime p → ∃ y y' u, C.SrcTgtCoreConditionToRData σ y y' u ∧ expSym M (u M) 1 ∧ ∀ Ψ, W.ClosedAppSubAppData σ u Ψ → ∀ i,
    ∀ b ∈ W.B v.V.toSubring M i, ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B v.V.toSubring M i
  off : ∀ [Fact p.Prime] σ d α β y y' u u', submoduleMatrix_2 K σ → DenEqvCondition D D d α → C.SrcTgtCoreConditionToRData σ y y' u → C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α y) (algebraicIndependentEqZero β y') u' → SrcSubMembershipConstSrcData u u' α β →
    DisjointRenamingCondition v D α → DisjointRenamingCondition v D β
  res : ∀ b ∈ v.V, ∃ c : AlgebraicNumbersImpl, v.V.valuation (b - c) < 1
def submonoidAbsoluteValue (S : Subring W.F) (σ : ℂ ≃+* ℂ) : Prop := ∀ c : AlgebraicNumbersImpl, algebraMap _ _ c ∈ S → σ c = c
def submoduleInProof_28 (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) (S : Subring W.F) : Prop := PrimesPminLogPminData M ∧ S ≤ W.subringInProof M ∧ ∃ h ∈ W.subringInProof M, h ≠ 0 ∧
  h⁻¹ ∈ W.toSubringIff (S ⊔ coeffEqSupport W.F O) ∧ ∀ a ∈ S, ∃ n, h ^ (n + 1) * a ∈ W.toSubringIff (W.Z O i)
structure subringInProof_54 (V : ValuationSubring ℂ) (M : ℕ) (j : Fin W.n) (S : Subring W.F) : Prop where
  le : W.S j ≤ S
  etaleLam : (inclusion le).Etale
  full : W.B V.toSubring M (W.i j) ≤ S ⊔ coeffEqSupport W.F V.toSubring
  idealMembership_2 : W.submoduleInProof_28 V.toSubring M (W.i j) S
  distIdentity_6 : ∀ σ, (W.submonoidAbsoluteValue S σ → intermediateFieldMatrix C σ M) ∧ (W.submonoidAbsoluteValue S σ ∨ commuteInProof V σ → ∀ a ∈ S, W.numberFieldHeight σ M 1 a a)
abbrev comapIffValuation_3 {R : Type} [CommRing R] (x : R →+* v.V) : R →+* ℂ := v.V.subtype.comp x
structure CardSubMembershipCondition (M : ℕ) (R : Type) [CommRing R] where
  j : Fin W.n
  S : Subring W.F
  mulMemToSubmodule : W.subringInProof_54 v.V M j S
  isRelPrimeBind : M.Coprime p
  lam : S →+* R
  g : FlipCondition s.N R
  grImpl : submoduleCompletion p (lam.comp (inclusion mulMemToSubmodule.le) ∘ (W.P j).t)
  iso : subsemiringDep (W.P j) W.𝒬 (lam.comp (inclusion mulMemToSubmodule.le)) g
  pt : ∃ (x : R →+* v.V) (y : _), W.Pt y ((comapIffValuation_3 v x).comp lam)
variable {W v} {M M' : ℕ} {R R' : Type} [CommRing R] [CommRing R']
abbrev CardSubMembershipCondition.φ (δ : W.CardSubMembershipCondition v M R) : W.S δ.j →+* R := δ.lam.comp (inclusion δ.mulMemToSubmodule.le)
abbrev CardSubMembershipCondition.PointOfChartSpecialization (δ : W.CardSubMembershipCondition v M R) (x : R →+* v.V) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := W.Pt y ((comapIffValuation_3 v x).comp δ.lam)
def CardSubMembershipCondition.EncPrimrecCondition (δ : W.CardSubMembershipCondition v M R) (δ' : W.CardSubMembershipCondition v M' R') (α : FlipCondition D.n ℚ) (η : R' →+* R) : Prop := (∃ d, DenEqvCondition D D d α) ∧
  (∀ a : δ'.S, ∃ h : W.π α a ∈ δ.S, η (δ'.lam a) = δ.lam ⟨_, h⟩) ∧ ∀ a b, (W.c δ.j δ'.j α)⁻¹ a b ∈ δ.S ∧ W.c δ.j δ'.j α a b ∈ δ.S
def CardSubMembershipCondition.subringInProof_5 (δ : W.CardSubMembershipCondition v M R) (δ' : W.CardSubMembershipCondition v M' R') (η : R' →+* R) : Prop := ∃ e : δ'.j = δ.j, δ'.g.map η = δ.g ∧
  ∀ a : W.S δ'.j, η (δ'.φ a) = δ.φ ⟨a.1, e ▸ a.2⟩
variable [Fact p.Prime]
structure SrcCompatAevalIffTgtData (a : EtaleCoordinates v C s M) (δ : W.CardSubMembershipCondition v M R) (ι : R →+* a.R) : Prop where
  cp : affineHeightIdeal p ι
  t : ∀ b, a.t b = ι (δ.φ ((W.P δ.j).t b)) ∧ addSubgroupLam (W.P δ.j) (ι.comp δ.φ) (δ.g.map ι) (a.d b) (a.A b)
  on : ∀ x y E, a.subringInProof_3 x y E ↔ δ.PointOfChartSpecialization (x.comp ι) y ∧ E = δ.g.map (comapIffValuation_3 v (x.comp ι)) * W.E δ.j y
variable (W v)
def etaleCoordinates_2 (M : ℕ) : Set (EtaleCoordinates v C s M) := {a | ∃ (R : Type) (_ : CommRing R) (δ : W.CardSubMembershipCondition v M R), ∃ ι, SrcCompatAevalIffTgtData a δ ι}
structure EtaleLamEtaleSubsemiringDepToData {N : ℕ} (a : DomIsDomainIsUnitSubringData C s K N) (j : Fin W.n) (φ : W.S j →+* a.R) (g : FlipCondition s.N a.R) : Prop where
  etaleLam : φ.Etale ∧ subsemiringDep (W.P j) W.𝒬 φ g
  t : ∀ b, a.t b = φ ((W.P j).t b) ∧ addSubgroupLam (W.P j) φ g (a.d b) (a.A b)
  on : ∀ x y E, a.subringInProof_3 x y E ↔ W.Pt y (RingHom.comp x φ) ∧ E = g.map x * W.E j y
def IsAlgClosedSubringCondition_2 (𝒢 : Set (DomIsDomainIsUnitSubringData C s K N)) : Prop := 𝒢.Finite ∧ (∀ a ∈ 𝒢, ∃ j φ g, W.EtaleLamEtaleSubsemiringDepToData a j φ g) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k]
  (x : W.S j →+* k), ∃ a ∈ 𝒢, ∃ φ g, ∃ y : a.R →+* k, W.EtaleLamEtaleSubsemiringDepToData a j φ g ∧ y.comp φ = x
def subringInProof_98 : Subring ℂ := ⨅ σ, ⨅ _ : commuteInProof v.V σ, RingHom.eqLocus (σ : ℂ →+* ℂ) (.id _)
def ExpCondition_3 (j : Fin W.n) (𝓗 : Set (FlipCondition D.n ℚ)) (q : 𝓗 → W.F) : Prop := ∀ β, q β ∈ W.toSubringIff (W.S j ⊔ coeffEqSupport W.F ⊤) ∧ ∀ σ y y' u u' β' z, commuteInProof v.V σ →
  C.SrcTgtCoreConditionToRData σ y y' u → C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero β.1 y) (algebraicIndependentEqZero β'.1 y') u' → SrcSubMembershipConstSrcData u u' β.1 β'.1 → W.subringInProof_10 y (q β) z → W.subringInProof_10 y' (q β') (σ z)
def SubmoduleParSubalgebraMatrixBindData {T : GradedRingModels.subgroupInProof} (o : GradedRingModels.SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (e : Fin (C.r 3) → m.κ) : Prop := ∀ y (τ : T.R →ₐ[GradedRingModels.AlgebraicNumbersImpl] IntegralExpansions.matrixInProof_9 T ℂ),
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev y f) → ∃ τ' : W.L (o.pr y) →+* IntegralExpansions.matrixInProof_9 T ℂ, (∀ a, MvPowerSeries.constantCoeff (τ' a) =
    W.ev _ a) ∧ ∀ i, C.θ 3 (o.pr y) i ≠ 0 → T.ev y (m.z (e i)) ≠ 0 ∧ ∀ β l a, a.1 = W.ζ (o.mat β) l / W.ζ 1 i →
      τ' a * τ (m.z (e i)) = τ (T.ρ β⁻¹ (m.z (e l)))
end DetIdentityAlgAlgebraicNumbersToData

end PureShimura.IntegralAffineCharts
