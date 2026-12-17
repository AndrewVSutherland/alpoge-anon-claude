import P.PureShimuraVarieties.GaloisActionOnPoints.RelativeInequalityAt
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints
open Matrix Complex Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open AutomorphicForms (adjoinEqA)

def FilterIsOpenCondition : Prop := ∀ (N : ℕ) (ι : Type) (𝓕 : Filter ι) (S : Set (Fin N → ℂ)) (F : ι → (Fin N → ℂ) → ℂ) f (C : ℝ), IsOpen S →
  IsPreconnected S → AnalyticOnNhd ℂ f S → (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (F i) S ∧ ∀ v ∈ S, ‖F i v‖ ≤ C) →
  ∀ p ∈ S, ∀ O ∈ 𝓝 p, TendstoUniformlyOn F f 𝓕 O → TendstoLocallyUniformlyOn F f 𝓕 S
def submonoidEnd_2 {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (𝓕 : Filter ι) (O : Set E)
    (Φ' : ι → E → F) (Φ : E → F) : Prop := AnalyticOnNhd ℂ Φ O ∧ (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (Φ' i) O) ∧ TendstoUniformlyOn Φ' Φ 𝓕 O
def NormedAddCommGroupNormedSpace_23 : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (n : ℕ) (𝓕 : Filter ι) (a : E),
  ∀ O ∈ 𝓝 a, ∀ (Φ : E → Fin n → ℂ) Φ', Module.finrank ℂ E = n → Function.Injective (fderiv ℂ Φ a) → submonoidEnd_2 𝓕 O Φ' Φ →
  (∃ O' ∈ 𝓝 a, ∀ᶠ i in 𝓕, Set.InjOn (Φ' i) O') ∧ ∀ hGt_14, submonoidEnd_2 𝓕 O hGt_14 Φ → ∃ x : ι → E, Tendsto x 𝓕 (𝓝 a) ∧
    (∀ᶠ i in 𝓕, Φ' i (x i) = hGt_14 i a) ∧ ∀ (r : E → ℂ) r' r'' (P : MvPolynomial (Option (Fin n)) ℂ) (P' : ι → MvPolynomial (Option (Fin n)) ℂ),
      submonoidEnd_2 𝓕 O r' r → submonoidEnd_2 𝓕 O r'' r → (∀ i, (P' i).support ⊆ P.support) → (∀ m, Tendsto (fun i => (P' i).coeff m) 𝓕 (𝓝 (P.coeff m))) →
      (∀ᶠ i in 𝓕, ∀ p ∈ O, MvPolynomial.eval (fun b => b.elim (r' i p) (Φ' i p)) (P' i) = 0 ∧
        MvPolynomial.eval (fun b => b.elim (r'' i p) (hGt_14 i p)) (P' i) = 0) →
      (∃ᶠ p in 𝓝 a, MvPolynomial.eval (fun b => b.elim (r p) (Φ p)) (MvPolynomial.pderiv none P) ≠ 0) → ∀ᶠ i in 𝓕, r' i (x i) = r'' i a
def PolynomialRootSetCondition : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ (d : ℕ) (P : ℕ → Polynomial ℚ), 0 < d ∧ ∀ a ∈ f.rootSet ℂ,
  Tendsto (fun n : ℕ => (n : ℂ) * (Polynomial.aeval a (P n) - 1)) atTop (𝓝 (d * a)) ∧ ∀ᶠ n in atTop, ∀ b ∈ f.rootSet ℂ,
    a + b ∈ f.rootSet ℂ → Polynomial.aeval (a + b) (P n) = Polynomial.aeval a (P n) * Polynomial.aeval b (P n)
def IsAlgebraicSubDepCondition : Prop := ∀ D : Dt, (∀ y, D.FiniteDimensionalStarCondition y → (∀ i, IsAlgebraic ℚ (y i)) ∧ (∀ x ∈ D.subDep y, ∀ O ∈ 𝓝 (1 : FlipCondition D.n ℝ), ∃ α, AnalyticOnNhdBallMapsToKroneckerData D α y x ∧ matrixInProof_4 α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (matrixInProof_4 '' {α | ∃ x ∈ D.subDep y, AlgebraicNumbersCondition D α y x})) ∧
  (∀ g, SubsemiringDepSubringCondition D g → SubsemiringDepSubringCondition D g⁻¹ ∧ AutomorphicForms.StarCastGtCondition D (matrixInProof_4 g) ∧ (∀ g', SubsemiringDepSubringCondition D g' → SubsemiringDepSubringCondition D (g * g')) ∧
    ∀ α y x, AnalyticOnNhdBallMapsToKroneckerData D α y x → AnalyticOnNhdBallMapsToKroneckerData D (g * α * g⁻¹) (matrixInProof_4 g *ᵥ y) (g *ᵥ x)) ∧ (∀ γ ∈ D.subMembership 3, SubsemiringDepSubringCondition D (algebraMapIffMul γ)) ∧
  (∀ c ∈ D.X, ∀ Z ∈ D.pp c, NormedSpace.exp (ad D.L ℝ Z) ∈ closure (matrixInProof_4 '' {g | SubsemiringDepSubringCondition D g})) ∧ ∀ U, D.valuationPrimes U D.y₀ → D.submoduleSubmodule U D.y₀ = D.X →
    ∀ c ∈ D.X, D.subDep c ≤ U ∧ ∀ S ∈ 𝓝[D.X] c, ∀ V, D.Sub V → (∀ y ∈ S, D.FiniteDimensionalStarCondition y → D.subDep y ≤ V) → U ≤ V
def SubmoduleEvalCondition_2 : Prop := ∀ (F K ι Λ : Type) [Field F] [CommRing K] [Algebra F K] (n : ℕ) (a : ι → FlipCondition n F) (a' : ι → FlipCondition n K)
  (l : Λ → FlipCondition n F) (l' : Λ → FlipCondition n K), let B := Submodule.span F (Set.range a)
  let matrixInProof_135 := Submodule.span K (Set.range fun i => (a i).map (algebraMap F K))
  (∀ i j, a i * a j ∈ B) → (∀ b ∈ B, (∀ m, (l m * b).trace = 0) → b = 0) → (∀ i, a' i ∈ matrixInProof_135) →
  (∀ m i j, (l' m * a' i).trace = algebraMap F K (l m * a i).trace ∧
    (l' m * (a' i * a' j)).trace = algebraMap F K (l m * (a i * a j)).trace) → ∃ ψ : FlipCondition n K ≃ₗ[K] FlipCondition n K,
    (∀ i, ψ ((a i).map (algebraMap F K)) = a' i) ∧ ∀ b ∈ matrixInProof_135, ∀ b' ∈ matrixInProof_135, ψ (b * b') = ψ b * ψ b'
def InjectiveSubringMonomialCondition : Prop := ∀ (D : Dt) U (F K : Type) [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] (π : FlipCondition D.n F),
  D.valuationPrimes U D.y₀ → D.submoduleSubmodule U D.y₀ = D.X → π * π = π → (∀ x, π * ad D.L F x = ad D.L F (π *ᵥ x) ∧ ad D.L F x * π = ad D.L F (π *ᵥ x) ∧
    π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (MatrixMvPolynomialCondition D.n ℚ)))) →
  ∀ c ∈ D.X, ∀ S ∈ 𝓝[D.X] c, ∀ O ∈ 𝓝 (1 : FlipCondition D.n ℝ), let p := π.map (algebraMap F K)
  let 𝒜 := {α | (∃ y ∈ S, ∃ x, AnalyticOnNhdBallMapsToKroneckerData D α y x) ∧ matrixInProof_4 α ∈ O}
  let B := Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x))
  (∀ z, N.IsUnitCondition D z → (∀ α ∈ 𝒜, z * (p * α.map (algebraMap ℚ K)) = p * α.map (algebraMap ℚ K) * z) → z * p = p * z → z * p = p) ∧
  ∀ (ℰ : Set (FlipCondition D.n F)) (δ : FlipCondition D.n ℚ) (δ' : FlipCondition D.n K) (ρ : FlipCondition D.n ℚ → FlipCondition D.n K), IsUnit δ →
    δ ∈ Algebra.adjoin ℚ (ad D.L ℚ '' U) → (∀ b ∈ B, (∀ ε ∈ ℰ, ∀ b' ∈ B, (ε * π * b' * b).trace = 0) → π * b = 0) →
    (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, AnalyticOnNhdBallMapsToKroneckerData D α y x → ∃ x', ∀ P : Polynomial ℚ, (α = Polynomial.aeval (ad D.L ℚ x) P →
      ρ α = p * Polynomial.aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = Polynomial.aeval α P → p * ad D.L K x' = p * Polynomial.aeval (ρ α) P)) →
    (∀ ε ∈ ℰ, ∀ w : List (FlipCondition D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 → (ε.map (algebraMap F K) * δ' * p * (w.map ρ).prod).trace =
      algebraMap F K (ε * π * (δ * w.prod).map (algebraMap ℚ F)).trace) →
    ∃ u, N.IsUnitCondition D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ α ∈ 𝒜, ρ α * u = u * p * α.map (algebraMap ℚ K)
def FilterTendstoCondition : Prop := ∀ (D : Dt) e (ι : Type) (𝓕 : Filter ι) (h : MatrixMvPolynomialCondition D.n ℝ → ι → FlipCondition D.n ℂ) c, SubmoduleSpanCondition_4 D e → D.FiniteDimensionalStarCondition c → ∀ U ∈ 𝓝[D.X] c, U ⊆ D.X →
  (∀ q ∈ U, Tendsto (h q) 𝓕 (𝓝 1) ∧ ∀ᶠ i in 𝓕, N.IsUnitCondition D (h q i) ∧ h q i * e.map ofReal = e.map ofReal * h q i) →
  (∀ g, SubsemiringDepSubringCondition D g → ∀ q ∈ U, matrixInProof_4 g *ᵥ q ∈ U → matrixInProof_4 g *ᵥ c ∈ U → ∀ᶠ i in 𝓕,
    h (matrixInProof_4 g *ᵥ q) i * idealEqFinrank D g * (h q i)⁻¹ * e.map ofReal = h (matrixInProof_4 g *ᵥ c) i * idealEqFinrank D g * (h c i)⁻¹ * e.map ofReal) →
  ∃ u : ι → FlipCondition D.n ℂ, Tendsto u 𝓕 (𝓝 1) ∧ (∀ᶠ i in 𝓕, N.IsUnitCondition D (u i) ∧ u i * e.map ofReal = e.map ofReal * u i) ∧ ∀ g, SubsemiringDepSubringCondition D g →
    U ∈ 𝓝[D.X] (matrixInProof_4 g *ᵥ c) → ∀ᶠ i in 𝓕, h (matrixInProof_4 g *ᵥ c) i * idealEqFinrank D g * (h c i)⁻¹ * u i * e.map ofReal = u i * idealEqFinrank D g * e.map ofReal
section
variable {D : Dt} (K : HasDerivAtCondition D) (k : ℕ) {r : ℕ} (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ)
structure TotalDegreeValuationSubringCondition (p : MatrixMvPolynomialCondition D.n ℝ) (U : Set (MatrixMvPolynomialCondition D.n ℝ)) (S : (ℂ ≃+* ℂ) → ℕ → DerivationMatrixCondition D → DerivationMatrixCondition D) (d : MatrixMvPolynomialCondition D.n ℝ → (ℂ ≃+* ℂ) → numberFieldHeight D) : Prop where
  existsNumberFieldFinrank : ∀ q ∈ U, (∀ᶠ σ in finrankEqProd, (d q σ).σ = σ ∧ (d q σ).y = q ∧ K.lam (d q σ) ^ k = K.lam (d p σ) ^ k) ∧
    Tendsto (fun σ => (d q σ).y') finrankEqProd (𝓝 q) ∧ Tendsto (fun σ => (d q σ).h) finrankEqProd (𝓝 1) ∧
    (∀ w f, k ∣ w → CardMonoCondition D w f → ∀ᶠ σ in finrankEqProd, K.J (d q σ) w f (S σ w f)) ∧
    ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in finrankEqProd, ∀ x ∈ O, ∀ x' ∈ O, IdealIndRenameBindData (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x'
  all : ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → DerivationMatrixCondition D), (∀ i, CardMonoCondition D (k * j i) (f i)) → ∀ᶠ σ in finrankEqProd, ∀ x ∈ U,
    ∃ c, GaloisTwistMatchesAt K k θ (fun y i => S σ k (θ · i) y) σ x c ∧ ∀ i, K.J c (k * j i) (f i) (S σ (k * j i) (f i))
def Eqv (d : numberFieldHeight D) (θ' : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) {ι : Type} (j : ι → ℕ) (f f' : ι → DerivationMatrixCondition D) (g : FlipCondition D.n ℚ) : Prop :=
  K.idealInProof_4 d k (idealMatrix D g k θ) (idealMatrix D g k θ') ∧ ∀ i, K.J d (k * j i) (idealInProof D (matrixInProof_4 g) (k * j i) (f i)) (idealInProof D (matrixInProof_4 g) (k * j i) (f' i))
end
def BaseVarSubMembershipCondition : Prop := ProCondition fun {D} K k {_} θ => ∀ p, D.FiniteDimensionalStarCondition p → ∃ ρ S d, (D.n : ℝ) < ρ ∧ TotalDegreeValuationSubringCondition K k θ p (fromBlocksIdentity D p ρ) S d
def SubmoduleContractibleSpaceCondition : Prop := ∀ D : Dt, ∀ c ∈ D.X, ∀ ρ, submoduleInProof_28 D (fromBlocksIdentity D c ρ) ∧ ((D.n : ℝ) < ρ → c ∈ fromBlocksIdentity D c ρ ∧ ContractibleSpace (fromBlocksIdentity D c ρ)) ∧ (∀ g, AutomorphicForms.StarCastGtCondition D g → g.mulVec '' fromBlocksIdentity D c ρ = fromBlocksIdentity D (g *ᵥ c) ρ) ∧
  (∀ ρ' > ρ, ∃ T, IsCompact T ∧ fromBlocksIdentity D c ρ ⊆ T ∧ T ⊆ fromBlocksIdentity D c ρ') ∧ (∀ y ∈ D.X, y ∈ fromBlocksIdentity D c ρ ↔ c ∈ fromBlocksIdentity D y ρ) ∧
  ∃ C : ℝ, ∀ y ∈ D.X, y ∈ fromBlocksIdentity D c (C * (1 + ‖y‖) ^ 2) ∧ ∀ t, y ∈ fromBlocksIdentity D c t → ‖y‖ ≤ C * t
def ProConditionMatrixCondition : Prop := ProCondition fun {D} K k {_} θ => ∀ p, D.FiniteDimensionalStarCondition p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → DerivationMatrixCondition D)
  (𝒢 : Set (FlipCondition D.n ℚ)), (∀ i, CardMonoCondition D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, SubsemiringDepSubringCondition D g ∧ matrixInProof_4 g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite →
  (∀ q ∈ Q, D.FiniteDimensionalStarCondition q) → ∀ᶠ σ in finrankEqProd, ∃ θ' f', ∀ x ∈ U, ∃ d, GaloisTwistMatchesAt K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ (x = p → ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g)
def ProConditionIdealCondition_2 : Prop := ProCondition fun {D} K k {_} θ => ∀ (c : numberFieldHeight D) θ' (r₀ l : ℝ) (𝒜 : Set (FlipCondition D.n ℚ)), D.n < r₀ → 1 < l → 𝒜.Finite → 1 ∈ 𝒜 →
  K.idealInProof_4 c k θ θ' → (∀ a ∈ 𝒜, SubsemiringDepSubringCondition D a ∧ matrixInProof_4 a *ᵥ c.y' ∈ fromBlocksIdentity D c.y' r₀ ∧ K.idealInProof_4 c k (idealMatrix D a k θ) (idealMatrix D a k θ')) →
  (∀ r ≥ r₀, fromBlocksIdentity D c.y' (l * r) ⊆ ⋃ a ∈ 𝒜, (matrixInProof_4 a).mulVec '' fromBlocksIdentity D c.y' r) → (∀ x ∈ fromBlocksIdentity D c.y' r₀, ∃ d, GaloisTwistMatchesAt K k θ θ' c.σ x d) →
  ∃ dInProof, Set.EqOn dInProof θ' (fromBlocksIdentity D c.y' r₀) ∧ (∀ i, (dInProof · i) ∈ D.castGtDet) ∧ ∀ x ∈ D.X, ∃ d, GaloisTwistMatchesAt K k θ dInProof c.σ x d
def ProConditionCondition : Prop := ProCondition fun {D} K k {_} θ => ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → DerivationMatrixCondition D) (𝒢 : Set (FlipCondition D.n ℚ))
  (Q : Set (MatrixMvPolynomialCondition D.n ℝ)), (∀ i, CardMonoCondition D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, SubsemiringDepSubringCondition D g) → Q.Finite → (∀ q ∈ Q, D.FiniteDimensionalStarCondition q) →
  ∀ᶠ σ in finrankEqProd, ∃ θ' f', (∀ i, (θ' · i) ∈ D.castGtDet) ∧ (∀ i, f' i ∈ D.castGtDet) ∧ ∀ x ∈ D.X, (∃ d, GaloisTwistMatchesAt K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    ∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∃ d, GaloisTwistMatchesAt K k θ θ' σ x d ∧ (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g

def MatrixMvPolynomialCondition_25 {D : Dt} {r : ℕ} (η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop := ∃ Q : Set (MatrixMvPolynomialCondition D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.FiniteDimensionalStarCondition q) ∧
  ∀ (σ : ℂ ≃+* ℂ) (A : Matrix (Fin r) (Fin r) ℂ), (∀ x ∈ D.X, ∃ y ∈ D.X, IdealIndRenameBindData (A *ᵥ η x) (σ ∘ η y) ∧ (x ∈ Q → y = x)) →
    (∀ j (P : MvPolynomial (Fin r) ℂ), P.IsHomogeneous j → ((∀ x ∈ D.X, MvPolynomial.eval (η x) P = 0) ↔
      ∀ x ∈ D.X, MvPolynomial.eval (A *ᵥ η x) (P.map (σ : ℂ →+* ℂ)) = 0)) → ∃ t : ℂ, t ≠ 0 ∧ A = t • 1
structure IsSymmSubCondition (D : Dt) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, MatrixMvPolynomialCondition D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ BsImpl M (w M) (η M) ∧ MatrixMvPolynomialCondition_25 (η M)
def PtsTailGtCondition : Prop := ∀ D : Dt, Nonempty (IsSymmSubCondition D)
def TwoFamGenSymData {D : Dt} (K : HasDerivAtCondition D) (Y : IsSymmSubCondition D) (N : ℕ) (c : numberFieldHeight D) : Prop := K.idealInProof_4 c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.subMembership 3, ∀ i, K.J c (Y.w M) (AutomorphicForms.idealInProof D γ (Y.w M) (Y.η M · i)) (t • AutomorphicForms.idealInProof D γ (Y.w M) (Y.η M · i))
def SubgroupRingAutCondition : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D) Y N, 0 < N → ∀ᶠ σ in finrankEqProd, ∀ x ∈ D.X, ∃ c : numberFieldHeight D, c.σ = σ ∧ c.y' = x ∧ TwoFamGenSymData K Y N c
def AddSubgroupMatrixCondition : Prop := ∀ (H : Subgroup (RingAut ℂ)) (b : Finset ℂ), (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → σ ∈ H) → (∀ᶠ σ in finrankEqProd, σ ∈ H) →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ ∈ H
def inrIdentitySubmodule {D : Dt} (σ : ℂ ≃+* ℂ) (P : numberFieldHeight D → Prop) : Prop :=
  ∀ y ∈ D.X, (∃ c : numberFieldHeight D, c.σ = σ ∧ c.y = y ∧ P c) ∧ ∃ c : numberFieldHeight D, c.σ = σ ∧ c.y' = y ∧ P c
def IsAlgebraicCondition_4 : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D) Y N, 0 < N → ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → inrIdentitySubmodule σ (TwoFamGenSymData K Y N)

def PlaceMaxPrimeCondition : Prop := ProCondition fun {D} K k {_} θ => ∀ e (c : numberFieldHeight D), SubmoduleSpanCondition_4 D e → (∀ i j, c.σ (e i j) = e i j) → K.idealInProof_4 c k θ θ →
  inrIdentitySubmodule c.σ (K.idealInProof_4 · k θ θ) → (∀ j f, CardMonoCondition D (k * j) f → (∃ f', CardMonoCondition D (k * j) f' ∧ K.J c (k * j) f f') ∧ ∃ f', CardMonoCondition D (k * j) f' ∧ K.J c (k * j) f' f) ∧
  ∀ g (d : numberFieldHeight D), SubsemiringDepSubringCondition D g → d.σ = c.σ → d.y = matrixInProof_4 g *ᵥ c.y → K.idealInProof_4 d k θ θ → ∃ a, SubsemiringDepSubringCondition D a ∧ matrixInProof_4 a *ᵥ c.y' = d.y' ∧
    idealEqFinrank D a * c.h * e.map ofReal = d.h * idealEqFinrank D g * e.map ofReal ∧
    ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (idealInProof D (matrixInProof_4 g) (k * j) f) (idealInProof D (matrixInProof_4 a) (k * j) f')
def SubgroupSubsemiringDepCondition : Prop := ProCondition fun {D} K k {_} θ => ∀ e (c : numberFieldHeight D), SubmoduleSpanCondition_4 D e → (∀ i j, c.σ (e i j) = e i j) → K.idealInProof_4 c k θ θ →
  inrIdentitySubmodule c.σ (K.idealInProof_4 · k θ θ) → ∃ ν, subgroupInProof D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → SubsemiringDepSubringCondition D g → CardMonoCondition D (k * j) f → D.subringInProof_4 N (k * j) f' →
    K.J c (k * j) f f' → K.J c (k * j) (idealInProof D (matrixInProof_4 g) (k * j) f) (idealInProof D (matrixInProof_4 (ν N g)) (k * j) f')
def RCondition : Prop := ∀ D : Dt, Nonempty D.BaseBaseIsAlgebraicYData

end PureShimura.GaloisActionOnPoints
