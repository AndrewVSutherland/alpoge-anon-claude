import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def SubmonoidCondition_2 {G V : Type} [Group G] [AddCommGroup V] (y : G → V) : Prop :=
  ∀ γ, ∃ M : V →+ V, ∀ δ, y (γ * δ) = y δ + 4 • M (y δ)
def isAdicCompleteIdeal {p : Type} (x : p → ℤ) : p → ℚ := fun i => x i

def MvPolynomialSubmonoidCondition : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (m : ℕ) (P : MvPolynomial p ℚ),
  Submonoid.closure A = ⊤ → SubmonoidCondition_2 y → P.totalDegree ≤ m → (∃ γ, eval (isAdicCompleteIdeal (y γ)) P ≠ 0) →
    ∃ γ, SubGenBotBotMemCases A ((m + 1) ^ Fintype.card p) γ ∧ eval (isAdicCompleteIdeal (y γ)) P ≠ 0
def SubmonoidClosureCondition : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] (y : G → V) (Φ : Finset (V →+ ℤ)), SubmonoidCondition_2 y →
  (∀ φ ∈ Φ, ∃ γ, φ (y γ) ≠ 0) → ∃ γ, ∀ φ ∈ Φ, φ (y γ) ≠ 0
def MatrixPosDefCondition_3 : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (K : ℕ),
  Submonoid.closure A = ⊤ → SubmonoidCondition_2 y → ∃ w : Fin K → G,
    (∀ j, SubGenBotBotMemCases A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧ ∀ s : Finset (Fin K),
      Fintype.card p ≤ s.card → ∀ γ, isAdicCompleteIdeal (y γ) ∈ Submodule.span ℚ ((fun j => isAdicCompleteIdeal (y (w j))) '' s)
def LinearIndependentCondition_4 : Prop := MvPolynomialSubmonoidCondition → SubmonoidClosureCondition → MatrixPosDefCondition_3
def LinearIndependentCondition_3 : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, isAdicCompleteIdeal z ∈ Submodule.span ℚ (isAdicCompleteIdeal '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def IsHomogeneousAevalCondition : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → DerivationConstLinOrdCases g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → SubmonoidCondition_2 y → 2 ≤ B → (∀ k γ, SubGenBotBotMemCases A k γ → Bd (B ^ (k + 1)) (y γ)) →
  ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∀ φ : DerivationConstLinOrdCases g ℤ →+ DerivationConstLinOrdCases g ℤ,
    (∀ γ, Dv l (φ (y γ))) ∨ ArithmeticSubmoduleMatrixCondition K c fun γ => Dv l (φ (y γ))
def CoreConditionSpanInsertCondition_2 : Prop := MatrixPosDefCondition_3 → LinearIndependentCondition_3 → IsHomogeneousAevalCondition
def CoreConditionSpanInsertCondition : Prop := ∀ g, (∀ γ δ : submoduleAddSubmonoid g, kroneckerMapCast_2 (γ * δ) = kroneckerMapCast_2 γ * kroneckerMapCast_2 δ) ∧ kroneckerMapCast_2 (1 : submoduleAddSubmonoid g) = 1 ∧
  (∀ γ : submoduleAddSubmonoid g, CoreCondition 4 γ.1 1 → Dv 4 (kroneckerMapCast_2 γ - 1)) ∧ (∀ x : matrixSymplecticGroup g ℤ, spanInsert (kroneckerMapCast x) = kroneckerMapCast (toR (derivationInProof x))) ∧
  (∀ x : matrixSymplecticGroup g ℝ, (kroneckerMapCast x).map ofReal = kroneckerMapCast (toC x)) ∧
  ∀ (R : Type) [CommRing R], (∀ (y z : DerivationConstLinOrdCases g R) A, eNNRealIdentity (y * z) A = eNNRealIdentity y (eNNRealIdentity z A)) ∧
    (∀ y z : DerivationConstLinOrdCases g R, (∀ A, eNNRealIdentity y A = eNNRealIdentity z A) → y = z) ∧ (∀ x A : matrixSymplecticGroup g R, eNNRealIdentity (kroneckerMapCast x) A = x * A - A * x) ∧
    (∀ (γ : submoduleAddSubmonoid g) (A : matrixSymplecticGroup g R), eNNRealIdentity ((kroneckerMapCast_2 γ).map (Int.cast : ℤ → R)) A = castMatrixMatrix R γ A ∧
      (kroneckerMapCast_2 γ).map (Int.cast : ℤ → R) * kroneckerMapCast A = kroneckerMapCast (castMatrixMatrix R γ A) * (kroneckerMapCast_2 γ).map (Int.cast : ℤ → R)) ∧
    (∃ φ : matrixSymplecticGroup g R →ₗ[R] DerivationConstLinOrdCases g R, ∀ x, φ x = kroneckerMapCast x) ∧
    (∀ x y : matrixSymplecticGroup g R, kroneckerMapCast (x * y - y * x) = kroneckerMapCast x * kroneckerMapCast y - kroneckerMapCast y * kroneckerMapCast x) ∧
    ∀ a : matrixSymplecticGroup g R, a * a = -1 → Dd a a * (Dd a a ^ 2 + 4) * (Dd a a ^ 2 + 16) = 0
def SubmonoidCondition : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* submoduleAddSubmonoid g) (A : Set G) (y : DerivationConstLinOrdCases g ℤ) (B : ℝ), 2 ≤ B →
  Bd B y → (∀ a ∈ A, Bd B (σ a).1 ∧ Bd B (σ a)⁻¹.1 ∧ Bd B (σ' a).1 ∧ Bd B (σ' a)⁻¹.1) →
  (∀ k γ, SubGenBotBotMemCases A k γ → Bd ((B ^ c) ^ (k + 1)) (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹) ∧ Bd ((B ^ c) ^ (k + 1)) (kroneckerMapCast_2 (σ γ)) ∧
    Bd ((B ^ c) ^ (k + 1)) (kroneckerMapCast_2 (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, SubGenBotBotMemCases A c (w i)) ∧
    LinearIndependent ℝ (fun i => spanInsert (kroneckerMapCast_2 (σ (w i)) * y * kroneckerMapCast_2 (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      spanInsert (kroneckerMapCast_2 (σ γ) * y * kroneckerMapCast_2 (σ' γ)⁻¹) ∈ submoduleInProof_67 (Set.range fun i => kroneckerMapCast_2 (σ (w i)) * y * kroneckerMapCast_2 (σ' (w i))⁻¹)
def LinearMapBilinFormCondition : Prop := CoreConditionSpanInsertCondition → SubmonoidCondition
def LinearMapBilinFormCondition_2 : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (θ φ : Module.End ℝ V)
  (n : ℕ) (x : Fin n → V) (N : ℝ) (G A : Matrix (Fin n) (Fin n) ℝ), (∀ u w, Q u (θ w) = Q w (θ u)) →
  (∀ u, u ≠ 0 → 0 < Q u (θ u)) → θ * φ = φ * θ → (∀ u, Q (φ u) (θ (φ u)) ≤ N * Q u (θ u)) → LinearIndependent ℝ x →
  (∀ i, θ (x i) ∈ Submodule.span ℝ (Set.range x)) → (∀ i j, G i j = Q (x i) (x j) ∧ A i j = Q (φ (x i)) (φ (x j))) →
  (∀ i, φ (x i) = 0) ∨ ((G.adjugate * A).trace ≠ 0 ∧ |(G.adjugate * A).trace| ≤ n * N * |G.det|)
def kroneckerMapTraceEnd (g : ℕ) (R : Type) [CommRing R] : DerivationConstLinOrdCases g R := kroneckerMap (· * ·) (J (Fin g) R) (J (Fin g) R)
def traceEnd {R : Type} [CommRing R] (y z : DerivationConstLinOrdCases g R) : R := (y * kroneckerMapTraceEnd g R * zᵀ * kroneckerMapTraceEnd g R).trace
def endInProof_6 (a : matrixSymplecticGroup g ℝ) : Module.End ℝ (DerivationConstLinOrdCases g ℝ) := 1 + (1 / 24 : ℝ) • (Dd a a ^ 2 * (Dd a a ^ 2 + 16))
def PosDefTraceEndCondition : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ pNeEval g, ∃ H : DerivationConstLinOrdCases g ℝ, H.PosDef ∧
  (∀ y z, traceEnd y (endInProof_6 (ofRealIdentity τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, Bd B (ofRealIdentity τ) → Bd (B ^ 2) H ∧ Bd (B ^ 2) H⁻¹) ∧
  ∀ A B : matrixSymplecticGroup g ℝ, (fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * ofRealIdentity τ * B * ofRealIdentity τ * J (Fin g) ℝ).trace
def CoefficientNormLieCondition_2 : Prop := coefficientNormImpl → CoreConditionSpanInsertCondition → PosDefTraceEndCondition
def LieSpanInsertCondition : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, SubSubmoduleCondition 𝔩 τ → AddSubmonoidFormIsHomogeneousData 𝔩 N v → Dd (ofRealIdentity τ) (ofRealIdentity τ) (spanInsert v) = 0 ∧
  (∀ y, traceEnd (y * spanInsert v - spanInsert v * y) (endInProof_6 (ofRealIdentity τ) (y * spanInsert v - spanInsert v * y)) ≤ 4 * N ^ 2 * traceEnd y (endInProof_6 (ofRealIdentity τ) y)) ∧
  (∀ B, 1 ≤ B → Bd B (ofRealIdentity τ) → Bd (C * N * B ^ 4) v) ∧ (∀ x, Dd x x (spanInsert v) = 0 → x ∈ submoduleInProof_2 𝔩.normalizer) ∧
  ∀ (α : submoduleAddSubmonoid g) lieInProof_138, numberFieldHeight (derivationInProof α.1) 𝔩 lieInProof_138 → AddSubmonoidFormIsHomogeneousData lieInProof_138 N (kroneckerMapCast_2 α * v * kroneckerMapCast_2 α⁻¹)
def CoefficientNormLieCondition : Prop := coefficientNormImpl → SubmoduleFinrankCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleCondition → CoreConditionSpanInsertCondition → PosDefTraceEndCondition → LieSpanInsertCondition
def LieLinearIndependentCondition : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → DerivationConstLinOrdCases g ℤ) (B : ℝ), SubSubmoduleCondition 𝔩 τ → AddSubmonoidFormIsHomogeneousData 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, Bd B (x i)) → LinearIndependent ℝ (fun i => spanInsert (x i)) →
  Stab (Dd (ofRealIdentity τ) (ofRealIdentity τ)) (Set.range x) → (∀ y ∈ submoduleInProof_67 (Set.range x), y * spanInsert v = spanInsert v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Dv l (x i * v - v * x i)) → l ∣ m
def FamClosureCondition_2 : Prop := LinearMapBilinFormCondition_2 → PosDefTraceEndCondition → LieSpanInsertCondition → LieLinearIndependentCondition
def FamClosureCondition : Prop := ∀ g, (∀ τ ∈ pNeEval g, ∀ τ' ∈ pNeEval g, ofRealIdentity τ * ofRealIdentity τ' = ofRealIdentity τ' * ofRealIdentity τ → τ = τ') ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯, FamImpl ρ 𝒯 → FamImpl ρ (closure 𝒯 ∩ {τ | ∀ j, τ j ∈ pNeEval g}) ∧
    ∀ i j (Λ : Set (DerivationConstLinOrdCases g ℤ)), (∀ γ, ∀ y ∈ Λ, kroneckerMapCast_2 (ρ j γ) * y * kroneckerMapCast_2 (ρ i γ)⁻¹ ∈ Λ) → ∀ τ ∈ 𝒯, ∀ y ∈ Λ,
      Dd (ofRealIdentity (τ j)) (ofRealIdentity (τ i)) (spanInsert y) ∈ submoduleInProof_67 Λ → ∀ γ, Dd (ofRealIdentity (τ j)) (ofRealIdentity (τ i)) (spanInsert (kroneckerMapCast_2 (ρ j γ) * y * kroneckerMapCast_2 (ρ i γ)⁻¹)) ∈ submoduleInProof_67 Λ
def CoefficientNormCoreCondition : Prop := coefficientNormImpl → TendstoFilterCondition → CoreConditionSpanInsertCondition → FamClosureCondition
def Core {G : Type} [Group G] (σ : G →* submoduleAddSubmonoid g) (𝔥 : Lie g) (τ : Pt g) : Prop :=
  ∃ x : matrixSymplecticGroup g ℝ, SubringIsHomogeneousOneData x ∧ (∀ γ, castMatrixMatrix ℝ (σ γ) x ∈ submoduleInProof_2 𝔥.normalizer) ∧ x * ofRealIdentity τ ≠ ofRealIdentity τ * x
def submoduleInProof_7 {G : Type} [Group G] (σ : G →* submoduleAddSubmonoid g) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, Bd B (σ a).1 ∧ Bd B (σ a)⁻¹.1
def R1Impl : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, FamImpl ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, submoduleInProof_7 (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, SubSubmoduleCondition 𝔥 (s false) →
  AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : DerivationConstLinOrdCases g ℤ), (∀ γ, Dv l (kroneckerMapCast_2 (ρ true γ * (ρ false γ)⁻¹) * v - v' * kroneckerMapCast_2 (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def CoefficientNormFamCondition_2 : Prop := coefficientNormImpl → CoreConditionSpanInsertCondition → SubmonoidCondition → LieSpanInsertCondition → LieLinearIndependentCondition → FamClosureCondition → R1Impl
def R2Impl : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  FamImpl ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → submoduleInProof_7 (ρ false) A B → Bd B (kroneckerMapCast ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → SubringIsHomogeneousOneData ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, SubSubmoduleCondition 𝔥 (s false) →
  AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, Dv l (kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * kroneckerMapCast ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def CoefficientNormFamCondition : Prop := coefficientNormImpl → CoreConditionSpanInsertCondition → SubmonoidCondition → LieSpanInsertCondition → LieLinearIndependentCondition → R2Impl
def SubfieldAddSubmonoidCondition : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) 𝒯 𝔥 lieInProof_140 (N : ℕ), FamImpl ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, LieValuationPrimesCondition_3 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → LieValuationPrimesCondition_3 lieInProof_140 (τ false) → MatrixSubmoduleCondition (lieInProof_140 : Set (matrixSymplecticGroup g ℚ)) N →
  SubSubmoduleCondition lieInProof_140 (s false) → MatrixDerivationCondition (s false) ((N + 2) ^ c)
def CoefficientNormCondition : Prop := coefficientNormImpl → TendstoFilterCondition → SubmoduleFinrankCondition → ModelSequenceOfBlowupsCondition → LieSubmoduleCondition → LieSubmoduleSubmoduleCondition → LieValuationPrimesCondition → LieSubmoduleSubmoduleCondition_3 → SymplecticGroupSubDepCondition → ContainsSpecialLinearCardCondition → SubfieldAddSubmonoidCondition
end SiegelModularVarieties.GaloisOrbitLemmas
