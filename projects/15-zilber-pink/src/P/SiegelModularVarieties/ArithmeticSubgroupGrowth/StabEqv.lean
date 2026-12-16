import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition
import P.SiegelModularVarieties.AnalyticDiscs.UniqCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition EvalGtMvPolynomialCondition evalGt pMemIdeal EvalGtNcardCondition CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubGenBotBotMemCases ArithmeticSubmoduleMatrixCondition SubmonoidCondition_2 Dv)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
variable {g : MatrixMvPolynomialMatrixZeroLocus} {D : Dt}
structure AnalyticOnNhdBallMapsToKroneckerData (g : MatrixMvPolynomialMatrixZeroLocus) where
  c : ℂ
  R : ℝ
  β : ℂ → submoduleInProof_9 g
def AnalyticOnNhdBallMapsToKroneckerData.subalgebraSubring (a : AnalyticOnNhdBallMapsToKroneckerData g) : Prop := 0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) g.X
def AnalyticOnNhdBallMapsToKroneckerData.valuationStrictBound (γ : submoduleAddSubmonoid g) (a : AnalyticOnNhdBallMapsToKroneckerData g) : AnalyticOnNhdBallMapsToKroneckerData g := ⟨a.c, a.R, submoduleInProof_13 γ ∘ a.β⟩
def InrInlCondition_2 (a b : AnalyticOnNhdBallMapsToKroneckerData g) : Prop := a.subalgebraSubring ∧ b.subalgebraSubring ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def MvPolynomialSubgroupCondition_31 : Prop := ∃ C : ℕ, ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h Δ : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
  (Γ : Subgroup (submoduleAddSubmonoid g)) (b o : d → ℂ) (ρ Y : ℝ), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → (∀ o, eval o Δ ≠ 0 → EvalGtNcardCondition h b o) → eval o Δ ≠ 0 →
  (evalGt h b o).Finite → (evalGt h b o).Nonempty → EvalGtMvPolynomialCondition (evalGt h b o) ρ → 1 ≤ Y → ((evalGt h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  CardInrIdentityCondition Y S Γ → (∃ q, (b, q) ∈ S) → ∃ (a : AnalyticOnNhdBallMapsToKroneckerData g) (k : ℕ), a.subalgebraSubring ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧ Submonoid.closure {γ : Γ | BoundCondition InrInlCondition_2 k a (a.valuationStrictBound γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', BoundCondition InrInlCondition_2 k a a' ∧ a'.β a'.c = submoduleInProof_13 γ q.1
def submoduleInProof_70 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (inrIdentitySubmodule g (Option d) e))
  (Γ : Subgroup (submoduleAddSubmonoid g)) (X r : ℝ) (y : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → CardInrIdentityCondition X S Γ → (∀ u ∈ HsInProof, eval (mvPolynomialEqLam r y u) h ≠ 0) →
  (∀ u ∈ HsInProof, ∀ q, (mvPolynomialEqLam r y u, q) ∈ S → ∃ β, AnalyticOnNhdSubfieldCondition S r y β ∧ β u = q) ∧
    ∀ β, AnalyticOnNhdSubfieldCondition S r y β → (∀ β', AnalyticOnNhdSubfieldCondition S r y β' → ∀ γ ∈ Γ, β' I = inrIdentity γ (β I) → ∀ u ∈ HsInProof, β' u = inrIdentity γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ HsInProof, β (u + m) = inrIdentity T (β u)
def AevalIdentityArithmeticAction : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y ∈ D.X, (D.summableGtExp y).PosDef ∧ ∀ y' ∈ D.X, (ad D.L ℝ y *ᵥ y' = 0 → y = y') ∧
  ∀ κ, Eqv D κ y y' → (∀ γ ∈ D.subMembership 3, Eqv D κ (arithmeticAction γ y) (arithmeticAction γ y')) ∧ ∀ B, 2 ≤ B → κ ≤ B → ‖y‖ ≤ B → ‖y'‖ ≤ B ^ c ∧
    ∀ γ ∈ D.subMembership 3, y' = arithmeticAction γ y → Bd (B ^ c) γ.1 ∧ Bd (B ^ c) (γ⁻¹).1
def MatrixIsNilpotentCondition : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ) (c : ℕ), Dv 4 (T - 1) →
  (∀ n : ℕ, Bd (C * (n + 1) ^ c) (T ^ n)) → IsNilpotent (T - 1) ∧ (c = 0 → T = 1)
def AnalyticOnNhdMapsToCondition_3 : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ (m : ℕ) (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) (T : D.subMembership 3), Set.MapsTo β HsInProof D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) HsInProof → 0 < m → expSym 4 T.1.1 1 → (∀ u ∈ HsInProof, β (u + m) = arithmeticAction T.1 (β u)) →
  IsNilpotent (T.1.1 - 1) ∧ (T = 1 → ∃ b, subfieldInProof_3 D β b) ∧ (valuationSubringInProof_8 D β → T = 1) ∧ Eqv D ((m + 2) ^ c) (β I) (arithmeticAction T.1 (β I)) ∧
    ∀ b, subfieldInProof_3 D β b → Eqv D ((m + 2) ^ c) (β I) b
def MvPolynomialSubgroupCondition_24 : Prop := F.CanonicalHeightsImpl → MonodromyFramework.BasisDifferentiableCondition → supportMonomialSubalgebraCondition → AevalIdentityArithmeticAction → MatrixIsNilpotentCondition → AnalyticOnNhdMapsToCondition_3
def spanInsert {n : ℕ} (y : FlipCondition n ℤ) : FlipCondition n ℝ := y.map Int.cast
def submoduleInProof_67 {n : ℕ} (Λ : Set (FlipCondition n ℤ)) : Submodule ℝ (FlipCondition n ℝ) := Submodule.span ℝ (spanInsert '' Λ)
def Dd (a b : MatrixMvPolynomialCondition D.n ℝ) : Module.End ℝ (FlipCondition D.n ℝ) := LinearMap.mulLeft ℝ (ad D.L ℝ a) - LinearMap.mulRight ℝ (ad D.L ℝ b)
def Stab {n : ℕ} (φ : Module.End ℝ (FlipCondition n ℝ)) (Λ : Set (FlipCondition n ℤ)) : Prop := ∀ y ∈ submoduleInProof_67 Λ, φ y ∈ submoduleInProof_67 Λ
section
variable {G : Type} [Group G]
def IsAlgebraicInlIdentityCondition (σ σ' : G →* D.subMembership 3) (Λ : Set (FlipCondition D.n ℤ)) : Prop := ∀ γ, ∀ y ∈ Λ, (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 ∈ Λ
structure FamImpl (ρ : Bool → G →* D.subMembership 3) (𝒯 : Set (Bool → MatrixMvPolynomialCondition D.n ℝ)) : Prop where
  mem : ∀ τ ∈ 𝒯, (∀ j, τ j ∈ D.X) ∧ ∀ γ, (fun j => arithmeticAction (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, expSym 4 (ρ j γ).1.1 1
  key : ∀ i j Λ, IsAlgebraicInlIdentityCondition (ρ j) (ρ i) Λ → ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (Dd (τ j - τ' j) (τ i - τ' i)) Λ
  split : ∃ Z, (∀ γ, arithmeticAction (ρ false γ).1 Z = Z) ∧ ∀ Λ, IsAlgebraicInlIdentityCondition (ρ false) (ρ false) Λ → ∀ τ ∈ 𝒯, Stab (Dd (τ false - Z) (τ false - Z)) Λ
def Core (σ : G →* D.subMembership 3) (v : FlipCondition D.n ℤ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  ∃ x, (∀ γ, Dd (arithmeticAction (σ γ).1 x) (arithmeticAction (σ γ).1 x) (spanInsert v) = 0) ∧ ad D.L ℝ y *ᵥ x ≠ 0
def submoduleInProof_7 (σ : G →* D.subMembership 3) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, Bd B (σ a).1.1 ∧ Bd B (σ a)⁻¹.1.1
end
def asIdealLeFinrank {d e : Type} (R : PrImpl D g) (S : Set (inrIdentitySubmodule g d e)) : Set (Bool → MatrixMvPolynomialCondition D.n ℝ) :=
  closure ((fun p j => R.pt j p.2.1) '' S) ∩ {τ | ∀ j, τ j ∈ D.X}
def rangeInclusion (R : PrImpl D g) (Γ : Subgroup (submoduleAddSubmonoid g)) (j : Bool) : Γ →* D.subMembership 3 := (R.ρ j).comp Γ.subtype
def MvPolynomialSubgroupCondition_3 : Prop := ∀ (D : Dt) (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e)) Γ,
  MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, expSym 4 (R.ρ j γ).1.1 1) → FamImpl (rangeInclusion R Γ) (asIdealLeFinrank R S)
def SymCondition_3 : Prop := F.CanonicalHeightsImpl → F.LieSubmoduleCondition → F.LieValuationPrimesCondition → F.SymplecticGroupSubDepCondition → F.C2Impl → MonodromyFramework.BasisDifferentiableCondition → AutomorphicForms.MapsToAnalyticOnNhdCondition → MonodromyFramework.hImageDisjoint → MvPolynomialIsConnectedCondition_3 → MvPolynomialSubgroupCondition_3
def FamSubmonoidCondition_3 (P : ∀ (D : Dt) (_ : ℕ) (G : Type) [Group G], (Bool → G →* D.subMembership 3) → Set (Bool → MatrixMvPolynomialCondition D.n ℝ) → Set G → ℝ → Prop) : Prop :=
  ∀ D : Dt, ∃ c : ℕ, ∀ (G : Type) [Group G] ρ 𝒯 A B, FamImpl ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → P D c G ρ 𝒯 A B
def IsHomogeneousAevalCondition : Prop := ∀ n, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → FlipCondition n ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → SubmonoidCondition_2 y → 2 ≤ B → (∀ k γ, SubGenBotBotMemCases A k γ → Bd (B ^ (k + 1)) (y γ)) →
  ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∀ φ : FlipCondition n ℤ →+ FlipCondition n (ZMod l),
    (∀ γ, φ (y γ) = 0) ∨ ArithmeticSubmoduleMatrixCondition K c fun γ => φ (y γ) = 0
def SubmonoidCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.subMembership 3) (A : Set G) (y : FlipCondition D.n ℤ) (B : ℝ), 2 ≤ B →
  Bd B y → submoduleInProof_7 σ A B → submoduleInProof_7 σ' A B → let o := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1
  (∀ k γ, SubGenBotBotMemCases A k γ → Bd ((B ^ c) ^ (k + 1)) (o γ) ∧ submoduleInProof_7 σ {γ} ((B ^ c) ^ (k + 1))) ∧ ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧
    (∀ i, SubGenBotBotMemCases A c (w i)) ∧ LinearIndependent ℝ (fun i => spanInsert (o (w i))) ∧ ∀ γ ∈ Submonoid.closure A, spanInsert (o γ) ∈ submoduleInProof_67 (Set.range (o ∘ w))
def MatrixContainsSpecialLinearCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ U y N v, D.SubSubmoduleCondition U y → D.AddSubmonoidFormIsHomogeneousData U N v → (∀ B, 2 ≤ B → ‖y‖ ≤ B → Bd (N * B ^ c) v) ∧
  (∀ x, Dd x x (spanInsert v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ isAdicCompleteIdeal a ∈ submoduleInProof_2 U) ∧
  ∀ γ ∈ D.subMembership 3, D.AddSubmonoidFormIsHomogeneousData (U.map (algebraMapIffMul γ).mulVecLin) N (γ.1 * v * (γ⁻¹).1)
def LieLinearIndependentCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → FlipCondition D.n ℤ) (B : ℝ), D.SubSubmoduleCondition U y → D.AddSubmonoidFormIsHomogeneousData U N v → 2 ≤ B →
  (N : ℝ) ≤ B → (∀ i, Bd B (x i)) → LinearIndependent ℝ (fun i => spanInsert (x i)) → Stab (Dd y y) (Set.range x) →
  (∀ z ∈ submoduleInProof_67 (Set.range x), Commute z (spanInsert v)) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Commute (fractionRingAlgebraMap l (x i)) (fractionRingAlgebraMap l v)) → l ∣ m
def SubmoduleCoreCondition_2 : Prop := FamSubmonoidCondition_3 fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.SubSubmoduleCondition U (s false) → D.AddSubmonoidFormIsHomogeneousData U N v → (N : ℝ) ≤ B → submoduleInProof_7 (ρ false) A B →
  (submoduleInProof_7 (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l v', (∀ γ, fractionRingAlgebraMap l (ρ true γ * (ρ false γ)⁻¹).1.1 * fractionRingAlgebraMap l v = v' * fractionRingAlgebraMap l (ρ true γ * (ρ false γ)⁻¹).1.1) → l ∣ m) ∧
  ∀ T, Bd B (ρ false T).1.1 → ρ false T ≠ 1 → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l, (∀ γ, Commute (fractionRingAlgebraMap l (ρ false (γ * T * γ⁻¹)).1.1) (fractionRingAlgebraMap l v)) → l ∣ m
def CanonicalHeightsCoreCondition : Prop := F.CanonicalHeightsImpl → AevalIdentityArithmeticAction → MatrixIsNilpotentCondition → SubmonoidCondition → LieLinearIndependentCondition → SubmoduleCoreCondition_2
def SubfieldAddSubmonoidCondition : Prop := FamSubmonoidCondition_3 fun D c _ _ ρ 𝒯 _ B => ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯, ∀ U N v U' (N' : ℕ), LieValuationPrimesCondition_3 D U (s false) → D.AddSubmonoidFormIsHomogeneousData U N v →
  Core (ρ false) v (s false) → LieValuationPrimesCondition_3 D U' (τ false) → D.MatrixSubmoduleCondition U' N' → (N' : ℝ) ≤ B → D.SubSubmoduleCondition U' (s false) → MatrixDerivationCondition D (s false) (B ^ c)
def CoefficientNormCondition : Prop := F.CanonicalHeightsImpl → F.LieSubmoduleCondition → F.LieSubmoduleSubmoduleCondition → F.LieValuationPrimesCondition → F.LieSubmoduleSubmoduleCondition_3 → MatrixContainsSpecialLinearCondition → ContainsSpecialLinearCardCondition → SubfieldAddSubmonoidCondition
def DifferentiableCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ z : FlipCondition D.n ℝ, ∃ F : Bool → FlipCondition D.n (MvPolynomial (Fin D.n) ℂ), ∀ y ∈ D.X,
  let f := fun b => (F b).map (eval (D.co D.y₀ y))
  (Dd y y z = 0 → f = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → (Bd μ z → ∀ b, Bd (B ^ c * μ) (f b)) ∧
    (‖y‖ ≤ B → (∀ b, Bd μ (f b)) → Bd (B ^ c * μ) (Dd y y z))
def FamSubmonoidCondition : Prop := FamSubmonoidCondition_3 fun _ c _ _ ρ 𝒯 A B => ∀ (η : ℝ) v, submoduleInProof_7 (ρ false) A B → Bd B v → ∀ τ ∈ 𝒯, ‖τ false‖ ≤ B →
  Dd (τ false) (τ false) (spanInsert v) = 0 → η * B ^ c ≤ 1 → (∀ γ, SubGenBotBotMemCases A c γ →
    Bd η (Dd (arithmeticAction (ρ false γ).1 (τ false)) (arithmeticAction (ρ false γ).1 (τ false)) (spanInsert v))) → ∀ τ' ∈ 𝒯, Dd (τ' false) (τ' false) (spanInsert v) = 0
def CoefficientNormExpCondition : Prop := F.CanonicalHeightsImpl → SiegelModularVarieties.GaloisOrbitLemmas.LinearIndependentCondition_3 → SubmonoidCondition → FamSubmonoidCondition
structure TwoFamGenSymData (c₀ : ℕ) (R : PrImpl D g) (Γ : Subgroup (submoduleAddSubmonoid g)) (𝒯 : Set (Bool → MatrixMvPolynomialCondition D.n ℝ)) (A : Set Γ) (a : AnalyticOnNhdBallMapsToKroneckerData g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  evalEqZero_3 : FamImpl (rangeInclusion R Γ) 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.subalgebraSubring ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, (R.pt · (a.β t)) ∈ 𝒯
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, BoundCondition InrInlCondition_2 k a (a.valuationStrictBound γ.1)
  evalMemMul : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.EncArrTopEncData (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def EqvSymCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) k (a : AnalyticOnNhdBallMapsToKroneckerData g), a.subalgebraSubring →
  (∀ b, BoundCondition InrInlCondition_2 k a b → b.subalgebraSubring ∧ ∀ t ∈ closedBall b.c (b.R / 2), ∀ j, Eqv D (2 ^ (c * (k + 1))) (R.pt j (a.β a.c)) (R.pt j (b.β t))) ∧
  ∀ (Γ : Subgroup (submoduleAddSubmonoid g)) (A : Set Γ) m γ, (∀ δ ∈ A, BoundCondition InrInlCondition_2 k a (a.valuationStrictBound δ.1)) → SubGenBotBotMemCases A m γ → BoundCondition InrInlCondition_2 (m * (k + 1) + 1) a (a.valuationStrictBound γ.1)
def MatrixAnalyticOnNhdCondition_2 : Prop := supportMonomialSubalgebraCondition → AevalIdentityArithmeticAction → EqvSymCondition
def ExpLieCondition : Prop := ∀ (D : Dt) c₀, ∃ c : ℕ, ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) Γ 𝒯 A a (Y : ℝ), TwoFamGenSymData c₀ R Γ 𝒯 A a Y →
  ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∃ τ ∈ 𝒯, ∃ (U : _) (N : ℕ), LieValuationPrimesCondition_3 D U (τ false) ∧ D.MatrixSubmoduleCondition U N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, D.SubSubmoduleCondition U (τ' false)
def ArithmeticActionCondition_4 : Prop := F.LieSubmoduleCondition → SiegelModularVarieties.GaloisOrbitLemmas.DifferentiableOnBallCondition_2 → AevalIdentityArithmeticAction → EqvSymCondition → MatrixContainsSpecialLinearCondition → DifferentiableCondition → FamSubmonoidCondition → ExpLieCondition
def CanonicalHeightsSubmoduleCondition_2 : Prop := F.CanonicalHeightsImpl → F.LieSubmoduleCondition → F.SymplecticGroupSubDepCondition → MonodromyFramework.MatrixIntermediateFieldCondition_3 → SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialBallCondition → SiegelModularVarieties.GaloisOrbitLemmas.BallAlgebraicIndependentCondition → supportMonomialSubalgebraCondition → MvPolynomialSubgroupCondition_31 → submoduleInProof_70 → AevalIdentityArithmeticAction → AnalyticOnNhdMapsToCondition_3 → MvPolynomialSubgroupCondition_3 → IsHomogeneousAevalCondition → SubmonoidCondition → MatrixContainsSpecialLinearCondition →
  SubmoduleCoreCondition_2 → SubfieldAddSubmonoidCondition → EqvSymCondition → ExpLieCondition → IdealMvPolynomialCondition_8
theorem idealMembershipAddBound (ht : SubIffHscalarCondition) (sz : ∀ S, NumberFieldSubalgebraCondition S) (idealMembership : IsConnectedCondition_2) (addBound_3 : F.LieSubmoduleCondition) (hasDerivAtEqEta : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (cls : SubringNumberFieldCondition) (s1 : arithmeticActionSubring true) (s2 : arithmeticActionSubring false)
    (aevalIff_3 : CharZeroIsAlgClosedCondition_26) (cjImpl : LieValuationPrimesCondition_2) (matrixInProof_26 : CoreConditionSpanInsertCondition) (smImpl : ∀ S, SubmoduleSubringCondition S) (S : EvenAevalIdentityValuationData) (e : ContainsSpecialLinearCondition S) : AffineHeightInlIdentityCondition S :=
  ht S (sz S) (idealMembership addBound_3 hasDerivAtEqEta cls s1 s2 S (aevalIff_3 addBound_3 cjImpl matrixInProof_26 S) (smImpl S) e)
end PureShimura.MonodromyBounds
