import P.SiegelModularVarieties.AnalyticDiscs.UniqCondition
import P.SiegelModularVarieties.ProductLieSubalgebras.NormalizerCondition
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def tLeNatAbs (lam : ℝ) (w : submoduleInProof_9 (g + r)) : Pt (g + r) := sym w + distBound_6 g (-((lam : ℂ) * I) • (1 : Pt r))
structure LamTwoExpToSubmoduleData {Γ : Type} [Group Γ] (c₀ : ℕ) (ρ : Γ →* submoduleAddSubmonoid (g + r)) (π : Γ →* submoduleAddSubmonoid g) (𝒯 : Set (Pt (g + r))) (A : Set Γ)
    (a : AnalyticOnNhdBallMapsToKroneckerData (g + r)) (lam Y : ℝ) : Prop where
  two : 2 ≤ Y
  sz : |lam| ≤ Real.exp Y
  mem : 𝒯 ⊆ detEqUniv g r
  baseVarInProof_4 : ∀ γ, baseVarInProof (ρ γ) ∧ (π γ).1 = coeffMembership (ρ γ).1
  adjoinLeSubmodule : ∀ γ, ∀ T ∈ 𝒯, arithmeticActionImpl (ρ γ).1 T ∈ 𝒯
  pure : FamImpl (fun _ => π) ((fun T _ => rankLeMinpoly T) '' 𝒯)
  mon : ∀ U : Submodule ℚ (matrixSymplecticGroup (g + r) ℚ), (∀ x ∈ U, LowLieCondition x ∧ ∀ γ, derivationInProof (ρ γ).1 * x * derivationInProof (ρ γ)⁻¹.1 ∈ U) →
    ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∀ x ∈ U, (grImpl T - grImpl T') * toC x - toC x * (grImpl T - grImpl T') ∈ submoduleMatrix_6 ℂ U
  gen : Submonoid.closure A = ⊤
  base : a.subalgebraSubring ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, BoundCondition InrInlCondition_2 k a (a.map (submoduleInProof_13 (ρ γ)))
  evalMemMul : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → tLeNatAbs lam (a.β (m / Q)) ∈ 𝒯 ∧
    ∃ N : ℕ, TotalDegreeCondition (closedBallMembership ⊥ (tLeNatAbs lam (a.β (m / Q)))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def ArtinLSeriesCarrier_2 : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* submoduleAddSubmonoid (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : submoduleAddSubmonoid (g + r)),
  LamTwoExpToSubmoduleData c₀ ρ π 𝒯 A a lam Y → baseVarInProof δ → Bd (Real.exp Y) (castAddNatAdd (submoduleInProof_13 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ TotalDegreeCondition (closedBallMembership ⊥ T) N ∧ SubmoduleSpanCondition (closedBallMembership ⊥ (arithmeticActionImpl δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ T) P

def SubmoduleSubmoduleLieCondition_2 : Prop := ∀ g r, ∀ T ∈ detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ T) T ∧ OptimalSubvarieties.submoduleSubmodule (closedBallMembership ⊥ T) T ⊆ OptimalSubvarieties.submoduleSubmodule (lieInProof_2 ⊥ T) T ∧
  (∀ A, LowLieCondition A → A ∈ (closedBallMembership ⊥ T).normalizer → A ∈ closedBallMembership ⊥ T) ∧
  ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → SiegelModularVarieties.numberFieldHeight (derivationInProof γ.1) (closedBallMembership ⊥ T) (closedBallMembership ⊥ (arithmeticActionImpl γ.1 T))
def MatrixDetCondition (B : ℝ) (T : Pt (g + r)) : Prop := Bd B (ofRealIdentity (rankLeMinpoly T)) ∧ Bd B (morGt T) ∧ Bd B (ssImpl T)
def IsAlgClosedMvPolynomialCondition : Prop := ∀ g r, ∃ c : ℕ, ∀ (lam : ℝ), ∀ w ∈ submoduleInProof_11 (g + r), tLeNatAbs lam w ∈ detEqUniv g r ∧
  (∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → tLeNatAbs lam (submoduleInProof_13 γ w) = arithmeticActionImpl γ.1 (tLeNatAbs lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → Bd B (castAddNatAdd w) → Bd (B ^ c) (tLeNatAbs lam w) ∧ MatrixDetCondition (B ^ c) (tLeNatAbs lam w)
def BaseVarArithmeticActionCondition : Prop := ∀ g r (c : ℝ), 0 < c → ∃ e : ℕ, ∀ T ∈ detEqUniv g r, ∀ (γ : submoduleAddSubmonoid (g + r)) (B : ℝ), 2 ≤ B → MatrixDetCondition B T → baseVarInProof γ →
  MorGtSubmoduleCondition c (arithmeticActionImpl γ.1 T) → Bd (B ^ e) γ.1 ∧ Bd (B ^ e) γ⁻¹.1
def algebraMapIdentity_5 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def SubalgebraEndIdemSupportIdentityData (N q : ℕ) (v₀ : OptimalSubvarieties.subringInProof_9 g r ℤ) (s₀ : subalgebraInProof_3 r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (L : Sub r)
    (𝔮 : Lie (g + r)) : Prop := 0 < q ∧ q ≤ N ∧ s₀.IsSymm ∧ (∀ i j, |v₀ i j| ≤ N) ∧ (∀ i j, |s₀ i j| ≤ N) ∧ ConstVarSaturationData 𝔥 B L ∧
  SiegelModularVarieties.numberFieldHeight (mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q s₀)) (mk true 𝔥 B L) 𝔮 ∧ SubmoduleSpanCondition 𝔥.toSubmodule N ∧ SubmoduleSpanCondition B N ∧ SubmoduleSpanCondition L N
def SubmoduleSubalgebraCondition_3 : Prop := ∀ g r, ∃ e : ℕ, (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), SubalgebraEndIdemSupportIdentityData N q v₀ s₀ 𝔥 B L 𝔮 →
    SubmoduleSpanCondition 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : submoduleAddSubmonoid (g + r)) (𝔮 lieInProof_139 : Lie (g + r)), Bd N γ.1 → Bd N γ⁻¹.1 →
    SiegelModularVarieties.numberFieldHeight (derivationInProof γ.1) 𝔮 lieInProof_139 → SubmoduleSpanCondition lieInProof_139.toSubmodule N → SubmoduleSpanCondition 𝔮.toSubmodule ((N + 2) ^ e)
def degreeOfEqMinpoly {m n R : Type} [Fintype m] [Fintype n] [Ring R] (l : Matrix m n ℤ) (x : Matrix m n R) : R := ∑ i, ∑ j, l i j * x i j
def BinaryPolynomialTopCondition : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ e : ℕ, ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, SubmoduleSpanCondition U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, SubmoduleSpanCondition U N → x ∉ U → ∃ l : Matrix m n ℤ, Bd ((N + 2) ^ e) l ∧ degreeOfEqMinpoly l x ≠ 0 ∧
    ∀ y ∈ U, degreeOfEqMinpoly l y = 0
def matrixInProof_44 {R : Type} [CommRing R] (P : Fin r → Fin r → matrixSymplecticGroup g R) (x : OptimalSubvarieties.subringInProof_9 g r R) : OptimalSubvarieties.subringInProof_9 g r R :=
  ∑ j, ∑ k, P j k * x * single k j (1 : R)
def LieSubmoduleCondition_3 : Prop := ∀ g r, ∃ e : ℕ, ∀ (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) τ (X : ℝ), 2 ≤ X → SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ →
  Bd X (ofRealIdentity τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → matrixSymplecticGroup g ℚ, (∀ x, matrixInProof_44 P x ∈ B) ∧ (∀ x ∈ B, matrixInProof_44 P x = x) ∧
    ∀ j k, Bd (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def CharZeroIsAlgClosedCondition : Prop := ∀ g (𝒯 : Set (Pt g)) (γ : submoduleAddSubmonoid g) (x : matrixSymplecticGroup g ℚ), 𝒯.Nonempty → 𝒯 ⊆ pNeEval g → CoreCondition 4 γ.1 1 →
  (∀ τ ∈ 𝒯, arithmeticActionImpl γ⁻¹.1 τ ∈ 𝒯) → (∀ τ ∈ 𝒯, ofRealIdentity τ * toR x = toR x * ofRealIdentity τ) → derivationInProof γ.1 * x = x * derivationInProof γ.1

def MvPowerSeriesMonomialCondition (B : ℝ) (T : Pt (g + r)) : Prop := T ∈ detEqUniv g r ∧ Bd B T ∧ MatrixDetCondition B T
def ContinuousDifferentiableCondition (F : Pt (g + r) → ℂ) : Prop := ∀ T : submoduleInProof_9 (g + r) → Pt (g + r), (∀ i j, Differentiable ℂ fun w => T w i j) →
  Differentiable ℂ fun w => F (T w)
def AevalNormCondition (𝔮 : Lie (g + r)) (B ε : ℝ) (T₁ : Pt (g + r)) : Prop := MvPowerSeriesMonomialCondition B T₁ ∧ ∀ (F : Pt (g + r) → ℂ) (M : ℝ), ContinuousDifferentiableCondition F →
  (∀ T, MvPowerSeriesMonomialCondition B T → ‖F T‖ ≤ M) → (∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → F T = 0) → ‖F T₁‖ ≤ M * ε
def SubringSubalgebraCondition_7 : Prop := ∀ g r (b : OptimalSubvarieties.subringInProof_9 g r ℚ) (c : subalgebraInProof_3 r ℚ) 𝔥 B L 𝔮, c.IsSymm → ConstVarSaturationData 𝔥 B L → SiegelModularVarieties.numberFieldHeight (mulMembership 1 b c) (mk true 𝔥 B L) 𝔮 →
  ∀ T ∈ detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T ↔ SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T) ∧ morGt T - matrixInProof_4 b ∈ submoduleMatrix_6 ℝ B ∧
    ssImpl T - matrixInProof_12 (matrixInProof_4 c + (2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 b) (morGt T)) ∈ submoduleMatrix_6 ℂ L
def MvPolynomialAlgebraicNumbers : Prop := ∀ g r, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* submoduleAddSubmonoid (g + r)) (π : Γ →* submoduleAddSubmonoid g) (𝒯 : Set (Bool → Pt g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, FamImpl (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  SiegelModularVarieties.GaloisOrbitLemmas.submoduleInProof_7 π A B → SubmoduleSpanCondition 𝔥.toSubmodule N → (∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T)) → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T₀ → (fun _ => rankLeMinpoly T₀) ∈ 𝒯 →
  MvPowerSeriesMonomialCondition B T₀ → (∀ γ, rankLeMinpoly (arithmeticActionImpl (ρ γ).1 T₀) = arithmeticActionImpl (π γ).1 (rankLeMinpoly T₀)) → (∀ γ, SubGenBotBotMemCases A c γ → AevalNormCondition 𝔮 B ε (arithmeticActionImpl (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (τ false)
def C2Impl : Prop := ∀ g r, ∃ c : ℕ, ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : submoduleAddSubmonoid (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  SubalgebraEndIdemSupportIdentityData N q v₀ s₀ 𝔥 U L 𝔮 → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T₀ → baseVarInProof γ → AevalNormCondition 𝔮 B ε (arithmeticActionImpl γ.1 T₀) → SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly (arithmeticActionImpl γ.1 T₀)) →
  (∀ x : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → derivationInProof (coeffMembership γ.1) * x = x * derivationInProof (coeffMembership γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 T₀)
def LieIntegralBoundCondition_3 : Prop := ∀ g r c₀, ∃ c : ℕ, ∀ (Γ : Type) [Group Γ] (ρ : Γ →* submoduleAddSubmonoid (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : submoduleAddSubmonoid (g + r)),
  LamTwoExpToSubmoduleData c₀ ρ π 𝒯 A a lam Y → baseVarInProof δ → Bd (Real.exp Y) (castAddNatAdd (submoduleInProof_13 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ tLeNatAbs lam (a.β t) ∈ 𝒯 ∧
      closedBallMembership ⊥ (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : submoduleAddSubmonoid (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        TotalDegreeCondition (closedBallMembership ⊥ (tLeNatAbs lam (a.β t))) N ∧ SubmoduleSpanCondition 𝔮.toSubmodule N' ∧ baseVarInProof γ ∧ Bd N' γ.1 ∧ Bd N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, SubalgebraEndIdemSupportIdentityData N' q v₀ s₀ 𝔥 U L (closedBallMembership ⊥ (arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β t)))))
def submonoidSubgroupSubalgebra : Prop := ∀ g r c₀ (Γ : Type) [Group Γ] (ρ : Γ →* submoduleAddSubmonoid (g + r)) π 𝒯 A a (lam Y : ℝ), LamTwoExpToSubmoduleData c₀ ρ π 𝒯 A a lam Y →
  ∀ T ∈ 𝒯, (∀ γ ∈ A, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ T) (arithmeticActionImpl (ρ γ).1 T)) → ∀ P ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ T) P
end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
