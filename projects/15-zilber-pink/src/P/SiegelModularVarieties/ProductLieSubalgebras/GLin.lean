import P.SiegelModularVarieties.ProductLieSubalgebras.PowBound
import P.SiegelModularVarieties.ProductLieSubalgebras.ToSubmoduleLam
import P.SiegelModularVarieties.ProductLieSubalgebras.MvPolynomialSubgroupCondition
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelOptimalBounds (E ContainsSpecialLinearImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure subringInProof_4 (G R : ℕ) : Prop where
  factorialBound : ContainsSpecialLinearImpl R
  lin : 2 * G + 1 ≤ R
  sq : (G + G) * (G + G) ≤ R
theorem subringInProof_4.up {G R : ℕ} (h : subringInProof_4 G R) (k : ℕ) : subringInProof_4 G (E k R) := ⟨h.factorialBound.E k, SiegelOptimalBounds.cardLeMinpoly k h.lin, SiegelOptimalBounds.cardLeMinpoly k h.sq⟩
theorem subringInProof_4.mono {G G' R : ℕ} (h : subringInProof_4 G R) (e : G' ≤ G) : subringInProof_4 G' R :=
  ⟨h.factorialBound, by have := h.lin; omega, le_trans (by gcongr) h.sq⟩
theorem subringInProof_4.submatrixIdentity {g r R : ℕ} (h : subringInProof_4 (g + r) R) : g ≤ R := by have := h.lin; omega
theorem subringInProof_4.r {g r R : ℕ} (h : subringInProof_4 (g + r) R) : r ≤ R := by have := h.lin; omega
theorem subringInProof_4.s {G R : ℕ} (h : subringInProof_4 G R) : G ≤ R := by have := h.lin; omega
theorem subringInProof_4.c {G R a b : ℕ} (h : subringInProof_4 G R) (ha : a ≤ G + G) (hb : b ≤ G + G) : a * b ≤ R := (Nat.mul_le_mul ha hb).trans h.sq
theorem EEImpl {a b c R : ℕ} (h : c ≤ E a (E b R)) : c ≤ E (a + b) R := SiegelOptimalBounds.addIdentity_3 a b R ▸ h

def ContainsSpecialLinearArithmetic : Prop := ∀ g R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)
def ContainsSpecialLinearCardCondition_32 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def ContainsSpecialLinearLieCondition_8 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 25 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, MorGtSubmoduleCondition c T → SubSubmoduleCondition 𝔩 T → TotalDegreeCondition 𝔩 N →
  ∃ (q : ℕ) (v₀ : subringInProof_9 g r ℤ) (s₀ : subalgebraInProof_3 r ℤ) (lieInProof_138 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    numberFieldHeight (mulMembership 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) lieInProof_138 𝔩 ∧ submatrixIdentity_2 g r ∈ lieInProof_138.normalizer ∧
    (IntegralIdentityLogCondition 𝔩 T → submatrixIdentity_2 g r ∈ lieInProof_138) ∧ SubmoduleSpanCondition (valuationBound_7 lieInProof_138).toSubmodule ((N + 2) ^ e) ∧ SubmoduleSpanCondition (valuationEqOne_3 lieInProof_138) ((N + 2) ^ e) ∧
    SubmoduleSpanCondition (subInProof_7 lieInProof_138) ((N + 2) ^ e)
namespace ThetaGaloisOrbits
section
open SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
def ContainsSpecialLinearMvPolynomial_4 : Prop := ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → ∃ c : ℕ, c ≤ E 3 R₀ ∧
  ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (inrIdentitySubmodule G (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid G)) (f : submoduleInProof_9 G → submoduleInProof_9 G') (π : Γ →* submoduleAddSubmonoid G'), 2 ≤ X → CardNatAbsCondition X h →
  MvPolynomial.X none ∣ h → MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 h) S Γ → IsConnected S → CardInrIdentityCondition X S Γ → SubgroupSubmoduleAnalyticOnNhdGData S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β mapsToIdentity T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → ZModTailDistSigData G e) (a : AnalyticOnNhdBallMapsToKroneckerData G') (k : ℕ),
    MvPolynomialSubgroupIndGData (mvPolynomialInProof_16 h) S Γ X s y n β mapsToIdentity T ∧ (∀ u ∈ HsInProof, ‖mvPolynomialEqLam s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.subalgebraSubring ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → ExpElimCondition (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, BoundCondition InrInlCondition_2 k a (a.map (submoduleInProof_13 (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : submoduleInProof_9 G' → submoduleInProof_9 G''), AnalyticOnNhd ℂ F (submoduleInProof_11 G') → Set.MapsTo F (submoduleInProof_11 G') (submoduleInProof_11 G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end
namespace ExpLieCondition
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
def SubringLamCondition_3 : Prop := ∀ g r, ∀ R₀ : ℕ, subringInProof_4 (g + r) R₀ → ∃ c : ℕ, c ≤ E 1 R₀ ∧
  ∀ (lam : ℝ), ∀ w ∈ submoduleInProof_11 (g + r), tLeNatAbs lam w ∈ detEqUniv g r ∧
  (∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → tLeNatAbs lam (submoduleInProof_13 γ w) = arithmeticActionImpl γ.1 (tLeNatAbs lam w)) ∧
  ∀ B : ℝ, 2 ≤ B → |lam| ≤ B → Bd B (castAddNatAdd w) → Bd (B ^ c) (tLeNatAbs lam w) ∧ MatrixDetCondition (B ^ c) (tLeNatAbs lam w)
def SubringBaseVarCondition : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, subringInProof_4 (g + r) R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 4 R₀ ∧
  ∀ T ∈ detEqUniv g r, ∀ (γ : submoduleAddSubmonoid (g + r)) (B : ℝ), 2 ≤ B → MatrixDetCondition B T → baseVarInProof γ →
  MorGtSubmoduleCondition c (arithmeticActionImpl γ.1 T) → Bd (B ^ e) γ.1 ∧ Bd (B ^ e) γ⁻¹.1
def SubringLieCondition_6 : Prop := ∀ g r, ∀ R₀ : ℕ, subringInProof_4 (g + r) R₀ → ∃ e : ℕ, e ≤ E 1 R₀ ∧
  (∀ N q v₀ s₀ 𝔥 B L (𝔮 : Lie (g + r)), SubalgebraEndIdemSupportIdentityData N q v₀ s₀ 𝔥 B L 𝔮 →
    SubmoduleSpanCondition 𝔮.toSubmodule ((N + 2) ^ e)) ∧ ∀ (N : ℕ) (γ : submoduleAddSubmonoid (g + r)) (𝔮 lieInProof_139 : Lie (g + r)), Bd N γ.1 → Bd N γ⁻¹.1 →
    SiegelModularVarieties.numberFieldHeight (derivationInProof γ.1) 𝔮 lieInProof_139 → SubmoduleSpanCondition lieInProof_139.toSubmodule N → SubmoduleSpanCondition 𝔮.toSubmodule ((N + 2) ^ e)
def BinaryPolynomialTopCondition_2 : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, ContainsSpecialLinearImpl R₀ → Fintype.card m * Fintype.card n ≤ R₀ → ∃ e : ℕ, e ≤ E 11 R₀ ∧
  ∀ N : ℕ,
  (∃ 𝒰 : Finset (Submodule ℚ (Matrix m n ℚ)), 𝒰.card ≤ (N + 2) ^ e ∧ ∀ U, SubmoduleSpanCondition U N → U ∈ 𝒰) ∧
  ∀ (U : Submodule ℚ (Matrix m n ℚ)) x, SubmoduleSpanCondition U N → x ∉ U → ∃ l : Matrix m n ℤ, Bd ((N + 2) ^ e) l ∧ degreeOfEqMinpoly l x ≠ 0 ∧
    ∀ y ∈ U, degreeOfEqMinpoly l y = 0
def SubringLieCondition_4 : Prop := ∀ g r, ∀ R₀ : ℕ, subringInProof_4 (g + r) R₀ → ∃ e : ℕ, e ≤ E 2 R₀ ∧
  ∀ (𝔥 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) τ (X : ℝ), 2 ≤ X → SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ →
  Bd X (ofRealIdentity τ) → (∀ A ∈ 𝔥, ∀ v ∈ B, A * v ∈ B) → ∃ P : Fin r → Fin r → matrixSymplecticGroup g ℚ, (∀ x, matrixInProof_44 P x ∈ B) ∧ (∀ x ∈ B, matrixInProof_44 P x = x) ∧
    ∀ j k, Bd (X ^ e) (P j k) ∧ ∀ A ∈ 𝔥, A * P j k = P j k * A
def ContainsSpecialLinearSubring : Prop := ∀ g r, ∀ R₀ : ℕ, subringInProof_4 (g + r) R₀ → ∃ c : ℕ, c ≤ E 14 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* submoduleAddSubmonoid (g + r)) (π : Γ →* submoduleAddSubmonoid g) (𝒯 : Set (Bool → Pt g))
  (A : Set Γ) (B ε : ℝ) (N : ℕ) (𝔥 : Lie g) 𝔮 T₀, FamImpl (fun _ => π) 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → (N : ℝ) ≤ B →
  SiegelModularVarieties.GaloisOrbitLemmas.submoduleInProof_7 π A B → SubmoduleSpanCondition 𝔥.toSubmodule N → (∀ T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T → SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly T)) → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T₀ → (fun _ => rankLeMinpoly T₀) ∈ 𝒯 →
  MvPowerSeriesMonomialCondition B T₀ → (∀ γ, rankLeMinpoly (arithmeticActionImpl (ρ γ).1 T₀) = arithmeticActionImpl (π γ).1 (rankLeMinpoly T₀)) → (∀ γ, SubGenBotBotMemCases A c γ → AevalNormCondition 𝔮 B ε (arithmeticActionImpl (ρ γ).1 T₀)) → 0 ≤ ε →
  ε * B ^ c ≤ 1 → ∀ τ ∈ 𝒯, SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (τ false)
def ContainsSpecialLinearSubmodule_4 : Prop := ∀ g r, ∀ R₀ : ℕ, subringInProof_4 (g + r) R₀ → ∃ c : ℕ, c ≤ E 12 R₀ ∧
  ∀ (B ε : ℝ) (N q : ℕ) v₀ s₀ 𝔥 U L (𝔮 : Lie (g + r)) T₀ (γ : submoduleAddSubmonoid (g + r)), 2 ≤ B → (N : ℝ) ≤ B →
  SubalgebraEndIdemSupportIdentityData N q v₀ s₀ 𝔥 U L 𝔮 → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 T₀ → baseVarInProof γ → AevalNormCondition 𝔮 B ε (arithmeticActionImpl γ.1 T₀) → SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 (rankLeMinpoly (arithmeticActionImpl γ.1 T₀)) →
  (∀ x : matrixSymplecticGroup g ℚ, (∀ A ∈ 𝔥, A * x = x * A) → derivationInProof (coeffMembership γ.1) * x = x * derivationInProof (coeffMembership γ.1)) → 0 ≤ ε → ε * B ^ c ≤ 1 →
    OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 (arithmeticActionImpl γ.1 T₀)
def SubringLamCondition_5 : Prop := ∀ g r c₀, ∀ R₀ : ℕ, subringInProof_4 (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 29 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* submoduleAddSubmonoid (g + r)) π 𝒯 A a (lam Y Z : ℝ) (δ : submoduleAddSubmonoid (g + r)),
  LamTwoExpToSubmoduleData c₀ ρ π 𝒯 A a lam Y → baseVarInProof δ → Bd (Real.exp Y) (castAddNatAdd (submoduleInProof_13 δ (a.β 0))) → Y ≤ Z → ∃ (𝔮 : Lie (g + r)) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧ tLeNatAbs lam (a.β t) ∈ 𝒯 ∧
      closedBallMembership ⊥ (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β t))) = 𝔮 ∧ ∃ (N N' : ℕ) (γ : submoduleAddSubmonoid (g + r)), (N : ℝ) ≤ Z ^ c ∧ (N' : ℝ) ≤ Real.exp (Z ^ c) ∧
        TotalDegreeCondition (closedBallMembership ⊥ (tLeNatAbs lam (a.β t))) N ∧ SubmoduleSpanCondition 𝔮.toSubmodule N' ∧ baseVarInProof γ ∧ Bd N' γ.1 ∧ Bd N' γ⁻¹.1 ∧
        ∃ q v₀ s₀ 𝔥 U L, SubalgebraEndIdemSupportIdentityData N' q v₀ s₀ 𝔥 U L (closedBallMembership ⊥ (arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 (tLeNatAbs lam (a.β t)))))
def SubringLamCondition_4 : Prop := ∀ g r c₀, ∀ R₀ : ℕ, subringInProof_4 (g + r) R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ E 30 R₀ ∧
  ∀ (Γ : Type) [Group Γ] (ρ : Γ →* submoduleAddSubmonoid (g + r)) π 𝒯 A a (lam Y : ℝ) (δ : submoduleAddSubmonoid (g + r)),
  LamTwoExpToSubmoduleData c₀ ρ π 𝒯 A a lam Y → baseVarInProof δ → Bd (Real.exp Y) (castAddNatAdd (submoduleInProof_13 δ (a.β 0))) → ∃ T ∈ 𝒯, ∃ N N' : ℕ, (N : ℝ) ≤ Y ^ c ∧
    (N' : ℝ) ≤ Real.exp (Y ^ c) ∧ TotalDegreeCondition (closedBallMembership ⊥ T) N ∧ SubmoduleSpanCondition (closedBallMembership ⊥ (arithmeticActionImpl δ.1 T)).toSubmodule N' ∧ ∀ P ∈ 𝒯, OptimalSubvarieties.IntegralIdentityLogCondition (closedBallMembership ⊥ T) P
end ExpLieCondition
end ThetaGaloisOrbits
end OptimalSubvarieties
