import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def Bd {m n R : Type} [Norm R] (B : ℝ) (A : Matrix m n R) : Prop := ∀ i j, ‖A i j‖ ≤ B
def Eqv (κ : ℝ) (τ τ' : Pt g) : Prop := ∀ x : idealMvPowerSeries_2 g → ℝ,
  x ⬝ᵥ matrixInProof_17 τ' *ᵥ x ≤ κ * (x ⬝ᵥ matrixInProof_17 τ *ᵥ x) ∧ x ⬝ᵥ matrixInProof_17 τ *ᵥ x ≤ κ * (x ⬝ᵥ matrixInProof_17 τ' *ᵥ x)

structure AnalyticOnNhdBallMapsToKroneckerData (g : ℕ) where
  c : ℂ
  R : ℝ
  β : ℂ → submoduleInProof_9 g
def AnalyticOnNhdBallMapsToKroneckerData.subalgebraSubring (a : AnalyticOnNhdBallMapsToKroneckerData g) : Prop :=
  0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) (submoduleInProof_11 g)
def AnalyticOnNhdBallMapsToKroneckerData.map {g' : ℕ} (f : submoduleInProof_9 g → submoduleInProof_9 g') (a : AnalyticOnNhdBallMapsToKroneckerData g) : AnalyticOnNhdBallMapsToKroneckerData g' := ⟨a.c, a.R, f ∘ a.β⟩
def InrInlCondition_2 (a b : AnalyticOnNhdBallMapsToKroneckerData g) : Prop := a.subalgebraSubring ∧ b.subalgebraSubring ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def BoundCondition {X : Type} (r : X → X → Prop) (k : ℕ) (a b : X) : Prop :=
  ∃ x : ℕ → X, x 0 = a ∧ x k = b ∧ ∀ i < k, r (x i) (x (i + 1))
def MinInfDistCondition (P : Set ℂ) (s t : ℂ) : Prop := s ∉ P ∧ t ∉ P ∧ ‖s - t‖ ≤ min (infDist s P) (infDist t P) / 10
def maximalIdealIdentity (P : Set ℂ) (ρ : ℝ) : Set ℂ := {t | ‖t‖ ≤ 2 / ρ ∧ ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖}
def EvalGtMvPolynomialCondition (P : Set ℂ) (ρ : ℝ) : Prop := 0 < ρ ∧ ρ ≤ 1 ∧ (∀ p ∈ P, ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 1 / ρ) ∧
  ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → ρ ≤ ‖p - p'‖
section
variable {d Φ : Type}
def evalGt (h : MvPolynomial d ℂ) (b o : d → ℂ) : Set ℂ := {t | MvPolynomial.eval (b + t • o) h = 0}
def pMemIdeal (S : Set ((d → ℂ) × Φ)) (b o : d → ℂ) (A : Set ℂ) : Set (ℂ × Φ) :=
  {x | x.1 ∈ A ∧ (b + x.1 • o, x.2) ∈ S}
def EvalGtNcardCondition (h : MvPolynomial d ℂ) (b o : d → ℂ) : Prop := ∀ o', (evalGt h b o').ncard ≤ (evalGt h b o).ncard
def submonoidEnd_2 [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)) : Prop :=
  (∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0) ∧
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def CardNatAbsCondition (X : ℝ) (h : MvPolynomial d ℤ) : Prop :=
  (h.totalDegree : ℝ) ≤ X ∧ ∑ m ∈ h.support, |(h.coeff m : ℝ)| ≤ Real.exp X
def mvPolynomialInProof_16 (h : MvPolynomial d ℤ) : MvPolynomial d ℂ := MvPolynomial.map (Int.castRingHom ℂ) h
def ExpElimCondition (Z : ℝ) (w : d → ℂ) : Prop := ∃ (q : ℕ) (a : d → ℤ), 0 < q ∧ (q : ℝ) ≤ Real.exp Z ∧
  ∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ w i = (a i : ℂ) / q
def mvPolynomialEqLam (r : ℝ) (y : d → ℂ) (u : ℂ) : Option d → ℂ := fun i => i.elim (r * ex u) y
end
abbrev SubgroupCardCondition {d e : Type} (S : Set (inrIdentitySubmodule g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ submoduleInProof_11 g
def CardInrIdentityCondition {d e : Type} (X : ℝ) (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)) : Prop :=
  ∀ w, ∃ T : Finset (ZModTailDistSigData g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧
    ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, inrIdentity γ q ∈ T
def AnalyticOnNhdSubfieldCondition {d e : Type} [Fintype e] (S : Set (inrIdentitySubmodule g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → ZModTailDistSigData g e) : Prop :=
  AnalyticOnNhd ℂ β HsInProof ∧ ∀ u ∈ HsInProof, (mvPolynomialEqLam r y u, β u) ∈ S
def subfieldInProof_3 (β : ℂ → submoduleInProof_9 g) (b : submoduleInProof_9 g) : Prop := b ∈ submoduleInProof_11 g ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def valuationSubringInProof_8 (β : ℂ → submoduleInProof_9 g) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : submoduleAddSubmonoid g, Bd B (castAddNatAdd (submoduleInProof_13 γ (β (y * I))))

def e2 (g : ℕ) : nonUnitalSubalgebra (g + g) ≃ nonUnitalSubalgebra g ⊕ nonUnitalSubalgebra g :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
def fromBlocksSubmatrix {R : Type} [Zero R] (a : Bool → matrixSymplecticGroup g R) : matrixSymplecticGroup (g + g) R :=
  (fromBlocks (a false) 0 0 (a true)).submatrix (e2 g) (e2 g)
def fromBlocksSym (v : Bool → submoduleInProof_9 g) : submoduleInProof_9 (g + g) :=
  isTranscendenceBasisEqTrdeg ((fromBlocks (sym (v false)) 0 0 (sym (v true))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
def supIdentity (j : Bool) (i : Fin g) : Fin (g + g) := finSumFinEquiv (cond j (Sum.inr i) (Sum.inl i))
def symSubmatrix (j : Bool) (v : submoduleInProof_9 (g + g)) : submoduleInProof_9 g := isTranscendenceBasisEqTrdeg ((sym v).submatrix (supIdentity j) (supIdentity j))
def FamElimInrDepNilData {d e : Type} (S : Set (inrIdentitySubmodule (g + g) d e)) (Γ : Subgroup (submoduleAddSubmonoid (g + g))) (ρ : Bool → Γ →* submoduleAddSubmonoid g) : Prop :=
  (∀ p ∈ S, ∃ v, p.2.1 = fromBlocksSym v) ∧ ∀ γ : Γ, γ.1.1 = fromBlocksSubmatrix fun j => (ρ j γ).1

def kroneckerMapCast_2 (γ : submoduleAddSubmonoid g) : DerivationConstLinOrdCases g ℤ := kroneckerMap (· * ·) γ.1 (γ⁻¹).1ᵀ
def kroneckerMapCast {R : Type} [CommRing R] (a : matrixSymplecticGroup g R) : DerivationConstLinOrdCases g R :=
  kroneckerMap (· * ·) a 1 - kroneckerMap (· * ·) 1 aᵀ
def spanInsert (y : DerivationConstLinOrdCases g ℤ) : DerivationConstLinOrdCases g ℝ := y.map (Int.cast : ℤ → ℝ)
def submoduleInProof_67 (Λ : Set (DerivationConstLinOrdCases g ℤ)) : Submodule ℝ (DerivationConstLinOrdCases g ℝ) := Submodule.span ℝ (spanInsert '' Λ)
def Dd {R : Type} [CommRing R] (a b : matrixSymplecticGroup g R) : Module.End R (DerivationConstLinOrdCases g R) :=
  LinearMap.mulLeft R (kroneckerMapCast a) - LinearMap.mulRight R (kroneckerMapCast b)
def Stab (D : Module.End ℝ (DerivationConstLinOrdCases g ℝ)) (Λ : Set (DerivationConstLinOrdCases g ℤ)) : Prop := ∀ y ∈ submoduleInProof_67 Λ, D y ∈ submoduleInProof_67 Λ
def Dv {m n : Type} (l : ℕ) (y : Matrix m n ℤ) : Prop := ∀ a b, (l : ℤ) ∣ y a b

structure FamImpl {G : Type} [Group G] (ρ : Bool → G →* submoduleAddSubmonoid g) (𝒯 : Set (Bool → Pt g)) : Prop where
  mem : ∀ τ ∈ 𝒯, ∀ j, τ j ∈ pNeEval g
  adjoinLeSubmodule : ∀ γ, ∀ τ ∈ 𝒯, (fun j => arithmeticActionImpl (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, CoreCondition 4 (ρ j γ).1 1
  key : ∀ i j (Λ : Set (DerivationConstLinOrdCases g ℤ)), (∀ γ, ∀ y ∈ Λ, kroneckerMapCast_2 (ρ j γ) * y * kroneckerMapCast_2 (ρ i γ)⁻¹ ∈ Λ) →
    ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (Dd (ofRealIdentity (τ j) - ofRealIdentity (τ' j)) (ofRealIdentity (τ i) - ofRealIdentity (τ' i))) Λ
  split : ∀ j, ∃ Z : matrixSymplecticGroup g ℝ, (∀ γ, castMatrixMatrix ℝ (ρ j γ) Z = Z) ∧ ∀ U : Submodule ℝ (matrixSymplecticGroup g ℝ),
    (∀ γ, ∀ x ∈ U, castMatrixMatrix ℝ (ρ j γ) x ∈ U) → ∀ τ ∈ 𝒯, SubMatrixLowRelEqCases (ofRealIdentity (τ j) - Z) U
def mulAutConj {G : Type} [Group G] (α : submoduleAddSubmonoid g) (ρ : G →* submoduleAddSubmonoid g) : G →* submoduleAddSubmonoid g := (MulAut.conj α).toMonoidHom.comp ρ
def SubGenBotBotMemCases {G : Type} [Group G] (A : Set G) (k : ℕ) (γ : G) : Prop :=
  ∃ L : List G, L.length ≤ k ∧ (∀ a ∈ L, a ∈ A) ∧ L.prod = γ
def ArithmeticSubmoduleMatrixCondition {G : Type} [Group G] (K c : ℕ) (lam : G → Prop) : Prop :=
  ∃ w : Fin K → G, ∀ γ, {j | lam (γ * w j)}.ncard ≤ c
def LieValuationPrimesCondition_3 (𝔥 : Lie g) (τ : Pt g) : Prop := IntegralIdentityLogCondition 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ subDep τ
def MatrixDerivationCondition (τ : Pt g) (Y : ℝ) : Prop :=
  ∃ (𝔫 : Lie g) (N : ℕ), 𝔫 ≠ ⊥ ∧ valuationPrimes 𝔫 τ ∧ 𝔫 ≤ subDep τ ∧ MatrixSubmoduleCondition (𝔫 : Set (matrixSymplecticGroup g ℚ)) N ∧ (N : ℝ) ≤ Y
def LieSymCondition {d e : Type} (c₀ : ℕ) (X : ℝ) (S : Set (inrIdentitySubmodule (g + g) d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, ExpElimCondition Z p.1 →
  (∃ (𝔥 : Lie g) (N : ℕ), LieValuationPrimesCondition_3 𝔥 (sym (symSubmatrix false p.2.1)) ∧ MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
  ∃ α : submoduleAddSubmonoid g, Bd (Real.exp ((X + Z) ^ c₀)) (castAddNatAdd (submoduleInProof_13 α (symSubmatrix false p.2.1)))

structure MvPolynomialSubgroupIndKroneckerData {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (inrIdentitySubmodule (g + g) (Option d) e))
    (Γ : Subgroup (submoduleAddSubmonoid (g + g))) (ρ : Bool → Γ →* submoduleAddSubmonoid g) (X r : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → ZModTailDistSigData (g + g) e) (mapsToIdentity : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ HsInProof, MvPolynomial.eval (mvPolynomialEqLam r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  colIdentity : ∀ i, AnalyticOnNhdSubfieldCondition S r y (β i)
  all : ∀ β', AnalyticOnNhdSubfieldCondition S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ HsInProof, β' u = inrIdentity γ (β i u)
  finrankBound_3 : ∀ u ∈ HsInProof, ∀ q, (mvPolynomialEqLam r y u, q) ∈ S → ∃ β', AnalyticOnNhdSubfieldCondition S r y β' ∧ β' u = q
  mapsToIdentity : ∀ i, 0 < mapsToIdentity i ∧ (mapsToIdentity i : ℝ) ≤ X ∧ ∀ u ∈ HsInProof, β i (u + mapsToIdentity i) = inrIdentity (T i).1 (β i u)
  aevalIdentity : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ SubringIsHomogeneousOneData ((ρ j (T i)).1 - 1)
  lim : ∀ i j, ρ j (T i) = 1 → ∃ b, subfieldInProof_3 (fun u => symSubmatrix j (β i u).1) b
  mvPolynomialAeval_4 : ∀ i j, valuationSubringInProof_8 (fun u => symSubmatrix j (β i u).1) → ρ j (T i) = 1

def IdealMvPolynomialCondition_8 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (inrIdentitySubmodule (g + g) (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid (g + g)))
  (ρ : Bool → Γ →* submoduleAddSubmonoid g), 2 ≤ X → CardNatAbsCondition X h → MvPolynomial.X none ∣ h → MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 h) S Γ → SubgroupCardCondition S → IsConnected S →
  FamElimInrDepNilData S Γ ρ → (∀ γ ∈ Γ, CoreCondition 4 γ.1 1) → CardInrIdentityCondition X S Γ → LieSymCondition c₀ X S →
  ∃ r y n β mapsToIdentity T, MvPolynomialSubgroupIndKroneckerData (mvPolynomialInProof_16 h) S Γ ρ X r y n β mapsToIdentity T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : DerivationConstLinOrdCases g ℤ) (K : ℕ) (κ : Fin n → submoduleAddSubmonoid g),
      LieValuationPrimesCondition_3 𝔥 (sym (symSubmatrix false s.2.1)) → AddSubmonoidFormIsHomogeneousData 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      MatrixDerivationCondition (sym (symSubmatrix false s.2.1)) (X ^ c) ∨ ∃ mulIdentity : ℕ, 0 < mulIdentity ∧ (mulIdentity : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ mulIdentity → ∀ i,
          ((∃ b, subfieldInProof_3 (fun u => symSubmatrix false (β i u).1) b ∧ subfieldInProof_3 (fun u => symSubmatrix true (β i u).1) (submoduleInProof_13 (κ i) b)) →
            symSubmatrix true s.2.1 ≠ submoduleInProof_13 (κ i) (symSubmatrix false s.2.1) → ∀ v' : DerivationConstLinOrdCases g ℤ, ArithmeticSubmoduleMatrixCondition K c fun γ : Γ =>
              Dv l (kroneckerMapCast_2 (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * kroneckerMapCast_2 (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → ArithmeticSubmoduleMatrixCondition K c fun γ : Γ =>
            Dv l (kroneckerMapCast ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * kroneckerMapCast ((ρ false (γ * T i * γ⁻¹)).1 - 1)))
end SiegelModularVarieties.GaloisOrbitLemmas
