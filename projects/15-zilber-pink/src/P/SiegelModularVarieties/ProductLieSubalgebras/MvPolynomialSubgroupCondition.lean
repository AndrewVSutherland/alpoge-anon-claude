import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)

section
variable {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure SubgroupSubmoduleAnalyticOnNhdGData (S : Set (inrIdentitySubmodule G d e)) (Γ : Subgroup (submoduleAddSubmonoid G)) (f : submoduleInProof_9 G → submoduleInProof_9 G') (π : Γ →* submoduleAddSubmonoid G') (R : ℝ) : Prop where
  analyticAtGtPolynomial : AnalyticOnNhd ℂ f Set.univ
  mem : ∀ p ∈ S, ‖p.1‖ ≤ R → f p.2.1 ∈ submoduleInProof_11 G'
  zMod_5 : ∀ γ : Γ, ∀ p ∈ S, f (submoduleInProof_13 γ.1 p.2.1) = submoduleInProof_13 (π γ) (f p.2.1)
structure MvPolynomialSubgroupIndGData (h : MvPolynomial (Option d) ℂ) (S : Set (inrIdentitySubmodule G (Option d) e)) (Γ : Subgroup (submoduleAddSubmonoid G)) (X s : ℝ)
    (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → ZModTailDistSigData G e) (mapsToIdentity : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ HsInProof, eval (mvPolynomialEqLam s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  colIdentity : ∀ i, AnalyticOnNhdSubfieldCondition S s y (β i)
  all : ∀ β', AnalyticOnNhdSubfieldCondition S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ HsInProof, β' u = inrIdentity γ (β i u)
  finrankBound_3 : ∀ u ∈ HsInProof, ∀ q, (mvPolynomialEqLam s y u, q) ∈ S → ∃ β', AnalyticOnNhdSubfieldCondition S s y β' ∧ β' u = q
  mapsToIdentity : ∀ i, 0 < mapsToIdentity i ∧ (mapsToIdentity i : ℝ) ≤ X ∧ ∀ u ∈ HsInProof, β i (u + mapsToIdentity i) = inrIdentity (T i).1 (β i u)
end
def MvPolynomialSubgroupCondition_44 : Prop := ∃ c : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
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
end OptimalSubvarieties.ThetaGaloisOrbits
