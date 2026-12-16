module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.Submodule
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import P.AbcPolynomialMethod.DerivativeIdealElimination.Split

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def supIdentity : idealMvPowerSeries K (depInProof 2 (m + 1)) →ₐ[K] idealMvPowerSeries K (depInProof_17 (m + 1)) :=
  ev K _ ![aevalIdentity p (depInProof_17 (m + 1)) K 0, aevalIdentity p (depInProof_17 (m + 1)) K 1]

def submoduleInProof_314 (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (idealMvPowerSeries K (depInProof_17 (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, submoduleDep_4 _ K (wittVector_2 p K (sig v e z)) (valuationLtOne_2 ackMembership) θ

def submoduleInProof_210 (v : Fin 3) (θ : ℝ) : Submodule K (idealMvPowerSeries K (depInProof_17 (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, submoduleDep_4 _ K (wittVector_2 p K (univToList_2 v z)) (valuationLtOne_2 Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem supIdentityEqAevalIdentity : supIdentity p K m = ev K _ fun k => aevalIdentity p (depInProof_17 (m + 1)) K (SigDepTheory.differentiableOnIdentity k) := by
  unfold supIdentity
  congr 1
  funext k
  fin_cases k <;> rfl

theorem supIdentity_7 {ω : Fin 7 → ℝ} {γ : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (h : P ∈ submoduleDep p _ K ![ω 0, ω 1] γ) :
    supIdentity p K m P ∈ submoduleDep p _ K ω γ := by
  have hω : (fun k => ω (SigDepTheory.differentiableOnIdentity k)) = ![ω 0, ω 1] := by
    funext k
    fin_cases k <;> rfl
  rw [supIdentityEqAevalIdentity, SigDepTheory.aevalIdentityEqRename (SigDepTheory.nIdentityEq (m + 1))]
  exact SigDepTheory.renameMemSubmoduleDep _ (hω ▸ h)

theorem supIdentityMemSubmodule [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : idealMvPowerSeries K (depInProof 2 (m + 1))}
    {R : idealMvPowerSeries K (depInProof_17 (m + 1))} (hP : P ∈ submoduleInProof_122 p K m v e g₀) (hδ : P ∈ submoduleDep p _ K 1 δ) (hR : R ∈ submoduleDep p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    supIdentity p K m P * R ∈ (submoduleInProof_314 p K m v e θ ⊓ submoduleDep_5 p _ K N) ⊔ (submoduleDep_7 p _ K (valuationLtOne_2 {6}) g ⊓ submoduleDep_5 p _ K N) := by
  open SigDepTheory in
  rw [supIdentityEqAevalIdentity, aevalIdentityEqSupport v e P, Finset.sum_mul]
  refine Submodule.sum_mem _ fun I _ => ?_
  have hOT : fIff K m v (ev K _ (sigInProof p K m v e) (D p K I P)) *
      ev K _ (subringMembership p K m v e) (monomial I 1) * R ∈ submoduleDep_5 p _ K N := qMemSubmoduleDep_3 (mulMemDep (fIffMemSubmoduleDep v e hδ I) hR) hN
  by_cases hI : θ < asIdealEqP p 1 I
  ·
    refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, hOT⟩
    rw [mul_comm (fIff K m v _), mul_assoc]
    exact mulMemDep_5 (valueNonneg_21 ackMembership) (subringMembershipMemSubmoduleDep v e z hI) _
  ·
    set s := g₀ - (e + m + 1) * asIdealEqP p 1 I
    have hs : g + θ + 1 ≤ s := by
      have : ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith
    have hk : g + θ < (⌊s⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one s]
    obtain ⟨B, hB⟩ := elimInrDvdFIff v ((submoduleIffSig.1 hP) I)
    rw [hB, mul_assoc, mul_assoc] at hOT ⊢
    exact split v e hk hOT

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
