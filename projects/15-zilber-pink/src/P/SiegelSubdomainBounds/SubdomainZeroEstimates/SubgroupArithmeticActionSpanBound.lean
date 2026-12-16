import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.HselfUnfoldHcommSubmodule
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubmoduleMatrix
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.PowGt

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.BijectiveFderivCondition
open Matrix Complex SiegelModularVarieties
variable {g : ℕ}

theorem arithmeticActionIdentity (a b : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl (a * b).1 τ = arithmeticActionImpl a.1 (arithmeticActionImpl b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  rw [h1, h1, h1, Submonoid.coe_mul, show derivationInProof (a.1 * b.1) = derivationInProof a.1 * derivationInProof b.1 from
    Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1
theorem arithmeticActionMembership (a : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl a.1 τ ∈ pNeEval g := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1
theorem arithmeticActionEqEval {τ : Pt g} : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := zmultiplesInProof g
  rw [h1, OneMemClass.coe_one, show derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 by simp [derivationInProof]]
  exact (h3 τ).1
theorem invMemInvMulCancelEq (a : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl a⁻¹.1 (arithmeticActionImpl a.1 τ) = τ := by
  rw [← arithmeticActionIdentity _ _ hτ, inv_mul_cancel, arithmeticActionEqEval]
theorem arithmeticActionIdentity_50 (a : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl a.1 (arithmeticActionImpl a⁻¹.1 τ) = τ := by
  rw [← arithmeticActionIdentity _ _ hτ, mul_inv_cancel, arithmeticActionEqEval]
theorem continuousOnArithmeticAction (a : submoduleAddSubmonoid g) : ContinuousOn (arithmeticActionImpl a.1) (pNeEval g) := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  rw [show arithmeticActionImpl a.1 = castToBlocks (derivationInProof a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

def DifferentiableOnMatrixCondition_2 (W : Set (Pt g)) (u : Pt g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ W}
def mvPolynomialIffMatrix (W : Set (Pt g)) : Subgroup (submoduleAddSubmonoid g) where
  carrier := {γ | ∀ τ ∈ pNeEval g, arithmeticActionImpl γ.1 τ ∈ W ↔ τ ∈ W}
  mul_mem' := fun {a b} ha hb τ hτ => by rw [arithmeticActionIdentity _ _ hτ, ha _ (arithmeticActionMembership b hτ), hb τ hτ]
  one_mem' := fun τ _ => by rw [arithmeticActionEqEval]
  inv_mem' := fun {a} ha τ hτ => by rw [← ha _ (arithmeticActionMembership a⁻¹ hτ), arithmeticActionIdentity_50 _ hτ]
structure AtTopCondition_4 (M : ℕ) (W : Set (Pt g)) (Δ : Subgroup (submoduleAddSubmonoid g)) : Prop where
  le : Δ ≤ adjoinLeSubmodule g M
  mvPolynomialIff : Δ ≤ mvPolynomialIffMatrix W
  fin : (Δ.subgroupOf (mvPolynomialIffMatrix W)).FiniteIndex
structure SubgroupArithmeticActionSpanBound (W : Set (Pt g)) (Δ : Subgroup (submoduleAddSubmonoid g)) (M b : ℕ) (u : Pt g → ℂ) : Prop where
  differentiableAtGtTop : DifferentiableOnMatrixCondition_2 W u
  inv : ∀ τ ∈ W, ∀ τ' ∈ W, ∀ s : ℂ, (∃ δ ∈ Δ, τ' = arithmeticActionImpl δ.1 τ) ∧ spanBound M τ' = s • spanBound M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ W, ‖u τ‖ ≤ C * ‖spanBound M τ‖ ^ b

variable {W : Set (Pt g)} {Δ : Subgroup (submoduleAddSubmonoid g)} {M : ℕ} {u : Pt g → ℂ}
theorem monoBdd {b : ℕ} (hW : W ⊆ pNeEval g) (h : SpanBoundBddAevalIdentityData M b u) : SubgroupArithmeticActionSpanBound W Δ M b u :=
  ⟨h.differentiableAtGtTop.mono fun _ hx => hW hx, fun τ hτ τ' hτ' s e => h.inv τ (hW hτ) τ' (hW hτ') s e.2,
    h.bdd.imp fun _ hC τ hτ => hC τ (hW hτ)⟩
theorem submoduleMatrixInfLeLeft {𝒯 : Finset (Finset (toLexInProof g M))} (hL : MatrixZModCondition g M 𝒯) (W : Set (Pt g)) : AtTopCondition_4 M W (adjoinLeSubmodule g M ⊓ mvPolynomialIffMatrix W) := by
  have := (submoduleMatrix_24 g M 𝒯 hL).2.2.1
  exact ⟨inf_le_left, inf_le_right, by rw [Subgroup.inf_subgroupOf_right]; infer_instance⟩
theorem differentiableOnGt {τ₀ : Pt g} {m : ℕ} {D : Set (Fin m → ℂ)} {Φ : (Fin m → ℂ) → Pt g} (hΦ : EtaleCoordinates W τ₀ m D Φ)
    (hu : DifferentiableOnMatrixCondition_2 W u) : DifferentiableOn ℂ (fun w => u (Φ w)) D :=
  DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) hu hΦ.differentiableAtGtTop fun w hw => hΦ.evalDistinct.le ⟨w, hw, rfl⟩
theorem differentiableAtGtArithmeticAction_2 (γ : submoduleAddSubmonoid g) (σ S : Pt g) (hu : DifferentiableOnMatrixCondition_2 W u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ pNeEval g)
    (hz' : ∀ᶠ w in nhds z, arithmeticActionImpl γ.1 (σ + w • S) ∈ W) : DifferentiableAt ℂ (fun w : ℂ => u (arithmeticActionImpl γ.1 (σ + w • S))) z := by
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => arithmeticActionImpl γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      DifferentiableWithinAtConstTheory.differentiableAtGtArithmeticAction zmultiplesInProof γ σ S (u := fun τ => τ i j)
        (show Differentiable ℂ fun τ : Fin g → Fin g → ℂ => τ i j by fun_prop).differentiableOn hz
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => arithmeticActionImpl γ.1 (σ + w • S) i j)
      {w | arithmeticActionImpl γ.1 (σ + w • S) ∈ W} {τ | Matrix.of τ ∈ W} := fun w hw => hw
  exact ((hu _ (hmaps hz'.self_of_nhds)).comp z hh.differentiableWithinAt hmaps).differentiableAt hz'

theorem pNeNatDegree_2 {𝔩 : Lie g} {τ₀ : Pt g} (hN : SubSubmoduleCondition 𝔩 τ₀) (hΔ : AtTopCondition_4 M (submoduleSubmodule 𝔩 τ₀) Δ) {C : Set (Pt g)} (hC : C ⊆ pNeEval g)
    (hc : IsCompact C) : ∃ K ⊆ submoduleSubmodule 𝔩 τ₀, IsCompact K ∧ ∀ (γ : submoduleAddSubmonoid g), ∀ τ ∈ submoduleSubmodule 𝔩 τ₀, arithmeticActionImpl γ.1 τ ∈ C → τ ∈ fixedFieldMemIcc Δ K := by
  have h1 := (hselfUnfoldHcommSubmodule g 𝔩 τ₀ hN).1 C hC hc
  choose y hy using fun Z : relBound_6 (submoduleSubmodule 𝔩 τ₀) C => Z.2.1
  have := h1.to_subtype
  have := hΔ.fin
  have h2 : IsCompact (⋃ p : relBound_6 (submoduleSubmodule 𝔩 τ₀) C × (mvPolynomialIffMatrix (submoduleSubmodule 𝔩 τ₀) ⧸ Δ.subgroupOf (mvPolynomialIffMatrix (submoduleSubmodule 𝔩 τ₀))),
      arithmeticActionImpl (y p.1 * p.2.out.1)⁻¹.1 '' C) :=
    isCompact_iUnion fun p => hc.image_of_continuousOn ((continuousOnArithmeticAction _).mono hC)
  refine ⟨_, Set.inter_subset_left, h2.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    Set.inter_subset_right, fun γ τ hτ hγ => ?_⟩
  · have h3 := h2.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    obtain ⟨p, x', h4, rfl⟩ := Set.mem_iUnion.1 h3
    exact ⟨(hselfUnfold g _ _ hN).2.2.1 _ (arithmeticActionMembership _ (hC h4)) (closure_mono Set.inter_subset_left hx), h3⟩
  · let Z : relBound_6 (submoduleSubmodule 𝔩 τ₀) C := ⟨arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀, ⟨γ, rfl⟩, _, ⟨τ, hτ, rfl⟩, hγ⟩
    have e : arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ = arithmeticActionImpl (y Z).1 '' submoduleSubmodule 𝔩 τ₀ := hy Z
    have k : (y Z)⁻¹ * γ ∈ mvPolynomialIffMatrix (submoduleSubmodule 𝔩 τ₀) := fun σ hσ => by
      rw [arithmeticActionIdentity _ _ hσ]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨w, hw, e1⟩ := e.ge ⟨_, h, rfl⟩
        have e2 := congrArg (arithmeticActionImpl γ⁻¹.1) e1
        rw [arithmeticActionIdentity_50 _ (arithmeticActionMembership _ hσ), invMemInvMulCancelEq _ hw.1, invMemInvMulCancelEq _ hσ] at e2
        exact e2 ▸ hw
      · obtain ⟨w, hw, e1⟩ := e.le ⟨_, h, rfl⟩
        rwa [← e1, invMemInvMulCancelEq _ hw.1]
    let q : mvPolynomialIffMatrix (submoduleSubmodule 𝔩 τ₀) ⧸ Δ.subgroupOf (mvPolynomialIffMatrix (submoduleSubmodule 𝔩 τ₀)) := QuotientGroup.mk ⟨_, k⟩
    have d : (y Z * q.out.1)⁻¹ * γ ∈ Δ := by
      rw [_root_.mul_inv_rev, mul_assoc]
      exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (b := ⟨_, k⟩)).1 (QuotientGroup.out_eq' q))
    exact ⟨_, inv_mem d, _, ⟨(hΔ.mvPolynomialIff d τ hτ.1).2 hτ, Set.mem_iUnion.2 ⟨(Z, q), _, hγ, (arithmeticActionIdentity _ _ hτ.1).symm⟩⟩,
      (invMemInvMulCancelEq _ hτ.1).symm⟩

end SubdomainZilberPink.BijectiveFderivCondition
