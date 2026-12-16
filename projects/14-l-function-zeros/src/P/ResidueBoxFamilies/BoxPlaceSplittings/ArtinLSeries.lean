module

public import P.ResidueBoxFamilies.OrderReduction.BoxEvalAddMonoidHom
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

section Gen
variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ Θ carrierInProof : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype carrierInProof]

theorem actInProof_16 {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0)
    (φ : Δ → Θ) : Le act ξ (distDistBound ρ φ y) δ := by
  have h1 := actInProof_6 h (distDistBound ρ φ (aevalIff : FamImpl w Δ))
  have hn : CondSuccCondition (add y (distDistBound ρ φ (aevalIff : FamImpl w Δ))) (distDistBound ρ φ y) 0 := by
    intro X _
    simp [add, distDistBound, aevalIff, FamImpl.famInProof_4, xIdentity]
  simpa using actInProof_2 h1 hn

theorem actInProof_15 {act : Γ → Δ → Γ} {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → carrierInProof)
    (b : carrierInProof → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (distDistBound ρ φ ξ) (distDistBound ρ ψ y) δ := by
  have h1 := eNNRealBound h (actAevalIff (w := w) hact ρ φ ψ b hb hφ)
  have hn : CondSuccCondition (add ξ (distDistBound ρ φ (aevalIff : FamImpl w Γ))) (distDistBound ρ φ ξ) 0 := by
    intro X _
    simp [add, distDistBound, aevalIff, FamImpl.famInProof_4, xIdentity]
  have hn' : CondSuccCondition (add y (distDistBound ρ ψ (aevalIff : FamImpl w Δ))) (distDistBound ρ ψ y) 0 := by
    intro X _
    simp [add, distDistBound, aevalIff, FamImpl.famInProof_4, xIdentity]
  simpa using actInProof_2 (actInProof_3 h1 hn) hn'

end Gen

section SubmoduleCondition_5
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ)

def mvPolynomialInProof_92 {Q' : σ → ℕ} (i : Fin 2) (c : Pl → ℤ) (b : Box Q') : Box Q' := fun α =>
  match e.symm α with
  | Sum.inl (π, j) => if j = i then b α + ((c π : ℤ) : ZMod (Q' α)) else b α
  | Sum.inr _ => b α

def artinLSeries_34 {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  (((b (e.up π)).val % a + (d (e.up π)).val % a) / a : ℕ)

def artinLSeries_35 {Q' q' : σ → ℕ} (a : ℕ) (b : Box Q') (d : Box q') (π : Pl) : ℤ :=
  ((((b (e.up π)).val : ℤ) - ((d (e.up π)).val : ℤ)) % (a : ℤ) + (((d (e.up π)).val % a : ℕ) : ℤ)) / (a : ℤ)

end SubmoduleCondition_5

end ArtinLSeries.BoxShearEstimates.BoxStTheory
