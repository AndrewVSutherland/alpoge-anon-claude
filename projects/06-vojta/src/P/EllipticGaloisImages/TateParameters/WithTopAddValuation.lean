module
public import P.EllipticGaloisImages.TateParameters.AlgebraMapXRep

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

def ZModSubringCondition {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : subringInProof_6 p →+* L) (x : Ω) (g : SL(2, ℤ)) (Λ : ℝ) :
    Prop :=
  ∀ (k : Fin 3) (a : Fin 2 → ZMod p) (β : ℕ → subringInProof_6 p), a ≠ 0 →
    SummableExpCondition p p (fun τ => corollariesInProof_2 k p *
      periodPair_2 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) τ) (fun i => β i) →
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
      ν (algebraMap L Ω ((corollariesInProof_2 k p : L) * algebraMapXRep e k a) * x ^ p -
        ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β i)) * x ^ i)

theorem ZModSubringCondition.mono {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {Ω : Type} [Field Ω] [Algebra L Ω]
    {ν : AddValuation Ω (WithTop ℝ)} {κ : subringInProof_6 p →+* L} {x : Ω} {g : SL(2, ℤ)}
    {Λ Λ' : ℝ} (h : ZModSubringCondition e ν κ x g Λ) (hΛ : Λ' ≤ Λ) : ZModSubringCondition e ν κ x g Λ' := by
  intro k a β ha hβ
  obtain ⟨D₀, hD⟩ := h k a β ha hβ
  exact ⟨D₀, fun D hFactorialIdentity => le_trans (WithTop.coe_le_coe.2 hΛ) (hD D hFactorialIdentity)⟩

end Corollaries
