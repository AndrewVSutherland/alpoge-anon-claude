module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField AbcStatement Arithmetic.V.UniformlyEncardCondition
open Fintype (card)

namespace LiftCondition_8

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBoundedDegreeCondition g q)
    (hg : g ≤ g') : NatDegreeBoundedDegreeCondition g' q :=
  ⟨h.1.trans hg, fun k => boundedDegree (h.2 k) hg⟩

theorem boundedDegree_12 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : UniformlyEncardCondition γ ι ζ φ} (h : BoundedDegreeCondition_2 g 𝒜) (hg : g ≤ g') :
    BoundedDegreeCondition_2 g' 𝒜 :=
  ⟨boundedDegree h.1 hg, boundedDegree_7 h.2.1 hg, fun f i => boundedDegree_7 (h.2.2.1 f i) hg,
    fun f => boundedDegree_7 (h.2.2.2 f) hg⟩

theorem oneLeMul_7 {a b : ℕ} {x : ℝ} (hab : a ≤ b) (h : 1 ≤ (a : ℝ) * x) : 1 ≤ (b : ℝ) * x := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  have hx : 0 ≤ x := by
    by_contra hx
    nlinarith
  nlinarith

theorem powBoundInProof_693 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

end LiftCondition_8

open LiftCondition_8 in
theorem liftCondition_16 : LiftCondition_8 := by
  intro lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C r _ hn etaleLam formsImpl hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', naturalInProof_42, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, hInjectiveEqRingHom, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : Bounded (g + g + G (𝒜.W.natDegree + E + k')) τ :=
    boundedDegree hInjectiveEqRingHom ((hG.1 (by omega : 𝒜.W.natDegree + E ≤ 𝒜.W.natDegree + E + k')).trans (by omega))
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (g + g + G (𝒜.W.natDegree + E + k')) τ (by omega)
    (boundedDegree_12 hcs (by omega)) hτ₁
  set g₁ := g + g + G (𝒜.W.natDegree + E + k') with hg₁
  have et' : ℬ.CharZeroMvPolynomialCondition_2 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, evalDerivation]
  have coverInProof_3 : ℬ.AlgebraMapRedCondition I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, aevalEqEvalEval, h₀, he, hg, hR⟩ := formsImpl p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM etaleLam hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', aevalEqEvalEval, h₀, he, hg, fun i =>
      ⟨depIffSupport.2 fun a ha => (depIffSupport.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  have hk₁ : k' ≤ G (𝒜.W.natDegree + E + k') := (hG.valuationStrictBound_2 _).le.trans' (by omega)
  have hsq := powBoundInProof_693 hG g₁
  have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcard : n + k' + e + d + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.valuationStrictBound_2 g₁).le
  obtain ⟨ρ, hρ, hDenIdentity_3⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e d (G g₁) δ C r
    (by simp [hℬ.trivial]) hn et' coverInProof_3 hcard hℬs (oneLeMul_7 hgg hδ)
    (hC.trans (Nat.cast_le.2 hgg)) (oneLeMul_7 hgg hr)
  have h₄ : 𝒜.W.natDegree + E + k' ≤ G^[4] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    have h₂ : 𝒜.W.natDegree + g + n + k ≤ G^[2] g :=
      (hG.add_memInProof (hG.add_memInProof h₀ h₀) (hG.add_memInProof h₀ h₀)).trans' (by omega)
    have h₃ : E + k' ≤ G^[3] g := naturalInProof_42.trans (hG.powBoundInProof_4 h₂)
    exact (hG.add_memInProof (hG.up h₀ (by omega : 0 ≤ 3)) h₃).trans' (by omega)
  have h₆ : g₁ ≤ G^[6] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    exact hG.add_memInProof (hG.up (hG.add_memInProof h₀ h₀) (by omega)) (hG.powBoundInProof_4 h₄)
  have h₈ : G (G g₁) ≤ G' g := hL.le (hG.powBoundInProof_4 (hG.powBoundInProof_4 h₆)) (by omega)
  exact ⟨ρ, oneLeMul_7 h₈ hρ, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE etaleLam hτ hℬ hDenIdentity_3⟩

end Arithmetic.V.EffectiveForm.ModelProximityRelations
