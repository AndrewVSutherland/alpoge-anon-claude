module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionEtaleCoordinates

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

private theorem algOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  unfold AlgOfSize Exceptional at hx ⊢
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem dualLiftInProof_2 (above : EtaleCoordinatesRelativeInequality) (closure : EtaleCoordinatesSubfieldCondition) (sizes : EtaleCoordinatesCharZeroCondition_5)
    (indep : EtaleCoordinatesCharZeroCondition_4) (valueEqZero_23 : EtaleCoordinatesIsAlgebraicCondition) (deriv : CharZeroIntermediateFieldCondition_44) (etaleInProof_16 : InjectiveAlgOfSizeCondition)
    (basis : NumberFieldSubmoduleCondition_7) (chartImpl : DualConditionEtaleCoordinates) (etaleInProof_17 : Field.FieldCharZeroCharZeroContractionData.CharZeroAlgebraicIndependent_5) :
    DualConditionLiftCondition_3 := by
  intro dual lift etale G G' hL bGt X g τ _ ω S c hX hτ hS hRootHzero_2
  obtain ⟨isIntegralInProof_181, hT, a, ha⟩ := hRootHzero_2
  have hp : ∀ k, X.y k ∈ X.z.A := by
    rintro (k | i)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  obtain ⟨K', _, _, x', z', hloc, hvalImpl, hx', heq, hind, htop⟩ :=
    lift X.K ℚ (Fin X.m ⊕ Fin X.s) (S.γ ⊕ τ) X.z X.y (mvPolynomialElimInr X S a) (mvPolynomialInProof_183 X S a) (Sum.elim c ω) hp
      (closure X g hX) (above X τ ω S c a isIntegralInProof_181 hT ha)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap X.K K').injective
  have hs : X.s ≤ g := by
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨hU, hallImpl⟩ := sizes etale G bGt.2.2.2.2.2.2.2.2.2.1 X g τ ω S c a K' x' z' (by omega) hS isIntegralInProof_181 hT ha
    hvalImpl hx' heq
  have hidImpl : ∀ b, 3 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hL.1.2 b
    nlinarith
  have hupImpl : ∀ m b, b ≤ G^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (by have := hidImpl (G^[m] b); omega)
  have hle : G (3 * g) ≤ G' g :=
    calc G (3 * g) ≤ G^[2] g := hL.1.1 (by have := hidImpl g; simpa using this)
      _ ≤ G^[97] (G^[2] g) := hupImpl 97 _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := hL.2 g
  have h8Impl : 8 * g ≤ G' g := by have := hidImpl (3 * g); omega
  have hb := basis etaleInProof_17 indep valueEqZero_23 etaleInProof_16 X g (G' g) τ S a K' x' hX hT (fun k => (ha k).1) heq hind htop
    (fun j => algOfSize hle (hU j)) (fun l => algOfSize hle (hallImpl l))
  exact chartImpl dual indep deriv etaleInProof_16 X g (G' g) τ ω S c a K' x' z' hX hτ hS h8Impl hT ha hloc hvalImpl hx' heq hind htop
    (fun l => algOfSize hle (hallImpl l)) hb

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
