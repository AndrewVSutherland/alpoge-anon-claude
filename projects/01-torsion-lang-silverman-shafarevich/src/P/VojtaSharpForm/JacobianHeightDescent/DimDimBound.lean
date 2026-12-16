module
public import P.VojtaSharpForm.JacobianHeightDescent.GermCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix
open Fintype (card)

private theorem dimBound_27 (a k : ℕ) :
    a * dimInProof a k ≤ dimInProof a (k + 1) ∧ 2 * dimInProof a k ≤ dimInProof a (k + 1) := by
  unfold dimInProof
  rw [pow_succ]
  constructor
  · calc a * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _
  · calc 2 * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _

private theorem sizeInProof_2 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (h : Arithmetic.WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X b P) : Arithmetic.WittVectorMethod.NumberFieldSide.MatrixDerivationCondition X b' P := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.trans hb, h₂.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem sizeDim {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (hL : L ≤ L') (hc : L' + dimInProof a k' ≤ L + dimInProof a k) :
    𝒢.IntermediateFieldValMaskMaskData a X L' k' := by
  obtain ⟨hs, hALeL, hX, hH⟩ := h
  refine ⟨hs, hALeL.trans hL, hX, fun H memSpanPair hHs => hH H memSpanPair (sizeInProof_2 (by omega) ?_ hHs)⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)

private theorem dimInProof_19 (hR : CharZeroGermCondition) {𝒢 : Germ ℚ} {a X L : ℕ} {κ : Type}
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (pNat_3 : 𝒢.IntermediateFieldValMaskMaskData a X L 4) (hvImpl : 𝒢.LeadInlCarrier X L v) {f : 𝒢.K}
    (hf : 𝒢.CoeffEvalCondition X L f) :
    ∀ ℓ : List κ, ℓ.length ≤ a → 𝒢.CoeffEvalCondition X (L + ℓ.length * dimInProof a 2) (foldrInProof_4 v ℓ f)
  | [], _ => by simpa [foldrInProof_4] using hf
  | i :: ℓ, hlen => by
    have hlen' : ℓ.length + 1 ≤ a := by simpa using hlen
    have ih := dimInProof_19 hR pNat_3 hvImpl hf ℓ (by omega)
    have hX : 1 ≤ X := by have := pNat_3.2.2.1; omega
    have h23 : a * dimInProof a 2 ≤ dimInProof a 3 ∧ 2 * dimInProof a 2 ≤ dimInProof a 3 := dimBound_27 a 2
    have ltTransPolynomialIdentityLt : a * dimInProof a 3 ≤ dimInProof a 4 ∧ 2 * dimInProof a 3 ≤ dimInProof a 4 := dimBound_27 a 3
    have hmul : (ℓ.length + 1) * dimInProof a 2 ≤ a * dimInProof a 2 := Nat.mul_le_mul_right _ hlen'
    rw [add_mul, one_mul] at hmul
    have hr : 𝒢.IntermediateFieldValMaskMaskData a X (L + ℓ.length * dimInProof a 2) 2 :=
      sizeDim pNat_3 (by omega) (by omega)
    have hvT : ∀ k, 𝒢.CoeffEvalCondition X (L + ℓ.length * dimInProof a 2) (v i (𝒢.T k)) := fun k =>
      (hR ℚ 𝒢 a X L).1 X _ _ hX le_rfl (by omega) (hvImpl.2 i k)
    have h := (hR ℚ 𝒢 a X (L + ℓ.length * dimInProof a 2)).2.2.2.2.2.1 _ (v i) hr ih hvT
    have e : L + (i :: ℓ).length * dimInProof a 2 = L + ℓ.length * dimInProof a 2 + dimInProof a 2 := by
      simp only [List.length_cons, add_mul, one_mul, add_assoc]
    rw [e]
    exact h

theorem dimDimBound_2 : GermCondition_4 := by
  intro hR hgateInProof 𝒢 a X L j κ ν _ _ v Ψ pNat_3 hν hj hvImpl hΨ
  have hX : 1 ≤ X := by have := pNat_3.2.2.1; omega
  have h23 : a * dimInProof a 2 ≤ dimInProof a 3 ∧ 2 * dimInProof a 2 ≤ dimInProof a 3 := dimBound_27 a 2
  have ltTransPolynomialIdentityLt : a * dimInProof a 3 ≤ dimInProof a 4 ∧ 2 * dimInProof a 3 ≤ dimInProof a 4 := dimBound_27 a 3
  have hreg : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l,
      𝒢.CoeffEvalCondition X (L + dimInProof a 3) (foldrInProof_4 v ℓ (Ψ l)) := by
    intro ℓ hℓ l
    have hmul : ℓ.length * dimInProof a 2 ≤ a * dimInProof a 2 := Nat.mul_le_mul_right _ (hℓ.trans hj)
    exact (hR ℚ 𝒢 a X _).1 X _ _ hX le_rfl (by omega)
      (dimInProof_19 hR pNat_3 hvImpl (hΨ l) ℓ (by omega))
  refine ⟨hreg, ?_⟩
  have hLeRflIdentity_19 : 𝒢.IntermediateFieldValMaskMaskData a X (L + dimInProof a 3) 2 := sizeDim pNat_3 (by omega) (by omega)
  classical
  let S : Set (List κ) := {ℓ | ℓ.length < j}
  let _ : Fintype S := (List.finite_length_lt κ j).fintype
  have hS : ∀ (s : S) l, 𝒢.CoeffEvalCondition X (L + dimInProof a 3) (foldrInProof_4 v s.1 (Ψ l)) :=
    fun s l => hreg s.1 (le_of_lt s.2) l
  let g : S → ν → ℚ := fun s => 𝒢.z.val ∘ foldrInProof_4 v s.1 ∘ Ψ
  let M : Matrix S ν 𝒢.K := Matrix.of fun s l => foldrInProof_4 v s.1 (Ψ l)
  have hSubmoduleIdentity_6 : normStrictBound v Ψ j = Submodule.span 𝒢.K (Set.range M.row) := by
    unfold normStrictBound
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have hSubmoduleIdentity_147 : 𝒢.submoduleInProof_206 v Ψ j = Submodule.span ℚ (Set.range g) := by
    unfold Germ.submoduleInProof_206
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have hMatrixIdentity_38 : (M.map 𝒢.z.val).row = g := rfl
  obtain ⟨τ, e, he, hspanImpl, hli⟩ := exists_linearIndependent' ℚ g
  have : Finite τ := Finite.of_injective e he
  let _ : Fintype τ := Fintype.ofFinite τ
  let q := (Fintype.equivFin τ).symm
  refine ⟨card τ, fun i => (e (q i)).1, fun i => (e (q i)).2, ?_, hli.comp q q.injective, ?_⟩
  · let N : Matrix (Fin (card τ)) ν 𝒢.K := Matrix.of fun i l => foldrInProof_4 v (e (q i)).1 (Ψ l)
    have hLinearIndependentEqInjective : LinearIndependent ℚ (N.map 𝒢.z.val).row := hli.comp q q.injective
    have hSubmatrixEqCard : N.rank = card τ := by
      rw [← (hgateInProof ℚ 𝒢 a X _ hLeRflIdentity_19).1 _ _ N hν (fun i l => hS _ l), hLinearIndependentEqInjective.rank_matrix,
        Fintype.card_fin]
    have hRankEqCard : M.rank = card τ := by
      rw [← (hgateInProof ℚ 𝒢 a X _ hLeRflIdentity_19).1 _ _ M hν (fun s l => hS s l),
        rank_eq_finrank_span_row, hMatrixIdentity_38, ← hspanImpl, finrank_span_eq_card hli]
    have hle : Submodule.span 𝒢.K (Set.range N.row) ≤ Submodule.span 𝒢.K (Set.range M.row) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e (q i), rfl⟩
    change Submodule.span 𝒢.K (Set.range N.row) = normStrictBound v Ψ j
    rw [hSubmoduleIdentity_6]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row, hSubmatrixEqCard, hRankEqCard]
  · rw [hSubmoduleIdentity_147, ← hspanImpl]
    congr 1
    exact q.surjective.range_comp (g ∘ e)

end Arithmetic.V.SharpForm
