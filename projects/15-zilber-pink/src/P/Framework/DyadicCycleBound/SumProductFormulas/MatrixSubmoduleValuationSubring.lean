module
public import P.Framework.DyadicCycleBound.SumProductFormulas.AlgebraMapIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

lemma submoduleGt_81 {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, CompCondition (a · i))
    (hb : ∀ i, CompCondition (b · i)) (hvImpl : CompCondition v) (ho : CompCondition o) :
    submoduleInProof_14 (10 * n + 5) fun x => adjoinEqTop (o x = adjoinEqTop (v x = 1 ∧ a x = b x)) := by
  have hA : ∀ i, CompCondition fun z : ι ⊕ Fin 2 → F => a (fun j => z (.inl j)) i := fun i => (ha i).supportEqAlgebraMap Sum.inl
  have hB : ∀ i, CompCondition fun z : ι ⊕ Fin 2 → F => b (fun j => z (.inl j)) i := fun i => (hb i).supportEqAlgebraMap Sum.inl
  have c1 := submoduleSubmoduleGt_5.submoduleGt_7 n hA hB ((Comp.CompCondition.existsArithmeticAbelianHeights (.inr 0)).map fun _ => 0) (Comp.CompCondition.existsArithmeticAbelianHeights (.inr 0))
  have c2 := submoduleSubmoduleGt_5.submoduleGt_7 n hA hB (hvImpl.supportEqAlgebraMap Sum.inl) (Comp.CompCondition.existsArithmeticAbelianHeights (.inr 1))
  have c3Impl := submoduleGt_2 (Comp.CompCondition.existsArithmeticAbelianHeights (.inr 0 : ι ⊕ Fin 2)) (Comp.CompCondition.existsArithmeticAbelianHeights (.inr 1)) (ho.supportEqAlgebraMap Sum.inl)
    fun e₁ e₂ o => (o = 1 ↔ e₁ ≠ 1 ∧ e₂ = 1)
  have := submoduleGt_6 (q := fun x => o x = adjoinEqTop (v x = 1 ∧ a x = b x)) (submoduleGt_3 (submoduleGt_3 c1 c2) c3Impl)
    (fun x => ![adjoinEqTop (normedFieldEqNorm (a x) < normedFieldEqNorm (b x)), adjoinEqTop (normedFieldEqNorm (a x) < normedFieldEqNorm (b x) ∨ normedFieldEqNorm (a x) = normedFieldEqNorm (b x) ∧ v x = 1)]) (by
      intro x e
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [funext_iff, Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [iffAIdentity, iffAIdentity, iffAIdentity, ← injectiveInProof.eq_iff]
      have h01Impl : ¬ (0 : F) = 1 := zero_ne_one
      generalize normedFieldEqNorm (a x) = A, normedFieldEqNorm (b x) = B, v x = V, o x = O, e 0 = E₀, e 1 = E₁
      rcases lt_trichotomy A B with h | h | h
      · have h' : A ≠ B := h.ne
        tauto
      · have h' : ¬ A < B := by omega
        tauto
      · have h' : ¬ A < B := by omega
        have h'' : A ≠ B := by omega
        tauto)
  exact submoduleInProof_27 this (by simp; omega)

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)
abbrev submoduleMatrix_23 := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.Cc ⊕ 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ Fin 𝓛.SubmoduleMatrixCondition
abbrev ElimZeroCondition := ((𝓛.submoduleMatrix_23 ⊕ Option 𝓛.submoduleValuationSubring_2) ⊕ 𝓛.matrixSubmoduleValuationSubring) ⊕ Fin 𝓛.T

def InrInlCondition_9 (y : 𝓛.submoduleMatrix_23 → F) (ok : F) (rw : 𝓛.submoduleValuationSubring_2 → F) (ar : 𝓛.matrixSubmoduleValuationSubring → F) (ad : zMod 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.elimInl_6 c rw (𝓛.valuationSubringInProof_37 c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def matrixSubmoduleValuationSubring_2 (rw : 𝓛.submoduleValuationSubring_2 → F) (ar : 𝓛.matrixSubmoduleValuationSubring → F) (ad : zMod 𝓛.T) :
    𝓛.matrixSubmodule × Fin 𝓛.b ⊕ (𝓛.matrixSubmodule ⊕ 𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.valuationSubringInProof_8 → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.valuationSubringInProof_36 rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.submoduleMatrix_23 → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.submoduleValuationSubring_2 → F}
  {ar : (ι → F) → 𝓛.matrixSubmoduleValuationSubring → F} {ad : (ι → F) → zMod 𝓛.T}

lemma exactsSumBoundGt (hrw : ∀ k, CompCondition (rw · k)) (sumBound : ∀ k, CompCondition (ad · k)) (u k) :
    CompCondition fun x => 𝓛.valuationSubringInProof_36 (rw x) (ad x) u k := by
  rcases k with o | t | t
  · exact hrw _
  · exact sumBound _
  · exact Comp.CompCondition.const (ι := ι) (𝓛.cn u t)
lemma exactsConstGt (hrw : ∀ k, CompCondition (rw · k)) (completionEqZero : ∀ k, CompCondition (ar · k)) (sumBound : ∀ k, CompCondition (ad · k)) (c i k) :
    CompCondition fun x => 𝓛.valuationSubringInProof_37 c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | k
    · exact hrw _
    · exact Comp.CompCondition.const (ι := ι) (valuationLeOne 𝓛.b c t)
    · exact hrw _
  · exact completionEqZero _
  · exact completionEqZero _
  · exact exactsSumBoundGt hrw sumBound _ _
lemma exactsSumBoundGt_2 (hrw : ∀ k, CompCondition (rw · k)) (completionEqZero : ∀ k, CompCondition (ar · k)) (sumBound : ∀ k, CompCondition (ad · k)) (k) :
    CompCondition fun x => 𝓛.matrixSubmoduleValuationSubring_2 (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  · exact hrw _
  · exact exactsSumBoundGt hrw sumBound _ _
  · exact completionEqZero _

lemma submoduleGt_76 (c) {d : (ι → F) → 𝓛.ValuationSubringValuationCondition → 𝓛.valuationSubringInProof_8 → F} {z : (ι → F) → 𝓛.Cc → F} (hrw : ∀ k, CompCondition (rw · k))
    (hd : ∀ i k, CompCondition (d · i k)) (hz : ∀ k, CompCondition (z · k)) (k) :
    submoduleInProof_14 (10 * 𝓛.b + 5) fun x => adjoinEqTop (z x k = 𝓛.elimInl_6 c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, a | t⟩
  · exact submoduleInProof_27 (submoduleGt_2 (hz _) (hrw _) (hz (.inl k)) fun u w _ => u = w) (by omega)
  · cases a
    · exact submoduleInProof_27 (submoduleGt_2 (hz _) (hz (.inr (i, .inl true))) (hz (.inr (i, .inl true)))
        fun u w _ => u = (adjoinEqTop (i.isLeft = true) : F) * w) (by omega)
    · exact submoduleGt_81 (a := fun x t => d x i (.inl (some t))) (b := fun _ => valuationLeOne 𝓛.b c)
        (fun t => hd i _) (fun t => Comp.CompCondition.const (ι := ι) _) (hd i _) (hz _)
  · exact submoduleInProof_27 (submoduleGt_2 (hz _) (hz (.inr (i, .inl true))) (hd i (.inr t)) fun u w r => u = w * r) (by omega)

lemma submoduleGt_99 (hy : ∀ k, CompCondition (y · k)) (hok : CompCondition ok) (hrw : ∀ k, CompCondition (rw · k)) (completionEqZero : ∀ k, CompCondition (ar · k))
    (sumBound : ∀ k, CompCondition (ad · k)) :
    submoduleInProof_14 (1 + ((𝓛.H + 1) * (card 𝓛.Cc * (10 * 𝓛.b + 5)) + (card 𝓛.matrixSubmodule * 𝓛.b + 𝓛.SubmoduleMatrixCondition)))
      fun x => adjoinEqTop (𝓛.InrInlCondition_9 (y x) (ok x) (rw x) (ar x) (ad x)) := by
  refine submoduleInProof_27 (submoduleGt_3 (submoduleGt_2 hok hok hok fun u _ _ => u = 1) (submoduleGt_3
    (submoduleGt fun c => submoduleGt fun k => submoduleGt_76 c (d := fun x => 𝓛.valuationSubringInProof_37 c (rw x) (ad x) (ar x))
      (z := fun x k => y x (.inr (.inl (c, k)))) hrw (fun i k => exactsConstGt hrw completionEqZero sumBound c i k) (fun _ => hy _) k)
    (submoduleGt_3 (submoduleGt fun q => submoduleGt fun t => submoduleGt_2 (hy _) (hrw _) hok fun u w _ => u = w)
      (submoduleGt fun r => submoduleGt_2 (hy _) (hrw _) hok fun u w _ => u = w)))) ?_
  simp
end
end MatrixSubmoduleSrcData

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} {p : ShapeKindData 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.SubringLamCondition)
include hb ok

lemma inrIff_11 (hψ : 𝓛.InjectiveInlCondition) (g : zMod 𝓛.T) (y : 𝓛.submoduleMatrix_23 → F) :
    𝓛.InrInlCondition_9 y 1 (p.submoduleMatrixSubmodule g) (p.algebraMapIdentity_15 g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.valuationBound_20 c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.centerInvariant (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = adjoinEqTop (p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none) := by
  have ht : ∀ r, p.submoduleMatrixSubmodule g (.inr (.inr (.inl (r, false)), none)) = adjoinEqTop (p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none) := by
    intro r
    simp only [ShapeKindData.submoduleMatrixSubmodule, Sum.elim_inr]
    cases p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) <;> simp [adjoinEqTop]
  simp only [MatrixSubmoduleSrcData.InrInlCondition_9, true_and, inrEqCenterInvariant ok, ht]
  exact and_congr_left' (forall_congr' fun c => p.elimInlIffValuationBound (nullConditionValuationSubring hb ok hψ c g) _)

lemma keyMatrixSubmoduleGt {Θ : (zMod 𝓛.T → 𝓛.matrixSubmodule × Fin 𝓛.b ⊕ (𝓛.matrixSubmodule ⊕ 𝓛.matrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × 𝓛.valuationSubringInProof_8 → F) → submoduleInProof_3}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : zMod 𝓛.T × 𝓛.matrixSubmodule | normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : zMod 𝓛.T × 𝓛.matrixSubmodule, normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = adjoinEqTop (∀ g p v, x g (.inr (.inr p, v)) = existsMatrixFull (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : zMod 𝓛.T → 𝓛.matrixSubmoduleValuationSubring → F) : Θ (fun g => 𝓛.matrixSubmoduleValuationSubring_2 (p.submoduleMatrixSubmodule g) (ar g) g) = adjoinEqTop (ar = p.algebraMapIdentity_15) := by
  have hk : ∀ (o : zMod 𝓛.T × 𝓛.matrixSubmodule) t, 𝓛.matrixSubmoduleValuationSubring_2 (p.submoduleMatrixSubmodule o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.centerInvariant o t :=
    fun o t => inrEqCenterInvariant ok o.1 o.2 t
  rw [hΘ _ (fun γ => by simpa only [hk] using matrixSubmoduleLePow hb ok γ) (fun o => by simpa only [hk] using centerInvariantLtAdd hb ok o)]
  refine propextExactsEq ?_
  simp only [hk]
  constructor
  · intro h; funext g ⟨a, v⟩; exact h g a v
  · rintro rfl g a v; rfl
end ShapeKindData

lemma MatrixSubmoduleSrcData.cardBound_220 (𝓛 : MatrixSubmoduleSrcData) (h6Impl : 𝓛.b ≤ 𝓛.T) : card 𝓛.submoduleValuationSubring_2 ≤ (𝓛.H + 1) * card 𝓛.Cc := by
  simp only [MatrixSubmoduleSrcData.submoduleValuationSubring_2, MatrixSubmoduleSrcData.Cc, MatrixSubmoduleSrcData.ValuationSubringValuationCondition, MatrixSubmoduleSrcData.SubfieldExplicitInequalities, MatrixSubmoduleSrcData.submoduleSubmonoidEnd, MatrixSubmoduleSrcData.matrixSubmodule, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Fintype.card_bool]
  have : ((𝓛.H + 1) * 𝓛.π + 𝓛.SubmoduleMatrixCondition * 2 + 𝓛.matrixInProof_10) * (𝓛.b + 1) ≤
      ((𝓛.H + 1) * (𝓛.π + 𝓛.ratFuncSubmodule + 𝓛.SubmoduleMatrixCondition * 2 + 𝓛.matrixInProof_10)) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * card 𝓛.TwoNegCondition * card 𝓛.submoduleInProof_25)]
lemma MatrixSubmoduleSrcData.addLeCard_10 (𝓛 : MatrixSubmoduleSrcData) : 𝓛.ratFuncSubmodule + 𝓛.SubmoduleMatrixCondition ≤ card 𝓛.Cc := by
  simp only [MatrixSubmoduleSrcData.Cc, MatrixSubmoduleSrcData.ValuationSubringValuationCondition, MatrixSubmoduleSrcData.submoduleSubmonoidEnd, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  nlinarith [Nat.zero_le (card 𝓛.TwoNegCondition * card 𝓛.Ls), Nat.zero_le (card 𝓛.TwoNegCondition * card 𝓛.submoduleInProof_25)]

lemma MatrixSubmoduleSrcData.cardStrictBound_10 {𝓛 : MatrixSubmoduleSrcData} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (h6Impl : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.matrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.submoduleValuationSubring_2) < x ∧ card 𝓛.matrixSubmoduleValuationSubring ≤ x ∧
      c * card 𝓛.matrixSubmodule * (card 𝓛.valuationSubringInProof_8 + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.Cc * (10 * 𝓛.b + 5)) + (card 𝓛.matrixSubmodule * 𝓛.b + 𝓛.SubmoduleMatrixCondition)) ≤ x := by
  have hT : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow (by norm_num) _
  have key : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.matrixSubmodule + 1) →
      e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x := fun a e ha he => (Nat.mul_le_mul ha (he.trans hT)).trans h7
  have hR := 𝓛.cardBound_220 h6Impl
  have hB := 𝓛.addLeCard_10
  have formHeightCoeff : card 𝓛.valuationSubringInProof_8 ≤ 4 * 𝓛.T := by
    simp only [MatrixSubmoduleSrcData.valuationSubringInProof_8, MatrixSubmoduleSrcData.submoduleSubmonoidEnd, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]; omega
  have hcoordEach_2 : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 := by
    have := Nat.pow_le_pow_left (show 𝓛.T + 1 ≤ 2 * 𝓛.T by omega) 4
    rw [mul_pow] at this; norm_num at this; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key (𝓛.k₀ + (𝓛.H + 1) * card 𝓛.Cc + 2) 1 (by nlinarith) (by nlinarith)
    simp only [Fintype.card_fin, Fintype.card_option]; omega
  · rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact key _ _ (by nlinarith) (by nlinarith)
  · exact key _ _ (by nlinarith) (by nlinarith)
  · have := key ((𝓛.H + 1) * card 𝓛.Cc + card 𝓛.matrixSubmodule + 1) (10 * 𝓛.b + 6) (by nlinarith) (by nlinarith)
    nlinarith

theorem goodGt {𝓛 : MatrixSubmoduleSrcData} {x c : ℕ} (hψ : 𝓛.InjectiveInlCondition) (hn : 𝓛.MatrixSubmoduleSubmoduleCondition_2 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6Impl : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.Cc + 1) + (c + 1) * (card 𝓛.matrixSubmodule + 1)) * 𝓛.T ^ 5 ≤ x)
    (h8Impl : x ≤ 2 ^ 𝓛.T) : StarCastGtCondition (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (y : zMod 𝓛.T → 𝓛.submoduleMatrix_23 → F) =>
      adjoinEqTop (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.cardBound_3 fun g k => y g (.inl k)).valuationBound_20 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.cardBound_3 fun g k => y g (.inl k)).centerInvariant (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          adjoinEqTop ((P.cardBound_3 fun g k => y g (.inl k)).matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨Θ, hΘ, hCarrierBound⟩ := hn 𝓛.valuationSubringInProof_8
  obtain ⟨s1, s2, s3Impl, s4Impl⟩ := 𝓛.cardStrictBound_10 h5 h6Impl h7
  have hl := StarCastGtCondition.detLog (I := GoodCardBoundSubmoduleSrcData 𝓛 x) (T := 𝓛.T) (MatrixSubmoduleSrcData.submoduleGt_99 (ι := 𝓛.ElimZeroCondition)
    (y := fun z k => z (.inl (.inl (.inl k)))) (ok := fun z => z (.inl (.inl (.inr none))))
    (rw := fun z r => z (.inl (.inl (.inr (some r))))) (ar := fun z a => z (.inl (.inr a)))
    (ad := fun z t => z (.inr t)) (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _) (Comp.CompCondition.existsArithmeticAbelianHeights _) (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _)
    (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _) (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _))
  have hp := (StarCastGtCondition.subringLinearMap (I := GoodCardBoundSubmoduleSrcData 𝓛 x) hΘ).comp
    (fun (z : 𝓛.ElimZeroCondition → F) k => 𝓛.matrixSubmoduleValuationSubring_2 (fun r => z (.inl (.inl (.inr (some r))))) (fun a => z (.inl (.inr a)))
      (fun t => z (.inr t)) k)
    (MatrixSubmoduleSrcData.exactsSumBoundGt_2 (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _) (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _) (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _))
  have h4 := (((hl.mul hp).fullEqSingle fun _ g => g).mprInProof).instMulIdentityCard h5 (fun k : Fin 𝓛.k₀ => (.inl k : 𝓛.submoduleMatrix_23))
    (fun (P : GoodCardBoundSubmoduleSrcData 𝓛 x) κ p => adjoinEqTop (P.good fun g k => κ (g, k)) * p.2.elim 1 ((P.cardBound_3 fun g k => κ (g, k)).submoduleMatrixSubmodule p.1))
    (fun P => P.fn) (by simpa using s1) h8Impl
  refine StarCastGtCondition.mono h4 ?_ ?_ ?_
  · have : 1 ≤ 𝓛.T ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · simp only [Fintype.card_fin, zero_add]
    have : 𝓛.T ≤ 𝓛.T ^ 2 := Nat.le_self_pow (by norm_num) _
    have : 1 ≤ x := by simp at s1; omega
    nlinarith
  · intro P y
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim]
    by_cases hg : P.good fun g k => y g (.inl k)
    · have hok := P.ok _ hg
      simp only [oneIdentity_2 hg, one_mul, mul_one]
      rw [Finset.sum_congr rfl fun b _ => by rw [ShapeKindData.keyMatrixSubmoduleGt hb hok hCarrierBound b, mul_comm], sumIdentity_4, prodIdentity]
      exact propextExactsEq ⟨fun h => ⟨hg, fun g => (ShapeKindData.inrIff_11 hb hok hψ g (y g)).1 (h g)⟩,
        fun h g => (ShapeKindData.inrIff_11 hb hok hψ g (y g)).2 (h.2 g)⟩
    · simp only [valueEqZero_9 hg, zero_mul]
      rw [valueEqZero_9 fun h => hg h.1]
      refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ 0) ?_) _
      exact valueEqZero_9 fun h => zero_ne_one h.1

end
end ArithmeticProofFramework.DyadicCycleBound
