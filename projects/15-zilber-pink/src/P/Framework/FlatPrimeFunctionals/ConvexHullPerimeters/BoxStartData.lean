module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialLeLog2
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.DataAt

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}
  {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlane} {q : A} {ϖ L : ℝ}

structure BoxStartData (k : A → EuclideanPlane) (q : A) (ϖ : ℝ) : Prop where
  box : ∀ a, -ϖ ≤ k a 0 ∧ k a 0 ≤ 0 ∧ 0 ≤ k a 1
  left : ∃ a, k a 0 = -ϖ
  right : k q 0 = 0

theorem BoxStartData.valueNonneg_3 (h : BoxStartData k q ϖ) : 0 ≤ ϖ := by
  obtain ⟨a, -⟩ := h.left
  linarith [(h.box a).1, (h.box a).2.1]

private def hat (k : A → EuclideanPlane) (ϖ : ℝ) : A ⊕ Fin 2 → EuclideanPlane := Sum.elim k ![!₂[-ϖ, 0], 0]

private theorem vleftEqRange_3 (h : BoxStartData k q ϖ) : Vleft (hat k ϖ) - Vleft k = ϖ / 2 - rangeInProof_18 k := by
  have hc := vleftEqRange_2 k (a := -ϖ) (a' := 0) (d := 0)
    (fun i => by simpa using h.box i) h.left ⟨q, h.right⟩
  have e : (![!₂[-ϖ, -0], !₂[0, -0]] : Fin 2 → EuclideanPlane) = ![!₂[-ϖ, 0], 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e] at hc
  rw [hat, hc, ← rangeEqVleft]; ring

private def surjectiveIffValuation (ξ : E → ℝ) (L : ℝ) (k : A → EuclideanPlane) (ϖ : ℝ) (p : (Bool ⊕ E) × (A ⊕ Fin 2)) : EuclideanPlane :=
  inlInr_23 ξ L p.1 + hat k ϖ p.2

private def tendstoGtElimDistinct (q : A) : Bool ⊕ E → (Bool ⊕ E) × (A ⊕ Fin 2)
  | .inl true => (.inl true, .inl q)
  | v => (v, .inr 1)

private theorem vIdentity_36 (v : Bool ⊕ E) : (tendstoGtElimDistinct q v).1 = v := by
  rcases v with ((_ | _) | _) <;> rfl

private theorem addIdentity_465 (h : BoxStartData k q ϖ) (v : Bool ⊕ E) :
    surjectiveIffValuation ξ L k ϖ (tendstoGtElimDistinct q v) = inlInr_23 ξ (L + k q 1) v := by
  rcases v with ((_ | _) | e) <;> ext i <;> fin_cases i <;>
    simp [surjectiveIffValuation, tendstoGtElimDistinct, hat, inlInr_23, h.right, add_comm]

private theorem inlIdentity_63 : surjectiveIffValuation ξ L k ϖ (.inl false, .inr 0) = !₂[-ϖ, 0] := by
  simp [surjectiveIffValuation, hat, inlInr_23]

private theorem evalIdentityLePolynomial (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) (hk : BoxStartData k q ϖ) :
    polynomialElimPos G (evalIdentity_2 T) (surjectiveIffValuation ξ L k ϖ) (dataAt (setoidInProof T) {.inl true}ᶜ (setoidInProof T (.inl false))) ≤
      G.val (labelledTensor (subalgebraInProof_23 T A) fun p => inlInr_23 ξ L p.1 + k p.2) +
        (ϖ / 2 - rangeInProof_18 k) * logInProof_26 T (.inl false) := by
  haveI : Nonempty A := ⟨q⟩
  haveI := elimCondition_6 h.ne
  letI := mulActionElimCondition h
  have hs := dataAtBound G (evalIdentity_2 T) (inlInr_23 ξ L) (hat k ϖ) (B := {.inl true}ᶜ)
    (letIInProof_14 h) (fun v _ => letIInProof_16 h v) (Sum.elim (fun _ => -1) ξ) (by
      rintro (b | e) hvImpl (b' | e') hv' hle
      · obtain rfl : b = false := by simpa using hvImpl
        obtain rfl : b' = false := by simpa using hv'
        exact le_rfl
      · obtain rfl : b = false := by simpa using hvImpl
        exact setoidBound_5 h e'
      · linarith [(h.range e).1, show ξ e ≤ -1 from hle]
      · exact setoidBound_4 h hle) (u := .inl false) (by simp)
  rw [show hat k ϖ ∘ Sum.inl = k from rfl, vleftEqRange_3 hk, ← logEqSubmoduleCard] at hs
  refine hs.trans (add_le_add ?_ le_rfl)
  rw [polynomialEqEvalIdentity_2]
  refine polynomialBoundImpLe G _ fun ⟨v, i⟩ => ?_
  rcases i with a | i
  · exact Or.inr ⟨(v, a), rfl, le_rfl⟩
  · left; simp [dataAt]

private theorem integralIdentityBound_5 (hξ : ∀ e, 0 ≤ ξ e) (hk : BoxStartData k q ϖ) (hL : 0 ≤ L) :
    ϖ / 2 ≤ integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) -
      integralIdentity (surjectiveIffValuation ξ L k ϖ) (univ.image (tendstoGtElimDistinct q)) := by
  have hH : 0 ≤ L + k q 1 := by linarith [(hk.box q).2.2]
  have he := vleftIdentity_5 (inlInr_23 ξ (L + k q 1)) (u := .inl false) (v := .inl true) rfl rfl
    (by rintro ((_ | _) | e) <;> simp [inlInr_23, hξ, hH]) !₂[-ϖ, 0] (by simp [hk.valueNonneg_3, hH])
  rw [vleftEqPow_2 hH, abs_neg, abs_of_nonneg hk.valueNonneg_3, neg_sq] at he
  have h3 : L + k q 1 ≤ √((L + k q 1) ^ 2 + ϖ ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  refine le_trans (by linarith) (sub_le_sub
    (vleftLeIntegralIdentity (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[-ϖ, 0] (inlInr_23 ξ (L + k q 1))) fun
      | none => ⟨_, by simp, inlIdentity_63⟩
      | some v => ⟨tendstoGtElimDistinct q v, by simp, addIdentity_465 hk v⟩)
    (integralIdentityLeVleft (y' := inlInr_23 ξ (L + k q 1)) fun p hp => ?_))
  obtain ⟨v, -, rfl⟩ := mem_image.1 hp
  exact subset_convexHull ℝ _ ⟨v, (addIdentity_465 hk v).symm⟩

private theorem rangeLeIntegralIdentity (hξ : ∀ e, 0 ≤ ξ e ∧ ξ e ≤ Y) (hY : 0 ≤ Y) (hk : BoxStartData k q ϖ) (hL : 0 < L) :
    rangeInProof_19 k - k q 1 - Vleft k * (Y / L) ^ 2 - Vleft k * (ϖ / L) ≤
      integralIdentity (surjectiveIffValuation ξ L k ϖ) ((univ.image fun a => (.inl true, .inl a)) ∪
              ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q))) -
        integralIdentity (surjectiveIffValuation ξ L k ϖ) ({(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q)) := by
  haveI : Nonempty A := ⟨q⟩
  have hϖ := hk.valueNonneg_3
  have hV := vleftNonneg k
  have hq := (hk.box q).2.2
  have hH : 0 < L + k q 1 := by linarith
  obtain ⟨base, hbase⟩ : ∃ b : Bool ⊕ E → EuclideanPlane,
      b = Function.update (inlInr_23 ξ (L + k q 1)) (.inl true) !₂[-ϖ, 0] := ⟨_, rfl⟩
  have ht := vleftBound_4 base (fun a => k a + -k q) (δ := Vleft k) hH hϖ hY (by
      rintro ((_ | _) | e) <;> simp [hbase, inlInr_23, hϖ, hY]
      · linarith
      · constructor <;> linarith [hξ e]) ⟨q, add_neg_cancel _⟩ fun a =>
    ⟨by simp [(hk.box a).2.1, hk.right], by
      rw [← sub_eq_add_neg, ← dist_eq_norm, vleftEqRange]
      exact distBound_47 (Set.finite_range k).isBounded ⟨a, rfl⟩ ⟨q, rfl⟩⟩
  have g1 : Vleft k * (Y / (L + k q 1)) ^ 2 ≤ Vleft k * (Y / L) ^ 2 := by gcongr; linarith
  have g2 : Vleft k * (ϖ / (L + k q 1)) ≤ Vleft k * (ϖ / L) := by gcongr; linarith
  rw [rangeIdentity_64 k (-k q), PiLp.neg_apply] at ht
  refine le_trans (by linarith) (sub_le_sub
    (vleftLeIntegralIdentity (y' := Sum.elim base fun i => !₂[0, L + k q 1] + (k i + -k q)) fun i => ?_)
    (integralIdentityLeVleft (y' := fun o : Option (Bool ⊕ E) => o.elim !₂[0, L + k q 1] base) fun p hp =>
      subset_convexHull ℝ _ ?_))
  · rcases i with ((_ | _) | e) | a
    · exact ⟨tendstoGtElimDistinct q (.inl false), by simp, by simp [addIdentity_465 hk, hbase]⟩
    · exact ⟨(.inl false, .inr 0), by simp, by simp [inlIdentity_63, hbase]⟩
    · exact ⟨tendstoGtElimDistinct q (.inr e), by simp, by simp [addIdentity_465 hk, hbase]⟩
    · refine ⟨(.inl true, .inl a), by simp, ?_⟩
      ext i; fin_cases i <;> simp [surjectiveIffValuation, hat, inlInr_23, hk.right] <;> ring
  · rcases mem_union.1 hp with hp | hp
    · rw [mem_singleton.1 hp, inlIdentity_63]; exact ⟨some (.inl true), by simp [hbase]⟩
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      rw [addIdentity_465 hk]
      rcases v with ((_ | _) | e)
      · exact ⟨some (.inl false), by simp [hbase]⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr e), by simp [hbase]⟩

private theorem polynomialLeEvalIdentity (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) (hk : BoxStartData k q ϖ)
    (hL : 0 < L) :
    G.val (labelledTensor T (inlInr_23 ξ (L + k q 1))) + ϖ / 2 * logInProof_26 T (.inl false) +
        (rangeInProof_19 k - k q 1 - Vleft k * (Y / L) ^ 2 - Vleft k * (ϖ / L)) * logInProof_26 T (.inl true) ≤
      polynomialElimPos G (evalIdentity_2 T) (surjectiveIffValuation ξ L k ϖ) (dataAt (setoidInProof T) {.inl true}ᶜ (setoidInProof T (.inl false))) := by
  haveI := elimCondition_6 h.ne
  letI := mulActionElimCondition h
  obtain ⟨κ, hκ⟩ : ∃ κ : (Bool ⊕ E) × (A ⊕ Fin 2) → Setoid (ElimCondition T), κ = fun p =>
      if p ∈ univ.image (tendstoGtElimDistinct q) then dataAt (setoidInProof T) {.inl true}ᶜ (setoidInProof T (.inl false)) p else ⊤ :=
    ⟨_, rfl⟩
  have hIntermediateFieldEqTop_4 : ∀ v, κ (tendstoGtElimDistinct q v) = setoidInProof T v := fun v => by
    simp only [hκ]; rw [if_pos (mem_image_of_mem _ (mem_univ v))]
    rcases v with ((_ | _) | e) <;> simp [dataAt, tendstoGtElimDistinct, setoidBound_5 h]
  have hMulLeOne_3 : ∀ p ∉ univ.image (tendstoGtElimDistinct q), κ p = ⊤ := fun p hp => by simp only [hκ]; exact if_neg hp
  have hinv : ∀ p, TellCondition Γ (κ p) := fun p => by
    by_cases hp : p ∈ univ.image (tendstoGtElimDistinct q)
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp; rw [hIntermediateFieldEqTop_4]; exact letIInProof_14 h v
    · rw [hMulLeOne_3 p hp]; exact setoidInProof_11
  have hsep : ∀ x x', (∀ p, κ p x x') → x = x' := fun x x' hx => xIdentity_59 fun v => by
    have := hx (tendstoGtElimDistinct q v); rwa [hIntermediateFieldEqTop_4] at this
  have s0 : G.val (labelledTensor T (inlInr_23 ξ (L + k q 1))) ≤ polynomialElimPos G (evalIdentity_2 T) (surjectiveIffValuation ξ L k ϖ) κ := by
    rw [polynomialEqEvalIdentity]
    exact polynomialBoundImpLe G _ fun v => Or.inr ⟨tendstoGtElimDistinct q v, addIdentity_465 hk v, (hIntermediateFieldEqTop_4 v).le⟩
  have s1 := integralIdentityLeSetoid G (surjectiveIffValuation ξ L k ϖ) (letIInProof_4 h) (evalIdentityNeZero h.ne) hinv hsep
    (letIInProof_14 h (.inl false)) (letIInProof_16 h (.inl false)) hMulLeOne_3 (u := tendstoGtElimDistinct q (.inl false))
    (mem_image_of_mem _ (mem_univ _)) (hIntermediateFieldEqTop_4 _).le {(.inl false, .inr 0)}
  have s2 := integralIdentityLeSetoid G (surjectiveIffValuation ξ L k ϖ) (letIInProof_4 h) (evalIdentityNeZero h.ne)
    (TellCondition.setoidInProof_8 hinv (letIInProof_14 h (.inl false)) {(.inl false, .inr 0)})
    (fun x x' hx => hsep x x' fun p =>
      setoidBound_3 κ {(.inl false, .inr 0)} (setoidInProof T (.inl false)) p (hx p))
    (letIInProof_14 h (.inl true)) (letIInProof_16 h (.inl true))
    (S := {(.inl false, .inr 0)} ∪ univ.image (tendstoGtElimDistinct q))
    (fun p hp => by
      rw [setoidIdentity_3 _ _ fun h' => hp (mem_union_left _ h')]
      exact hMulLeOne_3 p fun h' => hp (mem_union_right _ h'))
    (u := tendstoGtElimDistinct q (.inl true)) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by rw [setoidIdentity_3 _ _ (by simp [tendstoGtElimDistinct])]; exact (hIntermediateFieldEqTop_4 _).le)
    (univ.image fun a => (.inl true, .inl a))
  have c1 := integralIdentityBound_5 (fun e => (h.range e).1) hk hL.le
  have c2 := rangeLeIntegralIdentity h.range h.valueNonneg_42 hk hL
  rw [← logEqSubmoduleCard] at s1 s2
  have m1 := mul_le_mul_of_nonneg_right c1 (logNonneg_9 T (.inl false))
  have prodEqMul := mul_le_mul_of_nonneg_right c2 (logNonneg_9 T (.inl true))
  refine le_trans (by linarith)
    (s2.trans (inrLe G _ _ fun p => sLeSetoid (sLeSetoid ?_ fun h' => ?_) fun h' => ?_))
  · simp only [hκ]; split_ifs; exacts [le_rfl, le_top]
  · rw [mem_singleton.1 h']; simp [dataAt]
  · obtain ⟨a, -, rfl⟩ := mem_image.1 h'; exact le_rfl

theorem polynomialBound_8 (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) (hk : BoxStartData k q ϖ) (hL : 0 < L) :
    G.val (labelledTensor T (inlInr_23 ξ (L + k q 1))) + rangeInProof_18 k * logInProof_26 T (.inl false) +
        (rangeInProof_19 k - k q 1 - Vleft k * (Y / L) ^ 2 - Vleft k * (ϖ / L)) * logInProof_26 T (.inl true) ≤
      G.val (labelledTensor (subalgebraInProof_23 T A) fun p => inlInr_23 ξ L p.1 + k p.2) := by
  linarith [evalIdentityLePolynomial h G hk (L := L), polynomialLeEvalIdentity h G hk hL]

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
