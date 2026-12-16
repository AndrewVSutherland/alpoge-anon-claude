module
public import P.Framework.DyadicCycleBound.EqualityGadgets.EvalDistinctEqComapSubmodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace mvPowerSeries_6

def SubmoduleParSubalgebraMatrixBindData (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => condInProof_2 v b = condInProof_2 v' b
def MaskCondition {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', SubmoduleParSubalgebraMatrixBindData ch v v' → d v e = d v' e

structure MaskedFourVertexModel (St E intermediateFieldInProof_6 Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → intermediateFieldInProof_6 → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace MaskedFourVertexModel
variable {St subgroupInProof_42 E intermediateFieldInProof_6 Y Bl subalgebraInProof_5 ι : Type} [Fintype E] [Fintype Bl] [Fintype intermediateFieldInProof_6] (S : MaskedFourVertexModel St E intermediateFieldInProof_6 Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : submoduleInProof_3 :=
  ∑ d : Fin 4 → E → F, adjoinEqTop (MaskCondition (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def IsAlgebraicSubringCondition (Q : intermediateFieldInProof_6 → ℕ → Prop) (st : Bl → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def matrixNeNatAbs [Fintype St] (i : ℕ) (Q : intermediateFieldInProof_6 → ℕ → Prop) (x : Bl → Fin 4 → Y → F) : submoduleInProof_3 :=
  ∑ st : Bl → St, adjoinEqTop (S.IsAlgebraicSubringCondition Q st) * ∏ b, S.term i (st b) (x b)
def maskSubmodule (st : Bl → St) (ch : Option Bool) (p : Bl × E) : F := S.mask (st p.1) ch p.2
def trdegEqCardinal (i : ℕ) (v : Fin 4) (st : Bl → St) (x : Bl → Y → F) (d : Bl × E → F) : submoduleInProof_3 :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma maskSubmoduleEqMask (st : Bl → St) (ch) : wt (S.maskSubmodule st ch) = ∑ b, wt (S.mask (st b) ch) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rfl

lemma termMaskSubmodule (i : ℕ) (st : Bl → St) (x : Bl → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → Bl × E → F, adjoinEqTop (MaskCondition (S.maskSubmodule st) d) * ∏ v, S.trdegEqCardinal i v st (x · v) (d v) := by
  let eqv : (Bl → Fin 4 → E → F) ≃ (Fin 4 → Bl × E → F) :=
    { toFun := fun D v p => D p.1 v p.2, invFun := fun d b v e => d v (b, e),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  simp only [term]
  rw [← sumIdentity_8 (X := fun _ : Bl => Fin 4 → E → F)
    (fun b d => adjoinEqTop (MaskCondition (S.mask (st b)) d) * ∏ v, mono i (S.τ v (st b) (x b v) (d v)))]
  refine Fintype.sum_equiv eqv _ _ fun D => ?_
  rw [prod_mul_distrib, prodIdentity, Finset.prod_comm]
  congr 1
  exact propextExactsEq ⟨fun h ch p hm v v' hl => h p.1 ch p.2 hm v v' hl, fun h b ch e hm v v' hl => h ch (b, e) hm v v' hl⟩

def encodeBound_2 (enc : St → subgroupInProof_42) (dec : subgroupInProof_42 → St) : MaskedFourVertexModel subgroupInProof_42 E intermediateFieldInProof_6 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

private lemma encodeBoundEqEnc {enc : St → subgroupInProof_42} {dec : subgroupInProof_42 → St} (i : ℕ) (c : subgroupInProof_42) (x : Fin 4 → Y → F) :
    (S.encodeBound_2 enc dec).term i c x = if enc (dec c) = c then S.term i (dec c) x else 0 := by
  unfold term encodeBound_2
  split_ifs with h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, monoEqZero, Fin.prod_univ_four, mul_zero, Finset.sum_const_zero]

lemma encodeBoundIdentity [Fintype St] [Fintype subgroupInProof_42] {enc : St → subgroupInProof_42} {dec : subgroupInProof_42 → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : Bl → Fin 4 → Y → F) : (S.encodeBound_2 enc dec).matrixNeNatAbs i Q x = S.matrixNeNatAbs i Q x := by
  have hinj : Function.Injective fun st : Bl → St => enc ∘ st := fun a b e =>
    funext fun b' => by simpa [h] using congrArg (fun f => dec (f b')) e
  refine (Fintype.sum_of_injective _ hinj _ _ (fun st' hst => ?_) fun st => ?_).symm
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (st' b)) ≠ st' b := by
      by_contra hc
      exact hst ⟨dec ∘ st', funext fun b => not_not.1 fun hb => hc ⟨b, hb⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp only [encodeBoundEqEnc, hb, ↓reduceIte]), mul_zero]
  · simp only [encodeBoundEqEnc]
    simp only [IsAlgebraicSubringCondition, encodeBound_2, Function.comp_apply, h, ↓reduceIte]

def signType_3 (S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y) (v : Fin 4) (y : subalgebraInProof_5 ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure IntermediateFieldValMaskMaskData (S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, SubmoduleMonoCondition V i (evalDistinctEqComapSubmodule fun c => S.mask c ch)
  flag : SubmoduleMonoCondition V i (evalDistinctEqComapSubmodule S.flag)
  τ : ∀ v, SubmoduleMonoCondition V i (S.signType_3 v)

lemma finrankEqValuationIdentity [Fintype subalgebraInProof_5] [Fintype Y] (S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y) {a R : ℕ} (h1 : card subalgebraInProof_5 + card intermediateFieldInProof_6 ≤ a)
    (h2 : card subalgebraInProof_5 + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.SrcCompatAevalIffTgtData i φ → S.IntermediateFieldValMaskMaskData V i := by
  let T : Option Bool ⊕ Unit ⊕ Fin 4 → FinSignTypeAttributeData :=
    Sum.elim (fun ch => { κ := subalgebraInProof_5 ⊕ E, ψ := evalDistinctEqComapSubmodule fun c => S.mask c ch })
      (Sum.elim (fun _ => { κ := subalgebraInProof_5 ⊕ intermediateFieldInProof_6, ψ := evalDistinctEqComapSubmodule S.flag }) fun v => { κ := subalgebraInProof_5 ⊕ Y ⊕ E, ψ := S.signType_3 v })
  have ha : ∀ m, card (T m).κ ≤ a := by
    rintro (ch | _ | v)
    · show card (subalgebraInProof_5 ⊕ E) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (subalgebraInProof_5 ⊕ intermediateFieldInProof_6) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (subalgebraInProof_5 ⊕ Y ⊕ E) ≤ a
      simp only [Fintype.card_sum]
      omega
  have hR' : ∀ m y, |((T m).ψ y).2| ≤ R := by
    rintro (ch | _ | v) y
    · have h0 : ((T (.inl ch)).ψ y).2 = 0 := valueEqZero_251 _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · have h0 : ((T (.inr (.inl ()))).ψ y).2 = 0 := valueEqZero_251 _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · exact hR _ _ _ _
  obtain ⟨φ, hφ, hc⟩ := existsCardIntermediateField (by simp) T ha hR'
  exact ⟨φ, hφ, fun V i hV => ⟨fun ch => hc V i hV (.inl ch), hc V i hV (.inr (.inl ())), fun v => hc V i hV (.inr (.inr v))⟩⟩

section maskInProof
variable [V : Val] {S : MaskedFourVertexModel (subalgebraInProof_5 → F) E intermediateFieldInProof_6 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → Bl → subalgebraInProof_5 → F}

lemma submoduleGt_22 (hS : S.IntermediateFieldValMaskMaskData V i) (hc : ∀ b k, CompCondition (cd · b k)) (Q : intermediateFieldInProof_6 → ℕ → Prop) :
    submoduleInProof_14 (5000 * (card intermediateFieldInProof_6 + 1) * (card Bl + 1)) fun x => adjoinEqTop (S.IsAlgebraicSubringCondition Q (cd x)) := by
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleGtElim (s := card intermediateFieldInProof_6 * (4000 * (card Bl + 1))) hS.flag hc
    (submoduleGt fun k => submoduleGt_17 (a := fun z b => z (.inr (b, k))) (fun b => CompCondition.existsArithmeticAbelianHeights _) (Q k))) fun x => rfl) ?_
  simp only [Fintype.card_prod]
  nlinarith

lemma submoduleGt_34 (hS : S.IntermediateFieldValMaskMaskData V i) (hc : ∀ b k, CompCondition (cd · b k)) (v : Fin 4) {y : (ι → F) → Bl → Y → F}
    (hy : ∀ b k, CompCondition (y · b k)) {d : (ι → F) → Bl × E → F} (hd : ∀ p, CompCondition (d · p)) :
    submoduleInProof_14 (card Bl) fun x => S.trdegEqCardinal i v (cd x) (y x) (d x) := by
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleGtProd fun b => hS.τ v _
    (g := fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> first | exact hc b k | exact hy b k | exact hd (b, k)))
    fun x => rfl) (by simp)

lemma submoduleGtMaskSubmodule (hS : S.IntermediateFieldValMaskMaskData V i) (hc : ∀ b k, CompCondition (cd · b k)) {d : (ι → F) → Fin 4 → Bl × E → F}
    (hd : ∀ v p, CompCondition (d · v p)) : submoduleInProof_14 (3 * card Bl + 51 * card (Bl × E)) fun x => adjoinEqTop (MaskCondition (S.maskSubmodule (cd x)) (d x)) := by
  have H : ∀ ch : Option Bool, submoduleInProof_14 (card (Bl × E) + (card Bl + card (Bl × E) * (4 * (4 * 1)))) fun x =>
      adjoinEqTop (∀ (p : Bl × E) (v v' : Fin 4), S.mask (cd x p.1) ch p.2 = 1 → SubmoduleParSubalgebraMatrixBindData ch v v' → d x v p = d x v' p) :=
    fun ch => submoduleGtElim (hS.mask ch) hc (submoduleGt fun p => submoduleGt fun v => submoduleGt fun v' =>
      submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (Sum.inr p)) ((hd v p).supportEqAlgebraMap Sum.inl) ((hd v' p).supportEqAlgebraMap Sum.inl)
        fun a b c => a = 1 → SubmoduleParSubalgebraMatrixBindData ch v v' → b = c)
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleGt H) fun x => propextExactsEq ?_) ?_
  · exact ⟨fun h ch p v v' hm hl => h ch p hm v v' hl, fun h ch p hm v v' hl => h ch p v v' hm hl⟩
  · simp only [Fintype.card_option, Fintype.card_bool]
    omega

lemma submoduleGt_23 [Fintype subalgebraInProof_5] (hS : S.IntermediateFieldValMaskMaskData V i) (Q : intermediateFieldInProof_6 → ℕ → Prop) {y : (ι → F) → Bl → Fin 4 → Y → F}
    (hy : ∀ b v k, CompCondition (y · b v k)) : submoduleInProof_14 (card (Bl × subalgebraInProof_5) + 5000 * (card intermediateFieldInProof_6 + 2) * (card Bl + 1) + 55 * card (Bl × E))
      fun x => S.matrixNeNatAbs i Q (y x) := by
  have inner := (submoduleGtMaskSubmodule hS (cd := fun (z : (ι ⊕ Bl × subalgebraInProof_5) ⊕ Fin 4 × Bl × E → F) b k => z (.inl (.inr (b, k))))
    (fun b k => CompCondition.existsArithmeticAbelianHeights _) (d := fun z v p => z (.inr (v, p))) fun v p => CompCondition.existsArithmeticAbelianHeights _).mul
    (submoduleGtProd fun v => submoduleGt_34 hS (fun b k => CompCondition.existsArithmeticAbelianHeights (Sum.inl (Sum.inr (b, k)))) v
      (y := fun z b k => y (fun j => z (.inl (.inl j))) b v k) (fun b k => (hy b v k).supportEqAlgebraMap _)
      (d := fun z p => z (.inr (v, p))) fun p => CompCondition.existsArithmeticAbelianHeights _)
  have top := submoduleCard ((submoduleGt_22 hS (cd := fun (z : ι ⊕ Bl × subalgebraInProof_5 → F) b k => z (.inr (b, k))) (fun b k => CompCondition.existsArithmeticAbelianHeights _) Q).mul
    (submoduleCard inner))
  refine submoduleInProof_27 (submoduleInProof_40 top fun x => ?_) ?_
  · simp only [matrixNeNatAbs, termMaskSubmodule]
    refine (Fintype.sum_equiv (Equiv.curry Bl subalgebraInProof_5 F) _ _ fun u => ?_).symm
    congr 1
    exact Fintype.sum_equiv (Equiv.curry (Fin 4) (Bl × E) F) _ _ fun u => rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
end maskInProof
end MaskedFourVertexModel
end mvPowerSeries_6
end
end ArithmeticProofFramework.DyadicCycleBound
