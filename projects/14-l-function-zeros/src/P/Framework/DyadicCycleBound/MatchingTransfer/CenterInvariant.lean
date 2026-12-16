module

public import P.Framework.DyadicCycleBound.MatchingTransfer.ArithmeticAction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J}

namespace submoduleMatrix_23
variable (C : submoduleMatrix_23 π)
def fderivIdentityInl (p : J × Bool) : J × Bool := (C.σ p.2 p.1, p.2)
abbrev InlCondition := {p : J × Bool // ¬ C.toPArithmeticAction p.2 p.1}
lemma iffExtIffConjIdentity (p : J × Bool) : C.fderivIdentityInl p = p ↔ C.σ p.2 p.1 = p.1 := by
  simp [fderivIdentityInl, Prod.ext_iff]
lemma pIdentity_14 (p : J × Bool) : C.fderivIdentityInl (C.fderivIdentityInl p) = p := by
  simp [fderivIdentityInl, C.inv]
lemma conjIdentity (p : J × Bool) : C.fderivIdentityInl (C.fderivIdentityInl p) = p ∧ (C.fderivIdentityInl p = p → ¬ C.toPArithmeticAction p.2 p.1) ∧
    (C.fderivIdentityInl p ≠ p → (¬ C.toPArithmeticAction (C.fderivIdentityInl p).2 (C.fderivIdentityInl p).1 ↔ ¬ ¬ C.toPArithmeticAction p.2 p.1)) := by
  exact ⟨C.pIdentity_14 p, fun e r => C.yDistinct r ((C.iffExtIffConjIdentity p).1 e),
    fun n => not_congr (C.iffAevalIffYDistinct (mt (C.iffExtIffConjIdentity p).2 n))⟩
def rep (p : J × Bool) : C.InlCondition :=
  if h : C.toPArithmeticAction p.2 p.1 then ⟨C.fderivIdentityInl p, fun t => (C.iffAevalIffYDistinct (C.yDistinct h)).1 t h⟩ else ⟨p, h⟩
lemma repEqR (r : C.InlCondition) : C.rep r.1 = r := by
  simp [rep, r.2]
lemma repIdentity_7 (p : J × Bool) : C.rep (C.fderivIdentityInl p) = C.rep p := by
  by_cases e : C.fderivIdentityInl p = p
  · rw [e]
  have t := C.iffAevalIffYDistinct (mt (C.iffExtIffConjIdentity p).2 e)
  unfold rep
  by_cases r : C.toPArithmeticAction p.2 p.1 <;> simp_all [submoduleMatrix_23.fderivIdentityInl, C.inv]
lemma repIdentity_11 (p : J × Bool) : (C.rep p).1 = p ∨ (C.rep p).1 = C.fderivIdentityInl p := by
  unfold rep; split_ifs <;> simp

lemma iccEqRange {V : Type} [Fintype V] (G : (J × Bool → V) → submoduleInProof_3) :
    ∑ m : J × Bool → V, adjoinEqTop (∀ p, m p = m (C.fderivIdentityInl p)) * G m =
      ∑ μ : C.InlCondition → V, G fun p => μ (C.rep p) := by
  refine (Fintype.sum_of_injective (fun μ p => μ (C.rep p)) (fun μ ν e => funext fun r => by
    simpa [C.repEqR] using congrFun e r.1) _ _ (fun m hm => ?_) fun μ => by simp [C.repIdentity_7]).symm
  rw [valueEqZero_9 fun hs => hm ⟨fun r => m r.1, funext fun p => ?_⟩, zero_mul]
  rcases C.repIdentity_11 p with e | e <;> simp [e, ← hs]
end submoduleMatrix_23

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)
  (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (submoduleInProof_75 R w ⊕ Bool × L → F) → submoduleInProof_3) (c : J → Option (Bool × Fin τ) → F)

def inlGt (x : J × Bool × L → F) (y : (J × submoduleInProof_25 R) × BtImpl R τ w → F) : submoduleInProof_3 :=
  ∏ j, argInProof_2 e₁ e₂ e₃ A (Fintype.equivFin J j)
    (Sum.elim (Sum.elim (c j) fun p => x (j, p)) fun p => y ((j, p.1), p.2))
def matrixInProof_73 (x : J × Bool × L → F) (v : J × L → F) (p : J × Bool) (q : Bool × L) : F :=
  if q.1 = p.2 then x (p.1, q) else v (p.1, q.2)
def submoduleMatrix_23.idealInProof (C : submoduleMatrix_23 π) (m : J × Bool → submoduleInProof_75 R w → F) : (J × submoduleInProof_25 R) × BtImpl R τ w → F :=
  cardLeN e₁ e₂ e₃ c (C.u k) fun j q => m (j, q.1) q.2
def submoduleMatrix_23.mvPolynomialEqAeval (C : submoduleMatrix_23 π) (X : J × Bool → Bool × L → F) (r : J × Bool) (μ : submoduleInProof_75 R w → F) : submoduleInProof_3 :=
  if C.fderivIdentityInl r = r then adjoinEqTop (μ = 0 ∧ ∀ i, X r (false, i) = X r (true, i))
  else ∏ b, A b (Sum.elim μ (X (cond b (C.fderivIdentityInl r) r)))

def ElimCondition_5 : Prop := ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → ∀ j i, a j = 0 → θ (j, i) = 0

variable {A c}
lemma inrEqZero_8 (h2 : ElimCondition_5 A) {g g' m x} (h : existsNumberFieldMvPolynomial A g g' m x ≠ 0) (j i) (t : m (.inl j) ≠ 1) :
    m (.inr (j, i)) = 0 := by
  have t0 := (aIdentity_3 _).resolve_right t
  unfold existsNumberFieldMvPolynomial at h
  split_ifs at h
  iterate 2 exact h2 _ (m ∘ Sum.inl) (m ∘ Sum.inr) x (by rwa [Sum.elim_comp_inl_inr]) j i t0
  rw [(prodIdentityIndep h).1]; rfl

lemma submoduleConditionIff (hk : card J ≤ 2 ^ k) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) (y : (J × submoduleInProof_25 R) × BtImpl R τ w → F)
    (m : J → Bool × submoduleInProof_75 R w → F) :
    (∀ j, SubmoduleCondition_50 e₁ e₂ e₃ (Fintype.equivFin J j) (c j) (fun p => y ((j, p.1), p.2))
      (C.u k j) (m j)) ↔ y = cardLeN e₁ e₂ e₃ c (C.u k) m := by
  refine ⟨fun H => funext fun p => (H p.1.1).1 (p.1.2, p.2), ?_⟩
  rintro rfl j
  refine ⟨fun _ => rfl, ?_, fun t p => ?_⟩
  · simpa [funext (C.condIdentity hk j _)] using (C.lab C.a).2 rfl (π⁻¹ j)
  · have : π⁻¹ j = j := Equiv.Perm.inv_eq_iff_eq.2 (h.idle j t).symm
    simp [submoduleMatrix_23.u, this]

theorem centerInvariant (hk : card J ≤ 2 ^ k) (h2 : ElimCondition_5 A) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) (x y) :
    inlGt e₁ e₂ e₃ A c x y * PrImpl y = ∑ v, ∑ m : J × Bool → submoduleInProof_75 R w → F, adjoinEqTop (∀ p, m p = m (C.fderivIdentityInl p)) *
      (adjoinEqTop (y = C.idealInProof e₁ e₂ e₃ c m) *
        ∏ p, existsNumberFieldMvPolynomial A (adjoinEqTop (C.toPArithmeticAction p.2 p.1)) (adjoinEqTop (C.toPArithmeticAction p.2 (C.σ p.2 p.1))) (m p) (matrixInProof_73 x v p)) := by
  simp only [inlGt, argInProof_2, Fintype.prod_sum, Finset.sum_mul]
  rw [Fintype.sum_eq_single (C.u k), ← sumIdentity_10]
  · refine Fintype.sum_congr _ _ fun v => ?_
    rw [sumEquivEquivGt]
    refine Fintype.sum_congr _ _ fun m => ?_
    simp only [existsIdealMvPolynomial, prod_mul_distrib, prodIdentity, Sum.elim_inl, Sum.elim_inr, C.condIdentity_2 hk,
      Bool.cond_true, Bool.cond_false, Fintype.prod_prod_type, matrixInProof_73, submoduleMatrix_23.idealInProof]
    rw [propextExactsEq (submoduleConditionIff e₁ e₂ e₃ hk h C y _),
      mul_comm (adjoinEqTop (∀ p : J × Bool, m p = m (C.fderivIdentityInl p)))]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
    rw [prodIdentityIndep (left_ne_zero_of_mul z), inlIdentityRecEq e₁ e₂ e₃ hk h C _ fun s j i l t => inrEqZero_8 h2
      (prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul z) j (mem_univ _)) s
        (mem_univ _)) i l t]
    exact propextExactsEq ⟨fun H p => funext fun q => H p.2 p.1 q, fun H s j q => congrFun (H (j, s)) q⟩
  · intro U hU
    refine Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun M _ => ?_
    by_contra n
    have ok := fun j => prodIdentityIndep (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul n) j (mem_univ j)))
    have hy : y = cardLeN e₁ e₂ e₃ c U M := funext fun p => (ok p.1.1).1 (p.1.2, p.2)
    exact hU (uIdentity_7 e₁ e₂ e₃ h C (fun j => (ok j).2.1) (fun j => (ok j).2.2)
      (hy ▸ right_ne_zero_of_mul n))

lemma repEqInlCondition (C : submoduleMatrix_23 π) (μ : C.InlCondition → submoduleInProof_75 R w → F) (X : J × Bool → Bool × L → F) :
    ∏ p : J × Bool, existsNumberFieldMvPolynomial A (adjoinEqTop (C.toPArithmeticAction p.2 p.1)) (adjoinEqTop (C.toPArithmeticAction p.2 (C.σ p.2 p.1))) (μ (C.rep p)) (X p) =
      ∏ r : C.InlCondition, C.mvPolynomialEqAeval A X r (μ r) := by
  rw [prod_pair C.conjIdentity]
  refine Finset.prod_congr (by ext; simp) fun r _ => ?_
  rw [C.repIdentity_7, C.repEqR]
  have z : (0 : F) ≠ 1 := by decide
  by_cases e : C.fderivIdentityInl r.1 = r.1
  · simp [existsNumberFieldMvPolynomial, submoduleMatrix_23.mvPolynomialEqAeval, e, (C.iffExtIffConjIdentity _).1 e, r.2, z, funext_iff]
  · have e' : C.σ r.1.2 r.1.1 ≠ r.1.1 := mt (C.iffExtIffConjIdentity _).2 e
    simp [existsNumberFieldMvPolynomial, submoduleMatrix_23.mvPolynomialEqAeval, submoduleMatrix_23.fderivIdentityInl, e', r.2, z, C.iffAevalIffYDistinct e', C.inv, Prod.ext_iff, mul_comm]

theorem idealGtRep (hk : card J ≤ 2 ^ k) (h2 : ElimCondition_5 A) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) (x)
    (G : ((J × submoduleInProof_25 R) × BtImpl R τ w → F) → submoduleInProof_3) : ∑ y, G y * (inlGt e₁ e₂ e₃ A c x y * PrImpl y) =
      ∑ v, ∑ μ : C.InlCondition → submoduleInProof_75 R w → F, G (C.idealInProof e₁ e₂ e₃ c fun p => μ (C.rep p)) *
        ∏ r : C.InlCondition, C.mvPolynomialEqAeval A (matrixInProof_73 x v) r (μ r) := by
  simp only [centerInvariant e₁ e₂ e₃ hk h2 h C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun v => ?_
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (adjoinEqTop (_ = _)), sumIdentity_4]
  simp only [mul_left_comm (G _), C.iccEqRange, repEqInlCondition]

lemma idealIdentity_22 (hk : card J ≤ 2 ^ k) (h2 : ElimCondition_5 A) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) {x y}
    (n : inlGt e₁ e₂ e₃ A c x y * PrImpl y ≠ 0) :
    ∃ m : J × Bool → submoduleInProof_75 R w → F, (∀ p, m p = m (C.fderivIdentityInl p)) ∧ y = C.idealInProof e₁ e₂ e₃ c m := by
  rw [centerInvariant e₁ e₂ e₃ hk h2 h C] at n
  obtain ⟨v, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨m, -, n⟩ := exists_ne_zero_of_sum_ne_zero n
  exact ⟨m, prodIdentityIndep (left_ne_zero_of_mul n), prodIdentityIndep (left_ne_zero_of_mul (right_ne_zero_of_mul n))⟩

lemma submoduleEqMatrix_4 (C : submoduleMatrix_23 π) (x : J × Bool × L → F) :
    (adjoinEqTop (∀ y i, x (y, false, i) = x (π y, true, i)) : submoduleInProof_3) =
      ∑ v, adjoinEqTop (∀ p i, matrixInProof_73 x v p (false, i) = matrixInProof_73 x v (C.fderivIdentityInl p) (true, i)) := by
  refine (sumIdentity_19 (fun v H y i => ?_) fun H => ⟨fun q => x (C.σ false q.1, false, q.2),
    ?_, fun v H' => funext fun q => ?_⟩).symm
  · simpa [matrixInProof_73, submoduleMatrix_23.fderivIdentityInl, C.comp] using (H (y, false) i).trans (H (C.σ false y, true) i)
  · rintro ⟨y, _ | _⟩ i <;> simp [matrixInProof_73, submoduleMatrix_23.fderivIdentityInl, C.inv, H, ← C.comp]
  · simpa [matrixInProof_73, submoduleMatrix_23.fderivIdentityInl, C.inv] using (H' (C.σ false q.1, false) q.2).symm

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
