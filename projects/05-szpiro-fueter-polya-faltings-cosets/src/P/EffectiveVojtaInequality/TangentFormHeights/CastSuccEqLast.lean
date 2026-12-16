import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights
open Height

namespace NumberFieldIsLeftCondition

variable {κ τ F : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Field F]

theorem aIdentity_150 {α : Type} [Fintype α] (a : α) : ∃ (q : ℕ) (s : Fin (q + 1) ≃ α), s 0 = a := by
  have hc : Fintype.card α = Fintype.card α - 1 + 1 := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    omega
  let e : Fin (Fintype.card α - 1 + 1) ≃ α := (finCongr hc.symm).trans (Fintype.equivFin α).symm
  exact ⟨Fintype.card α - 1, (Equiv.swap 0 (e.symm a)).trans e, by simp⟩

theorem univEqInr (D : Finset (κ ⊕ τ)) (f : κ ⊕ τ → F) :
    ∑ s ∈ Finset.univ.filter (fun s => s ∉ D ∧ Sum.isLeft s = false), f s =
      ∑ t : {t : τ // Sum.inr t ∉ D}, f (Sum.inr t.1) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Sum.isLeft_inl, Sum.isLeft_inr, Bool.true_eq_false, and_false, and_true, ite_false,
    Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

variable {c : κ → F} {z : τ → F} {n : ℕ} {v : κ ⊕ τ → κ ⊕ τ → F}

theorem inrIdentity_46 (isLeftInProof_7 : DualUnivCondition) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (hvImpl : S.Dual v) (t : τ) :
    z t = ∑ a : {t : τ // Sum.inr t ∉ S.D}, z a * v (Sum.inr a) (Sum.inr t) := by
  have h := (isLeftInProof_7 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v hvImpl).2 (Sum.inr t) rfl
  rw [univEqInr] at h
  simpa using h

theorem inrEqZero_16 (isLeftInProof_7 : DualUnivCondition) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (hvImpl : S.Dual v)
    (a : {t : τ // Sum.inr t ∉ S.D}) (k : κ) : v (Sum.inr a) (Sum.inl k) = 0 :=
  (isLeftInProof_7 (κ ⊕ τ) F Sum.isLeft (Sum.elim c z) n S v hvImpl).1 _ a.2 rfl _ rfl

theorem valueNeZero_465 (isLeftInProof_7 : DualUnivCondition) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (hvImpl : S.Dual v)
    (hz : z ≠ 0) : ∃ a : {t : τ // Sum.inr t ∉ S.D}, z a ≠ 0 := by
  by_contra h
  push Not at h
  apply hz
  funext t
  rw [inrIdentity_46 isLeftInProof_7 S hvImpl t]
  simp [h]

theorem inrIdentity_53 (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (hvImpl : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (a b : Fin (q + 1)) :
    v (Sum.inr (s a)) (Sum.inr (s b)) = if a = b then 1 else 0 := by
  rw [(hvImpl _ (s a).2).1 _ (s b).2]
  simp [Subtype.ext_iff.symm, s.injective.eq_iff]

theorem linearIndependentCons_4 (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (hvImpl : S.Dual v) {q : ℕ}
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (h0 : z (s 0) ≠ 0) :
    LinearIndependent F (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have logHeightLeFinrank : ∀ b, g 0 * z (s b) + ∑ j : Fin q, g j.succ * (if j.succ = b then 1 else 0) = 0 := by
    intro b
    have h := congrFun hg (s b)
    simpa [Fin.sum_univ_succ, inrIdentity_53 S hvImpl s] using h
  have hg0 : g 0 = 0 := by
    have h := logHeightLeFinrank 0
    simp only [Fin.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right h0
  intro i
  refine Fin.cases hg0 (fun k => ?_) i
  have h := logHeightLeFinrank k.succ
  simpa [hg0, Fin.succ_inj] using h

variable {D : Finset (κ ⊕ τ)} {q : ℕ}

def cardLead (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) :
    {l // l ∉ D} ≃ {k : κ // Sum.inl k ∉ D} ⊕ Fin (q + 1) :=
  Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _) s.symm)

def castSuccEqLast (D : Finset (κ ⊕ τ)) (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (l : {l // l ∉ D}) : κ ⊕ τ :=
  Sum.elim (fun k => Sum.inl k.1) (fun a => Sum.inr (I a)) (cardLead D s l)

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem cardLeadEqInl_2 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (k : {k : κ // Sum.inl k ∉ D}) :
    ((cardLead D s).symm (Sum.inl k)).1 = Sum.inl k.1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem cardLeadEqInr_2 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (a : Fin (q + 1)) :
    ((cardLead D s).symm (Sum.inr a)).1 = Sum.inr (s a).1 := rfl

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem cardLeadEqInl (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ)
    (k : {k : κ // Sum.inl k ∉ D}) : castSuccEqLast D s I ((cardLead D s).symm (Sum.inl k)) = Sum.inl k.1 := by
  simp [castSuccEqLast]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem cardLeadEqInr (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) (a : Fin (q + 1)) :
    castSuccEqLast D s I ((cardLead D s).symm (Sum.inr a)) = Sum.inr (I a) := by
  simp [castSuccEqLast]

omit [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
theorem isLeftIdentity_7 (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I : Fin (q + 1) → τ) :
    Sum.isLeft ∘ castSuccEqLast D s I = Sum.isLeft ∘ Subtype.val := by
  funext l
  obtain ⟨l | l, h⟩ := l <;> rfl

theorem matrixIdentity_1222 (isLeftInProof_7 : DualUnivCondition) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (hvImpl : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (castSuccEqLast S.D s I b)).det =
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  rw [← Matrix.det_submatrix_equiv_self (cardLead S.D s).symm]
  set M := (Matrix.of fun a b : {l // l ∉ S.D} => v a.1 (castSuccEqLast S.D s I b)).submatrix
    (cardLead S.D s).symm (cardLead S.D s).symm with hM
  have hMatrixGtElim : M = Matrix.fromBlocks 1 M.toBlocks₁₂ 0
      (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))) := by
    ext (i | i) (j | j)
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, cardLeadEqInl_2, cardLeadEqInl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      rw [(hvImpl _ i.2).1 _ j.2]
      simp [Subtype.ext_iff]
    · rfl
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, cardLeadEqInr_2, cardLeadEqInl,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact inrEqZero_16 isLeftInProof_7 S hvImpl (s i) j
    · simp only [hM, Matrix.submatrix_apply, Matrix.of_apply, cardLeadEqInr_2, cardLeadEqInr,
        Matrix.fromBlocks_apply₂₂]
  rw [hMatrixGtElim, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

open Classical in
theorem inrEqProd (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ D}) (I J : Fin (q + 1) → τ) (Λ : Set τ) :
    (∏ b : {l // l ∉ D}, if castSuccEqLast D s I b ∈ Sum.inr '' Λ then
        Sum.elim c z (castSuccEqLast D s J b) / Sum.elim c z (castSuccEqLast D s I b) else 1) =
      ∏ b : Fin (q + 1), if I b ∈ Λ then z (J b) / z (I b) else 1 := by
  rw [← (cardLead D s).symm.prod_comp, Fintype.prod_sum_type]
  simp [cardLeadEqInl, cardLeadEqInr]

theorem detEqMatrix_15 (isLeftInProof_7 : DualUnivCondition) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (hvImpl : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (I : Fin (q + 1) → τ) :
    (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr : Fin (q + 1) → τ → F) a
        (I b)).det = z (s 0) * (Matrix.of fun a b : Fin (q + 1) => v (Sum.inr (s a)) (Sum.inr (I b))).det := by
  set A : Matrix (Fin (q + 1)) (Fin (q + 1)) F :=
    Matrix.of (Fin.cons (fun b => z (s b)) fun j b => if j.succ = b then 1 else 0) with hA
  have hmul : (Matrix.of fun a b => (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr :
      Fin (q + 1) → τ → F) a (I b)) = A * Matrix.of fun a b => v (Sum.inr (s a)) (Sum.inr (I b)) := by
    ext a b
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [hA, Matrix.of_apply, Fin.cons_zero]
      rw [inrIdentity_46 isLeftInProof_7 S hvImpl (I b)]
      exact (s.sum_comp fun a => z a * v (Sum.inr a) (Sum.inr (I b))).symm
    · simp [hA]
  have hdetImpl : A.det = z (s 0) := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_succ, hA]
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ k => simp [hA, (show j < k.succ from hij).ne']
  rw [hmul, Matrix.det_mul, hdetImpl]

theorem matrixIdentity_966 (isLeftInProof_7 : DualUnivCondition) (S : MvPolynomialSmallAevalIsLeftData Sum.isLeft (Sum.elim c z) n) (hvImpl : S.Dual v)
    (s : Fin (q + 1) ≃ {t : τ // Sum.inr t ∉ S.D}) (Λ : Set τ) (I J : Fin (q + 1) → τ) :
    matrixInProof_80 Λ z (Fin.cons z fun j : Fin q => v (.inr (s j.succ)) ∘ .inr) I J =
      z (s 0) * matrixInProof_80 (Sum.inr '' Λ) (Sum.elim c z) (fun l : {l // l ∉ S.D} => v l.1)
        (castSuccEqLast S.D s I) (castSuccEqLast S.D s J) := by
  unfold matrixInProof_80
  rw [matrixIdentity_1222 isLeftInProof_7 S hvImpl s I, inrEqProd s I J Λ, detEqMatrix_15 isLeftInProof_7 S hvImpl s I, mul_assoc]

end NumberFieldIsLeftCondition

theorem aIdentityLeTrans : NumberFieldIsLeftCondition := by
  intro isLeftInProof_7 κ τ F _ _ _ _ _ _ c z n S v Λ hvImpl hz
  obtain ⟨t0, ht0Impl⟩ := NumberFieldIsLeftCondition.valueNeZero_465 isLeftInProof_7 S hvImpl hz
  obtain ⟨q, s, hs0⟩ := NumberFieldIsLeftCondition.aIdentity_150 t0
  have h0 : z (s 0) ≠ 0 := hs0 ▸ ht0Impl
  refine ⟨q, s, h0, NumberFieldIsLeftCondition.linearIndependentCons_4 S hvImpl s h0, ?_⟩
  refine le_trans (le_of_eq ?_) (logHeight_comp_le (fun p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ) =>
    (⟨(NumberFieldIsLeftCondition.castSuccEqLast S.D s p.1, NumberFieldIsLeftCondition.castSuccEqLast S.D s p.2), NumberFieldIsLeftCondition.isLeftIdentity_7 s p.1,
      NumberFieldIsLeftCondition.isLeftIdentity_7 s p.2⟩ : {p : ({l // l ∉ S.D} → κ ⊕ τ) × ({l // l ∉ S.D} → κ ⊕ τ) //
        Sum.isLeft ∘ p.1 = Sum.isLeft ∘ Subtype.val ∧ Sum.isLeft ∘ p.2 = Sum.isLeft ∘ Subtype.val})) _)
  refine Eq.trans ?_ (logHeight_smul_eq_logHeight _ h0)
  unfold logHeightMatrix
  congr 1
  funext p
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  exact NumberFieldIsLeftCondition.matrixIdentity_966 isLeftInProof_7 S hvImpl s Λ p.1 p.2

end Arithmetic.TangentFormHeights
