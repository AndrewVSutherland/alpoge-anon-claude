module

public import P.Framework.DyadicCycleBound.MatchingTransfer.SlotsIdle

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
variable {J : Type} [Fintype J]

structure submoduleMatrix_23 (π : Equiv.Perm J) where
  a : J → Fin 3 → ℕ
  σ : Bool → J → J
  lt : ∀ y i, a y i < card J
  lab : ∀ b : J → Fin 3 → ℕ, (∀ y, ComplIsComplStepRevData (Fintype.equivFin J (π y)) (b y) (b (π y))) ↔ b = a
  inj : ∀ y z, a y 0 = a z 0 → a y 1 = a z 1 → y = z
  inv : ∀ s y, σ s (σ s y) = y
  lead : ∀ s y, a (σ s y) 0 = a y 0
  pos : ∀ s y, a (σ s y) 1 = a (cond s (π⁻¹ y) y) 2
  fix : ∀ s y, π y = y → σ s y = y
  comp : ∀ y, σ true (σ false y) = π y

lemma submoduleMatrix_67 (π : Equiv.Perm J) : Nonempty (submoduleMatrix_23 π) := by
  obtain ⟨a, σ, h1, h2, h3, h4, h5⟩ := existsEquivPerm π (fun y => (Fintype.equivFin J y : ℕ))
    (fun _ _ e => (Fintype.equivFin J).injective (Fin.ext e)) fun y => (Fintype.equivFin J y).isLt
  exact ⟨⟨a, σ, h1, h2, h3, fun s y => (h4 s y).1, fun s y => (h4 s y).2.1,
    fun s y => (h4 s y).2.2.1, fun s y => (h4 s y).2.2.2, h5⟩⟩

namespace submoduleMatrix_23
variable {π : Equiv.Perm J} (C : submoduleMatrix_23 π) {k : ℕ}

def toPArithmeticAction (s : Bool) (y : J) : Prop := C.a y 1 < C.a (C.σ s y) 1
def u (k : ℕ) (y : J) (p : Bool × Fin 3 × Fin k) : F := valuationLeOne k (C.a (cond p.1 (π⁻¹ y) y) p.2.1) p.2.2

lemma aevalIff_17 (s y) : C.σ s y = y ↔ C.a (C.σ s y) 1 = C.a y 1 :=
  ⟨fun h => by rw [h], C.inj _ _ (C.lead s y)⟩
lemma yDistinct {s y} (h : C.toPArithmeticAction s y) : C.σ s y ≠ y :=
  fun e => by simp [toPArithmeticAction, e] at h
lemma iffAevalIffYDistinct {s y} (h : C.σ s y ≠ y) : C.toPArithmeticAction s (C.σ s y) ↔ ¬ C.toPArithmeticAction s y := by
  have := (C.aevalIff_17 s y).not.1 h
  simp only [toPArithmeticAction, C.inv]; omega
lemma addIdentity_505 (s y) : (adjoinEqTop (C.toPArithmeticAction s y) + adjoinEqTop (C.toPArithmeticAction s (C.σ s y)) : F) = adjoinEqTop (C.σ s y ≠ y) := by
  by_cases h : C.σ s y = y
  · simp [h, valueEqZero_9 fun r => C.yDistinct r h]
  · rw [oneIdentity_2 (p := C.σ s y ≠ y) h, propextExactsEq (C.iffAevalIffYDistinct h)]
    by_cases r : C.toPArithmeticAction s y <;> simp [r]
lemma condIdentity (hk : card J ≤ 2 ^ k) (y b i) : toLinearMapToAddMonoidHom (C.u k y) b i = C.a (cond b (π⁻¹ y) y) i :=
  by simp only [toLinearMapToAddMonoidHom, submoduleMatrix_23.u]; exact kIdentity ((C.lt _ _).trans_le hk)
lemma condIdentity_2 (hk : card J ≤ 2 ^ k) (e s y b) :
    cbImpl e (C.u k y) (some (s, b)) = adjoinEqTop (C.toPArithmeticAction s (cond b y (C.σ s y))) := by
  cases b <;> simp [cbImpl, C.condIdentity hk, toPArithmeticAction, C.inv, C.pos]

variable {τ : ℕ} (e₁ : Bool × Fin k ↪ Fin τ)

private lemma iffKIdentityTransLe (hk : card J ≤ 2 ^ k) {y z : J} {i j : Fin 3} :
    valuationLeOne k (C.a y i) = valuationLeOne k (C.a z j) ↔ C.a y i = C.a z j :=
  ⟨fun e => by rw [← kIdentity ((C.lt y i).trans_le hk), e, kIdentity ((C.lt z j).trans_le hk)], congrArg _⟩

private lemma extendCondEqExtend (s y) : extendCond e₁ (C.u k y) s (adjoinEqTop (C.toPArithmeticAction s y)) =
    Function.extend e₁ (fun q => valuationLeOne k (C.a (cond q.1 (if C.toPArithmeticAction s y then y else C.σ s y) y)
      (cond q.1 1 0)) q.2) 0 := by
  funext i
  by_cases r : C.toPArithmeticAction s y <;>
    simp only [extendCond, r, oneIdentity_4, valueEqZero_75, ↓reduceIte, eq_self_iff_true, zero_ne_one] <;>
    congr 1 <;> ext ⟨_ | _, j⟩ <;> simp [submoduleMatrix_23.u, C.pos]
lemma extendCondIff (hk : card J ≤ 2 ^ k) {s y} (z) (n : C.σ s y ≠ y) :
    extendCond e₁ (C.u k y) s (adjoinEqTop (C.toPArithmeticAction s y)) = extendCond e₁ (C.u k z) s (adjoinEqTop (C.toPArithmeticAction s z)) ↔ z = y ∨ z = C.σ s
        y := by
  have := (C.aevalIff_17 s y).not.1 n
  have := C.iffAevalIffYDistinct n
  rw [C.extendCondEqExtend e₁, C.extendCondEqExtend e₁]
  refine (funext_iff.trans (extendIff e₁ _ _)).trans ?_
  simp only [Prod.forall, Bool.forall_bool, cond_false, cond_true]
  simp only [← funext_iff, C.iffKIdentityTransLe hk]
  have := C.inj; have := C.lead s; have := C.inv s
  by_cases r1 : C.toPArithmeticAction s y <;> by_cases r2 : C.toPArithmeticAction s z <;> simp only [r1, r2, ↓reduceIte] <;> grind

end submoduleMatrix_23

variable {R L : Type} [Fintype R] [Fintype L] {k τ w : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 ×
    Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) {π : Equiv.Perm J} (c : J → Option (Bool × Fin τ) → F)

structure NameSpanChartKindData (c : J → Option (Bool × Fin τ) → F) (π : Equiv.Perm J) : Prop where
  idle : ∀ y, c y none ≠ 1 → π y = y
  tag : ∀ y z, c y none = 1 → c z none = 1 → ((∀ i, c y (some (false, i)) = c z (some (true, i))) ↔
      z = π y)

lemma NameSpanChartKindData.arithmeticActionImpl {c : J → Option (Bool × Fin τ) → F} (h : NameSpanChartKindData c π) (y) : c (π y) none = 1 ↔ c y
    none = 1 := by
  rw [← not_iff_not]
  exact ⟨fun a => by rwa [← π.injective (h.idle _ a)], fun a => by rwa [h.idle y a]⟩

def cardLeN (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × submoduleInProof_75 R w → F) (p : (J × submoduleInProof_25 R) × BtImpl R τ
    w) : F :=
  evalEqUniv e₁ e₂ e₃ (c p.1.1) (u p.1.1) (m p.1.1) (cbImpl (Fintype.equivFin J p.1.1) (u p.1.1)) p.1.2 p.2

variable {c}
lemma uIdentity_7 (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) {u : J → Bool × Fin 3 × Fin k → F} {m : J → Bool ×
    submoduleInProof_75 R w → F}
    (h1 : ∀ j, ComplIsComplStepRevData (Fintype.equivFin J j) (toLinearMapToAddMonoidHom (u j) true) (toLinearMapToAddMonoidHom (u j) false))
    (h2 : ∀ j, c j none ≠ 1 → ∀ p, u j (true, p) = u j (false, p)) (h3 : PrImpl (cardLeN e₁ e₂ e₃ c u m)
        ≠ 0) :
    u = C.u k := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  rw [inlIdentity_3] at h3; replace h3 := ArithmeticProofFramework.DyadicCycleBound.prodIdentityIndep h3
  have prodEqZero : ∀ z p, u (π z) (true, p) = u z (false, p) := by
    intro z p
    by_cases a : c z none = 1
    · obtain ⟨⟨j, (_ | _) | ⟨s, o⟩⟩, b, t, r, v, -⟩ := h3 (z, .inl false) a
      · exact (r rfl).elim
      · obtain rfl := (h.tag z j a b).1 fun i => congrFun t (.inr i)
        exact ((extendIff e₂ (fun p => u z (false, p)) fun p => u (π z) (true, p)).1 (congrFun v)
            p).symm
      · simpa [cardLeN, evalEqUniv] using congrFun t (.inl (some (s, o)))
    · rw [h.idle z a]; exact h2 z a p
  have hb := (C.lab fun z => toLinearMapToAddMonoidHom (u z) false).1 fun y => by
    have := h1 (π y)
    rwa [show toLinearMapToAddMonoidHom (u (π y)) true = toLinearMapToAddMonoidHom (u y) false from
      funext fun i => congrArg normedFieldEqNorm (funext fun j => prodEqZero y (i, j))] at this
  have hl : ∀ z b i, toLinearMapToAddMonoidHom (u z) b i = C.a (cond b (π⁻¹ z) z) i := by
    intro z b i; cases b
    · exact congrFun (congrFun hb z) i
    · conv_lhs => rw [← hi z]
      simp only [toLinearMapToAddMonoidHom, prodEqZero, cond_true]; exact congrFun (congrFun hb _) i
  funext z ⟨b, i, j⟩; exact congrFun (aIdentity_2 (hl z b i)) j

lemma elimGtExtend (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) :
    InlIdentityInlCondition (fun p : J × Bool => c p.1 none = 1) (fun p => adjoinEqTop p.2)
      (fun p => Sum.elim (fun i : Option (Bool × Option R) => (adjoinEqTop (none = i) : F)) fun i => c p.1
          (some (p.2, i)))
      fun p => Function.extend e₂ (fun i => C.u k p.1 (p.2, i)) 0 := by
  have hi : ∀ x, π (π⁻¹ x) = x := π.apply_symm_apply
  have ih : ∀ x, π⁻¹ (π x) = x := π.symm_apply_apply
  have A : ∀ y, c y none = 1 → c (π⁻¹ y) none = 1 :=
    fun y a => (h.arithmeticActionImpl _).1 (by rwa [hi])
  refine (iffInrExacts (fun p : J × Bool => (cond p.2 (π⁻¹ p.1) (π p.1), !p.2)) ?_).2 ?_
  swap
  · rintro ⟨y, b⟩ -; cases b <;> simp [submoduleMatrix_23.u]
  rintro ⟨y, b⟩ a
  refine ⟨by cases b; exacts [(h.arithmeticActionImpl y).2 a, A y a], by cases b <;> simp, fun ⟨z, b'⟩ a' => ?_⟩
  have ay := (h.arithmeticActionImpl y).2 a
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, eq_self_iff_true, implies_true,
    true_and, Prod.mk.injEq]
  cases b <;> cases b' <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false,
    eq_self_iff_true, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, or_false,
        false_or]
  · exact ⟨fun e => (π.injective ((h.tag z (π y) a' ay).1 fun i =>
      (e i).symm.trans ((h.tag y (π y) a ay).2 rfl i))).symm, by rintro rfl i; rfl⟩
  · exact h.tag y z a a'
  · exact (forall_congr' fun i => eq_comm).trans ((h.tag z y a' a).trans
      ⟨fun e => by rw [e, ih], fun e => by rw [e, hi]⟩)
  · refine ⟨fun e => ?_, by rintro rfl i; rfl⟩
    have := (h.tag (π⁻¹ y) z (A y a) a').1 fun i =>
      ((h.tag (π⁻¹ y) y (A y a) a).2 (hi y).symm i).trans (e i)
    rwa [hi] at this

lemma iffElimInl (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (m : J → Bool × submoduleInProof_75 R w → F) (s : Bool) (o : Option
    R)
    (t : ∀ y j, C.σ s y ≠ y → o = some j → m y (s, .inl j) = m (C.σ s y) (s, .inl j)) {V : Type}
        (polynomialMvPolynomial_3 : J → V) :
    InlIdentityInlCondition (fun y => adjoinEqTop (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1) (fun y => adjoinEqTop (C.toPArithmeticAction
            s y))
      (fun y => Sum.elim (fun i => (adjoinEqTop (some (s, o) = i) : F)) (extendCond e₁ (C.u k y) s (adjoinEqTop (C.toPArithmeticAction s
          y)))) polynomialMvPolynomial_3 ↔
    ∀ y, adjoinEqTop (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → polynomialMvPolynomial_3 y = polynomialMvPolynomial_3 (C.σ s y) := by
  have n : ∀ y, adjoinEqTop (C.σ s y ≠ y) * o.elim 1 (fun j => m y (s, .inl j)) = 1 → C.σ s y ≠ y :=
    fun y a => ArithmeticProofFramework.DyadicCycleBound.prodIdentityIndep (left_ne_zero_of_mul_eq_one a)
  refine iffInrExacts (C.σ s) fun y a => ⟨?_, ?_, fun z _ => ?_⟩
  · have e : o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = o.elim 1 (fun j => m y (s, .inl j)) := by
      cases o
      · rfl
      · exact (t y _ (n y a) rfl).symm
    show adjoinEqTop (C.σ s (C.σ s y) ≠ C.σ s y) * o.elim 1 (fun j => m (C.σ s y) (s, .inl j)) = 1
    rw [C.inv, e, ne_comm]; exact a
  · by_cases r : C.toPArithmeticAction s y <;> simp [r, C.iffAevalIffYDistinct (n y a)]
  · rw [← C.extendCondIff e₁ hk z (n y a)]
    exact ⟨fun e => funext fun i => congrFun e (.inr i), fun e => congrArg _ e⟩

lemma inlIdentityRecEq (hk : card J ≤ 2 ^ k) (h : NameSpanChartKindData c π) (C : submoduleMatrix_23 π) (m : J → Bool × submoduleInProof_75 R w → F)
    (sp : ∀ s y j i, m y (s, .inl j) ≠ 1 → m y (s, .inr (j, i)) = 0) :
    PrImpl (cardLeN e₁ e₂ e₃ c (C.u k) m) = adjoinEqTop (∀ s y j, m y (s, j) = m (C.σ s y) (s, j)) := by
  have st : ∀ y s o k', cardLeN e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inr k')) =
      Sum.elim (fun i => (adjoinEqTop (some (s, o) = i) : F)) (extendCond e₁ (C.u k y) s (adjoinEqTop (C.toPArithmeticAction s y))) k' :=
          by
    intro y s o k'; cases k' <;> simp [cardLeN, evalEqUniv, C.condIdentity_2 hk]
  have mulBoundInProof : ∀ y s o, cardLeN e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      adjoinEqTop (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
    intro y s o; simp [cardLeN, evalEqUniv, C.condIdentity_2 hk, C.addIdentity_505]
  have sr : ∀ y s o, cardLeN e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) =
      adjoinEqTop (C.toPArithmeticAction s y) := by
    intro y s o; simp [cardLeN, evalEqUniv, C.condIdentity_2 hk]
  let I : Option (Bool × Option R) → Type := fun | none => J × Bool | some _ => J
  let E : ∀ κ, I κ → J × submoduleInProof_25 R :=
    fun κ => match κ with
    | none => fun p => (p.1, .inl p.2)
    | some p => fun y => (y, .inr p)
  have he : ∀ κ, (E κ).Injective := by
    rintro (_ | p) a b e
    · simp only [E, Prod.mk.injEq, Sum.inl.injEq] at e; exact Prod.ext e.1 e.2
    · exact (Prod.mk.inj e).1
  rw [inlIdentity_3]; refine propextExactsEq ((iffImp E he
    (fun j _ => by rcases j with ⟨y, b | p⟩; exacts [⟨none, (y, b), rfl⟩, ⟨some p, y, rfl⟩])
    fun κ i κ' i' e => ?_).trans ?_)
  · have := congrFun e (.inl κ)
    cases κ <;> cases κ' <;> simp [E, cardLeN, evalEqUniv] at this ⊢
    first | exact (ArithmeticProofFramework.DyadicCycleBound.pIff.1 this.symm).symm | exact (ArithmeticProofFramework.DyadicCycleBound.pIff.1
        this).symm
  refine ⟨fun H s y j => ?_, fun H κ => ?_⟩
  · have H0 := H (some (s, none))
    simp only [Function.comp_def, E, mulBoundInProof, sr, st] at H0
    have mk : ∀ y j, m y (s, .inl j) = m (C.σ s y) (s, .inl j) := fun y j => by
      by_cases n : C.σ s y = y
      · rw [n]
      exact (extendIff e₃ (fun j => m y (s, .inl j)) fun j => m (C.σ s y) (s, .inl j)).1 (congrFun
        ((iffElimInl e₁ hk C m s none (fun _ _ _ e => nomatch e) _).1 H0 y (by simp [n]))) j
    rcases j with j | ⟨j, i⟩
    · exact mk y j
    by_cases n : C.σ s y = y
    · rw [n]
    by_cases q : m y (s, .inl j) = 1
    · have H1 := H (some (s, some j))
      simp only [Function.comp_def, E, mulBoundInProof, sr, st] at H1
      exact congrFun ((iffElimInl e₁ hk C m s (some j) (fun y j' _ e => by cases e; exact mk y _)
          _).1
        H1 y (by simp [n, q])) i
    · rw [sp s y j i q, sp s _ j i fun e => q (by rw [mk y j, e])]
  · rcases κ with _ | ⟨s, o⟩
    · exact elimGtExtend e₂ h C
    simp only [Function.comp_def, E, mulBoundInProof, sr, st]
    refine (iffElimInl e₁ hk C m s o (fun y j _ _ => H s y (.inl j)) _).2 fun y _ => funext fun k'
        => ?_
    cases o with
    | none => exact congrArg (Function.extend e₃ · 0 k') (funext fun j => H s y (.inl j))
    | some j => exact H s y (.inr (j, k'))

lemma inrEqElim (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (m : J → Bool × submoduleInProof_75 R w → F) (y s o) :
    cardLeN e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl true)) =
      adjoinEqTop (C.σ s y ≠ y) * o.elim 1 fun j => m y (s, .inl j) := by
  simp [cardLeN, evalEqUniv, C.condIdentity_2 hk, C.addIdentity_505]
lemma inrIdentity_15 (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (m : J → Bool × submoduleInProof_75 R w → F) (y s o) :
    cardLeN e₁ e₂ e₃ c (C.u k) m ((y, .inr (s, o)), .inl (.inl false)) = adjoinEqTop (C.toPArithmeticAction s y) := by
  simp [cardLeN, evalEqUniv, C.condIdentity_2 hk]
lemma inlIdentity_34 (u : J → Bool × Fin 3 × Fin k → F) (m : J → Bool × submoduleInProof_75 R w → F) (y b) :
    cardLeN e₁ e₂ e₃ c u m ((y, .inl b), .inl (.inl true)) = c y none := rfl

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
