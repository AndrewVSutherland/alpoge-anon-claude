module
public import P.Framework.DyadicCycleBound.MatchingTransfer.CenterInvariant
public import P.Framework.DyadicCycleBound.EqualityGadgets.ValElim
public import P.Framework.DyadicCycleBound.SumProductFormulas.FibreNofun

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
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : AddMonoidAlgebraData}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (submoduleInProof_75 (Bool ⊕ R) w ⊕ Bool × L → F) → submoduleInProof_3} {c : J → Option (Bool × Fin τ) → F}

structure SubmoduleMaskElimMaskData (D i : ℕ) (p : AddMonoidAlgebraData) (γ : ℝ) (A : Bool → (submoduleInProof_75 (Bool ⊕ R) w ⊕ Bool × L → F) → submoduleInProof_3) : Prop where
  mask : ElimCondition_5 A
  rowCond : ∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → hvImpl a ≤ 1
  triImpl : ∀ y : Bool × Bool × L → F, ConstVarSaturationData D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, adjoinEqTop (InlCondition_2 a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))
  cut : ∀ a, CutOutInWeightImpl (fun q : Bool × Bool × L => q.2.1) (2 * card L + 4 * w - wt a * w + 2 * γ * hvImpl a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

def logLeFinrank {T : Type} (y : (J × submoduleInProof_25 (Bool ⊕ R)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl true)) = 1 ∧
    y ((p.1, .inr (p.2, some (.inl b))), .inl (.inl false)) = 1}

lemma existsTwoInl {a : Bool ⊕ R → F} (h : hvImpl a ≤ 1) : ∃ t, ∀ t', InlCondition_2 a t' ↔ t' = t := by
  rcases aIdentity_3 (a (.inl true)) with h1 | h1 <;> rcases aIdentity_3 (a (.inl false)) with h0 | h0
  · exact ⟨none, fun t' => by rcases t' with _ | _ | _ <;> simp [InlCondition_2, Bool.forall_bool, h0, h1, adjoinEqTop]⟩
  · exact ⟨some false, fun t' => by rcases t' with _ | _ | _ <;> simp [InlCondition_2, Bool.forall_bool, h0, h1, adjoinEqTop]⟩
  · exact ⟨some true, fun t' => by rcases t' with _ | _ | _ <;> simp [InlCondition_2, Bool.forall_bool, h0, h1, adjoinEqTop]⟩
  · have e : (Finset.univ.filter fun c : Bool => a (.inl c) = 1) = Finset.univ := by
      ext c; cases c <;> simp [h0, h1]
    simp [hvImpl, wt, e] at h

lemma SubmoduleMaskElimMaskData.exp (h : SubmoduleMaskElimMaskData D i p γ A) : FilterExpCondition_2 D i p 1 0
    (fun y : Bool × Bool × L → F => adjoinEqTop (∀ b k, y (b, false, k) = y (!b, true, k)))
    (fun y (μ : submoduleInProof_75 (Bool ⊕ R) w → F) => ∏ b, A b (Sum.elim μ fun q => y (b, q)))
    fun _ μ b => if μ (.inl (.inl b)) = 1 then 1 else 0 := by
  refine (FilterExpCondition_2.ackMembership h.triImpl).congr (fun _ => rfl) fun y k => ?_
  rw [inlEqSum]
  conv_rhs => enter [2, t]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hl : hvImpl a ≤ 1
  · obtain ⟨t0, ht0Impl⟩ := existsTwoInl hl
    have e1 : ∀ t, (adjoinEqTop (InlCondition_2 a t) : submoduleInProof_3) = adjoinEqTop (t = t0) := fun t => propextExactsEq (ht0Impl t)
    have hn : (fun c => if a (.inl c) = 1 then 1 else 0 : Bool → ℕ) = fun c => if t0 = some c then 1 else 0 := by
      funext c
      have := (ht0Impl t0).2 rfl c
      rw [this]
      by_cases e : t0 = some c <;> simp [adjoinEqTop, e]
    conv_rhs => rw [Finset.sum_eq_single t0 (fun t _ ht => by simp [e1, valueEqZero_9 ht]) (by simp)]
    rw [e1, oneIdentity_2 rfl, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    exact congrArg (fun f : Bool → ℕ => (adjoinEqTop (f = k) : submoduleInProof_3) * ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) hn
  · have hz : ∀ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q)) = 0 := fun θ =>
      Finset.prod_eq_zero (Finset.mem_univ true) (by
        by_contra hNeInProof
        exact hl (h.rowCond true a θ _ hNeInProof))
    simp only [hz, mul_zero, Finset.sum_const_zero]

lemma flatGt {X X' B : Type} [Fintype B] {u m : ℕ} {f : X → submoduleInProof_3} {f' : X → B → submoduleInProof_3} {n : X → B → Bool → ℕ}
    (h : FilterExpCondition_2 D i p u m f f' n) (r : X' → X) :
    FilterExpCondition_2 D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := by
  exact fun x => h (r x)

lemma condNeInl (h : SubmoduleMaskElimMaskData D i p γ A) (C : submoduleMatrix_23 π) (r : J × Bool) : FilterExpCondition_2 D i p 1 0
    (fun X : J × Bool → Bool × L → F =>
      adjoinEqTop (∀ b k, X (cond b (C.fderivIdentityInl r) r) (false, k) = X (cond (!b) (C.fderivIdentityInl r) r) (true, k)))
    (fun X μ => C.mvPolynomialEqAeval A X r μ) fun _ μ b => if C.fderivIdentityInl r ≠ r ∧ μ (.inl (.inl b)) = 1 then 1 else 0 := by
  by_cases hr : C.fderivIdentityInl r = r
  · have hc : FilterExpCondition_2 D i p 0 0 (fun X : J × Bool → Bool × L → F =>
        adjoinEqTop (∀ b k, X (cond b (C.fderivIdentityInl r) r) (false, k) = X (cond (!b) (C.fderivIdentityInl r) r) (true, k)))
        (fun X (_ : Unit) => adjoinEqTop (∀ b k, X (cond b (C.fderivIdentityInl r) r) (false, k) = X (cond (!b) (C.fderivIdentityInl r) r) (true, k)))
        fun _ _ _ => 0 :=
      FilterExpCondition_2.const (fun _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl) fun _ => by simpa using oneBound_3 (D := D) _
    refine (hc.mono zero_le_one le_rfl).congr (fun _ => rfl) fun X k => ?_
    have hw : ∀ μ : submoduleInProof_75 (Bool ⊕ R) w → F,
        C.mvPolynomialEqAeval A X r μ = adjoinEqTop (μ = 0) * adjoinEqTop (∀ i, X r (false, i) = X r (true, i)) := fun μ => by
      simp only [submoduleMatrix_23.mvPolynomialEqAeval, hr, ↓reduceIte, mulIdentity_11]
    simp only [hw, hr, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [Finset.sum_eq_single 0 (fun μ _ hμ => by rw [valueEqZero_9 hμ]; ring) (by simp)]
    simp
  · refine (flatGt h.exp fun (X : J × Bool → Bool × L → F) (q : Bool × Bool × L) =>
      X (cond q.1 (C.fderivIdentityInl r) r) q.2).congr (fun X => rfl) fun X k => ?_
    simp only [submoduleMatrix_23.mvPolynomialEqAeval, ne_eq, hr, not_false_eq_true, true_and, ↓reduceIte]

lemma inlConditionIff_2 (C : submoduleMatrix_23 π) (X : J × Bool → Bool × L → F) :
    (∀ (r : C.InlCondition) b k, X (cond b (C.fderivIdentityInl r) r) (false, k) = X (cond (!b) (C.fderivIdentityInl r) r) (true, k)) ↔
      ∀ p k, X p (false, k) = X (C.fderivIdentityInl p) (true, k) := by
  constructor
  · intro H p k
    rcases C.repIdentity_11 p with hp | hp
    · simpa [hp] using H (C.rep p) false k
    · simpa [hp, C.pIdentity_14] using H (C.rep p) true k
  · intro H r b k
    cases b
    · exact H r k
    · simpa [C.pIdentity_14] using H (C.fderivIdentityInl r) k

lemma idealEqInl (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (m : J × Bool → submoduleInProof_75 (Bool ⊕ R) w → F) (b) :
    logLeFinrank (C.idealInProof e₁ e₂ e₃ c m) b = #{p : J × Bool | C.toPArithmeticAction p.2 p.1 ∧ m p (.inl (.inl b)) = 1} := by
  unfold logLeFinrank
  congr 1
  refine Finset.filter_congr fun q _ => ?_
  simp only [submoduleMatrix_23.idealInProof, inrEqElim e₁ e₂ e₃ hk, inrIdentity_15 e₁ e₂ e₃ hk, Option.elim_some]
  constructor
  · rintro ⟨h1, h2⟩
    have hq : C.toPArithmeticAction q.2 q.1 := by
      by_contra hq
      simp [valueEqZero_9 hq] at h2
    refine ⟨hq, ?_⟩
    simpa [oneIdentity_2 (C.yDistinct hq)] using h1
  · rintro ⟨hq, h1⟩
    simp [oneIdentity_2 hq, oneIdentity_2 (C.yDistinct hq), h1]

lemma idealEqInlCondition (hk : card J ≤ 2 ^ k) (C : submoduleMatrix_23 π) (μ : C.InlCondition → submoduleInProof_75 (Bool ⊕ R) w → F) (b) :
    logLeFinrank (C.idealInProof e₁ e₂ e₃ c fun p => μ (C.rep p)) b =
      ∑ r : C.InlCondition, if C.fderivIdentityInl r ≠ r ∧ μ r (.inl (.inl b)) = 1 then 1 else 0 := by
  have hrep : ∀ q : J × Bool, C.toPArithmeticAction q.2 q.1 → (C.rep q).1 = C.fderivIdentityInl q := fun q hq => by
    simp [submoduleMatrix_23.rep, hq]
  have hNeInProof : ∀ q : J × Bool, C.toPArithmeticAction q.2 q.1 → C.fderivIdentityInl q ≠ q := fun q hq e =>
    C.yDistinct hq ((C.iffExtIffConjIdentity q).1 e)
  rw [idealEqInl e₁ e₂ e₃ hk, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_nbij' C.rep (fun r => C.fderivIdentityInl r) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [hrep q hq.1, C.pIdentity_14]
    exact ⟨fun e => hNeInProof q hq.1 e.symm, hq.2⟩
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr ⊢
    have hs : C.σ r.1.2 r.1.1 ≠ r.1.1 := fun e => hr.1 ((C.iffExtIffConjIdentity r.1).2 e)
    refine ⟨(C.iffAevalIffYDistinct hs).2 r.2, ?_⟩
    rw [C.repIdentity_7, C.repEqR]
    exact hr.2
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq
    show C.fderivIdentityInl (C.rep q).1 = q
    rw [hrep q hq.1, C.pIdentity_14]
  · intro r _
    rw [C.repIdentity_7, C.repEqR]

theorem inlGtGt (hk : card J ≤ 2 ^ k) (h : SubmoduleMaskElimMaskData D i p γ A) (hc : NameSpanChartKindData c π) :
    FilterExpCondition_2 D i p (2 * card J) (card J * card L)
      (fun x : J × Bool × L → F => adjoinEqTop (∀ y i, x (y, false, i) = x (π y, true, i)))
      (fun x y => inlGt e₁ e₂ e₃ A c x y * PrImpl y) fun _ y => logLeFinrank y := by
  obtain ⟨C⟩ := submoduleMatrix_67 π
  have H := (FilterExpCondition_2.inlMemInr fun r : C.InlCondition => condNeInl h C r.1).comapAlgebraMap (fun _ (_ : J × L → F) => (1 : submoduleInProof_3))
    (fun x v => matrixInProof_73 x v) (fun _ _ => SignTypeExactsCondition.ackMembership.epImpl) (m' := card J * card L) fun _ => by
      simp [Fintype.card_prod, ZMod.card]
  refine (H.mono ?_ (by simp)).congr (fun x => ?_) fun x k => ?_
  · have := Fintype.card_le_of_injective (fun r : C.InlCondition => r.1) Subtype.val_injective
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    omega
  · rw [submoduleEqMatrix_4 C x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [one_mul, prodIdentity, propextExactsEq (inlConditionIff_2 C (matrixInProof_73 x v))]
  · rw [idealGtRep e₁ e₂ e₃ hk h.mask hc C x (fun y => adjoinEqTop (logLeFinrank y = k)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [one_mul, show (logLeFinrank (C.idealInProof e₁ e₂ e₃ c fun q => μ (C.rep q)) : Bool → ℕ) = _ from
      funext (idealEqInlCondition e₁ e₂ e₃ hk C μ)]

theorem inrLeMul_3 (hk : card J ≤ 2 ^ k) (h : ElimCondition_5 A) (hc : NameSpanChartKindData c π) {x y}
    (n : inlGt e₁ e₂ e₃ A c x y * PrImpl y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inr (r.2, some (.inl b))), .inl (.inl true))) ≤ 2 * logLeFinrank y b := by
  obtain ⟨C⟩ := submoduleMatrix_67 π
  obtain ⟨m, hm, rfl⟩ := idealIdentity_22 e₁ e₂ e₃ hk h hc C n
  rw [idealEqInl e₁ e₂ e₃ hk, wt]
  set S : Finset (J × Bool) := {q | C.toPArithmeticAction q.2 q.1 ∧ m q (.inl (.inl b)) = 1} with hS
  calc _ ≤ #(S ∪ S.image C.fderivIdentityInl) := Finset.card_le_card fun r hr => ?_
    _ ≤ #S + #(S.image C.fderivIdentityInl) := Finset.card_union_le _ _
    _ ≤ #S + #S := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * #S := by ring
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, submoduleMatrix_23.idealInProof, inrEqElim e₁ e₂ e₃ hk,
    Option.elim_some] at hr
  have hs : C.σ r.2 r.1 ≠ r.1 := fun e => by simp [e] at hr
  have hm1 : m r (.inl (.inl b)) = 1 := by simpa [oneIdentity_2 hs] using hr
  rw [Finset.mem_union, Finset.mem_image]
  by_cases hro : C.toPArithmeticAction r.2 r.1
  · exact Or.inl (by simp [hS, hro, hm1])
  · refine Or.inr ⟨C.fderivIdentityInl r, ?_, C.pIdentity_14 r⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(C.iffAevalIffYDistinct hs).2 hro, by rw [← hm r]; exact hm1⟩

theorem inrIdentity_11 (hk : card J ≤ 2 ^ k) (h : ElimCondition_5 A) (hc : NameSpanChartKindData c π) : ∃ ρ : J → Bool → F, ∀ x y,
    inlGt e₁ e₂ e₃ A c x y * PrImpl y ≠ 0 → ∀ j s o, y ((j, .inr (s, o)), .inl (.inl false)) = ρ j s := by
  obtain ⟨C⟩ := submoduleMatrix_67 π
  refine ⟨fun j s => adjoinEqTop (C.toPArithmeticAction s j), fun x y n j s o => ?_⟩
  obtain ⟨m, -, rfl⟩ := idealIdentity_22 e₁ e₂ e₃ hk h hc C n
  exact inrIdentity_15 e₁ e₂ e₃ hk C _ j s o

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
