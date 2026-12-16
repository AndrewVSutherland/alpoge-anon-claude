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
variable {J ι α : Type}

lemma cardGt_11 {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, MvPolynomialInlCarrier A (φ k)) :
    MvPolynomialInlCarrier (card K * A) fun x k => φ k x := by
  unfold MvPolynomialInlCarrier at h ⊢
  choose s hs h using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans ((sum_le_sum fun k _ => hs k).trans (by simp)),
    fun x y e => funext fun k => h k x y fun i hi => e i (mem_biUnion.2 ⟨k, mem_univ _, hi⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def finrankIdentity : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => finrankIdentity r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ finrankIdentity r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ finrankIdentity r ((g r)⁻¹ j))
lemma finrankBound_37 {r r' j} (h : r ≤ r') : finrankIdentity g ty r' j → finrankIdentity g ty r j := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun k => ih k.1
lemma powGtFinrankIdentity {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, MvPolynomialInlCarrier 2 (ty · j)) (r j) :
    MvPolynomialInlCarrier (2 * 6 ^ r) fun x => (ty x j, finrankIdentity g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact ((h j).starIdentity (MvPolynomialInlCarrier.const (A := 0) True) fun a b => (a, b)).mono (by simp)
  | succ r ih =>
    exact ((ih j).starIdentity ((ih (g r j)).starIdentity (ih ((g r)⁻¹ j)) Prod.mk) fun a b =>
      (a.1, a.2 ∧ ¬(a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬(a.1 true ∧ b.2.1 false ∧ b.2.2))).mono
      (by rw [pow_succ]; omega)
variable (D : ℕ)
def valuationStrictBound (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def FinrankIdentityCondition_2 (y : J) (r : Fin (D + 1)) : Prop := ty ((valuationStrictBound g D r)⁻¹ y) false ∧ finrankIdentity g ty r ((valuationStrictBound g D r)⁻¹ y) ∧
    finrankIdentity g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma notFinrankIdentity {y r r'} (h : FinrankIdentityCondition_2 g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ finrankIdentity g ty r' y ∧ ¬ finrankIdentity g ty r' ((valuationStrictBound g D r)⁻¹ y) := by
  have hr : r.1 ≠ D := by omega
  have e : valuationStrictBound g D r = g r := if_neg hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e] at h1 h2 ⊢
  exact ⟨fun k => (finrankBound_37 g ty (r := r.1 + 1) l k).2.2 ⟨h4 hr, h1, h2⟩,
    fun k => (finrankBound_37 g ty (r := r.1 + 1) l k).2.1 ⟨h1, by simpa using h4 hr, by simpa using h3⟩⟩
lemma rIdentity_7 {y y' r r'} (h : FinrankIdentityCondition_2 g ty D y r) (h' : FinrankIdentityCondition_2 g ty D y' r')
    (e : y = y' ∨ (valuationStrictBound g D r)⁻¹ y = (valuationStrictBound g D r')⁻¹ y') : r = r' := by
  rcases lt_trichotomy r.1 r'.1 with l | l | l
  · have k := notFinrankIdentity h l (Nat.le_of_lt_succ r'.2)
    rcases e with rfl | e
    exacts [(k.1 h'.2.2.1).elim, (k.2 (e ▸ h'.2.1)).elim]
  · exact Fin.ext l
  · have k := notFinrankIdentity h' l (Nat.le_of_lt_succ r.2)
    rcases e with rfl | e
    exacts [(k.1 h.2.2.1).elim, (k.2 (e ▸ h.2.1)).elim]
lemma existsAbsurdSucc {j r} (l : r ≤ D) (h : ¬ finrankIdentity g ty r j) :
    ∃ s, ty j false ∧ FinrankIdentityCondition_2 g ty D (valuationStrictBound g D s j) s ∨ ty j true ∧ FinrankIdentityCondition_2 g ty D j s := by
  induction r with
  | zero => exact (h trivial).elim
  | succ r ih =>
    by_cases k : finrankIdentity g ty r j
    · have hs : r < D + 1 := by omega
      have e : valuationStrictBound g D ⟨r, hs⟩ = g r := if_neg (show r ≠ D by omega)
      rcases not_and_or.1 (not_and.1 h k) with a | a <;> replace a := not_not.1 a
      · refine ⟨⟨r, hs⟩, .inl ⟨a.1, ?_⟩⟩
        unfold FinrankIdentityCondition_2; rw [e, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
        exact ⟨a.1, k, a.2.2, fun _ => a.2.1⟩
      · refine ⟨⟨r, hs⟩, .inr ⟨a.1, ?_⟩⟩
        unfold FinrankIdentityCondition_2; rw [e]
        exact ⟨a.2.1, a.2.2, k, fun _ => a.1⟩
    · exact ih (by omega) k
end
def selImpl {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose
    else 0

variable [Fintype J] {submoduleSubmonoidEnd : Type} [Fintype submoduleSubmonoidEnd] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : submoduleSubmonoidEnd ↪
    Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F)

def idealSpan_4 (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def mvPowerSeriesDvdDiagonal (y : J) : Prop := ∃ s, FinrankIdentityCondition_2 g (idealSpan_4 c) D y s
def constantCoeffMemSubalgebra (y : J) : J := if h : mvPowerSeriesDvdDiagonal g D c y then (valuationStrictBound g D h.choose)⁻¹ y else y
def finiteDimensionalAdjoin (b : Bool) (y : J) : Prop := cond b (FinrankIdentityCondition_2 g (idealSpan_4 c) D y (.last D)) (idealSpan_4 c y true ∧ ¬ ∃ s, FinrankIdentityCondition_2 g
    (idealSpan_4 c) D y s)
def degreeEqValuation (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def valuationLtOne_5 (v : J → F) (b : Bool) (y : J) : F :=
  cond b (adjoinEqTop (idealSpan_4 c y true) * v y) (selImpl (FinrankIdentityCondition_2 g (idealSpan_4 c) D y) fun s => v ((valuationStrictBound g D s)⁻¹ y))
def comapIdentity (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (adjoinEqTop (idealSpan_4 c y true ∨ finiteDimensionalAdjoin g D c true y)) fun i => Fin.cases (motive := fun _ => F) (adjoinEqTop (finiteDimensionalAdjoin g
      D c i.1 y))
    (fun j => if finiteDimensionalAdjoin g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else valuationLtOne_5 g D c (degreeEqValuation e₄ c · j)
        i.1 y) i.2
def finrankIdentity_2 (n : ℕ) (b : Bool) (y : J) : Fin n → F := valuationLeOne n (finrankLeMinpoly (finiteDimensionalAdjoin g D c b) y)

variable {g D c}
lemma notIdealSpan {y} (a : idealSpan_4 c y false) : ¬ idealSpan_4 c y true :=
    fun b => Bool.false_ne_true (a.2.1 (b.2.2 rfl))
lemma idealSpan_16 {y} (h : mvPowerSeriesDvdDiagonal g D c y) : idealSpan_4 c (constantCoeffMemSubalgebra g D c y) false := by
  unfold constantCoeffMemSubalgebra; rw [dif_pos h]; exact h.choose_spec.1
private lemma unfoldDifPosEq_2 {y s} (k : FinrankIdentityCondition_2 g (idealSpan_4 c) D y s) : mvPowerSeriesDvdDiagonal g D c y ∧ constantCoeffMemSubalgebra g D c y = (valuationStrictBound g D s)⁻¹ y := by
  have a : mvPowerSeriesDvdDiagonal g D c y := ⟨s, k⟩
  refine ⟨a, ?_⟩
  unfold constantCoeffMemSubalgebra; rw [dif_pos a, rIdentity_7 a.choose_spec k (.inl rfl)]
lemma yEqZ_3 {y z} (h : mvPowerSeriesDvdDiagonal g D c y) (h' : mvPowerSeriesDvdDiagonal g D c z) (e : constantCoeffMemSubalgebra g D c y = constantCoeffMemSubalgebra g D c z) : y = z := by
  rw [(unfoldDifPosEq_2 h.choose_spec).2, (unfoldDifPosEq_2 h'.choose_spec).2] at e
  have s := rIdentity_7 h.choose_spec h'.choose_spec (.inr e)
  rw [s] at e
  exact Equiv.injective _ e
lemma xIdentity_97 {x} (h : idealSpan_4 c x false) : ∃ y, mvPowerSeriesDvdDiagonal g D c y ∧ constantCoeffMemSubalgebra g D c y = x := by
  by_cases k : finrankIdentity g (idealSpan_4 c) D x
  · have hx : FinrankIdentityCondition_2 g (idealSpan_4 c) D x (.last D) :=
      ⟨by simpa [valuationStrictBound] using h, by simpa [valuationStrictBound] using k, k, fun e => (e rfl).elim⟩
    exact ⟨x, (unfoldDifPosEq_2 hx).1, (unfoldDifPosEq_2 hx).2.trans (by simp [valuationStrictBound])⟩
  · obtain ⟨s, ⟨-, t⟩ | ⟨t, -⟩⟩ := existsAbsurdSucc le_rfl k
    · exact ⟨_, (unfoldDifPosEq_2 t).1, (unfoldDifPosEq_2 t).2.trans (by simp)⟩
    · exact (notIdealSpan h t).elim
lemma ifPosDifPosEq (v : J → F) (y) : valuationLtOne_5 g D c v false y = if mvPowerSeriesDvdDiagonal g D c y then v (constantCoeffMemSubalgebra g D c y) else 0 :=
    by
  by_cases k : ∃ s, FinrankIdentityCondition_2 g (idealSpan_4 c) D y s <;> simp [valuationLtOne_5, selImpl, constantCoeffMemSubalgebra, mvPowerSeriesDvdDiagonal, k]
lemma idealSpanIdentity_11 (v : J → F) (y) : valuationLtOne_5 g D c v true y = if idealSpan_4 c y true then v y else 0 := by
  by_cases k : idealSpan_4 c y true <;> simp [valuationLtOne_5, adjoinEqTop, k]
lemma idealSpanIff_6 (y) : finiteDimensionalAdjoin g D c true y ↔ mvPowerSeriesDvdDiagonal g D c y ∧ ¬ idealSpan_4 c y true :=
    ⟨fun k => ⟨⟨.last D, k⟩, notIdealSpan (by simpa [valuationStrictBound] using (k : FinrankIdentityCondition_2 g (idealSpan_4 c) D y (.last D)).1)⟩, fun
    ⟨⟨s, k⟩, t⟩ => by
  obtain rfl : s = .last D := Fin.ext (Classical.byContradiction fun e => t (k.2.2.2 e))
  exact k⟩
lemma idealSpanIff_5 (y) : finiteDimensionalAdjoin g D c false y ↔ idealSpan_4 c y true ∧ ¬ mvPowerSeriesDvdDiagonal g D c y := Iff.rfl
lemma comapIdentityIffIdealSpan (ν : Bool → J → Fin n → F) (y) : comapIdentity g D e₄ e₅ c ν y none = 1 ↔ idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c
    y := by
  rw [show comapIdentity g D e₄ e₅ c ν y none = adjoinEqTop (idealSpan_4 c y true ∨ finiteDimensionalAdjoin g D c true y) from rfl, pIff,
    idealSpanIff_6]
  tauto

structure InlRoleUniqGrindData (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (μ : J → J) : Prop where
  fderivIdentityInl : ∀ y, c (y, .inl true) = 1 → InlInrCondition (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, InlInrCondition (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma existsGrind (h : rangeRenaming fun j k => c (j, k)) : ∃ μ, InlRoleUniqGrindData c μ := by
  unfold rangeRenaming at h
  choose! μ h using h
  exact ⟨μ, fun y k => (h y k).1, fun y k => (h y k).2.1, fun y k => (h y k).2.2⟩

namespace InlRoleUniqGrindData
variable {μ : J → J} (h : InlRoleUniqGrindData c μ)
include h
lemma idealSpan_25 {y b} (a : idealSpan_4 c y b) : idealSpan_4 c (μ y) !b := by
  have r := h.role y a.1
  refine ⟨(h.fderivIdentityInl y a.1).2.1, ?_⟩
  have a2 := a.2
  generalize c (y, .inl false) = u at r a2
  generalize c (μ y, .inl false) = w at r ⊢
  revert u w
  cases b <;> decide
lemma inrIff_4 {y b} (z) (a : idealSpan_4 c y b) (a' : idealSpan_4 c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔
    z = μ y := ⟨fun e => (h.uniq y a.1 z ⟨a.1, a'.1, e⟩).resolve_left fun k => by
    subst k; have := a.2.symm.trans a'.2; cases b <;> simp at this,
  fun k => k ▸ (h.fderivIdentityInl y a.1).2.2⟩
lemma fderivIdentity {y b} (a : idealSpan_4 c y b) : μ (μ y) = y :=
    ((h.inrIff_4 y (h.idealSpan_25 a) (by simpa using a)).1 fun i => ((h.fderivIdentityInl y a.1).2.2 i).symm).symm
lemma finrankLeNcard (b) : #{y | idealSpan_4 c y b} ≤ #{y | idealSpan_4 c y !b} :=
    card_le_card_of_injOn μ (fun y k => by simp at k ⊢; exact h.idealSpan_25 k)
  fun y k z k' e => by simp at k k'; rw [← h.fderivIdentity k, e, h.fderivIdentity k']
lemma idealSpanCardBijEq : #{y | finiteDimensionalAdjoin g D c true y} = #{y | finiteDimensionalAdjoin g D c false y} := by
  have e1 : #{y | mvPowerSeriesDvdDiagonal g D c y} = #{y | idealSpan_4 c y false} :=
    card_bij (fun y _ => constantCoeffMemSubalgebra g D c y)
      (fun y k => by simp only [mem_filter, mem_univ, true_and] at k ⊢; exact idealSpan_16 k)
      (fun y k z k' e => yEqZ_3 (by simpa using k) (by simpa using k') e)
      (fun x k => by obtain ⟨y, a, e⟩ := xIdentity_97 (by simpa using k); exact ⟨y, by simpa using a,
          e⟩)
  have e2 := h.finrankLeNcard false
  have e3Impl := h.finrankLeNcard true
  have a1 := card_filter_add_card_filter_not (s := ({y | mvPowerSeriesDvdDiagonal g D c y} : Finset J)) (idealSpan_4 c · true)
  have a2 := card_filter_add_card_filter_not (s := ({y | idealSpan_4 c y true} : Finset J)) (mvPowerSeriesDvdDiagonal g D c)
  have a3 : #{y | idealSpan_4 c y true ∧ mvPowerSeriesDvdDiagonal g D c y} = #{y | mvPowerSeriesDvdDiagonal g D c y ∧ idealSpan_4 c y true} := by
    simp only [and_comm]
  simp only [filter_filter, Bool.not_false, Bool.not_true] at a1 a2 e2 e3Impl
  simp only [idealSpanIff_6, idealSpanIff_5]
  omega
lemma mvPolynomialLeFinrank {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r
    a ∈ B) :
    Q * #{y | finiteDimensionalAdjoin g D c true y} ≤ card J := by
  by_contra! k
  have k' : card J < Q * #{y | finiteDimensionalAdjoin g D c false y} := by rwa [← h.idealSpanCardBijEq]
  obtain ⟨r, hr, a, ha, hb⟩ := hg _ _ k k'
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have ha' : FinrankIdentityCondition_2 g (idealSpan_4 c) D a (.last D) := ha
  have fa : finrankIdentity g (idealSpan_4 c) D a := ha'.2.2.1
  have ta : idealSpan_4 c a false := by simpa [valuationStrictBound] using ha'.1
  have fb : finrankIdentity g (idealSpan_4 c) r (g r a) := by
    by_contra n
    obtain ⟨s, ⟨t, -⟩ | ⟨-, t⟩⟩ := existsAbsurdSucc hr.le n
    · exact notIdealSpan t hb.1
    · exact hb.2 ⟨s, t⟩
  exact (finrankBound_37 g (idealSpan_4 c) (r := r + 1) hr fa).2.1 ⟨ta, hb.1, fb⟩
lemma comapIdentityLeInl (ν : Bool → J → Fin n → F) :
    2 * wt (comapIdentity g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | finiteDimensionalAdjoin g D c true y}
        := by
  have u : wt (comapIdentity g D e₄ e₅ c ν · none) ≤ #{y | idealSpan_4 c y true} + #{y | finiteDimensionalAdjoin g D c true y} := by
    unfold wt; simp only [comapIdentityIffIdealSpan]
    refine (card_le_card fun y k => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, mem_union, idealSpanIff_6] at k ⊢; tauto
  have d : #{y | idealSpan_4 c y true} + #{y | idealSpan_4 c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => notIdealSpan b a)]
    unfold wt
    refine card_le_card fun y k => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at k ⊢
    rcases k with k | k <;> exact k.1
  have := h.finrankLeNcard true
  simp only [Bool.not_true] at this
  omega

def IdealSpanCardCondition (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (μ : J → J) (y z : J) : Prop :=
  mvPowerSeriesDvdDiagonal g D c y ∧ z = μ (constantCoeffMemSubalgebra g D c y) ∨ ¬ mvPowerSeriesDvdDiagonal g D c y ∧ ¬ idealSpan_4 c z true ∧ finrankLeMinpoly (finiteDimensionalAdjoin g D c false) y = finrankLeMinpoly (finiteDimensionalAdjoin
      g D c true) z
lemma comapIdentityIff_3 (hk : card J < 2 ^ n) {y z} (a : idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y) (b : idealSpan_4 c z true ∨ mvPowerSeriesDvdDiagonal g D c
    z) :
    (∀ i, comapIdentity g D e₄ e₅ c (finrankIdentity_2 g D c n) y (some (false, i)) = comapIdentity g D e₄ e₅ c (finrankIdentity_2 g D c n) z (some
        (true, i))) ↔
      IdealSpanCardCondition g D c μ y z := by
  have r2 : ∀ b' x, finiteDimensionalAdjoin g D c b' x → finrankLeMinpoly (finiteDimensionalAdjoin g D c b') x < 2 ^ n := fun b' x k =>
    (cardLtCardEquivFinLt k).trans_le ((card_le_univ _).trans hk.le)
  rw [Fin.forall_fin_succ]
  simp only [comapIdentity, Option.elim, Fin.cases_zero, Fin.cases_succ, iffAIdentity, pIff, ifPosDifPosEq,
      idealSpanIdentity_11, degreeEqValuation]
  by_cases hy : mvPowerSeriesDvdDiagonal g D c y <;> by_cases hz : idealSpan_4 c z true
  · have n1 : ¬ finiteDimensionalAdjoin g D c false y := fun k => k.2 hy
    have n2Impl : ¬ finiteDimensionalAdjoin g D c true z := fun k => ((idealSpanIff_6 z).1 k).2 hz
    simpa [n1, n2Impl, hy, hz, extendIff, IdealSpanCardCondition] using h.inrIff_4 z (idealSpan_16 hy) hz
  · have n1 : ¬ finiteDimensionalAdjoin g D c false y := fun k => k.2 hy
    have hz' : finiteDimensionalAdjoin g D c true z := (idealSpanIff_6 z).2 ⟨b.resolve_left hz, hz⟩
    refine iff_of_false (fun k => n1 (k.1.2 hz')) ?_
    rintro (⟨-, rfl⟩ | ⟨k, -⟩)
    exacts [hz (h.idealSpan_25 (idealSpan_16 hy)), k hy]
  · have hy1 : finiteDimensionalAdjoin g D c false y := ⟨a.resolve_right hy, hy⟩
    have n2Impl : ¬ finiteDimensionalAdjoin g D c true z := fun k => ((idealSpanIff_6 z).1 k).2 hz
    refine iff_of_false (fun k => n2Impl (k.1.1 hy1)) ?_
    rintro (⟨k, -⟩ | ⟨-, k, -⟩)
    exacts [hy k, k hz]
  · have hy1 : finiteDimensionalAdjoin g D c false y := ⟨a.resolve_right hy, hy⟩
    have hz' : finiteDimensionalAdjoin g D c true z := (idealSpanIff_6 z).2 ⟨b.resolve_left hz, hz⟩
    simp only [hy1, hz', ↓reduceIte, iff_true, true_and, extendIff, IdealSpanCardCondition, hy, hz, false_and, false_or,
      not_false_eq_true]
    constructor
    · intro e
      have e' := congrArg normedFieldEqNorm (funext e : finrankIdentity_2 g D c n false y = finrankIdentity_2 g D c n true z)
      simpa only [finrankIdentity_2, kIdentity (r2 _ _ hy1), kIdentity (r2 _ _ hz')] using e'
    · intro e i; simp only [finrankIdentity_2, e]

theorem cardLeFactorial (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, NameSpanChartKindData (comapIdentity g D e₄ e₅ c (finrankIdentity_2 g D c n)) π ∧ ∀
    v : J → F,
    (∀ a b, InlInrCondition (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, valuationLtOne_5 g D c v false y = valuationLtOne_5 g D c v true
        (π y) := by
  have tm : ∀ {x}, idealSpan_4 c x false → idealSpan_4 c (μ x) true := fun k => h.idealSpan_25 k
  have ex : ∀ y, ∃ z, ((idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y) →
      IdealSpanCardCondition g D c μ y z ∧ (idealSpan_4 c z true ∨ mvPowerSeriesDvdDiagonal g D c z)) ∧ (¬(idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y) → z = y) := by
    intro y
    by_cases a : idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y
    · by_cases hy : mvPowerSeriesDvdDiagonal g D c y
      · exact ⟨_, fun _ => ⟨.inl ⟨hy, rfl⟩, .inl (tm (idealSpan_16 hy))⟩, fun k => (k a).elim⟩
      have k : finiteDimensionalAdjoin g D c false y := ⟨a.resolve_right hy, hy⟩
      obtain ⟨z, hz, e⟩ := nIdentity_5 ((cardLtCardEquivFinLt k).trans_eq h.idealSpanCardBijEq.symm)
      exact ⟨z, fun _ => ⟨.inr ⟨hy, ((idealSpanIff_6 z).1 hz).2, e.symm⟩, .inr ((idealSpanIff_6 z).1 hz).1⟩,
        fun k => (k a).elim⟩
    · exact ⟨y, fun k => (a k).elim, fun _ => rfl⟩
  choose f fa arrGt using ex
  have baseSuppIdentity : ∀ {y}, mvPowerSeriesDvdDiagonal g D c y → f y = μ (constantCoeffMemSubalgebra g D c y) := fun hy =>
    ((fa _ (.inr hy)).1.resolve_right fun k => k.1 hy).2
  have nu : ∀ y z z', (idealSpan_4 c z true ∨ mvPowerSeriesDvdDiagonal g D c z) → (idealSpan_4 c z' true ∨ mvPowerSeriesDvdDiagonal g D c z') →
      IdealSpanCardCondition g D c μ y z → IdealSpanCardCondition g D c μ y z' → z = z' := by
    rintro y z z' b b' (⟨hy, rfl⟩ | ⟨hy, hz, e⟩) (⟨hy', rfl⟩ | ⟨hy', hz', e'⟩)
    exacts [rfl, (hy' hy).elim, (hy hy').elim, iEqJ ((idealSpanIff_6 z).2 ⟨b.resolve_left hz, hz⟩)
      ((idealSpanIff_6 z').2 ⟨b'.resolve_left hz', hz'⟩) (e.symm.trans e')]
  have singleMembership : Function.Injective f := by
    intro y y' e
    by_cases a : idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y <;> by_cases a' : idealSpan_4 c y' true ∨ mvPowerSeriesDvdDiagonal g D c y'
    · obtain ⟨n1, -⟩ := fa y a
      obtain ⟨n2Impl, -⟩ := fa y' a'
      rw [e] at n1
      rcases n1 with ⟨hy, e1⟩ | ⟨hy, hz, e1⟩ <;> rcases n2Impl with ⟨hy', e2⟩ | ⟨hy', hz', e2⟩
      · apply yEqZ_3 hy hy'
        rw [← h.fderivIdentity (idealSpan_16 hy), ← e1, e2, h.fderivIdentity (idealSpan_16 hy')]
      · exact (hz' (e1 ▸ tm (idealSpan_16 hy))).elim
      · exact (hz (e2 ▸ tm (idealSpan_16 hy'))).elim
      · exact iEqJ (⟨a.resolve_right hy, hy⟩ : finiteDimensionalAdjoin g D c false y)
          (⟨a'.resolve_right hy', hy'⟩ : finiteDimensionalAdjoin g D c false y') (e1.trans e2.symm)
    · exact (a' (e.trans (arrGt y' a') ▸ (fa y a).2)).elim
    · exact (a (e.symm.trans (arrGt y a) ▸ (fa y' a').2)).elim
    · exact (arrGt y a).symm.trans (e.trans (arrGt y' a'))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 singleMembership),
    ⟨fun y k => arrGt y (mt (comapIdentityIffIdealSpan e₄ e₅ _ y).2 k), fun y z a b => ?_⟩, fun v => ?_⟩
  · have a' := (comapIdentityIffIdealSpan e₄ e₅ _ y).1 a
    have b' := (comapIdentityIffIdealSpan e₄ e₅ _ z).1 b
    rw [h.comapIdentityIff_3 e₄ e₅ hk a' b']
    exact ⟨fun k => nu y z (f y) b' (fa y a').2 k (fa y a').1, fun e => by rw [e]; exact (fa y
        a').1⟩
  simp only [ifPosDifPosEq, idealSpanIdentity_11, Equiv.ofBijective_apply]
  constructor
  · intro hvImpl y
    by_cases hy : mvPowerSeriesDvdDiagonal g D c y
    · rw [if_pos hy, baseSuppIdentity hy, if_pos (tm (idealSpan_16 hy))]; exact hvImpl _ _ (h.fderivIdentityInl _ (idealSpan_16 hy).1)
    · rw [if_neg hy, if_neg]
      by_cases a : idealSpan_4 c y true ∨ mvPowerSeriesDvdDiagonal g D c y
      · exact ((fa y a).1.resolve_left fun k => hy k.1).2.1
      · rw [arrGt y a]; exact fun k => a (.inl k)
  · intro hvImpl
    have key : ∀ x, idealSpan_4 c x false → v x = v (μ x) := fun x k => by
      obtain ⟨y, hy, rfl⟩ := xIdentity_97 (g := g) (D := D) k
      have := hvImpl y
      rwa [if_pos hy, baseSuppIdentity hy, if_pos (tm (idealSpan_16 hy))] at this
    intro a b m
    rcases h.uniq a m.1 b m with rfl | rfl
    · rfl
    · by_cases r : c (a, .inl false) = 1
      · have t : idealSpan_4 c a true := ⟨m.1, iff_of_true r rfl⟩
        rw [key _ (h.idealSpan_25 t), h.fderivIdentity t]
      · exact key a ⟨m.1, iff_of_false r (by simp)⟩
end InlRoleUniqGrindData

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
