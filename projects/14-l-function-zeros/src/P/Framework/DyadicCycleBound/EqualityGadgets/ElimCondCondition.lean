module
public import P.Framework.DyadicCycleBound.EqualityGadgets.MaskRightNeZeroOfMul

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
variable {n J z : ℕ}

def existsNumberFieldFinrank (n : ℕ) : (Fin n → F) ≃ Fin (2 ^ n) := finFunctionFinEquiv (m := 2)
abbrev snocLast (n : ℕ) := (Bool ⊕ Fin 4) × Fin n
def condInProof_5 (n p : ℕ) (b : Bool) : ℕ := cond b (n - p) p

lemma encEqA {l : ℕ} (h : l ≤ n) : ∃ (enc : Fin (2 ^ l) → Fin n → F) (dec : (Fin n → F) → Fin (2 ^ l)),
    (∀ y, dec (enc y) = y) ∧ (∀ y (r : Fin n), ¬ r < l → enc y r = 0) ∧
    ∀ a, (∀ r : Fin n, ¬ r < l → a r = 0) → enc (dec a) = a := by
  refine ⟨fun y => mvPolynomialIdentity_6 n ((existsNumberFieldFinrank l).symm y), fun a => existsNumberFieldFinrank l fun i => a (Fin.castLE h i), fun y => ?_, fun y r hr => ?_,
    fun a ha => ?_⟩
  · rw [← Equiv.eq_symm_apply]; funext i; simp [mvPolynomialIdentity_6]
  · simp [mvPolynomialIdentity_6, hr]
  · funext r; by_cases hr : (r : ℕ) < l
    · simp [mvPolynomialIdentity_6, hr]
    · simp [mvPolynomialIdentity_6, hr, ha r hr]

def inlCond (n p : ℕ) (ch : Option Bool) (e : snocLast n) : F := adjoinEqTop (∃ b, ch = some b ∧ e.1 = .inl b ∧ e.2 < condInProof_5 n p b)
def inrInProof_22 (n : ℕ) (ch : Option Bool) (e : snocLast n) : F := adjoinEqTop (ch = none ∧ ∃ k, e.1 = .inr k)

lemma inlCondLeCond (p : ℕ) (b : Bool) : wt (inlCond n p (some b)) ≤ condInProof_5 n p b := by
  have key : ∀ e, e ∈ ({e | inlCond n p (some b) e = 1} : Finset (snocLast n)) → e.1 = .inl b ∧ (e.2 : ℕ) < condInProof_5 n p b := by
    intro e he; rw [mem_filter, inlCond, @pIff Val.aevalEqZero_2] at he
    obtain ⟨b', hb', h1, h2⟩ := he.2; cases Option.some_inj.1 hb'; exact ⟨h1, h2⟩
  unfold wt
  calc #{e : snocLast n | inlCond n p (some b) e = 1} ≤ #(range (condInProof_5 n p b)) :=
        card_le_card_of_injOn (fun e => (e.2 : ℕ)) (fun e he => mem_range.2 (key e he).2)
          (fun e he e' heImpl hee => Prod.ext ((key e he).1.trans (key e' heImpl).1.symm) (Fin.ext hee))
    _ = condInProof_5 n p b := card_range _
lemma inlCondEqZero (p : ℕ) : wt (inlCond n p none) = 0 := by
  simp [wt, inlCond, adjoinEqTop]
lemma inrEqZero_7 (b : Bool) : wt (inrInProof_22 n (some b)) = 0 := by
  simp [wt, inrInProof_22, adjoinEqTop]
lemma inrLeMul_5 : wt (inrInProof_22 n none) ≤ 4 * n := by
  unfold wt
  calc #{e : snocLast n | inrInProof_22 n none e = 1} ≤ #(univ.image fun q : Fin 4 × Fin n => ((.inr q.1 : Bool ⊕ Fin 4), q.2)) := by
        apply card_le_card; intro e he
        rw [mem_filter, inrInProof_22, @pIff Val.aevalEqZero_2] at he
        obtain ⟨-, k, hk⟩ := he.2; exact mem_image.2 ⟨(k, e.2), mem_univ _, Prod.ext hk.symm rfl⟩
    _ ≤ 4 * n := card_image_le.trans (by simp)

lemma signTypeSubmodule {X : Type} {p : ℕ} (hp : p ≤ n) {t : (Fin 4 → X) → ℤ}
    (h : SignTypeCondition (weierstrassCurveSubmodule := fun _ => X) resultantIffRoots ![p, p, n - p, n - p] t) :
    ∃ T : Fin 4 → X → (snocLast n → F) → SignType, ∀ x, (t x : submoduleInProof_3) =
      ∑ d : Fin 4 → snocLast n → F, adjoinEqTop (MaskCondition (inlCond n p) d) * ∏ v, (T v (x v) (d v) : submoduleInProof_3) := by
  classical
  generalize hL : (![p, p, n - p, n - p] : Fin 4 → ℕ) = L at h
  have hl : ∀ s, L s = condInProof_5 n p (normLeC s) := by subst hL; intro s; fin_cases s <;> rfl
  have hln : ∀ s, L s ≤ n := fun s => by rw [hl]; cases normLeC s <;> simp [condInProof_5, hp]
  choose enc dec hde hValueEqZero_24 hed using fun s => encEqA (hln s)
  obtain ⟨A, hA, ht⟩ := h
  have hadj : ∀ s b v, resultantIffRoots s b = v → condInProof_2 v (normLeC s) = s := by decide
  have hsdImpl : ∀ v b, condInProof_2 (zMod_7 (condInProof_2 v b)) b = condInProof_2 v b := fun v b => by
    have := condEqS (condInProof_2 v b); rwa [condEqB] at this
  refine ⟨fun v x natDegreeBound => if ∀ e : snocLast n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < condInProof_5 n p b) → natDegreeBound e = 0 then
    A v x fun s => dec s fun r => natDegreeBound (.inl (normLeC s), r) else 0, fun x => ?_⟩
  let φ : ((s : Fin 4) → Fin (2 ^ L s)) → Fin 4 → snocLast n → F := fun y v e =>
    Sum.elim (fun b => enc (condInProof_2 v b) (y (condInProof_2 v b)) e.2) (fun _ => 0) e.1
  rw [ht x]; push_cast
  refine @Fintype.sum_of_injective _ _ _ Pi.instFintype _ _ φ ?_ _ _ ?_ ?_
  · intro y y' hyyImpl; funext s
    have h1 : ∀ r, enc s (y s) r = enc s (y' s) r := fun r => by
      have := congrFun (congrFun hyyImpl (zMod_7 s)) (.inl (normLeC s), r)
      simp only [φ, Sum.elim_inl] at this; rwa [condEqS] at this
    rw [← hde s (y s), ← hde s (y' s)]; congr 1; funext r; exact h1 r
  · intro d hd; by_contra hNeInProof; apply hd
    obtain ⟨hC, hp'⟩ := mul_ne_zero_iff.1 hNeInProof
    have hT : ∀ v, ∀ e : snocLast n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < condInProof_5 n p b) → d v e = 0 := by
      intro v; by_contra hvImpl; apply prod_ne_zero_iff.1 hp' v (mem_univ _); simp only [hvImpl, ↓reduceIte, SignType.coe_zero]
    have hC' : MaskCondition (inlCond n p) d := DyadicCycleBound.prodIdentityIndep hC
    refine ⟨fun s => dec s fun r => d (zMod_7 s) (.inl (normLeC s), r), ?_⟩
    funext v e; rcases e with ⟨b | k, r⟩
    · simp only [φ, Sum.elim_inl]
      rw [hed]
      · simp only [condEqB]
        by_cases hr : (r : ℕ) < condInProof_5 n p b
        · exact hC' (some b) (.inl b, r) (by rw [inlCond, @pIff Val.aevalEqZero_2]; exact ⟨b, rfl, rfl, hr⟩) _ v (hsdImpl v b)
        · rw [hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr'), hT _ _ (by rintro ⟨b', hb', hr'⟩; cases hb'; exact hr hr')]
      · intro r' hr'; apply hT; rintro ⟨b', hb', rInProof_3⟩; rw [hl] at hr'
        simp only [Sum.inl.injEq] at hb'; subst hb'; exact hr' rInProof_3
    · exact (hT v _ (by rintro ⟨b', hb', -⟩; cases hb')).symm
  · intro y
    have hboundInProof : MaskCondition (inlCond n p) (φ y) := by
      intro ch e he v v' hvv; rcases ch with _ | b
      · simp [inlCond, adjoinEqTop] at he
      · rw [inlCond, @pIff Val.aevalEqZero_2] at he; obtain ⟨b', hb', he1, -⟩ := he; obtain rfl : b = b' := Option.some_inj.1 hb'
        rcases e with ⟨c, r⟩; simp only at he1; subst he1; simp only [φ, Sum.elim_inl]
        rw [show condInProof_2 v b = condInProof_2 v' b from hvv]
    have hmiss_2 : ∀ v, ∀ e : snocLast n, (¬ ∃ b, e.1 = .inl b ∧ (e.2 : ℕ) < condInProof_5 n p b) → φ y v e = 0 := by
      rintro v ⟨b | k, r⟩ he
      · simp only [φ, Sum.elim_inl]; apply hValueEqZero_24; rw [hl, condEqB]; intro hr; exact he ⟨b, rfl, hr⟩
      · rfl
    rw [show (adjoinEqTop (MaskCondition (inlCond n p) (φ y)) : submoduleInProof_3) = 1 by simp only [adjoinEqTop, hboundInProof, ↓reduceIte], one_mul]
    refine prod_congr rfl fun v _ => ?_
    rw [ite_eq_left_iff.2 fun h => absurd (hmiss_2 v) h]; congr 1; refine hA _ _ _ _ ?_
    rintro s ⟨b, hsbImpl⟩; simp only [φ, Sum.elim_inl]; rw [hadj s b v hsbImpl]; exact (hde s (y s)).symm

def signType_8 (f : (Fin 4 → Fin n → F) → SignType × ℤ) (v : Fin 4) (x : Fin n → F) (d : snocLast n → F) : SignType × ℤ :=
  if (∀ b r, d (.inl b, r) = 0) ∧ ∀ r, d (.inr v, r) = x r then
    if v = 0 then f fun k r => d (.inr k, r) else (1, 0) else (0, 0)

lemma inrEqMono (i : ℕ) (f : (Fin 4 → Fin n → F) → SignType × ℤ) (x : Fin 4 → Fin n → F) :
    ∑ d : Fin 4 → snocLast n → F, adjoinEqTop (MaskCondition (inrInProof_22 n) d) * ∏ v, mono i (signType_8 f v (x v) (d v)) = mono i (f x) := by
  have hx : ∀ v, mono i (signType_8 f v (x v) (fun e : snocLast n => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)) =
      if v = 0 then mono i (f x) else 1 := by
    intro v; by_cases hvImpl : v = 0 <;> simp [signType_8, hvImpl, monoEqSubmodule_2]
  rw [Finset.sum_eq_single (fun _ (e : snocLast n) => Sum.elim (fun _ => 0) (fun k => x k e.2) e.1)]
  · have hc : MaskCondition (inrInProof_22 n) fun _ (e : snocLast n) => Sum.elim (fun _ => (0 : F)) (fun k => x k e.2) e.1 :=
      fun _ _ _ _ _ _ => rfl
    simp only [hx, adjoinEqTop, hc, ite_true, one_mul, Fin.prod_univ_four]; simp
  · intro d _ hd; by_contra hNeInProof
    obtain ⟨hC, hp⟩ := mul_ne_zero_iff.1 hNeInProof
    have H : ∀ v, (∀ b r, d v (.inl b, r) = 0) ∧ ∀ r, d v (.inr v, r) = x v r := by
      intro v; by_contra hvImpl; apply prod_ne_zero_iff.1 hp v (mem_univ _); rw [signType_8, ite_eq_right_of_eq_false _ _ (eq_false hvImpl), monoEqZero]
    apply hd; funext v e; rcases e with ⟨b | k, r⟩
    · exact (H v).1 b r
    · exact (DyadicCycleBound.prodIdentityIndep hC none (.inr k, r) (by simp [inrInProof_22, adjoinEqTop]) v k trivial).trans ((H k).2 r)
  · intro h; exact absurd (mem_univ _) h

def elimInr_19 (st : BsImpl J z) (k : Fin 3 ⊕ Bool) : F :=
  k.elim (fun c => adjoinEqTop (∃ a, st = .inr (some (c, a)))) fun b => cond b (adjoinEqTop (∃ j, st = .inl j)) (adjoinEqTop (st = .inr none))
def ElimCondCondition (κ : ℕ) (s : addMonoidAlgebra) (k : Fin 3 ⊕ Bool) (m : ℕ) : Prop :=
  s.elim (k.elim ![m ≤ κ, m ≤ κ, m = 0] fun b => cond b True (m = 0)) fun c => cond c
    (k.elim ![m ≤ κ, κ < m, m = 0] fun b => cond b True (m = 0))
    (k.elim ![κ < m, m = 0, True] fun b => cond b (m = 0) True)

lemma elimInrIff_2 {Bl : Type} [Fintype Bl] (κ : ℕ) (s : addMonoidAlgebra) (st : Bl → BsImpl J z) :
    (∀ k, ElimCondCondition κ s k (wt fun b => elimInr_19 (st b) k)) ↔ CharZeroCondition_4 κ s st := by
  have e1 : ∀ c, wt (fun b => elimInr_19 (st b) (.inl c)) = mulEqZero st c := fun c => by
    unfold wt mulEqZero; congr 1; ext b; simp [elimInr_19, @pIff Val.aevalEqZero_2]
  have e2 : ∀ c, wt (fun b => elimInr_19 (st b) (.inr c)) = 0 ↔ ∀ b, elimInr_19 (st b) (.inr c) ≠ 1 := fun c => by
    simp [wt, card_eq_zero, filter_eq_empty_iff]
  rcases s with _ | _ | _ <;> simp only [ElimCondCondition, CharZeroCondition_4, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, e1, e2] <;>
    simp [elimInr_19, @pIff Val.aevalEqZero_2] <;> tauto

lemma isRightLeMul {Bl : Type} [Fintype Bl] {κ : ℕ} {st : Bl → BsImpl J z} (h : CharZeroCondition_4 κ none st) :
    #{b | (st b).isRight} ≤ 2 * κ := by
  obtain ⟨h0, h2, ha, hb⟩ := h
  rw [mulEqZero, card_eq_zero, filter_eq_empty_iff] at h2
  calc #{b | (st b).isRight} ≤ #(univ.filter (fun b => ∃ k, st b = .inr (some (0, k))) ∪
        univ.filter (fun b => ∃ k, st b = .inr (some (1, k)))) := by
        apply card_le_card; intro b hb
        simp only [mem_filter, mem_univ, true_and, mem_union] at hb ⊢
        rcases hst : st b with j | _ | ⟨c, k⟩
        · simp [hst] at hb
        · exact absurd hst (h0 b)
        · fin_cases c
          · exact .inl ⟨k, rfl⟩
          · exact .inr ⟨k, rfl⟩
          · exact absurd ⟨k, hst⟩ (h2 (mem_univ b))
    _ ≤ mulEqZero st 0 + mulEqZero st 1 := card_union_le _ _
    _ ≤ 2 * κ := by omega

theorem existsDenCof {B : FamElimInrDepNilData (Fin 4 → Fin (2 ^ n)) J z} {lo hi acc R : ℕ} {I : (Fin 4 → Fin (2 ^ n)) → Prop}
    (hG : ∀ j, ∃ p ≤ n, SignTypeCondition (weierstrassCurveSubmodule := fun _ => Fin (2 ^ n)) resultantIffRoots ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec lo hi acc I) (h1 : lo ≤ R) (h2 : hi + z ≤ R) :
    ∃ S : MaskedFourVertexModel (BsImpl J z) (snocLast n) (Fin 3 ⊕ Bool) (Fin n), S.flag = elimInr_19 ∧
      (∀ i st x, S.term i st x = B.term lo hi i I (fun v => existsNumberFieldFinrank n (x v)) st) ∧
      (∀ st, wt (S.mask st (some false)) + wt (S.mask st (some true)) ≤ n) ∧
      (∀ st, wt (S.mask st none) ≤ if st.isRight then 4 * n else 0) ∧ ∀ v st x d, |(S.τ v st x d).2| ≤ R := by
  choose p hp hW using hG
  choose T hT using fun j => signTypeSubmodule (hp j) (hW j)
  let f : Option (Fin 3 × Fin (z + 1)) → (Fin 4 → Fin n → F) → SignType × ℤ := fun o w =>
    o.elim ((if I fun v => existsNumberFieldFinrank n (w v) then 1 else 0), 0) fun dg => B.signType lo hi dg.1 dg.2 fun v => existsNumberFieldFinrank n (w v)
  refine ⟨⟨fun st ch => st.elim (fun j => inlCond n (p j) ch) fun _ => inrInProof_22 n ch, elimInr_19,
    fun v st x d => st.elim (fun j => (T j v (existsNumberFieldFinrank n x) d, if v = 0 then -B.h j else 0)) fun o => signType_8 (f o) v x d⟩,
    rfl, ?_, ?_, ?_, ?_⟩
  · intro i st x; rcases st with j | o
    · have hm : ∀ v d, mono i (T j v (existsNumberFieldFinrank n (x v)) d, if v = 0 then -B.h j else 0) =
          (T j v (existsNumberFieldFinrank n (x v)) d : submoduleInProof_3) * if v = 0 then mono i (1, -B.h j) else 1 := by
        intro v d; split_ifs
        · exact monoEqSubmodule _ _ _
        · rw [monoEqSubmodule_2, mul_one]
      simp only [MaskedFourVertexModel.term, Sum.elim_inl, FamElimInrDepNilData.term, hm, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
      rw [hT j (fun v => existsNumberFieldFinrank n (x v)), sum_mul]; exact sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
    · simp only [MaskedFourVertexModel.term, Sum.elim_inr]; rw [inrEqMono]
      rcases o with _ | dg
      · simp only [f, Option.elim, FamElimInrDepNilData.term, Sum.elim_inr, monoEqSubmodule_2]; split_ifs <;> simp [adjoinEqTop, *]
      · rfl
  · rintro (j | o)
    · have h0 := inlCondLeCond (n := n) (p j) false; have h1 := inlCondLeCond (n := n) (p j) true
      simp only [Sum.elim_inl]; simp only [condInProof_5, Bool.cond_true, Bool.cond_false] at h0 h1; have := hp j; omega
    · simp [inrEqZero_7]
  · rintro (j | o)
    · simp [inlCondEqZero]
    · simpa using inrLeMul_5
  · have hh := hB.1
    rintro v (j | o) x d
    · have := hh j; simp only [Sum.elim_inl]; split_ifs <;> simp only [abs_neg, abs_zero] <;> try omega
      rw [abs_le]; omega
    · simp only [Sum.elim_inr, signType_8]; split_ifs <;> try simp
      rcases o with _ | ⟨c, k⟩
      · simp [f]
      · have := k.2; fin_cases c <;> simp [f, FamElimInrDepNilData.signType] <;> rw [abs_le] <;> constructor <;> omega

end mvPowerSeries_6
end
end ArithmeticProofFramework.DyadicCycleBound
