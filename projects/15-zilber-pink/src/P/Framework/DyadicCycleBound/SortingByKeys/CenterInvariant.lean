module
public import P.Framework.DyadicCycleBound.SortingByKeys.AIdentity
public import P.Framework.DyadicCycleBound.SortingByKeys.InvolutiveTest
public import P.Framework.DyadicCycleBound.SortingByKeys.Submodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {J submoduleSubmonoidEnd Kg : Type} [Fintype J]

def inlCond_3 (d : J → Bool ⊕ submoduleSubmonoidEnd → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def inlCond_2 (d : J → Bool ⊕ submoduleSubmonoidEnd → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def elimInr_60 (w : ℕ) (d : J → Bool ⊕ submoduleSubmonoidEnd → F) (z : J × Bool) : submoduleSubmonoidEnd ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then valuationLeOne w (cond z.2 1 0) i else valuationLeOne w (ixImpl z.1 + 2) i

lemma elimInrInlCond {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ submoduleSubmonoidEnd → F} {π : J → J} (h : IsAlgebraicInlIdentityCondition d π) :
    FlipCondition (elimInr_60 w d) (inlCond_2 d) (inlCond_3 d π) := by
  obtain ⟨fderivEqAdd, htv⟩ : ∃ fderivEqAdd : J × Bool → ℕ,
      ∀ z, fderivEqAdd z = if d z.1 (.inl true) = 1 then cond z.2 1 0 else ixImpl z.1 + 2 := ⟨_, fun _ => rfl⟩
  have hlt : ∀ z, fderivEqAdd z < 2 ^ w := by
    intro z
    have := cardStrictBound_3 z.1
    rw [htv]
    split_ifs
    · cases z.2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    · omega
  have hdt : ∀ z, elimInr_60 w d z = Sum.elim (fun k => d z.1 (.inr k)) (valuationLeOne w (fderivEqAdd z)) := by
    intro z
    funext u
    rcases u with k | i
    · rfl
    · simp only [elimInr_60, htv, Sum.elim_inr]
      split_ifs <;> rfl
  have hInrIff : ∀ x y, elimInr_60 w d x = elimInr_60 w d y ↔ (∀ k, d x.1 (.inr k) = d y.1 (.inr k)) ∧ fderivEqAdd x = fderivEqAdd y := by
    intro x y
    rw [hdt, hdt]
    constructor
    · intro e
      refine ⟨fun k => congrFun e (.inl k), ?_⟩
      rw [← kIdentity (hlt x), ← kIdentity (hlt y)]
      exact congrArg normedFieldEqNorm (funext fun i => congrFun e (.inr i))
    · rintro ⟨h1, h2⟩
      rw [h2]
      funext u
      rcases u with k | i
      · exact h1 k
      · rfl
  unfold FlipCondition
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [hInrIff, htv, htv]
  obtain ⟨-, -, hact⟩ := h i
  by_cases algebraicIndependentElim : d i (.inl true) = 1 <;> by_cases evalFderiv : d j (.inl true) = 1 <;>
    simp only [inlCond_2, inlCond_3, algebraicIndependentElim, evalFderiv, ↓reduceIte]
  · obtain ⟨hr, hm⟩ := hact algebraicIndependentElim
    have hc : cond a 1 0 = cond b 1 0 ↔ a = b := by cases a <;> cases b <;> decide
    rw [hc, Prod.mk.injEq]
    have hmjImpl := hm j
    simp only [InlInrCondition, algebraicIndependentElim, evalFderiv, true_and] at hmjImpl
    constructor
    · rintro ⟨⟨ht, rfl⟩, hNeInProof⟩
      rcases hmjImpl.1 ht with rfl | rfl
      · exact absurd rfl hNeInProof
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hmjImpl.2 (Or.inr rfl), rfl⟩, hr⟩
  · have hpi : d (π i) (.inl true) = 1 := (((hact algebraicIndependentElim).2 (π i)).2 (Or.inr rfl)).2.1
    constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases a <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at evalFderiv
      exact absurd hpi evalFderiv
  · constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases b <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at evalFderiv
      exact absurd evalFderiv algebraicIndependentElim
  · constructor
    · rintro ⟨⟨-, hix⟩, hr⟩
      obtain rfl := injectiveInProof_18 (by omega : ixImpl i = ixImpl j)
      refine Prod.ext rfl ?_
      cases a <;> cases b <;> simp_all
    · intro e
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨⟨fun _ => rfl, rfl⟩, ?_⟩
      cases a <;> decide

omit [Fintype J] in
lemma succGt_3 {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, normedFieldEqNorm (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    FlipCondition (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := by
  unfold FlipCondition
  intro x y
  show (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ∧ p x 0 ≠ p y 0 ↔ y = σ x
  have e1 : (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ↔
      normedFieldEqNorm (fun i : Fin w => p x i.succ) = normedFieldEqNorm (fun i => p y i.succ) := injectiveInProof.eq_iff.symm
  have e2 : p x 0 ≠ p y 0 ↔ (p x 0).val ≠ (p y 0).val := (ZMod.val_injective 2).ne_iff.symm
  have hx := succIdentity_6 (p x)
  have hy := succIdentity_6 (p y)
  rw [hp] at hx hy
  have axImpl := ZMod.val_lt (p x 0)
  have ay := ZMod.val_lt (p y 0)
  rw [e1, e2, ← h x y]
  omega

omit [Fintype J] in
lemma disjointEqPolynomialIff {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have hNeInProof : ∀ a : F, a + 1 ≠ a := by decide
  have hsub : A ⊆ C := fun j hj => (hA j hj).1
  have ht : #(A.filter fun j => (σ (j, false)).2 = true) ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    exact h1 i (hA i hi.1).1 j (hA j hj.1).1 hi.2 hj.2
  have hf : #(A.filter fun j => ¬ (σ (j, false)).2 = true) ≤ #(C \ A) := by
    refine Finset.card_le_card_of_injOn (fun j => (σ (j, false)).1) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      have e : σ (j, false) = ((σ (j, false)).1, false) := Prod.ext rfl (Bool.eq_false_iff.2 hj.2)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hC j (hA j hj.1).1, fun hm => hNeInProof v ?_⟩)
      have := hs (j, false)
      rw [e, (hA _ hm).2, (hA j hj.1).2] at this
      exact this.symm
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
      have e : σ (i, false) = σ (j, false) :=
        Prod.ext hij ((Bool.eq_false_iff.2 hi.2).trans (Bool.eq_false_iff.2 hj.2).symm)
      exact (Prod.mk.inj (hσ e)).1
  have e1 := Finset.card_sdiff_add_card_eq_card hsub
  have e2 := Finset.card_filter_add_card_filter_not (s := A) (fun j => (σ (j, false)).2 = true)
  omega

variable [Fintype submoduleSubmonoidEnd] [Fintype Kg]

def centerInvariant (c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype submoduleSubmonoidEnd] in
lemma centerInvariantIffInl_2 (c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) (i j : J) : normedFieldEqNorm (centerInvariant c i) = normedFieldEqNorm (centerInvariant c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [injectiveInProof.eq_iff]
  constructor
  · intro h
    refine ⟨fun b => ?_, fun t => ?_⟩
    · simpa [centerInvariant] using congrFun h (Fintype.equivFin _ (.inl b))
    · simpa [centerInvariant] using congrFun h (Fintype.equivFin _ (.inr t))
  · rintro ⟨h1, h2⟩
    funext u
    obtain ⟨v, rfl⟩ := (Fintype.equivFin (Bool ⊕ Kg)).surjective u
    rcases v with b | t <;> simp [centerInvariant, h1, h2]

def condCard (z : J × Bool) : ℕ := cond z.2 (card J) 0 + ixImpl z.1
lemma condCardInjective : (condCard : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := cardStrictBound_3 i
  have hj := cardStrictBound_3 j
  cases a <;> cases b <;> simp only [condCard, Bool.cond_true, Bool.cond_false] at h
  · rw [injectiveInProof_18 (by omega : ixImpl i = ixImpl j)]
  · omega
  · omega
  · rw [injectiveInProof_18 (by omega : ixImpl i = ixImpl j)]
lemma condCardLtCard (z : J × Bool) : condCard z < 2 * card J := by
  have := cardStrictBound_3 z.1
  cases h : z.2 <;> simp [condCard, h] <;> omega

lemma logBound {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have h1 := Nat.one_le_two_pow (n := σ)
  rw [pow_add]
  generalize 2 ^ σ = m at *
  norm_num
  omega

lemma inlEqInlCond {σ : ℕ} (hJImpl : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, aIdentity (fun z => normedFieldEqNorm (centerInvariant c z.1) * 2 ^ (σ + 2) + condCard z) x / 2 =
      aIdentity (fun z => normedFieldEqNorm (centerInvariant c z.1) * 2 ^ (σ + 2) + condCard z) y / 2 ∧
      aIdentity (fun z => normedFieldEqNorm (centerInvariant c z.1) * 2 ^ (σ + 2) + condCard z) x % 2 ≠
      aIdentity (fun z => normedFieldEqNorm (centerInvariant c z.1) * 2 ^ (σ + 2) + condCard z) y % 2 ↔ y = ν c x) :
    SumProductDefinableOn (fun x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J → F => IsAlgebraicInlIdentityCondition (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      resultantIffRoots (inlCond_3 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  have hr := logBound hJImpl
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]; exact hr.1
  have hdl : ∀ y : J × Bool, condCard y < 2 ^ (σ + 2) := fun y => (condCardLtCard y).trans hr.1
  have h1 := submoduleGt (ι := (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (y : J × Bool) (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false)) =
      inlCond_2 (fun j k => z (.inl (.inl (j, .inl k)))) y) fun y =>
    submoduleGt_2 (f := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false))) (g := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl true)))))
      (k := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a g k => a = if g = 1 then k else cond y.2 1 0
  have h2 := cardGtAIdentity (ι := (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (h := card (Bool ⊕ Kg)) hX condCardInjective hdl (k := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => centerInvariant (fun i => z (.inl (.inl i))) y.1)
    (p := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y t => z (.inr (y, .inr t))) (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ _ => ⟨_, id, fun _ => rfl⟩)
  have h3 := submoduleSystemIdentity_17 (ι := (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (submoduleSubmonoidEnd := submoduleSubmonoidEnd ⊕ Fin (σ + 2)) (subringInProof_43 := Fin (σ + 1)) hX
    (T := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => elimInr_60 (σ + 2) (fun j k => z (.inl (.inl (j, .inl k)))) y)
    (S := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y i => z (.inr (y, .inr i.succ))) (r := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl false)))
    (r' := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inr 0))) (o := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl true)))
    (fun y k => by
      rcases k with k | i
      · exact ⟨_, id, fun _ => rfl⟩
      · exact ⟨_, fun a => if a = 1 then valuationLeOne (σ + 2) (cond y.2 1 0) i else valuationLeOne (σ + 2) (ixImpl y.1 + 2) i,
          fun _ => rfl⟩)
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => inlCond_3 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => ν fun i => z (.inl (.inl i)))
  have h4 := submoduleGt (ι := (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (j : J) (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j)) = z (.inr ((j, false), .inl true)) +
      z (.inl (.inl (j, .inl (.inl false))))) fun j =>
    submoduleGt_2 (f := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j))) (g := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr ((j, false), .inl true)))
      (k := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (j, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b c => a = b + c
  have hInlGt := SumProductDefinableOn.subringLinearMap (P := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => IsAlgebraicInlIdentityCondition (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (submoduleGt_3 h1 h2) fun _ _ => Iff.rfl
  have BallEncardCondition := h3.mono le_rfl (P' := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => IsAlgebraicInlIdentityCondition (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = inlCond_2 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, normedFieldEqNorm (fun t => z (.inr (y, .inr t))) = aIdentity (fun y => normedFieldEqNorm (centerInvariant (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + condCard y) y))
    (fun z hz => by
      refine ⟨?_, succGt_3 (fun y => hz.2.2 y) (hν _)⟩
      have e : (fun y => z (.inr (y, .inl false))) = inlCond_2 (fun j k => z (.inl (.inl (j, .inl k)))) := funext hz.2.1
      simp only [e]
      exact elimInrInlCond hr.2 hz.1) fun _ _ => Iff.rfl
  have BallSigCondition := SumProductDefinableOn.subringLinearMap (P := fun (z : ((J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => (IsAlgebraicInlIdentityCondition (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = inlCond_2 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, normedFieldEqNorm (fun t => z (.inr (y, .inr t))) = aIdentity (fun y => normedFieldEqNorm (centerInvariant (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + condCard y) y)) ∧
      ∀ y, z (.inr (y, .inl true)) = resultantIffRoots (inlCond_3 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
        (ν fun i => z (.inl (.inl i))) y) h4 fun _ _ => Iff.rfl
  have A := SumProductDefinableOn.depGt hInlGt (SumProductDefinableOn.depGt BallEncardCondition BallSigCondition)
  have E := SumProductDefinableOn.elim (P := fun x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J → F => IsAlgebraicInlIdentityCondition (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
    (B := (J × Bool) × (Bool ⊕ Fin (σ + 2))) (q := fun x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J → F => (fun j => x (.inr j)) = fun j =>
      resultantIffRoots (inlCond_3 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false)))) A
    (fun (x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J → F) (u : (J × Bool) × (Bool ⊕ Fin (σ + 2))) => Sum.elim (fun b => cond b (resultantIffRoots (inlCond_3 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
        (ν fun i => x (.inl i)) u.1) (inlCond_2 (fun j k => x (.inl (j, .inl k))) u.1))
      (fun t => valuationLeOne (σ + 2) (aIdentity (fun y => normedFieldEqNorm (centerInvariant (fun i => x (.inl i)) y.1) * 2 ^ (σ + 2) + condCard y) u.1) t) u.2)
    (by
      intro x b hx
      constructor
      · rintro ⟨⟨e1, e2⟩, e3Impl, e4⟩
        refine ⟨funext fun hLogBound_4 => ?_, funext fun j => ?_⟩
        · obtain ⟨y, (_ | _) | t⟩ := hLogBound_4
          · exact e1 y
          · exact e3Impl y
          · exact congrFun (aIdentity_2 (e2 y)) t
        · exact (e4 j).trans (congrArg (· + x (.inl (j, .inl (.inl false)))) (e3Impl (j, false)))
      · rintro ⟨rfl, hq⟩
        exact ⟨⟨fun y => rfl, fun y => kIdentity ((aIdentityLeCard _ _).trans_lt hX)⟩, fun y => rfl,
          fun j => congrFun hq j⟩)
  refine E.mono ?_ (fun _ h => h) fun _ _ => Iff.rfl
  have key : ∀ a g s : ℕ, 2 * (s + 4) + 3 + 6000 * (g + 2 * s + 7) * (s + 4) ^ 2 +
      40000 * (a + 3 * s + 6) * (s + 4) ^ 2 ≤ 5 * 10 ^ 6 * (a + g + s + 1) ^ 3 := by
    intro a g s
    have hb : 1 ≤ a + g + s + 1 := by omega
    have h4 : s + 4 ≤ 4 * (a + g + s + 1) := by omega
    have h7 : g + 2 * s + 7 ≤ 7 * (a + g + s + 1) := by omega
    have h6Impl : a + 3 * s + 6 ≤ 6 * (a + g + s + 1) := by omega
    generalize a + g + s + 1 = β at *
    have hq : (s + 4) ^ 2 ≤ 16 * β ^ 2 := by nlinarith
    have e7Impl := Nat.mul_le_mul h7 hq
    have e6 := Nat.mul_le_mul h6Impl hq
    have hb2 : β ≤ β ^ 3 := by nlinarith
    nlinarith
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card J) (key (card submoduleSubmonoidEnd) (card Kg) σ)
  nlinarith

lemma inlBound {σ : ℕ} (hJImpl : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J → F,
    submoduleInProof_4 (10 ^ 8 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 3) t ∧ ∀ c, rangeRenaming (fun j k => c (j, .inl k)) →
      (∀ i j, InlInrCondition (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases Nat.eq_zero_or_pos (card J) with h0 | hpos
  · have : IsEmpty J := Fintype.card_eq_zero_iff.1 h0
    refine ⟨fun _ _ => 0, ?_, fun c _ => ⟨fun i => isEmptyElim i, fun γ ρ v => by simp⟩⟩
    unfold submoduleInProof_4
    refine relGtElim.2 ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, by simp, by simp,
      fun x => ?_⟩
    simp [adjoinEqTop, funext_iff]
  have hr := logBound hJImpl
  choose π hπ using fun c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F => fderivIdentity (fun j k => c (j, .inl k))
  have hdl : ∀ y : J × Bool, condCard y < 2 ^ (σ + 2) := fun y => (condCardLtCard y).trans hr.1
  have hb : ∀ i j : J, condCard (i, false) < condCard (j, true) := by
    intro i j
    have := cardStrictBound_3 i
    simp only [condCard, Bool.cond_true, Bool.cond_false]
    omega
  choose ν onePoint_30 onePoint_34 onePoint_35 using fun c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F =>
    algebraMapIdentity_69 (fun j => normedFieldEqNorm (centerInvariant c j)) condCardInjective hdl hb
  have hpp := inlEqInlCond hJImpl π ν onePoint_30
  have hValuationPolynomial : SubmoduleValCondition (1002 * (card J * (card submoduleSubmonoidEnd + card Empty + 2 * σ + 4) * (σ + 1) ^ 2))
      fun c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F => adjoinEqTop (rangeRenaming fun j k => c (j, .inl k)) := by
    refine submoduleInProof_40 (submoduleGt_5 (submoduleInProof_126 (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Empty) le_rfl hJImpl le_rfl)
      fun p => (p.1, Sum.elim Sum.inl Empty.elim p.2)) fun c => ?_
    simp only [PrImpl]
    congr 1
    exact propext ⟨fun h => ⟨h, fun _ _ _ k => k.elim⟩, And.left⟩
  have coeffInProof_52 := SumProductDefinableOn.disjointUnionImpl (P := fun c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F => rangeRenaming fun j k => c (j, .inl k))
    (g := fun c j => resultantIffRoots (inlCond_3 (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) + c (j, .inl (.inl false)))
    hValuationPolynomial (hpp.mono le_rfl (fun z hz => hπ _ hz) fun _ _ => Iff.rfl)
  refine ⟨_, submoduleInProof_198 coeffInProof_52 ?_, fun c hvImpl => ?_⟩
  · have key : ∀ n a g s : ℕ, 1 ≤ n → 10 * (1002 * (n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2) +
        5 * 10 ^ 6 * n * (a + g + s + 1) ^ 3 + n) + 3 ≤ 10 ^ 8 * n * (a + g + s + 1) ^ 3 := by
      intro n a g s hn
      have h4 : a + 0 + 2 * s + 4 ≤ 4 * (a + g + s + 1) := by omega
      have h1 : s + 1 ≤ a + g + s + 1 := by omega
      have hb : 1 ≤ a + g + s + 1 := by omega
      generalize a + g + s + 1 = β at *
      have hq : (s + 1) ^ 2 ≤ β ^ 2 := Nat.pow_le_pow_left h1 2
      have e := Nat.mul_le_mul h4 hq
      have coeffInProof_53 : 1 ≤ β ^ 3 := Nat.one_le_pow _ _ hb
      have hnb : n ≤ n * β ^ 3 := Nat.le_mul_of_pos_right n coeffInProof_53
      have e2 : n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2 ≤ n * (4 * β ^ 3) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left n (by nlinarith)
      nlinarith
    rw [Fintype.card_empty]
    exact key _ _ _ _ hpos
  simp only [hvImpl, ↓reduceIte]
  have hI := hπ c hvImpl
  have hmt := elimInrInlCond hr.2 hI
  have hMem_29 : ∀ z, ν c z ≠ z := fun z e => ((onePoint_30 c z (ν c z)).2 rfl).2 (by rw [e])
  have hMapNeZeroDistinct_2 : Function.Involutive (ν c) := fun x =>
    ((onePoint_30 c (ν c x) x).1 (let h := (onePoint_30 c x (ν c x)).2 rfl; ⟨h.1.symm, Ne.symm h.2⟩)).symm
  have hLeast := addIdentity_253 (fun x => hmt.xIdentity_14 x) hmt.evalIffFilter hMapNeZeroDistinct_2 hMem_29
  refine ⟨fun i j hij => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨-, -, hact⟩ := hI i
    rcases ((hact hij.1).2 j).1 hij with rfl | rfl
    · rfl
    · have hd : inlCond_3 (fun j k => c (j, .inl k)) (π c) (i, false) = (π c i, false) := by
        simp [inlCond_3, hij.1]
      have hs := (hLeast (i, false)).1
      rw [hd] at hs
      have two : ∀ a b : F, a ≠ b → b = a + 1 := by decide
      have hTwoIdentity := two _ _ (hact hij.1).1
      have vIdentity_2 : ∀ a b : F, a + b = a + 1 + (b + 1) := by decide
      rw [hs]
      exact (vIdentity_2 _ _).trans (congrArg _ hTwoIdentity.symm)
  · have key1Impl : ∀ i j, (c (i, .inl (.inl true)) = 1 ∧ c (i, .inl (.inl false)) = ρ ∧ ∀ k, c (i, .inr k) = γ k) →
        (normedFieldEqNorm (centerInvariant c i) = normedFieldEqNorm (centerInvariant c j) ↔
          c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) := by
      rintro i j ⟨a, r, g⟩
      rw [centerInvariantIffInl_2]
      constructor
      · rintro ⟨hb, ht⟩
        exact ⟨(hb true).symm.trans a, (hb false).symm.trans r, fun k => (ht k).symm.trans (g k)⟩
      · rintro ⟨a', r', g'⟩
        refine ⟨fun b => ?_, fun k => (g k).trans (g' k).symm⟩
        cases b
        · exact r.trans r'.symm
        · exact a.trans a'.symm
    refine disjointEqPolynomialIff (σ := ν c) (s := resultantIffRoots (inlCond_3 (fun j k => c (j, .inl k)) (π c)) (ν c)) (v := v - ρ)
      hMapNeZeroDistinct_2.injective (fun z => (hLeast z).2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (key1Impl j _ hj).1 (onePoint_34 c (j, false)).symm
    · intro i hi j hj hti htjImpl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact onePoint_35 c i j ((key1Impl i j hi).2 hj) hti htjImpl
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [← hj.2, hj.1.2.1]
      ring

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
