module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.CiInfLeCondition

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory

open Algebra

variable {M : Type*} [AddCommMonoid M]

def ValuationSubmonoidCondition (q : M → ℝ) (a b : M) (c : ℝ) : Prop := ∀ u, q (a + u) ≤ q (b + u) + c

variable {q : M → ℝ} {a b a' b' : M} {c c' : ℝ}

theorem ValuationSubmonoidCondition.reflImpl (q : M → ℝ) (a : M) : ValuationSubmonoidCondition q a a 0 := fun u => by rw [add_zero]

theorem ValuationSubmonoidCondition.add (h : ValuationSubmonoidCondition q a b c) (h' : ValuationSubmonoidCondition q a' b' c') :
    ValuationSubmonoidCondition q (a + a') (b + b') (c + c') := fun u => by
  have := h (a' + u)
  have := h' (b + u)
  abel_nf at *
  linarith

theorem ValuationSubmonoidCondition.mulOneInProof (h : ValuationSubmonoidCondition q a b c) (z : M) : ValuationSubmonoidCondition q (z + a) (z + b) c := fun u => by
  have := h (z + u)
  abel_nf at *
  linarith

theorem grothendieckAddGroupIffAdd :
    GrothendieckAddGroup.of a = GrothendieckAddGroup.of b ↔ ∃ z, z + a = z + b :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨z, h⟩ => ⟨z, h⟩, fun ⟨z, h⟩ => ⟨⟨z, trivial⟩, h⟩⟩

theorem degIdentity_4 (ξ : GrothendieckAddGroup M) :
    ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a := by
  obtain ⟨x, hx⟩ := (AddLocalization.addMonoidOf ⊤).surj ξ
  exact ⟨x.1, x.2, hx⟩

theorem vLeH (hMulLeAdd_2 : ∀ a, 2 * q a ≤ q (a + a)) {w : M} {r : ℝ}
    (hw : ∀ u, q u + r ≤ q (w + u)) (h : ValuationSubmonoidCondition q (a + w) w c) : q a ≤ c := by
  have hn (n : ℕ) : q (w + n • a) ≤ q w + n * c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul', add_left_comm, ← add_assoc]
      push_cast
      linarith [h (n • a)]
  have hk (k : ℕ) : 2 ^ k * q a ≤ q (2 ^ k • a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_two, mul_two, add_nsmul]
      linarith [hMulLeAdd_2 (2 ^ k • a)]
  by_contra! hlt
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt ((q w - r) / (q a - c)) one_lt_two
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hk'
  have := hn (2 ^ k)
  push_cast at this
  linarith [hw (2 ^ k • a), hk k]

theorem grothendieckAddGroupBound (hsub : ∀ a b, q (a + b) ≤ q a + q b)
    (hMulLeAdd_2 : ∀ a, 2 * q a ≤ q (a + a)) (hlowImpl : ∀ b, ∃ r, ∀ u, q u + r ≤ q (b + u)) :
    ∃ p : GrothendieckAddGroup M → ℝ, CiInfLeCondition p ∧
      (∀ a b c, ValuationSubmonoidCondition q a b c → p (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) ≤ c) ∧
      ∀ a, q a ≤ p (GrothendieckAddGroup.of a) := by
  obtain ⟨S, hS⟩ : ∃ S : GrothendieckAddGroup M → Set ℝ, ∀ ξ c, c ∈ S ξ ↔
      ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ ValuationSubmonoidCondition q a b c :=
    ⟨fun ξ c => ∃ a b, ξ + GrothendieckAddGroup.of b = GrothendieckAddGroup.of a ∧ ValuationSubmonoidCondition q a b c,
      fun _ _ => Iff.rfl⟩
  have hNeInProof (ξ) : (S ξ).Nonempty := by
    obtain ⟨a, b, hab⟩ := degIdentity_4 ξ
    obtain ⟨r, hr⟩ := hlowImpl b
    exact ⟨q a - r, (hS _ _).2 ⟨a, b, hab, fun u => by linarith [hsub a u, hr u]⟩⟩
  have haddImpl {ξ η c c'} (hc : c ∈ S ξ) (hc' : c' ∈ S η) : c + c' ∈ S (ξ + η) := by
    obtain ⟨a, b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨a', b', hab', h'⟩ := (hS _ _).1 hc'
    exact (hS _ _).2 ⟨_, _, by rw [map_add, map_add, ← hab, ← hab']; abel, h.add h'⟩
  have hbdd (ξ) : BddBelow (S ξ) := by
    obtain ⟨c', hc'⟩ := hNeInProof (-ξ)
    refine ⟨-c', fun c hc => ?_⟩
    have := haddImpl hc hc'
    rw [add_neg_cancel, hS] at this
    obtain ⟨a, b, hab, h⟩ := this
    rw [zero_add, eq_comm, grothendieckAddGroupIffAdd] at hab
    obtain ⟨z, hz⟩ := hab
    have := h.mulOneInProof z 0
    rw [hz] at this
    linarith
  refine ⟨fun ξ => sInf (S ξ), fun ξ η => ?_,
    fun a b c h => csInf_le (hbdd _) ((hS _ _).2 ⟨a, b, sub_add_cancel _ _, h⟩),
    fun a => le_csInf (hNeInProof _) fun c hc => ?_⟩
  · exact sub_le_iff_le_add.1 (le_csInf (hNeInProof ξ) fun c hc => sub_le_comm.1
      (le_csInf (hNeInProof η) fun c' hc' => sub_le_iff_le_add'.2 (csInf_le (hbdd _) (haddImpl hc hc'))))
  · obtain ⟨a', b, hab, h⟩ := (hS _ _).1 hc
    obtain ⟨z, hz⟩ := grothendieckAddGroupIffAdd.1 ((map_add _ _ _).trans hab)
    obtain ⟨r, hr⟩ := hlowImpl (z + b)
    refine vLeH hMulLeAdd_2 hr fun u => ?_
    have := h.mulOneInProof z u
    rw [← hz] at this
    abel_nf at this ⊢
    linarith

def adjoinLeSubmodule (X : AddSubmonoid (M × ℝ)) (q : M → ℝ) (a : M) : ℝ := ⨅ x : X, (q (a + x.1.1) - x.1.2)

section adjoinLeSubmodule
variable {X : AddSubmonoid (M × ℝ)}
  (hb : ∀ a, BddBelow (Set.range fun x : X => q (a + x.1.1) - x.1.2))
include hb

theorem addBound_336 (a : M) {x : M × ℝ} (hx : x ∈ X) : adjoinLeSubmodule X q a ≤ q (a + x.1) - x.2 :=
  ciInf_le (hb a) ⟨x, hx⟩

theorem ValuationSubmonoidCondition.adjoinLeSubmodule (h : ValuationSubmonoidCondition q a b c) : ValuationSubmonoidCondition (adjoinLeSubmodule X q) a b c := fun u =>
  sub_le_iff_le_add.1 (le_ciInf fun x => by
    have := h (u + x.1.1)
    simp only [← add_assoc] at this
    linarith [addBound_336 hb (a + u) x.2])

theorem addBound_151 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (a b : M) :
    adjoinLeSubmodule X q (a + b) ≤ adjoinLeSubmodule X q a + adjoinLeSubmodule X q b :=
  sub_le_iff_le_add.1 (le_ciInf fun x => sub_le_comm.1 (le_ciInf fun y => by
    have h1 := addBound_336 hb (a + b) (add_mem x.2 y.2)
    have := hsub (a + x.1.1) (b + y.1.1)
    rw [add_add_add_comm] at this
    simp only [Prod.fst_add, Prod.snd_add] at h1
    linarith))

theorem mulLeAdd_18 (hsub : ∀ a b, q (a + b) ≤ q a + q b) (hMulLeAdd_2 : ∀ a, 2 * q a ≤ q (a + a))
    (hX : ∀ x ∈ X, q x.1 ≤ x.2) (a : M) : 2 * adjoinLeSubmodule X q a ≤ adjoinLeSubmodule X q (a + a) :=
  le_ciInf fun x => by
    have := hMulLeAdd_2 (a + x.1.1)
    rw [add_add_add_comm, ← add_assoc] at this
    linarith [hsub (a + a + x.1.1) x.1.1, hX _ x.2, addBound_336 hb a x.2]

theorem addBound_170 {x : M × ℝ} (hx : x ∈ X) (u : M) : adjoinLeSubmodule X q u + x.2 ≤ adjoinLeSubmodule X q (x.1 + u) :=
  le_ciInf fun y => by
    have := addBound_336 hb u (add_mem hx y.2)
    simp only [Prod.fst_add, Prod.snd_add, ← add_assoc] at this
    rw [add_comm u] at this
    linarith

end adjoinLeSubmodule

end ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory
