module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.AppEqRel

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework

namespace RealValuedLattice
variable {L L' : Type*} [Lattice L] [RealValuedLattice L] [Lattice L'] [RealValuedLattice L']

theorem relBound_77 (a b : L) : rel a b ≤ rankDistance a b := by
  linarith [relIdentity_2 a b, relNonneg b a]

theorem relBound_60 (a b a' b' : L) : rel a b ≤ rel a' b' + rankDistance a a' + rankDistance b b' := by
  linarith [relBound_2 a a' b, relBound_2 a' b' b, relBound_77 a a', relBound_77 b' b,
    supCommInfCommEq b' b]

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ isAlgClosedIsLocalRing {b | ∃ b', P b b'})
include short

theorem addLeAddShortLe {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : rankDistance a' b' ≤ rankDistance a b := by
  linarith [relIdentity_2 a b, relIdentity_2 a' b', short ha hb, short hb ha]

include dense

theorem existsDenseOneDivPosOfNat_2 (a : L) : ∃ c : L', ∀ x x', P x x' → rankDistance c x' ≤ rankDistance a x := by
  choose b hP hb using fun n : ℕ => dense a _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose b' hP using hP
  have hb0Impl : Tendsto (fun n => rankDistance a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => valueNonneg_8 _ _) (fun n => (hb n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := existsLimSig b' fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [addLeAddShortLe short (hP m) (hP n), relBound_4 (b m) a (b n), supCommInfCommEq (b m) a, hb m,
      hb n, Nat.one_div_le_one_div (α := ℝ) hm, Nat.one_div_le_one_div (α := ℝ) hn]
  refine ⟨c, fun x x' hx =>
    ge_of_tendsto' (by simpa using (hc.add hb0Impl).add_const (rankDistance a x)) fun n => ?_⟩
  linarith [relBound_4 c (b' n) x', supCommInfCommEq c (b' n), addLeAddShortLe short (hP n) hx,
    relBound_4 (b n) a x, supCommInfCommEq (b n) a]

theorem existsShortDense (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose g hg using existsDenseOneDivPosOfNat_2 short dense
  have isOpenMemTarget : ∀ a {ε : ℝ}, 0 < ε → ∃ x x', P x x' ∧ rankDistance a x < ε ∧ rankDistance (g a) x' < ε := fun a ε hε => by
    obtain ⟨x, ⟨x', hx⟩, h⟩ := dense a ε hε
    exact ⟨x, x', hx, h, (hg a x x' hx).trans_lt h⟩
  have hrel : ∀ a b, rel (g a) (g b) ≤ rel a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, x', hx, h1, h2⟩ := isOpenMemTarget a (by positivity : 0 < ε / 4)
    obtain ⟨y, y', hy, h3, h4⟩ := isOpenMemTarget b (by positivity : 0 < ε / 4)
    linarith [relBound_60 (g a) (g b) x' y', short hx hy, relBound_60 x y a b, supCommInfCommEq x a,
      supCommInfCommEq y b]
  have hvalImpl : ∀ a, val (g a) = val a := fun a => sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨x, x', hx, h1, h2⟩ := isOpenMemTarget a (by positivity : 0 < ε / 2)
      have e := subBound (g a) x'
      rw [val_eq hx] at e
      linarith [abs_sub_le (val (g a)) (val x) (val a), abs_sub_comm (val x) (val a),
        subBound a x]
  exact ⟨⟨g, fun a b h => aLeB ((hrel a b).trans (relEqZero h).le)⟩, fun a a' ha =>
    aEqB_5 (le_antisymm ((hg a a a' ha).trans (valueEqZero_30 a).le) (valueNonneg_8 _ _)), hvalImpl⟩
end Extend

theorem cBound_5 {s : Set L} (dense : ∀ a, a ∈ isAlgClosedIsLocalRing s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, rankDistance a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c)
    (a : L) : f a ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hfaImpl⟩ := hf a ε hε
  obtain ⟨b, hb, hab⟩ := dense a δ hδ
  linarith [hfaImpl b hab, h b hb]

end RealValuedLattice

namespace CompleteRankLattice
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L']

theorem supLeIndEq {f : L → L'} (hf : Monotone f) (hvImpl : ∀ a, val (f a) = val a) {x a b : L}
    (ha : a ≤ x) (hb : b ≤ x) (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) :
    f x = f a ⊔ f b := by
  refine (RealValuedLattice.aEqB_3 (sup_le (hf ha) (hf hb)) ?_).symm
  have hm := RealValuedLattice.val_sup_add_val_inf (f a) (f b)
  rw [disjoint_iff.mp ind, CompleteRankLattice.val_bot] at hm
  linarith [hvImpl a, hvImpl b, hvImpl x]

end CompleteRankLattice

end ArithmeticProofFramework
