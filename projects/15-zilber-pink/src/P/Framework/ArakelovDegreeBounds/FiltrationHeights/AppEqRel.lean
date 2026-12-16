module

public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework

namespace RealValuedLattice
variable {L L' L'' : Type*} [Lattice L] [RealValuedLattice L] [Lattice L'] [RealValuedLattice L'] [Lattice L'']
  [RealValuedLattice L'']

private theorem aEqB_121 {a b : L} (h : ∀ ε > 0, rankDistance a b ≤ ε) : a = b :=
  letI := metricSpaceInProof (L := L); eq_of_forall_dist_le h

private theorem addBound_31 (a b c d : L) : rankDistance (a ⊓ b) (c ⊓ d) ≤ rankDistance a c + rankDistance b d := by
  linarith [addBound_35 a c b d, valueNonneg_8 (a ⊔ b) (c ⊔ d)]

theorem subLeSubLeMapSupLe {f : L → L'} (hf : Monotone f)
    (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    rankDistance (f a) (f b) ≤ rankDistance a b := by
  unfold rankDistance
  linarith [strictMonotoneLe (le_inf (hf inf_le_left) (hf inf_le_right) : f (a ⊓ b) ≤ f a ⊓ f b),
    strictMonotoneLe (sup_le (hf le_sup_left) (hf le_sup_right) : f a ⊔ f b ≤ f (a ⊔ b)),
    hvImpl (a ⊔ b) (a ⊓ b) (inf_le_left.trans le_sup_left)]

theorem leAntisymmLeOfForallPosLeAddEq {s : Set L} (dense : ∀ a, a ∈ isAlgClosedIsLocalRing s) {f g : L → L'}
    (hf : ∀ a b, rankDistance (f a) (f b) ≤ rankDistance a b)
    (hg : ∀ a b, rankDistance (g a) (g b) ≤ rankDistance a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine aEqB_121 fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (by positivity)
  linarith [relBound_4 (f a) (f b) (g a), hf a b, (h b hb).symm ▸ hg b a, supCommInfCommEq b a]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b'))
  (dense : ∀ a, a ∈ isAlgClosedIsLocalRing {b | ∃ b', P b b'})
include val_eq inf

theorem valEqInfEq {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') :
    rankDistance a' b' = rankDistance a b := by
  rw [addIdentity_27, addIdentity_27, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem existsDenseOneDivPosOfNat (a : L) : ∃ c : L', ∀ x x', P x x' → rankDistance c x' ≤ rankDistance a x := by
  choose y hy hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose y' hy using hy
  have ht : Tendsto (fun n : ℕ => rankDistance a (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => valueNonneg_8 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := existsLimSig y' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨k, fun m hm n hn => by
      linarith [valEqInfEq val_eq inf (hy m) (hy n), hk m hm, hk n hn,
        relBound_4 (y m) a (y n), supCommInfCommEq (y m) a]⟩
  refine ⟨c, fun x x' hxx => ?_⟩
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.add ht).add_const (rankDistance a x))
    fun n => by linarith [relBound_4 c (y' n) x', supCommInfCommEq c (y' n), relBound_4 (y n) a x,
      valEqInfEq    val_eq inf (hy n) hxx, supCommInfCommEq (y n) a]

theorem appEqRel : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using existsDenseOneDivPosOfNat val_eq inf dense
  refine ⟨f, fun a a' h => ?_, fun a => ?_, fun a b => ?_⟩
  · exact aEqB_5 (le_antisymm (by simpa [valueEqZero_30] using hf a a a' h) (valueNonneg_8 _ _))
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 2) (by positivity)
    rw [Real.dist_eq]
    linarith [val_eq hx ▸ subBound (f a) x', abs_sub_le (val (f a)) (val x) (val a),
      subBound x a, hf a x x' hx, supCommInfCommEq x a]
  · refine aEqB_121 fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, hby⟩ := dense b (ε / 4) (by positivity)
    linarith [hf (a ⊓ b) _ _ (inf hx hy), addBound_31 a b x y, hf a x x' hx, hf b y y' hy,
      addBound_31 (f a) (f b) x' y', relBound_4 (f (a ⊓ b)) (x' ⊓ y') (f a ⊓ f b),
      supCommInfCommEq (x' ⊓ y') (f a ⊓ f b)]
end Extend
end RealValuedLattice

end ArithmeticProofFramework
