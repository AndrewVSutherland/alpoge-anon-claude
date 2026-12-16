module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.DetGtFromBlocks2
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.InlInrIdentity
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.ScalarColumnImage
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.HsNeIffTheory
open ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset BinaryIndex} {j : ℕ} (φ : GNonnegMonoGNonnegData (MoveCarrier E))

open Classical in
private def inlInr_83 (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    MoveCarrier E → MoveCarrier_2 ρ' κ' I j → MoveCarrier_2 ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem inlInrEqInlLab {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ)
    (q : Matrix κ κ' ℤ) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ)
    (ω : UniformDyadicSample I j) (m : κ') (x : MoveCarrier E → MoveCarrier_2 ρ' κ' I j) :
    ∏ v, inlInr_83 p q v (x v) (inlLab s I E j r i ω v, if v ∈ algebraMapIdentity E then m else m₀) =
      ∑ r', if x = inlLab s' I E j r' m ω then p r' r * q i m else 0 := by
  by_cases hqm : q i m = 0
  · rw [prod_eq_zero (mem_univ (.inl false : MoveCarrier E))]
    · simp [hqm]
    · simp [inlInr_83, inlLab, algebraMapIdentity, hqm]
  have hx := hq i m hqm
  by_cases hx' : ∃ r', x = inlLab s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx'
    rw [sum_eq_single r' ?_ (by simp), if_pos rfl, Fintype.prod_sum_type, Fintype.prod_bool]
    · simp [inlInr_83, inlLab, algebraMapIdentity, hx, mul_comm]
    · exact fun b _ hb => if_neg fun h => hb (TypeCardLeCardOfSurjOnTheory.injectiveGtInlLab h).1.symm
  rw [sum_eq_zero fun r' _ => ?_]
  swap
  · exact if_neg fun h => hx' ⟨r', h⟩
  by_contra hNeInProof
  have hvImpl := fun v => prod_ne_zero_iff.1 hNeInProof v (mem_univ v)
  have ho := hvImpl (.inl false)
  have ht := hvImpl (.inl true)
  rcases h : x (.inl true) with ⟨_ | r', l'⟩ <;> simp [inlInr_83, inlLab, algebraMapIdentity, h] at ho ht
  refine hx' ⟨r', funext fun v => ?_⟩
  rcases v with (_ | _) | e
  · simpa [inlLab] using ho.1
  · simp [inlLab, h, ht.1]
  · simpa [inlInr_83, inlLab, algebraMapIdentity, hx] using hvImpl (.inr e)

theorem logBound_144 {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hvImpl : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i)
    (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ s' I j ≤ sSupInl φ s I j + φ.g (algebraMapIdentity E) * Real.log (Fintype.card κ') := by
  obtain ⟨m₀, -⟩ := Function.ne_iff.1 (Function.ne_iff.1 hs').choose_spec
  letI := Classical.decEq κ'
  refine ((inlEqSSup φ s').symm.trans_le (mulSumMulIteLe (N := injInjectiveGt inlMembership_2 m₀
    (cMFieldPropertiesInlLab s I E j)) (N' := cMFieldPropertiesInlLab s' I E j) (w := fun a => inlInProof_12 s I E j (.inl false) a.1) φ
    (.inl false) (inlInr_83 p q) (fun u' u => if u'.2.1 = u.2 ∧ u'.2.2 = u.1.2.2 then
      p u'.1 u.1.1 * q u.1.2.1 u.2 else 0) ?_ ?_ (pderivEqAeval_3 hs' hj) ?_)).trans_eq
    ((logIdentity_35 φ inlMembership_2 m₀ (pderivEqAeval_3 hs hj) _).trans
      (congrArg (· + φ.g (algebraMapIdentity E) * Real.log (Fintype.card κ')) (inlEqSSup φ s)))
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (inlInrEqInlLab p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    show _ = ∑ u' : ρ' × κ' × UniformDyadicSample I j, _
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun r' _ => ?_
    rw [sum_eq_single_of_mem m (mem_univ _), sum_eq_single_of_mem ω (mem_univ _)]
    · congr 1 <;> simp
    all_goals intro b _ hb; simp [hb]
  · rintro ⟨r', m', ω'⟩
    show (s'.v r' m' : ℚ) = ∑ u : (ρ × κ × UniformDyadicSample I j) × κ', _
    simp [injInjectiveGt, cMFieldPropertiesInlLab, hvImpl, Matrix.mul_apply, Fintype.sum_prod_type, sum_mul, ite_and]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ hk
    simp only [ne_eq, ite_eq_right_iff, not_imp] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    obtain ⟨hx, hb⟩ := hq i _ (right_ne_zero_of_mul hk)
    simpa [cMFieldPropertiesInlLab, injInjectiveGt, inlInProof_12, inlLab, hx] using hb

private theorem univIdentity_22 {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  have key (k : A → B) : #(univ.image k) = Nat.card (Quotient (Setoid.ker k)) := by
    rw [Nat.card_congr (Setoid.quotientKerEquivRange k), Nat.card_eq_card_toFinset,
      Set.toFinset_range]
  have hk : Setoid.ker (f ∘ e) = Setoid.ker g := Setoid.ext h
  have h1 : #(univ.image f) = #(univ.image (f ∘ e)) := by
    classical
    rw [← image_image, image_univ_equiv]
  rw [h1, key, key, hk]

theorem moveIdentity_24 {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) (x : PartitionPath BinaryIndex) :
    ioiLogUniv (x.move g) I j = ioiLogUniv x I j := by
  obtain ⟨e, he⟩ := elimInrIffLab hg j
  have key (Y : SamplePartition BinaryIndex) : logUniv_2 (Y.move g) I j = logUniv_2 Y I j := by
    unfold logUniv_2
    rw [univIdentity_22 e (he Y)]
  simp only [ioiLogUniv, PartitionPath.move, key]

theorem moveIdentity_21 (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') {g : Equiv.Perm (SampleSpace BinaryIndex)}
    (hg : Renaming g I) (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ ((s.mapLabels (PartitionPath.move g)).directSum s') I j = sSupInl φ (s.directSum s') I j := by
  have := UniformDyadicSample.nonempty_of_isPushforward hj
  have h : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' I E j).c u ≠ 0 := hs.imp (fun h => by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 h
    exact ⟨r, Function.ne_iff.1 hr⟩) fun h => pderivEqAeval_3 h hj
  obtain ⟨e, he⟩ := elimInrIffLab hg j
  unfold sSupInl
  rw [sSupEqInl φ (s.mapLabels (PartitionPath.move g)) s' hj h, sSupEqInl φ s s' hj h]
  simp only [FilteredColumnSystem.mapLabels, moveIdentity_24 hg]
  refine (RealDepData.matrixDepIdentity _ e (fun q a b => ?_) _).symm
  rcases q with _ | ⟨i, e'⟩
  · exact e.injective.eq_iff
  · exact he (s.x i e') a b

section scaleAndShiftColumn
variable [DecidableEq κ] (s : FilteredColumnSystem BinaryIndex ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem inlIdentity_77 (z : MoveCarrier E → MoveCarrier_2 ρ κ I j) :
    tendstoGtElimDistinct (s.scaleAndShiftColumn i a c) I E j z =
      (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * tendstoGtElimDistinct s I E j z := by
  simp only [tendstoGtElimDistinct, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  rw [show inlLab (s.scaleAndShiftColumn i a c) I E j r i' ω = inlLab s I E j r i' ω from rfl]
  by_cases hz : z = inlLab s I E j r i' ω
  · subst hz
    by_cases hi : i' = i <;> simp [FilteredColumnSystem.scaleAndShiftColumn, inlLab, hi]
  · simp [hz]

private theorem inlInrIdentity_7 (n : ℕ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
    moveCarrier (s.scaleAndShiftColumn i a c) I E j n τ = (a : ℚ) ^ inlInr_17 τ i • moveCarrier s I E j n τ := by
  funext z
  simp only [moveCarrier, zMemRange, Pi.smul_apply, smul_eq_mul]
  split_ifs with hτ
  · simp only [tensorPower, inlIdentity_77, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one]
    congr 2
    convert hτ (.inl false) (.inl i)
  · simp

private theorem inlInlInr_2 (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
    gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInProof_20 (s.scaleAndShiftColumn i a c) I E j) τ =
      gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInProof_20 s I E j) τ + c * inlInr_17 τ i := by
  have key (i' : κ) : ((if i' = i then s.β i' + c else s.β i') - ioiLogUniv (s.x i') I j) *
      (τ (.inl false) (.inl i') : ℝ) = (s.β i' - ioiLogUniv (s.x i') I j) * τ (.inl false) (.inl i') +
      if i' = i then c * τ (.inl false) (.inl i') else 0 := by
    split_ifs <;> ring
  simp [gNonneg, inlInProof_20, Fintype.sum_sum_type, FilteredColumnSystem.scaleAndShiftColumn, key, sum_add_distrib, inlInr_17]

theorem haCastNeZeroEq (ha : a ≠ 0)
    (h : ∀ {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.scaleAndShiftColumn i a 1).v ≠ 0)
    (hj : #I ≤ j) :
    sSupInl φ (s.scaleAndShiftColumn i a 1) I j = sSupInl φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hNeInProof (n : ℕ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
      moveCarrier (s.scaleAndShiftColumn i a 1) I E j n τ ≠ 0 ↔ moveCarrier s I E j n τ ≠ 0 := by
    rw [inlInrIdentity_7]
    exact smul_ne_zero_iff_right (pow_ne_zero _ ha')
  have key (n : ℕ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) (hp : moveCarrier s I E j n τ ≠ 0) :
      φ.val (moveCarrier (s.scaleAndShiftColumn i a 1) I E j n τ) +
        gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInProof_20 (s.scaleAndShiftColumn i a 1) I E j) τ =
      φ.val (moveCarrier s I E j n τ) + gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInProof_20 s I E j) τ := by
    rw [inlInrIdentity_7, powEqSub φ ha' h hp, inlInlInr_2]
    ring
  rw [sSupInl, sSupInl, inlIdentity_17, inlIdentity_17]
  exact le_antisymm
    (sSupLeB φ _ _ _ _ (valueNeZero_129 hs' hj) fun n τ hp =>
      ⟨(hNeInProof n τ).1 hp, (key n τ ((hNeInProof n τ).1 hp)).le⟩)
    (sSupLeB φ _ _ _ _ (valueNeZero_129 hs hj) fun n τ hp =>
      ⟨(hNeInProof n τ).2 hp, (key n τ hp).ge⟩)

end scaleAndShiftColumn
end ArithmeticProofFramework.FlatRealization.HsNeIffTheory
