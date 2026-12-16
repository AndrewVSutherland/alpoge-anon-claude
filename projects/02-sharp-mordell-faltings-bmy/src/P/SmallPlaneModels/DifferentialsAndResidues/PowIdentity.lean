module
public import P.SmallPlaneModels.DifferentialsAndResidues.IffSubLtOut
public import P.SmallPlaneModels.DifferentialsAndResidues.ValueEqZero

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private theorem hEqSum (hx : CoeffSubfieldCondition k x) (h : F) :
    h = ∑ i : Fin p, subLt p x h i ^ p * x ^ (i : ℕ) := by
  have hu := sumIdentity_45 p hx h
  rw [subLt, dite_eq_left hu]
  exact hu.exists.choose_spec

private theorem addIffSub {m : ℤ} {i : ℕ} (hi : i < p) :
    (p : ℤ) * m + i = -1 ↔ m = -1 ∧ i = p - 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have hi0Impl : (0 : ℤ) ≤ i := by positivity
  constructor
  · intro h
    have hm : m = -1 := by
      rcases lt_trichotomy m (-1) with hm | hm | hm
      · have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      · exact hm
      · have : (p : ℤ) * 0 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    subst hm
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast [Nat.cast_sub hp]
    ring

omit [IsAlgClosed k] [submoduleInProof_4 k F] [CharP F p] in
private theorem valuationIdentityBound_7 (P : valuationSubringInProof k F) {u : F} (hu : P.valuationIdentity u = 1) (c : Fin p → F) {g : F}
    (hg : g = ∑ i : Fin p, c i ^ p * u ^ (i : ℕ)) (j : Fin p) (hj : c j ≠ 0) :
    P.valuationIdentity g ≤ p * P.valuationIdentity (c j) + (j : ℕ) := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [valuationSubringInProof.valuationIdentity] at hu
  set a : Fin p → F := fun i => c i ^ p * u ^ (i : ℕ) with ha
  have hValuationIdentityIdentity_24 : ∀ i, c i ≠ 0 → P.valuationIdentity (a i) = p * P.valuationIdentity (c i) + (i : ℕ) := fun i hi => by
    rw [ha, P.orderIdentity_2 (pow_ne_zero _ hi) (pow_ne_zero _ u0), ← zpow_natCast (c i),
      ← zpow_natCast u, P.valuationIdentityIdentity, P.valuationIdentityIdentity, hu, mul_one]
  have valueNeZero_44 : ∀ i, c i ≠ 0 → a i ≠ 0 := fun i hi =>
    mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ u0)
  have : Nonempty (Fin p) := ⟨j⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => P.1 (a i))
    Finset.univ_nonempty
  have hj0 : P.1 (a j) ≠ 0 := (map_ne_zero _).2 (valueNeZero_44 j hj)
  have hi₀ : a i₀ ≠ 0 := by
    intro e
    have := hmax j (Finset.mem_univ _)
    rw [e, map_zero] at this
    exact hj0 (le_antisymm this zero_le)
  have hc₀ : c i₀ ≠ 0 := by
    intro e
    exact hi₀ (by simp [ha, e, (Fact.out : p.Prime).ne_zero])
  have hlt : ∀ i ∈ Finset.univ.erase i₀, P.1 (a i) < P.1 (a i₀) := by
    intro i hi
    have hNeInProof : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hci : c i = 0
    · rw [show a i = 0 by simp [ha, hci, (Fact.out : p.Prime).ne_zero], map_zero]
      exact zero_lt_iff.2 ((map_ne_zero _).2 hi₀)
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) fun e => hNeInProof ?_
    have e' : P.valuationIdentity (a i) = P.valuationIdentity (a i₀) := by rw [valuationSubringInProof.valuationIdentity, valuationSubringInProof.valuationIdentity, e]
    rw [hValuationIdentityIdentity_24 i hci, hValuationIdentityIdentity_24 i₀ hc₀] at e'
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hi₀' : ((i₀ : ℕ) : ℤ) < p := by exact_mod_cast i₀.2
    have key : ((i : ℕ) : ℤ) - (i₀ : ℕ) = p * (P.valuationIdentity (c i₀) - P.valuationIdentity (c i)) := by linarith
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy (P.valuationIdentity (c i₀) - P.valuationIdentity (c i)) 0 with hm | hm | hm
    · have : (p : ℤ) * (P.valuationIdentity (c i₀) - P.valuationIdentity (c i)) ≤ p * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i : ℕ) := by positivity
      linarith
    · rw [hm, mul_zero, sub_eq_zero] at key
      exact Fin.ext (by exact_mod_cast key)
    · have : (p : ℤ) * 1 ≤ p * (P.valuationIdentity (c i₀) - P.valuationIdentity (c i)) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i₀ : ℕ) := by positivity
      linarith
  have hg' : P.1 g = P.1 (a i₀) := by
    rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact P.1.map_add_eq_of_lt_left (P.1.map_sum_lt ((map_ne_zero _).2 hi₀) hlt)
  have hle : P.1 (a j) ≤ P.1 (a i₀) := hmax j (Finset.mem_univ _)
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, map_zero] at hg'
    exact (map_ne_zero _).2 hi₀ hg'.symm
  rw [P.subtypeIdentity (valueNeZero_44 j hj), P.subtypeIdentity hi₀, WithZero.exp_le_exp, neg_le_neg_iff] at hle
  have : P.valuationIdentity g = P.valuationIdentity (a i₀) := by rw [valuationSubringInProof.valuationIdentity, valuationSubringInProof.valuationIdentity, hg']
  rw [this, ← hValuationIdentityIdentity_24 j hj]
  exact hle

private theorem valuationIdentityBound_4 (P : valuationSubringInProof k F) {g : F} (hc : subLtOut p P.u g ≠ 0) :
    P.valuationIdentity g ≤ p * P.valuationIdentity (subLtOut p P.u g) + (p - 1 : ℕ) :=
  valuationIdentityBound_7 p P P.withZeroIdentity.2.1 _ (hEqSum p (transcendentalIsSeparable P) g)
    ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ hc

theorem valuationIdentityBound_3 (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) {h : F} (hh : h ≠ 0)
    (hc : subLtOut p x h ≠ 0) :
    (P.valuationIdentity h + valuationIdentity_12 k x P) / (p : ℤ) ≤ P.valuationIdentity (subLtOut p x h) + valuationIdentity_12 k x P := by
  have hu := transcendentalIsSeparable (k := k) P
  have hd : derivationRatFunc k P.u x ≠ 0 := (iffMulIdentityOneIdentity hu).1 hx
  have hSubmoduleIdentity_9 := mulIdentity_165 p hu hx h
  have hc' : subLtOut p P.u (h * derivationRatFunc k P.u x) ≠ 0 := by
    rw [hSubmoduleIdentity_9]
    exact mul_ne_zero hc hd
  have key := valuationIdentityBound_4 p P hc'
  rw [hSubmoduleIdentity_9, P.orderIdentity_2 hc hd, P.orderIdentity_2 hh hd] at key
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hp] at key
  rw [valuationIdentity_12, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp0]
  nlinarith

private theorem sumIdentity_377 (P : valuationSubringInProof k F) {ι : Type} (s : Finset ι) (f : ι → F) :
    existsPresheafStalk k P.u P (∑ i ∈ s, f i) = ∑ i ∈ s, existsPresheafStalk k P.u P (f i) := by
  classical
  have hu := transcendentalIsSeparable (k := k) P
  refine Finset.induction_on s (by simpa using algebraMapEqMul hu P 0 0) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, huHcardIdentity hu P, ih, Finset.sum_insert ha]

private theorem algebraMapEqSum_2 (P : valuationSubringInProof k F) (s : Finset ℕ) (a : ℕ → k) (e : ℕ → ℤ) {r : F}
    (hr : P.1 r ≤ 1) :
    existsPresheafStalk k P.u P (∑ j ∈ s, algebraMap k F (a j) * P.u ^ e j + r) =
      ∑ j ∈ s, a j * if e j = -1 then 1 else 0 := by
  have hu := transcendentalIsSeparable (k := k) P
  rw [huHcardIdentity hu P, sumIdentity_377 P,
    valueEqZero_67 hu P (by rwa [oneIdentity_3 hu, mul_one]), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [algebraMapEqMul hu P, powIdentity_33]

private theorem analyticOnNhdLeDeriv (P : valuationSubringInProof k F) {f : F} (hf : P.1 f ≤ 1) (n : ℕ) :
    ∃ (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      f = ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j + P.u ^ n * r := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, r, hr, hfr⟩ := ih
    obtain ⟨b, g, hg, hrgImpl⟩ := algebraMapIdentity_107 P hr
    refine ⟨fun j => if j < n then a j else b, g, hg, ?_⟩
    have hs : ∑ j ∈ Finset.range n, algebraMap k F (if j < n then a j else b) * P.u ^ j =
        ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    show f = ∑ j ∈ Finset.range (n + 1), algebraMap k F (if j < n then a j else b) * P.u ^ j +
      P.u ^ (n + 1) * g
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), hs, hfr, hrgImpl]
    ring

private theorem rangeIdentity_126 (P : valuationSubringInProof k F) (c : F) :
    ∃ (N : ℕ) (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      c = ∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r := by
  have u0 := P.withZeroIdentity.2.2
  have hf : P.1 (c * P.u ^ (-P.valuationIdentity c).toNat) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← P.vAddIffValuation, P.orderIdentity_2 hc (pow_ne_zero _ u0), ← zpow_natCast, P.valuationIdentityIdentity,
      P.withZeroIdentity.2.1]
    omega
  obtain ⟨a, r, hr, he⟩ := analyticOnNhdLeDeriv P hf (-P.valuationIdentity c).toNat
  refine ⟨(-P.valuationIdentity c).toNat, a, r, hr, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (-P.valuationIdentity c).toNat u0)
  rw [he, add_mul, Finset.sum_mul, mul_comm r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← zpow_natCast P.u (-P.valuationIdentity c).toNat, ← zpow_add₀ u0, sub_add_cancel,
    zpow_natCast]

private theorem powIdentity_419 (P : valuationSubringInProof k F) (c : F) {i : ℕ} (hi : i < p) :
    existsPresheafStalk k P.u P (c ^ p * P.u ^ i) = if i = p - 1 then existsPresheafStalk k P.u P c ^ p else 0 := by
  have : CharP k p := ((algebraMap k F).charP_iff_charP p).2 inferInstance
  obtain ⟨N, a, r, hr, rfl⟩ := rangeIdentity_126 P c
  have u0 := P.withZeroIdentity.2.2
  have hu1 : P.1 P.u ≤ 1 := (P.vAddIffValuation _).1 (by rw [P.withZeroIdentity.2.1]; norm_num)
  have hr' : P.1 (r ^ p * P.u ^ i) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hr _) (pow_le_one' hu1 _)
  have hexpImpl : (∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r) ^ p *
      P.u ^ i = ∑ j ∈ Finset.range N, algebraMap k F (a j ^ p) *
        P.u ^ ((p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) + r ^ p * P.u ^ i := by
    rw [add_pow_char, sum_pow_char, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, mul_comm (p : ℤ), zpow_add₀ u0, zpow_mul, mul_assoc]
    simp only [zpow_natCast]
  rw [hexpImpl, algebraMapEqSum_2 P _ _ (fun j => (p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) hr',
    algebraMapEqSum_2 P _ _ (fun j => (j : ℤ) - N) hr]
  split_ifs with hip
  · subst hip
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := addIffSub p (m := (j : ℤ) - N) hi
    simp only [and_true] at hiff
    rw [mul_pow]
    by_cases hj : (j : ℤ) - N = -1
    · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, one_pow]
    · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, zero_pow (Fact.out : p.Prime).ne_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hip ((addIffSub p hi).1 h).2, mul_zero]

private theorem powIdentity_329 (P : valuationSubringInProof k F) (g : F) :
    existsPresheafStalk k P.u P (subLtOut p P.u g) ^ p = existsPresheafStalk k P.u P g := by
  have hu := transcendentalIsSeparable (k := k) P
  have e := hEqSum p hu g
  conv_rhs => rw [e]
  rw [sumIdentity_377 P,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [powIdentity_419 p P _ (Fin.is_lt _), ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [powIdentity_419 p P _ i.2, ite_eq_right fun h => hi (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem powIdentity_63 (hx : CoeffSubfieldCondition k x) (P : valuationSubringInProof k F) (h : F) :
    existsPresheafStalk k x P (subLtOut p x h) ^ p = existsPresheafStalk k x P h := by
  have hu := transcendentalIsSeparable (k := k) P
  have hself : ∀ y, existsPresheafStalk k P.u P y = valuationIdentityToNat P y := fun y => by
    rw [existsPresheafStalk, oneIdentity_3 hu, mul_one]
  have := powIdentity_329 p P (h * derivationRatFunc k P.u x)
  rw [mulIdentity_165 p hu hx h, hself, hself] at this
  exact this

end FunctionFieldDifferentials
