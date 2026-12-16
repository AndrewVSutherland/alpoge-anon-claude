module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition
import Mathlib.Computability.RE
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Arithmetic.Roth.Subspace

open Encodable

section Integers

variable {α : Type} [Primcodable α]

private theorem encodeEqMul_2 (m : ℕ) : encode (Int.ofNat m) = 2 * m := rfl

private theorem encodeEqAdd (m : ℕ) : encode (Int.negSucc m) = 2 * m + 1 := rfl

private theorem toNatEqEncode (z : ℤ) :
    z.toNat = if encode z % 2 = 0 then encode z / 2 else 0 := by
  rcases z with m | m
  · show m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · show 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem natAbsEqEncode (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · show m = (2 * m + 1) / 2
    omega
  · show m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem encodeEqMul_3 (a b : ℕ) :
    encode ((a : ℤ) - b) = if b ≤ a then 2 * (a - b) else 2 * (b - a) - 1 := by
  split_ifs with h
  · have e : (a : ℤ) - b = Int.ofNat (a - b) := by rw [Int.ofNat_eq_natCast]; omega
    rw [e, encodeEqMul_2]
  · have e : (a : ℤ) - b = Int.negSucc (b - a - 1) := by rw [Int.negSucc_eq]; omega
    rw [e, encodeEqAdd]
    omega

private theorem primrecGtToNat {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).toNat :=
  ((Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).comp (Primrec.encode.comp hf)).of_eq fun a =>
    (toNatEqEncode (f a)).symm

private theorem primrecNatAbs {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (natAbsEqEncode (f a)).symm

private theorem primrecGtSub {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a : ℤ) - g a :=
  Primrec.encode_iff.1 ((Primrec.ite (Primrec.nat_le.comp hg hf)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf))
      (Primrec.const 1))).of_eq fun _ => (encodeEqMul_3 _ _).symm)

private theorem zEqToNat (z : ℤ) : z = (z.toNat : ℤ) - ((z.natAbs - z.toNat : ℕ) : ℤ) := by
  omega

private theorem primrecGt_13 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a : ℤ) :=
  (primrecGtSub hf (Primrec.const 0)).of_eq fun a => by simp

private theorem primrecGtAdd {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := by
  refine (primrecGtSub
    (Primrec.nat_add.comp (primrecGtToNat hf) (primrecGtToNat hg))
    (Primrec.nat_add.comp (Primrec.nat_sub.comp (primrecNatAbs hf) (primrecGtToNat hf))
      (Primrec.nat_sub.comp (primrecNatAbs hg) (primrecGtToNat hg)))).of_eq fun a => ?_
  conv_rhs => rw [zEqToNat (f a), zEqToNat (g a)]
  push_cast
  ring

private theorem primrecGtMul {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := by
  have hpf := primrecGtToNat hf
  have hpg := primrecGtToNat hg
  have hnfImpl := Primrec.nat_sub.comp (primrecNatAbs hf) hpf
  have hng := Primrec.nat_sub.comp (primrecNatAbs hg) hpg
  refine (primrecGtSub
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hpg) (Primrec.nat_mul.comp hnfImpl hng))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hng) (Primrec.nat_mul.comp hnfImpl hpg))).of_eq
    fun a => ?_
  conv_rhs => rw [zEqToNat (f a), zEqToNat (g a)]
  push_cast
  ring

end Integers

section Search

variable {α : Type} [Primcodable α]

private theorem primrecGtSum {M : Type} [AddCommMonoid M] [Primcodable M]
    (haddImpl : Primrec fun p : M × M => p.1 + p.2) :
    ∀ {n : ℕ} {f : α → Fin n → M}, (∀ i, Primrec fun a => f a i) → Primrec fun a => ∑ i, f a i
  | 0, f, _ => by simpa using (Primrec.const (0 : M) : Primrec fun _ : α => (0 : M))
  | n + 1, f, hf => by
    simp only [Fin.sum_univ_succ]
    exact haddImpl.comp ((hf 0).pair (primrecGtSum haddImpl fun i => hf i.succ))

private theorem primrecPredGt :
    ∀ {n : ℕ} {P : α → Fin n → Prop}, (∀ i, PrimrecPred fun a => P a i) →
      PrimrecPred fun a => ∀ i, P a i
  | 0, P, _ => (Primrec.primrecPred (p := fun _ : α => True) (by simpa using
      (Primrec.const true : Primrec fun _ : α => true))).of_eq fun a => by simp
  | n + 1, P, hP => ((hP 0).and (primrecPredGt fun i => hP i.succ)).of_eq fun _ =>
      Fin.forall_fin_succ.symm

private theorem primrecGt_35 {σ : Type} [Primcodable σ] {n : ℕ} {f : α → Fin n → σ}
    (hf : Primrec f) (i : Fin n) : Primrec fun a => f a i :=
  Primrec.fin_app.comp hf (Primrec.const i)

private theorem primrecPredPrime : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun m p : ℕ => ¬ p % m = 0 ∨ m = 1 :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not).or
      (Primrec.eq.comp Primrec.fst (Primrec.const 1))
  refine ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq fun p => ?_
  rw [Nat.prime_def_lt]
  exact and_congr_right fun _ => forall₂_congr fun m _ => by
    rw [Nat.dvd_iff_mod_eq_zero, imp_iff_not_or]
    exact Iff.rfl

private abbrev arithmeticRoth_127 (s L D : ℕ) :=
  (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) × (Fin L → ℤ)

variable {s L D : ℕ}

private def boundedDegree_38 (x : arithmeticRoth_127 s L D) : ℕ :=
  ∑ i, x.1 i + ∑ r, ∑ i, (x.2.1 r i).natAbs + ∑ r, ∑ d, (x.2.2.1 r d).natAbs +
    ∑ r, (x.2.2.2 r).natAbs

private def arithmeticRoth_129 (N k : ℕ) : Fin s → ℕ := fun i => k / (N + 1) ^ (i : ℕ) % (N + 1)

private def arithmeticRoth_105 (N k : ℕ) : Fin D → ℤ :=
  fun d => ((k / (2 * N + 1) ^ (d : ℕ) % (2 * N + 1) : ℕ) : ℤ) - N

private def PrimeRangeCondition_4 (y : arithmeticRoth_127 s L D × ℕ) : Prop :=
  (∀ i, (y.1.1 i).Prime) ∧ ∃ k ∈ List.range ((y.2 + 1) ^ s),
    ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
      ArithmeticRothCondition_43 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (arithmeticRoth_129 y.2 k) (arithmeticRoth_105 y.2 k')

private theorem primrecBoundedDegree : Primrec (boundedDegree_38 (s := s) (L := L) (D := D)) := by
  have hn : Primrec fun p : ℕ × ℕ => p.1 + p.2 := Primrec.nat_add
  have h1 : Primrec fun x : arithmeticRoth_127 s L D => x.1 := Primrec.fst
  have h2 : Primrec fun x : arithmeticRoth_127 s L D => x.2.1 := Primrec.fst.comp Primrec.snd
  have h3 : Primrec fun x : arithmeticRoth_127 s L D => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h4 : Primrec fun x : arithmeticRoth_127 s L D => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (primrecGtSum hn fun i => primrecGt_35 h1 i)
    (primrecGtSum hn fun r => primrecGtSum hn fun i =>
      primrecNatAbs (primrecGt_35 (primrecGt_35 h2 r) i)))
    (primrecGtSum hn fun r => primrecGtSum hn fun d =>
      primrecNatAbs (primrecGt_35 (primrecGt_35 h3 r) d)))
    (primrecGtSum hn fun r => primrecNatAbs (primrecGt_35 h4 r))

private theorem primrecRelGt :
    PrimrecRel fun (k' : ℕ) (y : (arithmeticRoth_127 s L D × ℕ) × ℕ) =>
      ArithmeticRothCondition_43 y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (arithmeticRoth_129 y.1.2 y.2)
        (arithmeticRoth_105 y.1.2 k') := by
  have hz : Primrec fun p : ℤ × ℤ => p.1 + p.2 := primrecGtAdd Primrec.fst Primrec.snd
  have hx : Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) => p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hN : Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) => p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hk : Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hq : Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) => p.2.1.1.1 :=
    Primrec.fst.comp hx
  have hC : Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) => p.2.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hx)
  have hC' : Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) => p.2.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have hb : Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) => p.2.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have hpowImpl : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hbase : Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) => p.2.1.2 + 1 :=
    Primrec.nat_add.comp hN (Primrec.const 1)
  have hPrimrecIdentity : Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) => 2 * p.2.1.2 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const 1)
  have he : ∀ i : Fin s, Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) =>
      arithmeticRoth_129 (s := s) p.2.1.2 p.2.2 i := fun i =>
    Primrec.nat_mod.comp (Primrec.nat_div.comp hk (hpowImpl.comp hbase (Primrec.const (i : ℕ))))
      hbase
  have hw : ∀ d : Fin D, Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) =>
      arithmeticRoth_105 (D := D) p.2.1.2 p.1 d := fun d =>
    primrecGtSub (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (hpowImpl.comp hPrimrecIdentity (Primrec.const (d : ℕ)))) hPrimrecIdentity) hN
  have ht : ∀ (r : Fin L) (i : Fin s), Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) =>
      p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ arithmeticRoth_129 (s := s) p.2.1.2 p.2.2 i := fun r i =>
    (primrecGtMul (primrecGt_35 (primrecGt_35 hC r) i)
      (primrecGt_13 (hpowImpl.comp (primrecGt_35 hq i) (he i)))).of_eq fun _ => by
        rw [Nat.cast_pow]
  have ht' : ∀ (r : Fin L) (d : Fin D), Primrec fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) =>
      p.2.1.1.2.2.1 r d * arithmeticRoth_105 (D := D) p.2.1.2 p.1 d := fun r d =>
    primrecGtMul (primrecGt_35 (primrecGt_35 hC' r) d) (hw d)
  have mulLeAdd : ∀ r : Fin L, PrimrecPred fun p : ℕ × ((arithmeticRoth_127 s L D × ℕ) × ℕ) =>
      ∑ i, p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ arithmeticRoth_129 (s := s) p.2.1.2 p.2.2 i +
        ∑ d, p.2.1.1.2.2.1 r d * arithmeticRoth_105 (D := D) p.2.1.2 p.1 d = p.2.1.1.2.2.2 r := fun r =>
    Primrec.eq.comp (primrecGtAdd (primrecGtSum hz (ht r)) (primrecGtSum hz (ht' r)))
      (primrecGt_35 hb r)
  exact (primrecPredGt mulLeAdd).of_eq fun _ => Iff.rfl

private theorem primrecPredInProof :
    PrimrecPred (PrimeRangeCondition_4 (s := s) (L := L) (D := D)) := by
  have hpowImpl : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h1 : PrimrecPred fun y : (arithmeticRoth_127 s L D × ℕ) × ℕ =>
      ∃ k' ∈ List.range ((2 * y.1.2 + 1) ^ D),
        ArithmeticRothCondition_43 y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (arithmeticRoth_129 y.1.2 y.2)
          (arithmeticRoth_105 y.1.2 k') :=
    primrecRelGt.exists_mem_list.comp (Primrec.list_range.comp (hpowImpl.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)) (Primrec.const D))) Primrec.id
  have h2 : PrimrecRel fun (k : ℕ) (y : arithmeticRoth_127 s L D × ℕ) =>
      ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
        ArithmeticRothCondition_43 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (arithmeticRoth_129 y.2 k) (arithmeticRoth_105 y.2 k') :=
    h1.comp (Primrec.snd.pair Primrec.fst)
  have h3 := h2.exists_mem_list.comp (Primrec.list_range.comp (hpowImpl.comp
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (Primrec.const s))) Primrec.id
  have h4 : PrimrecPred fun y : arithmeticRoth_127 s L D × ℕ => ∀ i, (y.1.1 i).Prime :=
    primrecPredGt fun i =>
      primrecPredPrime.comp (primrecGt_35 (Primrec.fst.comp Primrec.fst) i)
  exact (h4.and h3).of_eq fun _ => Iff.rfl


private theorem boundedDegreeBound (x : arithmeticRoth_127 s L D) :
    (∀ i, x.1 i ≤ boundedDegree_38 x) ∧ (∀ r i, |x.2.1 r i| ≤ boundedDegree_38 x) ∧
      (∀ r d, |x.2.2.1 r d| ≤ boundedDegree_38 x) ∧ ∀ r, |x.2.2.2 r| ≤ boundedDegree_38 x := by
  have h1 : ∀ i, x.1 i ≤ ∑ i, x.1 i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∀ r i, (x.2.1 r i).natAbs ≤ ∑ r, ∑ i, (x.2.1 r i).natAbs := fun r i =>
    (Finset.single_le_sum (f := fun i => (x.2.1 r i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun r => ∑ i, (x.2.1 r i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h3 : ∀ r d, (x.2.2.1 r d).natAbs ≤ ∑ r, ∑ d, (x.2.2.1 r d).natAbs := fun r d =>
    (Finset.single_le_sum (f := fun d => (x.2.2.1 r d).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ d)).trans (Finset.single_le_sum (f := fun r => ∑ d, (x.2.2.1 r d).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h4 : ∀ r, (x.2.2.2 r).natAbs ≤ ∑ r, (x.2.2.2 r).natAbs := fun r =>
    Finset.single_le_sum (f := fun r => (x.2.2.2 r).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ r)
  unfold boundedDegree_38
  refine ⟨fun i => ?_, fun r i => ?_, fun r d => ?_, fun r => ?_⟩
  · have := h1 i
    omega
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h2 r i).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h3 r d).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h4 r).trans (by omega)

private theorem iffBoundedDegreePrime {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : PrimeCondition_30 B)
    (x : arithmeticRoth_127 s L D) :
    PrimeRangeCondition_4 (x, B s L D (boundedDegree_38 x)) ↔ (∀ i, (x.1 i).Prime) ∧
      ∃ (n : Fin s → ℕ) (z : Fin D → ℤ), ArithmeticRothCondition_43 x.1 x.2.1 x.2.2.1 x.2.2.2 n z := by
  refine and_congr_right fun hq => ⟨?_, ?_⟩
  · rintro ⟨k, -, k', -, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨n, z, h⟩
    obtain ⟨hs1, hs2Impl, hEquivIdentity, hSBound_4⟩ := boundedDegreeBound x
    obtain ⟨n', z', h', hn', hz'⟩ := hB s L D (boundedDegree_38 x) x.1 x.2.1 x.2.2.1 x.2.2.2 hq hs1 hs2Impl
      hEquivIdentity hSBound_4 n z h
    set N := B s L D (boundedDegree_38 x)
    let f : Fin s → Fin (N + 1) := fun i => ⟨n' i, Nat.lt_succ_of_le (hn' i)⟩
    let g : Fin D → Fin (2 * N + 1) := fun d => ⟨(z' d + N).toNat, by
      have := abs_le.1 (hz' d)
      omega⟩
    refine ⟨finFunctionFinEquiv f, List.mem_range.2 (finFunctionFinEquiv f).isLt,
      finFunctionFinEquiv g, List.mem_range.2 (finFunctionFinEquiv g).isLt, ?_⟩
    have e1 : arithmeticRoth_129 N (finFunctionFinEquiv f) = n' := funext fun i => by
      rw [arithmeticRoth_129, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
    have e2 : arithmeticRoth_105 N (finFunctionFinEquiv g) = z' := funext fun d => by
      rw [arithmeticRoth_105, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
      have := abs_le.1 (hz' d)
      show (((z' d + N).toNat : ℕ) : ℤ) - N = z' d
      omega
    rw [e1, e2]
    exact h'

theorem computableBoundedDegree : ComputablePrimeConditionCondition := by
  intro B hB finsuppSingle_53 s L D
  have hN : Computable fun x : arithmeticRoth_127 s L D => B (s, L, D, boundedDegree_38 x) :=
    hB.comp ((Computable.const s).pair ((Computable.const L).pair
      ((Computable.const D).pair primrecBoundedDegree.to_comp)))
  have hcomp : ComputablePred fun x : arithmeticRoth_127 s L D =>
      PrimeRangeCondition_4 (x, B (s, L, D, boundedDegree_38 x)) := by
    obtain ⟨inst, hdec⟩ := primrecPredInProof (s := s) (L := L) (D := D)
    exact ⟨fun x => inst _, hdec.to_comp.comp (Computable.id.pair hN)⟩
  exact hcomp.of_eq fun x => iffBoundedDegreePrime (B := fun s L D H => B (s, L, D, H)) finsuppSingle_53 x

end Search

end Arithmetic.Roth.Subspace
