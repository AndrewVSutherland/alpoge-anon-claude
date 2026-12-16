module
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic.Roth.Subspace

open Encodable

private lemma encodeIdentity_2 (z : ℤ) :
    encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z <;> rfl

private lemma primrecEquiv_2 : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (encodeIdentity_2 z).symm)

private lemma primrecEquiv :
    Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← encodeIdentity_2, Equiv.apply_symm_apply])

private def toNatInProof_13 (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

private def arithmeticRoth_113 (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private lemma primrecToNat : Primrec toNatInProof_13 := by
  refine (Primrec.sumCasesOn primrecEquiv_2
    (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun z => ?_
  cases z with
  | ofNat n => change (n, 0) = (n, (-(n : ℤ)).toNat); simp
  | negSucc n => rfl

private lemma primrecInProof_42 : Primrec arithmeticRoth_113 := by
  have hle : PrimrecPred fun p : ℕ × ℕ => p.2 ≤ p.1 :=
    Primrec.nat_le.comp Primrec.snd Primrec.fst
  refine (Primrec.ite hle
    (primrecEquiv.comp
      (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd)))
    (primrecEquiv.comp
      (Primrec.sumInr.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1))))).of_eq ?_
  rintro ⟨a, b⟩
  simp only [arithmeticRoth_113]
  split_ifs with h
  · change ((a - b : ℕ) : ℤ) = _
    push_cast [h]
    ring
  · change Int.negSucc (b - a - 1) = _
    rw [Int.negSucc_eq]
    push_cast [show 1 ≤ b - a by omega, show a ≤ b by omega]
    ring

private lemma primrecInProof_41 : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h1 := primrecToNat.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := primrecToNat.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (primrecInProof_42.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
    (Primrec.nat_add.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [arithmeticRoth_113, toNatInProof_13]
  push_cast
  linear_combination hz + hw

private lemma primrecInProof_31 : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h1 := primrecToNat.comp (Primrec.fst : Primrec fun p : ℤ × ℤ => p.1)
  have h2 := primrecToNat.comp (Primrec.snd : Primrec fun p : ℤ × ℤ => p.2)
  refine (primrecInProof_42.comp (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.fst.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.snd.comp h2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp h1) (Primrec.snd.comp h2))
      (Primrec.nat_mul.comp (Primrec.snd.comp h1) (Primrec.fst.comp h2))))).of_eq ?_
  rintro ⟨z, w⟩
  have hz := Int.toNat_sub_toNat_neg z
  have hw := Int.toNat_sub_toNat_neg w
  simp only [arithmeticRoth_113, toNatInProof_13]
  push_cast
  linear_combination ((w.toNat : ℤ) - ((-w).toNat : ℤ)) * hz + z * hw

private lemma primrecSum_2 : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (primrecInProof_41.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun l => by induction l <;> simp_all

private def rangeGetD_2 (c w : List ℤ) : ℤ :=
  ((List.range c.length).map fun j => c.getD j 0 * w.getD (c.length - 1 - j) 0).sum

private def tailInProof_2 (c w : List ℤ) : List ℤ := w.tail ++ [rangeGetD_2 c w]

private def rangeGetD (c u0 : List ℤ) : List ℤ :=
  (List.range c.length).map fun i => u0.getD i 0

private def tailGetD (c u0 : List ℤ) (k : ℕ) : ℤ :=
  ((tailInProof_2 c)^[k] (rangeGetD c u0)).getD 0 0

private lemma ofFnEqGet (c : List ℤ) (s : Fin c.length → ℤ) :
    rangeGetD_2 c (List.ofFn s) = ∑ i : Fin c.length, c.get i * s (Fin.rev i) := by
  rw [← List.sum_ofFn, rangeGetD_2]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.rev, h1,
    show c.length - 1 - j < c.length by omega, show c.length - (j + 1) = c.length - 1 - j by omega]

private lemma ofFnEqTail (c : List ℤ) (hN : 0 < c.length) (s : Fin c.length → ℤ) :
    List.ofFn (recStep c.length (fun i => c.get i) s) = tailInProof_2 c (List.ofFn s) := by
  simp only [tailInProof_2]
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, recStep]
  split_ifs with h <;> dsimp only at h
  · rw [List.getElem_append_left (by simp; omega)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp [ofFnEqGet]

private lemma tailEqOfFn (c : List ℤ) (hN : 0 < c.length) (k : ℕ)
    (s : Fin c.length → ℤ) :
    (tailInProof_2 c)^[k] (List.ofFn s) =
      List.ofFn ((recStep c.length (fun i => c.get i))^[k] s) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      ofFnEqTail c hN]

private lemma tailIdentity_8 (k : ℕ) :
    (tailInProof_2 [])^[k] [] = [] ∨ (tailInProof_2 [])^[k] [] = [0] := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    right
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> rfl

private lemma recSeqListIdentity (c u0 : List ℤ) (k : ℕ) :
    tailGetD c u0 k = recSeqList c u0 k := by
  rcases Nat.eq_zero_or_pos c.length with h | hN
  · obtain rfl := List.length_eq_zero_iff.1 h
    have : rangeGetD [] u0 = [] := rfl
    rw [tailGetD, this, recSeqList, recSeq]
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceDIte]
    rcases tailIdentity_8 k with h' | h' <;> rw [h'] <;> rfl
  · have hinit : rangeGetD c u0 = List.ofFn fun i : Fin c.length => u0.getD i 0 := by
      apply List.ext_getElem (by simp [rangeGetD])
      intro j h1 h2
      simp [rangeGetD]
    rw [tailGetD, hinit, tailEqOfFn c hN, recSeqList, recSeq]
    simp [List.getD_eq_getElem?_getD, hN]

private lemma primrecInProof_28 : Primrec₂ rangeGetD_2 := by
  have hN : Primrec fun p : List ℤ × List ℤ => p.1.length := Primrec.list_length.comp Primrec.fst
  have htermImpl : Primrec₂ fun (p : List ℤ × List ℤ) (j : ℕ) =>
      p.1.getD j 0 * p.2.getD (p.1.length - 1 - j) 0 :=
    primrecInProof_31.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.const 1))
          Primrec.snd))
  exact primrecSum_2.comp (Primrec.list_map (Primrec.list_range.comp hN) htermImpl)

private lemma primrecTail : Primrec₂ tailInProof_2 :=
  Primrec.list_concat.comp (Primrec.list_tail.comp Primrec.snd) primrecInProof_28

private lemma primrecInProof_76 : Primrec₂ rangeGetD :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

private lemma primrecGt_19 :
    Primrec fun q : (List ℤ × List ℤ) × ℕ => tailGetD q.1.1 q.1.2 q.2 :=
  (Primrec.list_getD 0).comp
    (Primrec.nat_iterate Primrec.snd
      (primrecInProof_76.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (primrecTail.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.const 0)

theorem primrecGtOfEq : ComputableRecSeqListCondition :=
  (primrecGt_19.of_eq fun q => recSeqListIdentity q.1.1 q.1.2 q.2).to_comp

end Arithmetic.Roth.Subspace
