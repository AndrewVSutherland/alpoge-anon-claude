module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.IteNeRightIffReducible

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory

section tot
variable (a : kroneckerMapTraceEnd) {M : Type} [Fintype M] (v₀ : a.V)

private theorem inlIdentity_6 {Q : Type} [Fintype Q] [DecidableEq Q] (c : a.X v₀ → M) (q : Q → EuclideanPlane)
    (z) : (a.recGt v₀ c q).supportLeUniv z = a.supportLeUniv fun v => z (.inl v) := by
  change (∑ v : a.V ⊕ Q, _) + _ = _
  simp [kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.recGt, Fintype.sum_sum_type]

private theorem inlIdentity_14 (c : a.X v₀ → M) (Y : M → kroneckerMapTraceEnd)
    (z : ∀ v, (a.recInl_2 v₀ c Y).X v) : (a.recInl_2 v₀ c Y).supportLeUniv z = a.supportLeUniv (fun v => z (.inl v)) +
      ((Y (c (z (.inl v₀)))).finsuppStrictBound + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  change (∑ v : a.V ⊕ Σ m, (Y m).V, _) + _ = _
  simp [kroneckerMapTraceEnd.supportLeUniv, kroneckerMapTraceEnd.recInl_2, Fintype.sum_sum_type, sum_add_distrib, sum_dite_eq']
  ring

end tot

def triv : kroneckerMapTraceEnd := kroneckerMapTraceEnd.mvPolynomialIdentity (V := Empty) Unit Empty.elim

theorem trivEqOne (x) : triv.T x = 1 := by simp [triv, kroneckerMapTraceEnd.mvPolynomialIdentity]

theorem trivNeZero : triv.T ≠ 0 := fun h => by
  simpa [trivEqOne] using congrFun h fun e => Empty.elim e

namespace subringInProof_5
variable {H : PostCarrier_2} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def cutOutInWeightGt (H : PostCarrier_2) (K : Type) [Fintype K] : subringInProof_5 H K where
  O := Unit
  Z := K
  T _ b k x := if b = k ∧ x = H.blank then 1 else 0
  w _ := 0

variable (P : subringInProof_5 H K') (Z : subringInProof_5 H K) (h s : ℝ)

def cardEqAlgebraMap : Bool → kroneckerMapTraceEnd := Bool.rec triv (P.recZMod h h)

def comapIdentity_2 : kroneckerMapTraceEnd := ((cutOutInWeightGt H K ⊞ Z).recZMod h s).recInl_2 .o (lab (cutOutInWeightGt H K) Z h s .o) (cardEqAlgebraMap P h)

def symDistinctRecZMod : kroneckerMapTraceEnd := ((P.symDistinct K ⊞ Z).recZMod h s).recGt .o (lab (P.symDistinct K) Z h s .o) H.d

def recInProof_10 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (β : H.L → Bool) : ∀ v, (symDistinctRecZMod P Z h s).X v := Sum.rec (weierstrassCurveSubmodule.recInProof_4 a b k x) β

def comapIdentity_18 (a : Unit ⊕ Z.O) (b : K ⊕ Z.Z) (k : K) (x : ∀ l, H.X l)
    (y : ∀ v, Option ((P.recZMod h h).X v)) : ∀ v, (comapIdentity_2 P Z h s).X v :=
  Sum.rec (weierstrassCurveSubmodule.recInProof_4 a b k x) fun p => match p with
    | ⟨false, e⟩ => e.elim
    | ⟨true, v⟩ => y v

theorem xEqRec (x : ∀ v, (symDistinctRecZMod P Z h s).X v) :
    ∃ a b k y β, x = recInProof_10 P Z h s a b k y β :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.hidImpl l)), fun l => x (.inr l),
    funext fun v => by rcases v with (_ | _ | _ | _) | _ <;> rfl⟩

theorem xEqComapIdentity_2 (x : ∀ v, (comapIdentity_2 P Z h s).X v) : ∃ a b k x' y, x = comapIdentity_18 P Z h s a b k x' y :=
  ⟨x (.inl .o), x (.inl .z), x (.inl .t), fun l => x (.inl (.hidImpl l)),
    fun v => x (.inr ⟨true, v⟩), funext fun v => by
      rcases v with (_ | _ | _ | _) | ⟨_ | _, v⟩ <;> first | rfl | exact Empty.elim v⟩

def recZMod_2 (a : P.O ⊕ Z.O) (b : ((P.Z × K') × K) ⊕ Z.Z) (x : ∀ l, H.X l) (β : H.L → Bool) :
    ∀ v, Option ((P.recZMod h h).X v) :=
  weierstrassCurveSubmodule.rec a.getLeft? (b.getLeft?.map (·.1.1)) (b.getLeft?.map (·.1.2))
    fun l => if β l then some (x l) else none

def blankInProof (x : ∀ l, H.X l) (β : H.L → Bool) : ∀ l, H.X l :=
  fun l => if β l then H.blank l else x l

def split (x : ∀ v, (symDistinctRecZMod P Z h s).X v) : ∀ v, (comapIdentity_2 P Z h s).X v :=
  comapIdentity_18 P Z h s (Sum.map (fun _ => ()) id (x (.inl .o))) (Sum.map (·.2) id (x (.inl .z)))
    (x (.inl .t)) (blankInProof (fun l => x (.inl (.hidImpl l))) fun l => x (.inr l))
    (recZMod_2 P Z h (x (.inl .o)) (x (.inl .z)) (fun l => x (.inl (.hidImpl l))) fun l => x (.inr l))

theorem recEqComapIdentity_4 (a b k x β) : split P Z h s (recInProof_10 P Z h s a b k x β) =
    comapIdentity_18 P Z h s (a.map (fun _ => ()) id) (b.map (·.2) id) k (blankInProof x β) (recZMod_2 P Z h a b x β) :=
  rfl

theorem locComapIdentity : Loc (symDistinctRecZMod P Z h s) (comapIdentity_2 P Z h s) (split P Z h s) := by
  rintro ((_ | _ | _ | l) | ⟨_ | _, v⟩) x₁ x₂ hx
  · exact congrArg (Sum.map (fun _ => ()) id) (hx (.inl .o) rfl)
  · exact congrArg (Sum.map (·.2) id) (hx (.inl .z) rfl)
  · exact hx (.inl .t) rfl
  · exact congrArg₂ (fun (c : Bool) y => if c then H.blank l else y) (hx (.inr l) rfl)
      (hx (.inl (.hidImpl l)) rfl)
  · exact Empty.elim v
  rcases v with _ | _ | _ | l
  · exact congrArg Sum.getLeft? (hx (.inl .o) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.1))
      (hx (.inl .z) rfl)
  · exact congrArg (fun b : ((P.Z × K') × K) ⊕ Z.Z => b.getLeft?.map (·.1.2))
      (hx (.inl .z) rfl)
  · exact congrArg₂ (fun (c : Bool) (y : H.X l) => if c then some y else none) (hx (.inr l) rfl)
      (hx (.inl (.hidImpl l)) rfl)

theorem injectiveInProof_25 : Function.Injective (split P Z h s) := by
  intro x₁ x₂ he
  obtain ⟨a, b, k, x, β, rfl⟩ := xEqRec P Z h s x₁
  obtain ⟨a', b', k', x', β', rfl⟩ := xEqRec P Z h s x₂
  have e := congrFun he
  have ha : a.map (fun _ => ()) id = a'.map (fun _ => ()) id ∧ a.getLeft? = a'.getLeft? :=
    ⟨e (.inl .o), e (.inr ⟨true, .o⟩)⟩
  have hb : b.map (·.2) id = b'.map (·.2) id ∧
      b.getLeft?.map (·.1.1) = b'.getLeft?.map (·.1.1) ∧
      b.getLeft?.map (·.1.2) = b'.getLeft?.map (·.1.2) :=
    ⟨e (.inl .z), e (.inr ⟨true, .z⟩), e (.inr ⟨true, .t⟩)⟩
  have hl : ∀ l, blankInProof x β l = blankInProof x' β' l ∧
      (if β l then some (x l) else none) = if β' l then some (x' l) else none :=
    fun l => ⟨e (.inl (.hidImpl l)), e (.inr ⟨true, .hidImpl l⟩)⟩
  obtain rfl : k = k' := e (.inl .t)
  clear he e
  obtain rfl : a = a' := by rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  obtain rfl : b = b' := by
    rcases b with ⟨⟨_, _⟩, _⟩ | _ <;> rcases b' with ⟨⟨_, _⟩, _⟩ | _ <;> simp_all
  have hOneStrictBound_6 : ∀ l, x l = x' l ∧ β l = β' l := fun l => by
    obtain ⟨h1, h2⟩ := hl l
    clear hl
    simp only [blankInProof] at h1
    cases hb : β l <;> cases hb' : β' l <;> simp_all
  obtain rfl : x = x' := funext fun l => (hOneStrictBound_6 l).1
  obtain rfl : β = β' := funext fun l => (hOneStrictBound_6 l).2
  rfl

open Classical in
theorem recEqIsLeft (a b k x β) : (symDistinctRecZMod P Z h s).T (recInProof_10 P Z h s a b k x β) =
    if ∀ l, β l = a.isLeft then (P.symDistinct K ⊞ Z).T a b k x else 0 :=
  ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem comapIdentityInr {a b k x y a' b' k' x'} (hy : ∀ v, y v = some (weierstrassCurveSubmodule.recInProof_4 a' b' k' x' v)) :
    kroneckerMapTraceEnd.recInProof (X := fun m => (cardEqAlgebraMap P h m).X) true (cardEqAlgebraMap P h true).T
      (fun p => comapIdentity_18 P Z h s a b k x y (.inr p)) = P.T a' b' k' x' :=
  (arithmeticActionIdentity_21 (i := true) (x := weierstrassCurveSubmodule.recInProof_4 a' b' k' x')
    (fun (j : Bool) l hj => by cases j; exacts [Empty.elim l, absurd rfl hj]) hy).trans rfl

theorem comapIdentityInr_2 {a b k x y} (hy : ∀ v, y v = none) :
    kroneckerMapTraceEnd.recInProof (X := fun m => (cardEqAlgebraMap P h m).X) false (cardEqAlgebraMap P h false).T
      (fun p => comapIdentity_18 P Z h s a b k x y (.inr p)) = 1 :=
  (arithmeticActionIdentity_21 (i := false) (x := fun l => Empty.elim l)
    (fun (j : Bool) l hj => by cases j; exacts [absurd rfl hj, hy l])
    fun l => Empty.elim l).trans (trivEqOne _)

theorem comapIdentityIdentity_37 (a b k x y) : (comapIdentity_2 P Z h s).T (comapIdentity_18 P Z h s a b k x y) = (cutOutInWeightGt H K ⊞ Z).T a b k x *
    kroneckerMapTraceEnd.recInProof (X := fun m => (cardEqAlgebraMap P h m).X) a.isLeft (cardEqAlgebraMap P h a.isLeft).T
      fun p => comapIdentity_18 P Z h s a b k x y (.inr p) :=
  rfl

theorem inlIdentity_64 {a b k x y} (hx : (comapIdentity_2 P Z h s).T (comapIdentity_18 P Z h s a b k x y) ≠ 0) :
    (a = .inl () ∧ b = .inl k ∧ x = H.blank ∧
        ∃ a' b' k' x', ∀ v, y v = some (weierstrassCurveSubmodule.recInProof_4 a' b' k' x' v)) ∨
      (∃ a' b', a = .inr a' ∧ b = .inr b' ∧ ∀ v, y v = none) := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  rcases a with ⟨⟩ | a <;> rcases b with b | b
  · obtain ⟨rfl, rfl⟩ : b = k ∧ x = H.blank := by by_contra hc; exact h1 (ite_eq_right hc)
    obtain ⟨-, x', hy, -⟩ := iteNeRightIffExistsNeZeroOfSumNeNe h2
    obtain ⟨a', b', k', x'', rfl⟩ := weierstrassCurveSubmodule.pointsNeMvPolynomial x'
    exact .inl ⟨rfl, rfl, rfl, a', b', k', x'', hy⟩
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact .inr ⟨a, b, rfl, rfl,
      fun v => (iteNeRightIffExistsNeZeroOfSumNeNe h2).1 true v fun e => Bool.noConfusion e⟩

theorem recEqComapIdentity_2 (a b k' k x) :
    split P Z h s (recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      comapIdentity_18 P Z h s (.inl ()) (.inl k) k H.blank fun v => some (weierstrassCurveSubmodule.recInProof_4 a b k' x v) := by
  rw [recEqComapIdentity_4]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem recEqComapIdentity (a b k x) :
    split P Z h s (recInProof_10 P Z h s (.inr a) (.inr b) k x fun _ => false) =
      comapIdentity_18 P Z h s (.inr a) (.inr b) k x fun _ => none := by
  rw [recEqComapIdentity_4]; congr 1
  all_goals funext v; first | rfl | cases v <;> rfl

theorem recIdentity_5 (x) (hx : (comapIdentity_2 P Z h s).T x ≠ 0) : (∃ a b k' k y,
    x = split P Z h s (recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true)) ∨
      ∃ a b k y, x = split P Z h s (recInProof_10 P Z h s (.inr a) (.inr b) k y fun _ => false) := by
  obtain ⟨a, b, k, u, y, rfl⟩ := xEqComapIdentity_2 P Z h s x
  rcases inlIdentity_64 P Z h s hx with
    ⟨rfl, rfl, rfl, a', b', k', x', hy⟩ | ⟨a', b', rfl, rfl, hy⟩
  · exact .inl ⟨a', b', k', k, x', by rw [recEqComapIdentity_2, funext hy]⟩
  · exact .inr ⟨a', b', k, u, by rw [recEqComapIdentity, funext hy]⟩

theorem recIdentity_2 (x) (hx : (symDistinctRecZMod P Z h s).T x ≠ 0) :
    (∃ a b k' k y, x = recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k y fun _ => true) ∨
      ∃ a b k y, x = recInProof_10 P Z h s (.inr a) (.inr b) k y fun _ => false := by
  obtain ⟨a, b, k, y, β, rfl⟩ := xEqRec P Z h s x
  rw [recEqIsLeft] at hx
  split_ifs at hx with hβ
  swap; · exact absurd rfl hx
  obtain rfl : β = fun _ => a.isLeft := funext hβ
  rcases a with a | a <;> rcases b with ⟨⟨b, k'⟩, k''⟩ | b
  · obtain rfl : k'' = k := by by_contra hc; exact hx (ite_eq_right hc)
    exact .inl ⟨a, b, k', _, y, rfl⟩
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact .inr ⟨a, b, k, y, rfl⟩

theorem recEqComapIdentity_5 (a b k' k x) :
    (symDistinctRecZMod P Z h s).T (recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true) =
      (comapIdentity_2 P Z h s).T
        (split P Z h s (recInProof_10 P Z h s (.inl a) (.inl ((b, k'), k)) k x fun _ => true)) := by
  rw [recEqIsLeft, recEqComapIdentity_2, comapIdentityIdentity_37]
  simp [comapIdentityInr P Z h s (y := fun v => some (weierstrassCurveSubmodule.recInProof_4 a b k' x v)) fun _ => rfl, subringInProof_5.add]

theorem recEqComapIdentity_3 (a b k x) :
    (symDistinctRecZMod P Z h s).T (recInProof_10 P Z h s (.inr a) (.inr b) k x fun _ => false) =
      (comapIdentity_2 P Z h s).T (split P Z h s (recInProof_10 P Z h s (.inr a) (.inr b) k x fun _ => false)) := by
  rw [recEqIsLeft, recEqComapIdentity, comapIdentityIdentity_37]
  simp [comapIdentityInr_2 P Z h s (y := fun _ => none) fun _ => rfl, subringInProof_5.add]

theorem comapIdentityIdentity_28 (x) : (symDistinctRecZMod P Z h s).T x = (comapIdentity_2 P Z h s).T (split P Z h s x) := by
  by_cases hx : (symDistinctRecZMod P Z h s).T x = 0
  · by_contra hNeInProof
    rw [hx] at hNeInProof
    rcases recIdentity_5 P Z h s _ (Ne.symm hNeInProof) with ⟨a, b, k', k, y, e⟩ | ⟨a, b, k, y, e⟩ <;>
      obtain rfl := injectiveInProof_25 P Z h s e <;> simp_all [recEqComapIdentity_5, recEqComapIdentity_3]
  rcases recIdentity_2 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  exacts [recEqComapIdentity_5 P Z h s a b k' k y, recEqComapIdentity_3 P Z h s a b k y]

theorem comapIdentityEqElim (a b k x y) : (comapIdentity_2 P Z h s).supportLeUniv (comapIdentity_18 P Z h s a b k x y) =
    (cutOutInWeightGt H K ⊞ Z).w a + ∑ l, H.wt l (x l) + ∑ v, (y v).elim 0 ((P.recZMod h h).wt v) := by
  have : IsEmpty (cardEqAlgebraMap P h false).V := ⟨fun v => Empty.elim v⟩
  have w : ∀ m, (cardEqAlgebraMap P h m).finsuppStrictBound = 0 := fun m => by cases m <;> rfl
  refine (inlIdentity_14 ..).trans ?_
  rw [w, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_empty (ι := (cardEqAlgebraMap P h false).V),
    zero_add, add_zero]
  exact congrArg (· + _) (recZModEqSum (cutOutInWeightGt H K ⊞ Z) h s a b k x)

theorem comapIdentityIdentity_32 (x) (hx : (symDistinctRecZMod P Z h s).T x ≠ 0) :
    (symDistinctRecZMod P Z h s).supportLeUniv x = (comapIdentity_2 P Z h s).supportLeUniv (split P Z h s x) := by
  rcases recIdentity_2 P Z h s x hx with ⟨a, b, k', k, y, rfl⟩ | ⟨a, b, k, y, rfl⟩
  · have hP : ∑ v, (P.recZMod h h).wt v (weierstrassCurveSubmodule.recInProof_4 a b k' y v) = P.w a + ∑ l, H.wt l (y l) :=
      (add_zero _).symm.trans (recZModEqSum P h h a b k' y)
    refine ((inlIdentity_6 ..).trans (recZModEqSum _ h s _ _ k y)).trans ?_
    rw [recEqComapIdentity_2, comapIdentityEqElim]
    simp [hP, H.hBlankEqZero, symDistinct, cutOutInWeightGt]
  · refine ((inlIdentity_6 ..).trans (recZModEqSum _ h s _ _ k y)).trans ?_
    rw [recEqComapIdentity, comapIdentityEqElim]
    simp

theorem zXConditionComapIdentity : (symDistinctRecZMod P Z h s).ZXCondition (comapIdentity_2 P Z h s) ∧ (comapIdentity_2 P Z h s).ZXCondition (symDistinctRecZMod P Z h s) :=
  pushInj _ (locComapIdentity P Z h s) (injectiveInProof_25 P Z h s) (comapIdentityIdentity_28 P Z h s)
    (fun x hx => (recIdentity_5 P Z h s x hx).elim (fun ⟨_, _, _, _, _, e⟩ => ⟨_, e.symm⟩)
      fun ⟨_, _, _, _, e⟩ => ⟨_, e.symm⟩) (comapIdentityIdentity_32 P Z h s)

end subringInProof_5
end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
