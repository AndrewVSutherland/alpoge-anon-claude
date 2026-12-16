module
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimrecComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace PrimrecComputableCondition_2

variable {α : Type*} [Primcodable α]

theorem primrecInProof_7 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq
    fun a n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ← ih]

theorem primrecInProof {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ^ g a :=
  primrecInProof_7.comp hf hg

theorem primrecGt_14 {m k : α → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec fun a => arithmeticExplicitInequalities_27 (m a) (k a) :=
  primrecInProof (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hk hm)) hk

theorem primrecGt_24 {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => arithmeticExplicitInequalities_25 (m a) (k a) (c a) := by
  have hS := primrecGt_14 hm hk
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.const 1) hS)
    (primrecInProof
      (Primrec.nat_mul.comp (primrecInProof (Primrec.nat_add.comp hc (Primrec.const 1)) hk)
        (primrecInProof (Primrec.nat_mul.comp hS (primrecInProof hk hk))
          (Primrec.nat_add.comp hk (Primrec.const 1))))
      hk)

theorem primrecGt_17 {k : α → ℕ} (hk : Primrec k) :
    Primrec fun a => arithmeticExplicitInequalities_24 (k a) :=
  primrecInProof (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hk)

theorem primrecGt_36 {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => arithmeticExplicitInequalities_19 (m a) (k a) (c a) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (primrecGt_24 hm hk hc))
      (primrecInProof (primrecGt_17 hk) (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.const 2) (primrecInProof hk hk))

theorem computableGtRange_21 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, arithmeticExplicitInequalities_19 p.1 k (K (k - 1)) := by
  have hbound : Computable fun r : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_19 r.1 r.2.1 r.2.2 :=
    (primrecGt_36 Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have hargImpl : Computable fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1)) :=
    Computable.pair Computable.fst (Computable.pair Computable.snd
      (hK.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp))
  have htermImpl : Computable fun q : ℕ × ℕ => arithmeticExplicitInequalities_19 q.1 q.2 (K (q.2 - 1)) :=
    Computable.comp (f := fun r : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_19 r.1 r.2.1 r.2.2)
      (g := fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1))) hbound hargImpl
  have pairInProof_27 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1) :=
    Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hstepImpl : Computable fun x : (ℕ × ℕ) × ℕ × ℕ =>
      x.2.2 + arithmeticExplicitInequalities_19 x.1.1 x.2.1 (K (x.2.1 - 1)) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.comp (f := fun q : ℕ × ℕ => arithmeticExplicitInequalities_19 q.1 q.2 (K (q.2 - 1)))
        (g := fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1)) htermImpl pairInProof_27)
  refine (Computable.nat_rec (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 0)
    (h := fun p q => q.2 + arithmeticExplicitInequalities_19 p.1 q.1 (K (q.1 - 1)))
    Computable.snd (Computable.const 0) hstepImpl.to₂).of_eq ?_
  rintro ⟨m, n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, ← ih]

end PrimrecComputableCondition_2

open PrimrecComputableCondition_2 in
theorem primrecGtPrimrec : PrimrecComputableCondition_2 := by
  refine ⟨primrecGt_36 Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd), fun K hK => ?_⟩
  have hsum := computableGtRange_21 hK
  have hargImpl : Computable fun m : ℕ => (m, m + 2) :=
    Computable.pair Computable.id (Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp
  have nonnegativeLeMax : Computable fun m : ℕ =>
      ∑ k ∈ Finset.range (m + 2), arithmeticExplicitInequalities_19 m k (K (k - 1)) :=
    Computable.comp (f := fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, arithmeticExplicitInequalities_19 p.1 k (K (k - 1)))
      (g := fun m : ℕ => (m, m + 2)) hsum hargImpl
  exact Primrec.nat_add.to_comp.comp (Computable.const 1) nonnegativeLeMax

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
