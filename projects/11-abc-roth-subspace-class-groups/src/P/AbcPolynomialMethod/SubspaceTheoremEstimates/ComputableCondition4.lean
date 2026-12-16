import P.AbcPolynomialMethod.SubspaceTheoremEstimates.AdjoinMembership
import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth.Subspace
section Calculus
variable {α : Type} [Primcodable α]

theorem computableGtSub_2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computableGt_13 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem factorialEqRec (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

theorem computableGtFactorial_4 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (coeffMemW (coeffIdentity (Computable.fst.comp Computable.snd) (computableGtC 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (factorialEqRec (f a)).symm

theorem rangeEqRec (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computableGtRange_8 {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (coeffIdentity (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (rangeEqRec (F a) (m a)).symm

theorem computableGt_29 {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))

theorem computableGt_25 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))

theorem computableGt_30 {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))

end Calculus

variable {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalInProof_49 adjoinMembership_36 : ℕ → ℕ}

theorem computableGt_63 {α : Type} [Primcodable α]
    (hComputableGt_2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCondition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_11 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => kappa37 IsUnitSubmonoidCondition C₃ finitePlace_24 (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      IsUnitSubmonoidCondition ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        IsUnitSubmonoidCondition ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      computableGt_30 hComputableGt_2
        (computableGt_13 (computableGtFactorial_4 (hn.comp Computable.fst))
          (coeffMemW (computableGtFactorial_4 Computable.snd)
            (computableGtFactorial_4 (computableGtSub_2 (hn.comp Computable.fst) Computable.snd))))
        (computableGtPow (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (computableGtSub_2 (coeffMemW (coeffMemW (computableGtC 2) (coeffIdentity (coeffIdentity (hn.comp Computable.fst) (hR.comp
            Computable.fst))
          (computableGtC 1))) (coeffIdentity (hs.comp Computable.fst) (computableGtC 1))) (computableGtC 1))
        (hu.comp Computable.fst)
    refine (computableGtRange_8 (F := fun a k => IsUnitSubmonoidCondition ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold kappa37
  exact coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffIdentity (coeffIdentity (computableGt_29 h₃ hn hR hd) (computableGt_29 hComputableGt_11 hn hR hd))
    (computableGtC 1)) (computableGtPow (coeffIdentity (coeffIdentity hn hR) (computableGtC 2)) (computableGtC 2))) (coeffIdentity hd (computableGtC 1)))
    (coeffIdentity (computableGtFactorial_4 hn) (computableGtC 1))) (coeffIdentity hs (computableGtC 1))) (coeffIdentity (computableGtC 1) hsum)

theorem computableGt_11 {α : Type} [Primcodable α]
    (hComputableGt_2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCondition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_11 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_9 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableInProof_155 : Computable naturalInProof_49)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 (n a) (R a) (d a) (t a) := by
  unfold matrixBlockSize kappa38
  have hG := computableGt_63 hComputableGt_2 h₃ hComputableGt_11 hn hR hd
    (computableGtSub_2 (coeffMemW (computableGtPow hn (computableGtC 2)) (coeffIdentity ht (computableGtC 1))) (computableGtC 1))
    (computableGtSub_2 (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 2) (computableGtPow hR hn)) (computableGtPow hn (computableGtC 2)))
      (coeffIdentity (coeffIdentity hn hR) (computableGtC 1))) (coeffIdentity ht (computableGtC 1))) (computableGtC 1))
  exact coeffIdentity
    (coeffMemW (coeffMemW (coeffMemW (coeffMemW (computableGtC 8) (computableGtPow hn (computableGtC 2))) (coeffIdentity ht (computableGtC 1)))
      (coeffMemW (coeffMemW (coeffMemW (coeffMemW (coeffIdentity (coeffIdentity (coeffIdentity (computableGt_29 h₃ hn hR hd) (computableGt_29 h₇ hn hR hd))
        (computableInProof_155.comp hd)) (computableGtC 1)) (coeffIdentity (computableGt_29 hComputableGt_9 hn hR hd) (computableGtC 1)))
        (coeffIdentity (coeffIdentity hn hR) (computableGtC 1))) (coeffIdentity hd (computableGtC 1))) (coeffIdentity (computableGtPow hR hn) (computableGtC 1))))
      (coeffIdentity hG (computableGtC 1)))
    (coeffMemW (coeffMemW (computableGtPow (computableGtC 4) hn) hn) (coeffIdentity (coeffIdentity (coeffMemW (computableGtC 2) (computableGt_29 hComputableGt_9 hn hR hd)) hn)
        (computableGtC 1)))

theorem computableGtAdjoinMembership {α : Type} [Primcodable α]
    (hComputableGt_2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCondition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_11 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_9 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableInProof_155 : Computable naturalInProof_49)
    (computableInProof_157 : Computable adjoinMembership_36) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => adjoinMembership_6 IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 adjoinMembership_36 (n a) (R a) (d a) (t a) := by
  unfold adjoinMembership_6 adjoinMembership
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ => matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 (n p.1) (R p.1 * p.2) p.2 (t p.1) :=
      computableGt_11 hComputableGt_2 h₃ hComputableGt_11 h₇ hComputableGt_9 computableInProof_155 (hn.comp Computable.fst)
        (coeffMemW (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact computableGtRange_8 (F := fun a e => matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 (n a) (R a * e) e (t a))
      (coeffIdentity (computableGtFactorial_4 hd) (computableGtC 1)) hF
  exact coeffIdentity (coeffIdentity (coeffMemW (coeffMemW (computableGtFactorial_4 hd) (coeffIdentity (computableInProof_157.comp hd) (computableGtC 1))) hsum)
    (computableGtFactorial_4 hd)) (computableGtC 1)

theorem computableCondition_8
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCondition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableInProof_143 : Computable naturalInProof_49)
    (hH : NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition) (argumentInProof_4 : ExplicitBoundsCondition_7) (schemeInProof_22 : ExplicitBoundsCondition_9) (h₁ :
        NumberFieldFinitePlaceCondition_6) (h₃ : NumberFieldFinrankCondition_31 C₃)
    (h₄ : NumberFieldFinrankCondition_38 finitePlace_24) (hCB : MatrixMatrixCondition_4) (hclosedInProof_2 : AbsoluteValueMatrixCondition_4) (hDU :
        AbsoluteValueMaxCondition_2)
    (argumentInProof_12 : NumberFieldLinearIndependent) (h₇ : NumberFieldFinrankCondition_32 C₇) (nhdsInProof : NumberFieldSubmoduleCondition_10) (hN :
        NumberFieldSubmoduleCondition_4) (hS : NumberFieldFinrankCondition_47 Cₛ)
    (hP : NumberFieldFinrankCondition_41 naturalInProof_49) : ComputableCondition_18 :=
  ⟨fun p => matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computableGt_11 hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableInProof_143 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    arithmeticRoth_40 hH argumentInProof_4 schemeInProof_22 h₁ h₃ h₄ hCB hclosedInProof_2 hDU argumentInProof_12 h₇ nhdsInProof hN hS hP⟩

theorem computableCondition_10
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCondition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableInProof_143 : Computable naturalInProof_49)
    (computableInProof_154 : Computable adjoinMembership_36)
    (hH : NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition) (argumentInProof_4 : ExplicitBoundsCondition_7) (schemeInProof_22 : ExplicitBoundsCondition_9) (h₁ :
        NumberFieldFinitePlaceCondition_6) (h₃ : NumberFieldFinrankCondition_31 C₃)
    (h₄ : NumberFieldFinrankCondition_38 finitePlace_24) (hCB : MatrixMatrixCondition_4) (hclosedInProof_2 : AbsoluteValueMatrixCondition_4) (hDU :
        AbsoluteValueMaxCondition_2)
    (argumentInProof_12 : NumberFieldLinearIndependent) (h₇ : NumberFieldFinrankCondition_32 C₇) (nhdsInProof : NumberFieldSubmoduleCondition_10) (hN :
        NumberFieldSubmoduleCondition_4) (hS : NumberFieldFinrankCondition_47 Cₛ)
    (hP : NumberFieldFinrankCondition_41 naturalInProof_49) (hQ : AdjoinMembershipCondition_2) (hG : NumberFieldFinrankCondition_167 adjoinMembership_36) (hB :
        NumberFieldAffineHeightCondition_5)
    (hGH : NumberFieldAffineHeightCondition_7) (hT : NumberFieldLogCondition_14) : ComputableCondition_15 :=
  ⟨fun p => adjoinMembership_6 IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 adjoinMembership_36 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computableGtAdjoinMembership hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableInProof_143 computableInProof_154 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    adjoinMembership_7 hH argumentInProof_4 schemeInProof_22 h₁ h₃ h₄ hCB hclosedInProof_2 hDU argumentInProof_12 h₇ nhdsInProof hN hS hP hQ hG hB hGH hT⟩

end ExplicitBounds.SubspaceTheorem
