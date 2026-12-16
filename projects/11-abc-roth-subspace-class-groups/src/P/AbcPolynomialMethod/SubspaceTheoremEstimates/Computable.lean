import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ComputableCondition
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ComputableCondition4
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.ComputableLog
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

theorem computableGt_78 (hN : Computable N) (ht : Computable t) : Computable fun a => kappa4 (N a) (t
    a) :=
  (coeffMemW (coeffMemW (coeffMemW (computableGtC 24) hN) (coeffIdentity hN (computableGtC 1))) (coeffIdentity ht (computableGtC 1))).of_eq fun _ => rfl

theorem computableGt_32 (hN : Computable N) (ht : Computable t) : Computable fun a => kappa5 (N
    a) (t a) :=
  (computableGtPow (computableGt_78 hN ht) (computableGtC 2)).of_eq fun _ => rfl

theorem computableGt_64 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa6 (N a) (q
    a) :=
  (coeffIdentity (RothTheorem.computableLog.comp (coeffMemW (coeffMemW (computableGtC 8) (coeffIdentity hq (computableGtC 1))) hN)) (computableGtC
      1)).of_eq
    fun _ => rfl

theorem computableGt_88 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa7 (N
    a) (q a) :=
  have hb := computableGt_64 hN hq
  (coeffIdentity (coeffIdentity hN (coeffMemW (coeffIdentity hb (computableGtC 1)) hN)) hb).of_eq fun _ => rfl

theorem computableGt_55 (hN : Computable N) (hq : Computable q) : Computable fun a => kappa8 (N
    a) (q a) :=
  (coeffIdentity (coeffIdentity (computableGt_64 hN hq) (coeffMemW (computableGtC 2) (computableGt_88 hN hq))) (computableGtC
      4)).of_eq fun _ => rfl

theorem computableGt_80 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa9 (N a) (q a) (t a) :=
  (coeffMemW (coeffMemW (coeffMemW (computableGtC 16) hN) (computableGt_55 hN hq)) (coeffIdentity ht (computableGtC 1))).of_eq fun _ => rfl

theorem computableGt_122 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa10 (N a) (q a) (t a) :=
  (computableGtSub_2 (computableGtPow (computableGtC 4) (computableGt_13 (coeffIdentity (coeffIdentity (coeffIdentity (computableGt_80 hN hq ht) (computableGtC 3))
    (computableGt_64 hN hq)) (computableGtC 1)) (computableGtC 2))) (computableGtC 1)).of_eq fun _ => rfl

theorem computableGt_66 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa11 (N a) (q a) (d a) (t a) :=
  (coeffIdentity (coeffMemW (coeffMemW (coeffMemW (computableGtC 2) hd) (computableGtPow hN (computableGtC 2)))
    (coeffIdentity (computableGt_80 hN hq ht) (computableGt_55 hN hq))) (computableGtC 1)).of_eq fun _ => rfl

theorem computableGt_105 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa12 (N a) (q a) (d a) (t a) :=
  have hm := computableGt_122 hN hq ht
  (coeffIdentity (coeffIdentity (coeffMemW (coeffMemW (coeffIdentity (coeffMemW (computableGtC 4) hm) (computableGtC 4)) (coeffIdentity hm (computableGtC 1)))
    (coeffIdentity (computableGt_32 hN ht) (computableGtC 1))) (coeffMemW (computableGtC 8) (computableGt_66 hN hq hd ht))) (computableGtC
        5)).of_eq
    fun _ => rfl

theorem computableGt_28 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa13 (N a) (q a) (d a) (t a) :=
  (coeffMemW hd (coeffIdentity (coeffMemW (coeffMemW (coeffIdentity (computableGt_122 hN hq ht) (computableGtC 1)) hN)
    (coeffIdentity (computableGt_80 hN hq ht) (computableGt_55 hN hq))) (computableGtC 1))).of_eq fun _ => rfl

theorem computableGt_85 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa14 (N a) (q a) (d a) (t a) :=
  (coeffMemW (coeffMemW hN (coeffIdentity (computableGt_80 hN hq ht) (computableGt_55 hN hq))) (computableGt_105 hN hq
      hd ht)).of_eq
    fun _ => rfl

theorem computableGt_31 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa15 (N a) (q a) (t a) :=
  (coeffMemW (coeffMemW (computableGt_80 hN hq ht) hN) (computableGt_32 hN ht)).of_eq fun _ => rfl

theorem computableGt_120 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa16 (N a) (q a) (d a) (t a) :=
  have hm := computableGt_122 hN hq ht
  have hD := computableGt_85 hN hq hd ht
  (coeffIdentity (computableGtPow (coeffIdentity (coeffIdentity hD (coeffMemW (computableGtC 2) hm)) (computableGtC 4)) (coeffIdentity (coeffMemW (computableGtC 4) hm) (computableGtC 2)))
    (coeffMemW (coeffIdentity hm (computableGtC 1)) hD)).of_eq
    fun _ => rfl

theorem computableGt_99 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => kappa17 (N a) (q a) (d a) (t a) (u a) :=
  have hT := computableGt_105 hN hq hd ht
  have hA := computableGt_66 hN hq hd ht
  (coeffMemW (coeffMemW (coeffMemW hd hN) (coeffIdentity hu (computableGtC 1)))
    (coeffIdentity (coeffIdentity (coeffMemW (coeffMemW (computableGtC 2) hT) (coeffIdentity (coeffMemW (coeffMemW (computableGtC 2) hA) (computableGt_28 hN hq hd
        ht))
      (coeffMemW (computableGtC 2) hA))) hT) (coeffMemW (coeffMemW (computableGtC 2) (computableGt_120 hN hq hd ht))
          hN))).of_eq fun _ => rfl

theorem computableGt_22 (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => kappa20 (N a) (q a) (t a) :=
  (coeffMemW hq (computableGtPow (coeffIdentity (computableGt_32 hN ht) (computableGtC 1)) hN)).of_eq fun _ => rfl

theorem computableGt_54 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t) :
    Computable fun a => kappa21 (N a) (q a) (d a) (t a) :=
  have hA := computableGt_66 hN hq hd ht
  (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW (coeffMemW (computableGtC 4) hA) (computableGt_28 hN hq hd ht)) (coeffMemW (computableGtC 4) hA))
    (coeffMemW (coeffMemW (computableGt_31 hN hq ht) (computableGt_22 hN hq ht))
      (coeffIdentity (coeffMemW (coeffMemW (computableGtC 8) hd) hN) (computableGtC 8)))) (coeffMemW (computableGtC 4) hN)) (computableGtC
          4)).of_eq fun _ => rfl

end Constants

theorem addEqRec (N q d t u j : ℕ) : kappa18 N q d t u (j + 1) =
    Nat.rec (motive := fun _ => ℕ) (d * kappa16 N q d t)
      (fun _ x => x + kappa16 N q d t + (d - 1) * (4 * (x + kappa16 N q d t) + 2 + kappa17 N q d t
          u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show kappa18 N q d t u (j + 1 + 1) = kappa18 N q d t u (j + 1) + kappa16 N q d t +
      (d - 1) * (4 * (kappa18 N q d t u (j + 1) + kappa16 N q d t) + 2 + kappa17 N q d t u) from rfl, ih]

section Degrees
variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

theorem computableGt_94 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => kappa18 (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computableGt_120 hN hq hd ht
  have hC := computableGt_99 hN hq hd ht hu
  have hstepImpl : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + kappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) * (4 * (x.2.2 + kappa16 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
          kappa17 (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    coeffIdentity (coeffIdentity e2 (hK.comp f1)) (coeffMemW (computableGtSub_2 (hd.comp f1) (computableGtC 1))
      (coeffIdentity (coeffIdentity (coeffMemW (computableGtC 4) (coeffIdentity e2 (hK.comp f1))) (computableGtC 2)) (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (coeffMemW (hd.comp Computable.fst) (hK.comp Computable.fst)) hstepImpl.to₂
  refine (Computable.nat_casesOn hj (computableGtC 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (addEqRec (N a) (q a) (d a) (t a) (u a) n).symm

theorem computableGt_89 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) (hj : Computable j) :
    Computable fun a => kappa19 (N a) (q a) (d a) (t a) (u a) (j a) :=
  (coeffIdentity (coeffIdentity (coeffMemW (computableGtC 4) (coeffIdentity (computableGt_94 hN hq hd ht hu (computableGtSub_2 hj (computableGtC 1)))
    (computableGt_120 hN hq hd ht))) (computableGtC 2)) (computableGt_99 hN hq hd ht hu)).of_eq fun _ => rfl

theorem computableGt_119 (hN : Computable N) (hq : Computable q) (hd : Computable d) (ht :
    Computable t)
    (hu : Computable u) : Computable fun a => kappa22 (N a) (q a) (d a) (t a) (u a) :=
  (computableGtPow (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity
      (coeffIdentity
    (coeffIdentity (coeffIdentity hN hq) hd) ht) hu) (computableGt_122 hN hq ht)) (computableGt_32 hN ht))
    (computableGt_66 hN hq hd ht)) (computableGt_105 hN hq hd ht)) (computableGt_28 hN hq hd ht))
    (computableGt_31 hN hq ht)) (computableGt_85 hN hq hd ht)) (computableGt_120 hN hq hd ht))
    (computableGt_99 hN hq hd ht hu)) (computableGt_94 hN hq hd ht hu (coeffIdentity hd (computableGtC 1))))
    (computableGt_89 hN hq hd ht hu (coeffIdentity hd (computableGtC 1)))) (computableGt_54 hN hq hd ht))
    (computableGt_22 hN hq ht)) (computableGtC 10)) (computableGtC 8)).of_eq fun _ => rfl

end Degrees

theorem computableInProof_9 : ComputableCondition_28 := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computableGt_119 hN hq hd ht hu
  exact (coeffIdentity (coeffIdentity (coeffMemW (coeffIdentity (hB.comp (coeffMemW (computableGtC 5) (computableGtPow hk (computableGtC 2)))) (computableGtC 1)) (coeffIdentity hcF
      (computableGtC 1)))
    (coeffIdentity hu (computableGtC 1))) (coeffMemW (coeffMemW (computableGtC 6) (computableGtPow hd (computableGtC 2))) (computableGtPow hN (computableGtC
        2)))).of_eq fun _ => rfl

end ExplicitBounds.SubspaceTheorem
