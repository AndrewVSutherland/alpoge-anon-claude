import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa28
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Computable
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

private theorem computableGt_76 (hd : Computable d) : Computable fun a => kappa3 (d a) :=
  (coeffMemW (computableGtC 16) (computableGtPow (coeffIdentity hd (computableGtC 1)) (computableGtC 2))).of_eq fun _ => rfl

private theorem computableGt_86 (hN : Computable N) (hd : Computable d) :
    Computable fun a => kappa24 (N a) (d a) :=
  have hd1Impl := coeffIdentity hd (computableGtC 1)
  (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffMemW (computableGtC 16) (computableGtPow hd1Impl (computableGtC 2))) (coeffMemW hd1Impl (computableGtPow hN (computableGtC 2))))
    (coeffMemW hd1Impl hN)) (coeffMemW (computableGtC 2) hN)) hd) (computableGtC 3)).of_eq fun _ => rfl

private theorem computableGt_117 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa25 (N a) (q a) (d a) (t a) (u a) :=
  (coeffMemW (coeffMemW (coeffMemW (computableGtC 8) (coeffIdentity hN (computableGtC 1))) (coeffIdentity (computableGt_28 hN hq hd ht) (computableGtC 1)))
    (computableGt_86 hN hd)).of_eq fun _ => rfl

private theorem computableGt_109 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => kappa26 (N a) (q a) (d a) (t a) (u a) :=
  have hn := computableGt_22 hN hq ht
  have hg := computableGt_31 hN hq ht
  have hr := computableGt_32 hN ht
  (coeffIdentity (coeffIdentity (coeffMemW (computableGt_76 hd)
    (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (computableGtC 2) (coeffMemW hn hd)) (coeffMemW (coeffMemW (coeffIdentity hd (computableGtC 2)) hg)
        hn))
      (coeffMemW (coeffMemW hg hn) hd)) hn) (coeffMemW (coeffMemW hr hn) hd)) (coeffMemW hr hd))) hN) (computableGtC
          1)).of_eq fun _ => rfl

private theorem computableGt_62 (hN : Computable N) (hd : Computable d) (hu :
    Computable u) :
    Computable fun a => kappa27 (N a) (q a) (d a) (t a) (u a) :=
  (coeffIdentity (coeffMemW (computableGtC 2) (computableGtFactorial_4 hN))
    (coeffMemW (coeffMemW (coeffMemW (computableGtC 64) (computableGtPow (coeffIdentity hd (computableGtC 1)) (computableGtC 3))) (coeffIdentity hu (computableGtC 1))) hN)).of_eq
    fun _ => rfl

end Constants

theorem computableCondition_11 : ComputableCondition_39 := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (coeffMemW (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (computableGt_31 hN hq ht) (computableGt_32 hN ht))
      (coeffMemW (computableGt_28 hN hq hd ht) hd)) hd) (computableGtC 4))
    (coeffIdentity (coeffIdentity (coeffIdentity (computableGt_117 (u := fun p => p.2.2.2.2) hN hq hd ht)
      (computableGt_109 (u := fun p => p.2.2.2.2) hN hq hd ht))
      (computableGt_62 (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (computableGtC
          1))).of_eq
    fun _ => rfl

end ExplicitBounds.SubspaceTheorem
