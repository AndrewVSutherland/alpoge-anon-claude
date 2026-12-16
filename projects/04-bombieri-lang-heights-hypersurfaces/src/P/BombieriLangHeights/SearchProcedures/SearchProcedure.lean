module
public import Mathlib

@[expose] public section

namespace Arithmetic.V.SchemeSetting
open Encodable

abbrev SearchProcedure : Type := List (Bool × List ℕ)

namespace SearchProcedure
def val {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) : R :=
  (p.map fun m => (if m.1 then -1 else 1) * (m.2.map x).prod).sum
def intermediateFieldGt (p q : SearchProcedure) : SearchProcedure := p ++ q.map fun m => (!m.1, m.2)
def mul (p q : SearchProcedure) : SearchProcedure := p.flatMap fun m => q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)
def tendstoBound (l : ℕ) (p : SearchProcedure) : SearchProcedure := p.flatMap fun m => List.replicate (m.2.count l) (m.1, m.2.erase l)
def inlIdentity_2 (p q : List SearchProcedure) : SearchProcedure := (List.zipWith mul p q).flatten
def allCountP (p : SearchProcedure) : Bool := p.all fun m =>
  p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2
def allContains (a : ℕ) (L : List ℕ) (p : SearchProcedure) : Bool := p.all fun m => m.2.all fun i => i < a || L.contains i
def allContainsSearchProcedure (a : ℕ) (p : SearchProcedure) : Bool := p.allContains a [] && !p.allCountP
def orderEqLeadingCoeff (N : ℕ) (w : List SearchProcedure) : SearchProcedure := (false, List.replicate w.length N) ::
  w.zipIdx.flatMap fun c => c.1.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate c.2 N)
end SearchProcedure

abbrev SearchProcedureCarrier_3 : Type := List ℕ × List ℕ × List SearchProcedure × List (List SearchProcedure) × List (ℕ × ℕ × ℕ)

namespace SearchProcedureCarrier_3
variable (C : SearchProcedureCarrier_3)
def rangeEqTop : List ℕ := C.1 ++ C.2.1
def cNePolynomial (a N : ℕ) : Bool := C.1.length + a == N && C.2.2.1.length == C.2.1.length &&
  C.2.2.2.1.length == C.2.1.length && C.2.2.2.2.length == N + 1 && C.rangeEqTop.all (fun i => N < i && C.rangeEqTop.count i == 1) &&
  C.2.2.1.all (SearchProcedure.allContains a C.rangeEqTop) && C.2.2.2.1.all (fun c => c.all (SearchProcedure.allContains a C.rangeEqTop)) &&
  C.2.2.2.2.all fun t => C.rangeEqTop.contains t.1 && C.rangeEqTop.contains t.2.1 && C.rangeEqTop.contains t.2.2
def searchProcedure_2 : List SearchProcedure := C.rangeEqTop.map (fun i => [(false, [i, i + 1]), (true, [])]) ++ C.2.2.1 ++
  (C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
    (SearchProcedure.inlIdentity_2 (C.2.1.map fun l => r.1.tendstoBound l) c.1).intermediateFieldGt (if r.2 = c.2 then [(false, [])] else [])) ++
  C.2.2.2.2.zipIdx.map fun t => [(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])]
end SearchProcedureCarrier_3

abbrev SearchProcedureCarrier_2 : Type := SearchProcedure × List (SearchProcedure × SearchProcedure) × List SearchProcedureCarrier_3 × List (SearchProcedure × SearchProcedure) × List (SearchProcedure × List SearchProcedure)

namespace SearchProcedureCarrier_2
variable (P : SearchProcedureCarrier_2)
def equations (N : ℕ) : List SearchProcedure := P.1 :: P.2.1.zipIdx.map fun d => (d.1.1.mul [(false, [N + 1 + d.2])]).intermediateFieldGt d.1.2
def zMod_104 : List (List ℕ) := (P.2.2.1.map fun C => C.rangeEqTop.map (· + 1)).sections
def searchProcedure_2 : List SearchProcedure := P.2.2.1.flatMap SearchProcedureCarrier_3.searchProcedure_2 ++ P.2.2.2.1.map fun c => c.1.intermediateFieldGt c.2
def check (a N : ℕ) : Bool := P.1.allContains (N + 1) [] && P.2.1.all (fun d => d.1.allContainsSearchProcedure N && d.2.allContains (N + 1) []) &&
  P.2.2.1.all (·.cNePolynomial a N) && P.2.2.2.1.length == P.zMod_104.length &&
  (P.2.2.2.1.zip P.zMod_104).all (fun c => c.1.1.allContainsSearchProcedure a && c.1.2.allContains a c.2 && c.1.2.all fun m => m.2.any (a ≤ ·)) &&
  P.2.2.2.2.length == P.searchProcedure_2.length && (P.2.2.2.2.zip P.searchProcedure_2).all fun q =>
    q.1.1.allContainsSearchProcedure N && ((q.1.1.mul q.2).intermediateFieldGt (SearchProcedure.inlIdentity_2 q.1.2 (P.equations N))).allCountP
end SearchProcedureCarrier_2

def searchProcedureFoldr (i : ℕ × ℕ × List SearchProcedure) (c : List SearchProcedureCarrier_2) : Bool :=
  ((SearchProcedure.orderEqLeadingCoeff (i.1 + i.2.1) i.2.2).intermediateFieldGt (c.foldr (fun P q => P.1.mul q) [(false, [])])).allCountP &&
    c.all (·.check i.1 (i.1 + i.2.1))
def decodeSearchProcedure (i c : ℕ) : Bool :=
  (decode i : Option (ℕ × ℕ × List SearchProcedure)).all fun i => (decode₂ (List SearchProcedureCarrier_2) c).any (searchProcedureFoldr i)
def RangeFindCondition : Prop := ∀ i, ∃ c, decodeSearchProcedure i c = true
def rangeFind (h : RangeFindCondition) (g : ℕ) : ℕ := ∑ i ∈ Finset.range (g + 1), Nat.find (h i)

def SearchProcedureMvPolynomialCondition : Prop := ∀ p q : SearchProcedure, let ev := SearchProcedure.val (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)
  ev (p ++ q) = ev p + ev q ∧ ev (p.intermediateFieldGt q) = ev p - ev q ∧ ev (p.mul q) = ev p * ev q ∧
    (∀ l, ev (p.tendstoBound l) = MvPolynomial.pderiv l (ev p)) ∧ (p.allCountP = true ↔ ev p = 0) ∧
    (∀ (R : Type) [CommRing R] (x : ℕ → R), p.val x = MvPolynomial.aeval x (ev p)) ∧
    ∀ f : MvPolynomial ℕ ℤ, ∃ r : SearchProcedure, ev r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support
def PrimrecComputableCondition : Prop := Primrec₂ decodeSearchProcedure
def ComputableRangeFindCondition : Prop := PrimrecComputableCondition → ∀ h, Computable (rangeFind h)

end Arithmetic.V.SchemeSetting
