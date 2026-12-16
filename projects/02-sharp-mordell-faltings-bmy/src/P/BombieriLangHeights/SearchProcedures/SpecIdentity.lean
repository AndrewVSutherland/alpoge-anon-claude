import P.BombieriLangHeights.SearchProcedures.AvoidsCenters
import P.BombieriLangHeights.SearchProcedures.OptionCasesOnPrimrec
import P.EffectiveAbelianVarieties.RiemannForms.ComputablePredComputable

noncomputable section

namespace Arithmetic.SearchHeights.ArithmeticSearchHeightsCondition_3

open MvPolynomial V.SchemeSetting
open private primrecSearchProcedure_3 primrecSearchProcedure primrecSearchProcedure_2 primrecSearchProcedure_4 from
  P.BombieriLangHeights.SearchProcedures.OptionCasesOnPrimrec

variable {α : Type} [Primcodable α]

def ackMembership : SearchProcedure := [(false, [])]

def searchProcedure_12 (f : ℕ → ℕ) (c : SearchProcedure) : SearchProcedure := c.map fun m => (m.1, m.2.map f)

def searchProcedure (L : List ℕ) (d : ℕ → SearchProcedure) : SearchProcedure := L.foldr (fun i acc => SearchProcedure.mul (d i) acc) ackMembership

def searchProcedure_7 (c : SearchProcedure) (d : ℕ → SearchProcedure) : SearchProcedure := c.flatMap fun m => SearchProcedure.mul [(m.1, [])] (searchProcedure m.2 d)

def pairUnpair_2 (i k : ℕ) : ℕ :=
  Nat.pair ((Nat.unpair k).1 + min ((Nat.unpair k).1 + 1 - i) 1) ((Nat.unpair k).2 + 1)

def searchProcedure_13 (n : ℕ) (c : SearchProcedure) : SearchProcedure :=
  (List.range (n + 1)).flatMap fun i => SearchProcedure.mul [(Nat.bodd i, [Nat.pair i 0])] (searchProcedure_12 (pairUnpair_2 i) c)

def searchProcedure_9 : ℕ → SearchProcedure
  | 0 => ackMembership
  | n + 1 => searchProcedure_13 n (searchProcedure_9 n)

def specIdentity (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial ℕ ℤ) := Matrix.of fun i j => X (Nat.pair i j)

theorem searchProcedureIdentity_2 {R : Type} [CommRing R] (x : ℕ → R) (p q : SearchProcedure) :
    SearchProcedure.val x (p ++ q) = SearchProcedure.val x p + SearchProcedure.val x q := by
  simp [SearchProcedure.val]

theorem mvPolynomialEqSum_6 {β R : Type} [CommRing R] (x : ℕ → R) (L : List β) (g : β → SearchProcedure) :
    SearchProcedure.val x (L.flatMap g) = (L.map fun b => SearchProcedure.val x (g b)).sum := by
  induction L with
  | nil => simp [SearchProcedure.val]
  | cons b L ih => rw [List.flatMap_cons, searchProcedureIdentity_2, ih, List.map_cons, List.sum_cons]

theorem singleIdentity_48 {R : Type} [CommRing R] (x : ℕ → R) (b : Bool) (l : List ℕ) :
    SearchProcedure.val x [(b, l)] = (if b then -1 else 1) * (l.map x).prod := by
  simp [SearchProcedure.val]

theorem valuationEqOne {R : Type} [CommRing R] (x : ℕ → R) : SearchProcedure.val x ackMembership = 1 := by
  simp [ackMembership, SearchProcedure.val]

theorem searchProcedureIdentity_5 {R : Type} [CommRing R] (x : ℕ → R) (f : ℕ → ℕ) (c : SearchProcedure) :
    SearchProcedure.val x (searchProcedure_12 f c) = SearchProcedure.val (fun i => x (f i)) c := by
  simp [SearchProcedure.val, searchProcedure_12, Function.comp_def]

theorem rangeIdentity_111 {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem rangeIdentity_127 {M : Type} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.prod_range_succ, ih]

theorem mvPolynomialEqBodd (i : ℕ) : ((-1 : MvPolynomial ℕ ℤ) ^ i) = if Nat.bodd i then -1 else 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, Nat.bodd_succ]; cases Nat.bodd i <;> simp

theorem succAboveEqMin {n : ℕ} (i : Fin (n + 1)) (i' : Fin n) :
    (i.succAbove i' : ℕ) = (i' : ℕ) + min ((i' : ℕ) + 1 - (i : ℕ)) 1 := by
  rcases lt_or_ge (i' : ℕ) i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    simp only [Fin.val_castSucc]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp only [Fin.val_succ]
    omega

section Laws

variable (hC : SearchProcedureMvPolynomialCondition)
include hC

theorem searchProcedureMvPolynomial_2 (p q : SearchProcedure) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p ++ q) = SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p + SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).1

theorem evalIdentity_16 (p q : SearchProcedure) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.intermediateFieldGt q) = SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p - SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.1

theorem searchProcedureMvPolynomial (p q : SearchProcedure) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.mul q) = SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p * SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) q := (hC p q).2.2.1

theorem searchProcedureMvPolynomial_4 (p : SearchProcedure) (l : ℕ) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (p.tendstoBound l) = pderiv l (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) := (hC p p).2.2.2.1 l

theorem mvPolynomialEqZero_7 (p : SearchProcedure) : p.allCountP = true ↔ SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p = 0 := (hC p p).2.2.2.2.1

theorem aevalMvPolynomial {R : Type} [CommRing R] (x : ℕ → R) (p : SearchProcedure) : p.val x = aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) p) :=
  (hC p p).2.2.2.2.2.1 R x

theorem searchProcedureMvPolynomial_6 (f : ℕ → ℕ) (c : SearchProcedure) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (searchProcedure_12 f c) = rename f (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c) := by
  rw [searchProcedureIdentity_5, aevalMvPolynomial hC, ← aeval_X_left_apply (rename f _), aeval_rename]
  rfl

theorem searchProcedureMvPolynomial_3 (L : List ℕ) (d : ℕ → SearchProcedure) :
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (searchProcedure L d) = (L.map fun i => SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod := by
  induction L with
  | nil => simp [searchProcedure, valuationEqOne]
  | cons i L ih =>
    rw [searchProcedure, List.foldr_cons, searchProcedureMvPolynomial hC, ← searchProcedure, ih, List.map_cons, List.prod_cons]

theorem searchProcedureMvPolynomial_5 (c : SearchProcedure) (d : ℕ → SearchProcedure) :
    SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (searchProcedure_7 c d) = SearchProcedure.val (fun i => SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)) c := by
  rw [searchProcedure_7, mvPolynomialEqSum_6]
  change _ = (c.map fun m => (if m.1 then -1 else 1) *
    (m.2.map fun i => SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (d i)).prod).sum
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [searchProcedureMvPolynomial hC, searchProcedureMvPolynomial_3 hC, singleIdentity_48]
  simp

theorem mvPolynomialEqSpecIdentity (n : ℕ) : SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (searchProcedure_9 n) = (specIdentity n).det := by
  induction n with
  | zero => simp [searchProcedure_9, valuationEqOne, specIdentity]
  | succ n ih =>
    rw [searchProcedure_9, searchProcedure_13, mvPolynomialEqSum_6, rangeIdentity_111, ← Fin.sum_univ_eq_sum_range, Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : (specIdentity (n + 1)).submatrix i.succAbove Fin.succ = (rename (pairUnpair_2 i)).mapMatrix (specIdentity n) := by
      ext i' j'
      simp [specIdentity, pairUnpair_2, succAboveEqMin]
    rw [searchProcedureMvPolynomial hC, singleIdentity_48, searchProcedureMvPolynomial_6 hC, ih, hsub, ← AlgHom.map_det, mvPolynomialEqBodd]
    simp [specIdentity]

end Laws

section Computable

variable {γ : Type} [Primcodable γ]

@[fun_prop] theorem computableGtSearchProcedure {f g : γ → SearchProcedure} (hf : Computable f) (hg : Computable g) :
    Computable fun a => SearchProcedure.intermediateFieldGt (f a) (g a) := primrecSearchProcedure_3.to_comp.comp hf hg

@[fun_prop] theorem computableGt_5 {f g : γ → SearchProcedure} (hf : Computable f) (hg : Computable g) :
    Computable fun a => SearchProcedure.mul (f a) (g a) := primrecSearchProcedure.to_comp.comp hf hg

@[fun_prop] theorem computableGtBodd {f : γ → ℕ} (hf : Computable f) : Computable fun a => Nat.bodd (f a) :=
  Primrec.nat_bodd.to_comp.comp hf

theorem computableSearchProcedure_3 : Computable SearchProcedure.allCountP := primrecSearchProcedure_4.to_comp

theorem computableSearchProcedure_2 : Computable₂ SearchProcedure.tendstoBound := primrecSearchProcedure_2.to_comp

@[fun_prop] theorem computableGtSearchProcedure_8 {f : γ → ℕ → ℕ} (hf : Computable fun x : γ × ℕ => f x.1 x.2)
    {c : γ → SearchProcedure} (hc : Computable c) : Computable fun a => searchProcedure_12 (f a) (c a) := by
  unfold searchProcedure_12
  fun_prop

@[fun_prop] theorem computableGtSearchProcedure_3 {L : γ → List ℕ} (hL : Computable L) {d : γ → ℕ → SearchProcedure}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => searchProcedure (L a) (d a) := by
  unfold searchProcedure ackMembership
  fun_prop

@[fun_prop] theorem computableGtSearchProcedure_9 {c : γ → SearchProcedure} (hc : Computable c) {d : γ → ℕ → SearchProcedure}
    (hd : Computable fun x : γ × ℕ => d x.1 x.2) : Computable fun a => searchProcedure_7 (c a) (d a) := by
  unfold searchProcedure_7
  fun_prop

theorem computableGtPairUnpair : Computable fun x : ℕ × ℕ => pairUnpair_2 x.1 x.2 := by
  have hu1 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hu2 : Computable fun x : ℕ × ℕ => (Nat.unpair x.2).2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  exact ComputableAlgebraicNumbers.affineHeightIdeal.computableGtPair (ComputableAlgebraicNumbers.affineHeightIdeal.add hu1 (ComputableAlgebraicNumbers.affineHeightIdeal.min (ComputableAlgebraicNumbers.affineHeightIdeal.intermediateFieldGt (ComputableAlgebraicNumbers.affineHeightIdeal.add hu1 (Computable.const 1))
    Computable.fst) (Computable.const 1))) (ComputableAlgebraicNumbers.affineHeightIdeal.add hu2 (Computable.const 1))

theorem computableGtSearchProcedure_7 : Computable fun q : ℕ × SearchProcedure => searchProcedure_13 q.1 q.2 := by
  have hs := computableGtPairUnpair
  refine (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtFlatMap (f := fun q : ℕ × SearchProcedure => List.range (q.1 + 1)) (by fun_prop)
    (h := fun q i => SearchProcedure.mul [(Nat.bodd i, [Nat.pair i 0])] (searchProcedure_12 (pairUnpair_2 i) q.2)) ?_).of_eq
    fun q => rfl
  fun_prop

theorem searchProcedureIdentity_7 (n : ℕ) :
    (fun q : ℕ × SearchProcedure => (q.1 + 1, searchProcedure_13 q.1 q.2))^[n] (0, ackMembership) = (n, searchProcedure_9 n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, searchProcedure_9]

theorem computableSearchProcedure_4 : Computable searchProcedure_9 := by
  have h := computableGtSearchProcedure_7
  have h2 : Computable fun n : ℕ => ((fun q : ℕ × SearchProcedure => (q.1 + 1, searchProcedure_13 q.1 q.2))^[n] (0, ackMembership)).2 := by
    fun_prop
  exact h2.of_eq fun n => by rw [searchProcedureIdentity_7]

@[fun_prop] theorem computableGtSearchProcedure_5 {f : γ → ℕ} (hf : Computable f) : Computable fun a => searchProcedure_9 (f a) :=
  computableSearchProcedure_4.comp hf

end Computable

end Arithmetic.SearchHeights.ArithmeticSearchHeightsCondition_3
