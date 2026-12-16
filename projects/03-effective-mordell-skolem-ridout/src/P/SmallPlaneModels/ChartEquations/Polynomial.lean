module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S]

def CoeffNatDegreeCondition (n : ℕ) (q : R[X]) : Prop := q.coeff n = 1 ∧ q.natDegree ≤ n

def CoeffCondition_11 (n : ℕ) (l q : R[X]) : Prop := (l * q).coeff n = 1

def LiftsIffSetRangeCondition {Ω : Type*} {S : Ω → Type} [∀ o, CommRing (S o)] (f : ∀ o, R →+* S o) : Prop :=
  ∀ r, (∀ o, f o r = 0) → r = 0

def biUnionSupport (q : R[X]) : Set R := Set.range q.coeff

def rangeCoeff_4 (q : R[X][Y]) : Set R := Set.range fun ijImpl : ℕ × ℕ => (q.coeff ijImpl.2).coeff ijImpl.1

theorem CoeffNatDegreeCondition.orderEqLeadingCoeff {n : ℕ} {q : R[X]} (h : CoeffNatDegreeCondition n q) : q.Monic := by
  exact monic_of_natDegree_le_of_coeff_eq_one n h.2 h.1

theorem CoeffNatDegreeCondition.natDegreeEqDegree [Nontrivial R] {n : ℕ} {q : R[X]} (h : CoeffNatDegreeCondition n q) : q.natDegree = n := by
  exact natDegree_eq_of_le_of_coeff_ne_zero h.2 (by rw [h.1]; exact one_ne_zero)

theorem coeffNatDegreeLeRfl {n : ℕ} {q : R[X]} (h : q.Monic) (hn : q.natDegree = n) : CoeffNatDegreeCondition n q := by
  subst hn
  exact ⟨h.coeff_natDegree, le_rfl⟩

theorem CoeffNatDegreeCondition.map {n : ℕ} {q : R[X]} (h : CoeffNatDegreeCondition n q) (f : R →+* S) : CoeffNatDegreeCondition n (q.map f) := by
  exact ⟨by rw [coeff_map, h.1, map_one], natDegree_map_le.trans h.2⟩

theorem CoeffCondition_11.map {n : ℕ} {l q : R[X]} (h : CoeffCondition_11 n l q) (f : R →+* S) :
    CoeffCondition_11 n (l.map f) (q.map f) := by
  unfold CoeffCondition_11 at h ⊢
  rw [← Polynomial.map_mul, coeff_map, h, map_one]

theorem CoeffCondition_11.lamNeZero [Nontrivial R] {n : ℕ} {l q : R[X]} (h : CoeffCondition_11 n l q) : q ≠ 0 := by
  rintro rfl
  unfold CoeffCondition_11 at h
  rw [mul_zero, coeff_zero] at h
  exact zero_ne_one h

theorem finiteIicNatDegree (q : R[X]) : (biUnionSupport q).Finite := by
  refine (((Set.finite_Iic q.natDegree).image q.coeff).insert 0).subset ?_
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ≤ q.natDegree
  · exact Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩
  · exact Set.mem_insert_iff.2 (Or.inl (coeff_eq_zero_of_natDegree_lt (not_le.1 hi)))

theorem rangeCoeff_8 (q : R[X][Y]) : (rangeCoeff_4 q).Finite := by
  refine ((Set.finite_Iic q.natDegree).biUnion fun j _ => finiteIicNatDegree (q.coeff j)).subset ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  by_cases hj : j ≤ q.natDegree
  · exact Set.mem_biUnion (x := j) hj ⟨i, rfl⟩
  · refine Set.mem_biUnion (x := 0) (Nat.zero_le _) ⟨(q.coeff 0).natDegree + 1, ?_⟩
    simp only
    rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), coeff_zero,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]

theorem coeffMapEq (q : R[X]) (f : R →+* S) : biUnionSupport (q.map f) = f '' biUnionSupport q := by
  ext x
  simp [biUnionSupport, coeff_map]

theorem rangeCoeffIdentity_4 (q : R[X][Y]) (f : R →+* S) : rangeCoeff_4 (q.map (mapRingHom f)) = f '' rangeCoeff_4 q := by
  ext x
  simp [rangeCoeff_4, coeff_map]

theorem subtypeEqQ {A : Subring R} {q : R[X]} (h : biUnionSupport q ⊆ A) :
    ∃ q' : A[X], q'.map A.subtype = q := by
  have hl : q ∈ lifts A.subtype :=
    (lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, h ⟨n, rfl⟩⟩, rfl⟩
  exact (lifts_iff_set_range q).1 hl

theorem mapRingHomEqQ {A : Subring R} {q : R[X][Y]} (h : rangeCoeff_4 q ⊆ A) :
    ∃ q' : A[X][Y], q'.map (mapRingHom A.subtype) = q := by
  have hl : q ∈ lifts (mapRingHom A.subtype) := by
    refine (lifts_iff_coeff_lifts q).2 fun j => ?_
    obtain ⟨p, hp⟩ := subtypeEqQ (A := A) (q := q.coeff j) (by
      rintro _ ⟨i, rfl⟩
      exact h ⟨(i, j), rfl⟩)
    exact ⟨p, hp⟩
  exact (lifts_iff_set_range q).1 hl

theorem finiteTypeSubring {s : Set R} (hs : s.Finite) : Algebra.FiniteType ℤ (Subring.closure s) := by
  have hfg : (Algebra.adjoin ℤ s).FG := Subalgebra.fg_def.2 ⟨s, hs, rfl⟩
  exact ((Subalgebra.fg_iff_finiteType _).1 hfg).equiv (Subring.closureEquivAdjoinInt s).symm

namespace LiftsIffSetRangeCondition

variable {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o} (hf : LiftsIffSetRangeCondition f)
include hf

theorem eq {a b : R} (h : ∀ o, f o a = f o b) : a = b := by
  exact sub_eq_zero.1 (hf _ fun o => by rw [map_sub, h o, sub_self])

theorem polynomial : LiftsIffSetRangeCondition fun o => mapRingHom (f o) := by
  intro p hp
  ext n
  rw [coeff_zero]
  refine hf _ fun o => ?_
  have := congrArg (fun r : (T o)[X] => r.coeff n) (hp o)
  simpa [coeff_map] using this

theorem subtypeGt_2 (A : Subring R) : LiftsIffSetRangeCondition fun o => (f o).comp A.subtype := by
  intro a ha
  exact Subtype.ext (hf _ ha)

theorem minpolyBound {n : ℕ} {q : R[X]} (h : ∀ o, (q.map (f o)).natDegree ≤ n) : q.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact natDegree_le_iff_coeff_eq_zero.1 (h o) N hN

theorem transitionMapMinpolyBound {n : ℕ} {q : R[X]} (h : ∀ o, CoeffNatDegreeCondition n (q.map (f o))) : CoeffNatDegreeCondition n q := by
  refine ⟨hf.eq fun o => ?_, hf.minpolyBound fun o => (h o).2⟩
  rw [map_one, ← coeff_map]
  exact (h o).1

theorem unfoldPolynomial {n : ℕ} {l q : R[X]} (h : ∀ o, CoeffCondition_11 n (l.map (f o)) (q.map (f o))) :
    CoeffCondition_11 n l q := by
  unfold CoeffCondition_11 at h ⊢
  refine hf.eq fun o => ?_
  rw [map_one, ← coeff_map, Polynomial.map_mul]
  exact h o

theorem mulIdentity_10 {G E : R[X]} (hG : G.Monic) (h : ∀ o, G.map (f o) ∣ E.map (f o)) : G ∣ E := by
  rw [← modByMonic_eq_zero_iff_dvd hG]
  refine hf.polynomial _ fun o => ?_
  rw [coe_mapRingHom, map_modByMonic _ hG]
  exact (modByMonic_eq_zero_iff_dvd (hG.map _)).2 (h o)

end LiftsIffSetRangeCondition

end Arithmetic.CurveReduction
