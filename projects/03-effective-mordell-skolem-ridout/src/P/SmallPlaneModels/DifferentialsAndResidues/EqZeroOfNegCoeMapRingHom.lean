module
public import P.SmallPlaneModels.DifferentialsAndResidues.CoeffEvalEval
public import P.SmallPlaneModels.DifferentialsAndResidues.NatDegreeMembership

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open Polynomial TruncatedWittVectorCarrier
open scoped Polynomial.Bivariate
namespace AddSubgroupMonoEqZeroOfNegEqZeroOf
variable {T : Type} [CommRing T] (Φ : AddSubgroupMonoEqZeroOfNegEqZeroOf T)

private theorem coeffMemA {p : ℕ} {a : ℤ} {s t : T} (hs : s ∈ Φ.F a 0) (ht : t ∈ Φ.F a 0) :
    depInProof_6 p s t ∈ Φ.F (p * a) 0 := by
  refine neg_mem (AddSubgroup.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ioo] at hi
  have h := Φ.mul_mem (Φ.mul_mem (Φ.comapLinearMap hs i) (Φ.comapLinearMap ht (p - i))) (Φ.castRingHomMembership (p.choose i / p))
  convert h using 2
  rw [Nat.cast_sub hi.2.le]; ring

def surjectiveEqCoeff (p : ℕ) [Fact p.Prime] [CharP T p] : AddSubgroupMonoEqZeroOfNegEqZeroOf (TruncatedWittVectorCarrier p T) where
  F a _ :=
    { carrier := {u | toFunCoeff u ∈ Φ.F a 0 ∧ coeffInProof_5 u ∈ Φ.F (p * a) 1}
      add_mem' := fun {u v} hu hvImpl => by
        refine ⟨by simpa using add_mem hu.1 hvImpl.1, ?_⟩
        rw [coeffIdentity_50]
        exact add_mem (add_mem hu.2 hvImpl.2) (Φ.mono le_rfl zero_le_one (Φ.coeffMemA hu.1 hvImpl.1))
      zero_mem' := ⟨by simp, by simp⟩
      neg_mem' := fun {u} hu => by
        refine ⟨by simpa using neg_mem hu.1, ?_⟩
        rw [coeffIdentity_102]
        exact sub_mem (neg_mem hu.2) (Φ.mono le_rfl zero_le_one (Φ.coeffMemA hu.1 (neg_mem hu.1))) }
  mono := fun {a a' b b'} ha _ u hu =>
    ⟨Φ.mono ha le_rfl hu.1, Φ.mono (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p)) le_rfl hu.2⟩
  eq_zero_of_neg := fun {a b u} ha hu => by
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine uEqV ?_ ?_
    · simpa using Φ.eq_zero_of_neg ha hu.1
    · simpa using Φ.eq_zero_of_neg (mul_neg_of_pos_of_neg hp ha) hu.2
  one_mem := ⟨by simpa using Φ.one_mem, by simp⟩
  mul_mem := fun {a a' b b' u v} hu hvImpl => by
    refine ⟨by simpa using Φ.mul_mem hu.1 hvImpl.1, ?_⟩
    rw [coeffIdentity_48]
    have h1 := Φ.mul_mem (Φ.comapLinearMap hu.1 p) hvImpl.2
    have h2 := Φ.mul_mem (Φ.comapLinearMap hvImpl.1 p) hu.2
    refine add_mem ?_ ?_
    · convert h1 using 2; ring
    · convert h2 using 2; ring

private theorem evalBoundInProof_2 {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} (hf : f ∈ (Φ.carrierCoeff w).F a b) {x : T}
    (hx : x ∈ Φ.F w 0) :
    f.eval x ∈ Φ.F a b := by
  rw [eval_eq_sum_range]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have h1 := Φ.mul_mem (hf i) (Φ.comapLinearMap hx i)
  convert h1 using 2
  ring

def finsuppEqAdd (d : ℕ) : AddSubgroupMonoEqZeroOfNegEqZeroOf T[X][Y] := (Φ.carrierCoeff d).carrierCoeff (d * (d + 1))

def NatDegreeCoeffCondition_7 (d : ℕ) (Q : T[X][Y]) : Prop :=
  Q.natDegree ≤ d ∧ ∀ j, (Q.coeff j).natDegree ≤ d ∧ ∀ i, (Q.coeff j).coeff i ∈ Φ.F d 0

variable {Φ} {d : ℕ}

theorem NatDegreeCoeffCondition_7.mono {d' : ℕ} {Q : T[X][Y]} (h : Φ.NatDegreeCoeffCondition_7 d Q) (hd : d ≤ d') : Φ.NatDegreeCoeffCondition_7 d' Q :=
  ⟨h.1.trans hd, fun j => ⟨(h.2 j).1.trans hd, fun i => Φ.mono (by exact_mod_cast hd) le_rfl ((h.2 j).2 i)⟩⟩

theorem eqOrNeCoeffC {q : T[X]} (hq : q.natDegree ≤ d) (h : ∀ i, q.coeff i ∈ Φ.F d 0) : Φ.NatDegreeCoeffCondition_7 d (C q) := by
  refine ⟨by simp, fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using ⟨hq, h⟩
  · simp [coeff_C, hj]

private theorem NatDegreeCoeffCondition_7.rangeNonneg {Q : T[X][Y]} (h : Φ.NatDegreeCoeffCondition_7 d Q) (j : ℕ) :
    Q.coeff j ∈ (Φ.carrierCoeff d).F (d * (d + 1)) 0 := by
  have h1 := Φ.fMemCarrierCoeff d (h.2 j).1 (h.2 j).2
  convert h1 using 2
  ring

theorem NatDegreeCoeffCondition_7.qMemPow {Q : T[X][Y]} (h : Φ.NatDegreeCoeffCondition_7 d Q) : Q ∈ (Φ.finsuppEqAdd d).F (d * (d + 1) ^ 2) 0 := by
  have h1 := (Φ.carrierCoeff d).fMemCarrierCoeff (d * (d + 1)) h.1 h.rangeNonneg
  refine (Φ.finsuppEqAdd d).sMemSubmodule h1 (le_of_eq ?_) le_rfl
  push_cast
  ring

theorem derivativeMembership {a : ℤ} {b : ℕ} {Q : T[X][Y]} (h : Q ∈ (Φ.finsuppEqAdd d).F a b) :
    derivative Q ∈ (Φ.finsuppEqAdd d).F a b := by
  have h1 := (Φ.carrierCoeff d).derivativeMemCarrierCoeff h
  have h0 : (0 : ℤ) ≤ ((d * (d + 1) : ℕ) : ℤ) := by positivity
  exact (Φ.finsuppEqAdd d).sMemSubmodule h1 (by omega) le_rfl

theorem NatDegreeCoeffCondition_7.rangeNonnegMem {G : T[X][Y]} (hG : Φ.NatDegreeCoeffCondition_7 d G) (hm : G.Monic) {a : ℤ} {b : ℕ}
    {Q : T[X][Y]} (h : Q ∈ (Φ.finsuppEqAdd d).F a b) : Q %ₘ G ∈ (Φ.finsuppEqAdd d).F a b :=
  (Φ.carrierCoeff d).subsingletonOrNontrivialMem hm
    ((Φ.carrierCoeff d).fMemCarrierCoeff_2 (d * (d + 1)) hm fun i _ => hG.rangeNonneg i) h

variable {p : ℕ} [Fact p.Prime] [CharP T p]

theorem mulIff_25 {a : ℤ} {b : ℕ} {u : TruncatedWittVectorCarrier p T} :
    u ∈ (Φ.surjectiveEqCoeff p).F a b ↔ toFunCoeff u ∈ Φ.F a 0 ∧ coeffInProof_5 u ∈ Φ.F (p * a) 1 := Iff.rfl

theorem eqZeroOfNegMem {a : ℤ} {b : ℕ} {c : T} (hc : c ∈ Φ.F a 0) : lamWittVector c ∈ (Φ.surjectiveEqCoeff p).F a b :=
  ⟨by simpa using hc, by simp⟩

theorem NatDegreeCoeffCondition_7.natDegreeMapLeArithmetic {Q : (TruncatedWittVectorCarrier p T)[X][Y]} (h : (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d Q) : Φ.NatDegreeCoeffCondition_7 d (natDegreeMapLeArithmetic Q) := by
  refine ⟨(natDegree_map_le).trans h.1, fun j => ?_⟩
  rw [Arithmetic.CurveReduction.natDegreeMapLeArithmetic, coeff_map, coe_mapRingHom]
  exact ⟨(natDegree_map_le).trans (h.2 j).1, fun i => by rw [coeff_map]; exact ((h.2 j).2 i).1⟩

theorem mulMembership_37 {a : ℤ} {Q : (TruncatedWittVectorCarrier p T)[X][Y]} (h : Q ∈ ((Φ.surjectiveEqCoeff p).finsuppEqAdd d).F a 0) :
    coeffEvalEval Q ∈ (Φ.finsuppEqAdd d).F (p * a) 1 := by
  set Ψ := (Φ.finsuppEqAdd d).surjectiveEqCoeff p
  have hmapImpl : ∀ {a' : ℤ} {u : TruncatedWittVectorCarrier p T}, u ∈ (Φ.surjectiveEqCoeff p).F a' 0 →
      tagInProof ((C : T[X] →+* T[X][Y]).comp C) u ∈ Ψ.F a' 0 := fun hu =>
    ⟨by rw [tagIdentity_6]; exact (Φ.carrierCoeff d).carrierCoeffMembership _ (Φ.carrierCoeffMembership d hu.1),
      by rw [coeffIdentity_41]; exact (Φ.carrierCoeff d).carrierCoeffMembership _ (Φ.carrierCoeffMembership d hu.2)⟩
  have hQ : mapRingHomTag ((C : T[X] →+* T[X][Y]).comp C) Q ∈ ((Ψ.carrierCoeff d).carrierCoeff (d * (d + 1))).F a 0 := by
    intro j i
    rw [mapRingHomTag, coeff_map, coe_mapRingHom, coeff_map]
    exact hmapImpl (h j i)
  have hx : (lamWittVector (C X) : TruncatedWittVectorCarrier p T[X][Y]) ∈ Ψ.F d 0 :=
    (Φ.finsuppEqAdd d).eqZeroOfNegMem ((Φ.carrierCoeff d).carrierCoeffMembership _ (Φ.carrierCoeffMembership_2 d))
  have hy : (lamWittVector Y : TruncatedWittVectorCarrier p T[X][Y]) ∈ Ψ.F (d * (d + 1) : ℕ) 0 :=
    (Φ.finsuppEqAdd d).eqZeroOfNegMem ((Φ.carrierCoeff d).carrierCoeffMembership_2 _)
  exact (Ψ.evalBoundInProof_2 ((Ψ.carrierCoeff d).evalBoundInProof_2 hQ (Ψ.carrierCoeffMembership d hy)) hx).2

end AddSubgroupMonoEqZeroOfNegEqZeroOf
end Arithmetic.CurveReduction
