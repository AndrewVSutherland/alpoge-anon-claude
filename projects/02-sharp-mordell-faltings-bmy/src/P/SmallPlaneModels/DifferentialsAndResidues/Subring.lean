module
public import P.SmallPlaneModels.DifferentialsAndResidues.TruncTruncateSurjective

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.TruncatedWittVectorCarrier
open Polynomial
variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

omit [Fact p.Prime] in
private theorem depMemO {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : depInProof_6 p a b ∈ O :=
  O.neg_mem (O.sum_mem fun _ _ => O.mul_mem (O.mul_mem (O.pow_mem ha _) (O.pow_mem hb _)) (natCast_mem O _))

variable (p) in
def subringInProof_169 (O : Subring R) : Subring (TruncatedWittVectorCarrier p R) where
  carrier := {u | toFunCoeff u ∈ O ∧ coeffInProof_5 u ∈ O}
  mul_mem' := by
    intro u v hu hvImpl
    change toFunCoeff u ∈ O ∧ coeffInProof_5 u ∈ O at hu
    change toFunCoeff v ∈ O ∧ coeffInProof_5 v ∈ O at hvImpl
    change toFunCoeff (u * v) ∈ O ∧ coeffInProof_5 (u * v) ∈ O
    rw [map_mul, coeffIdentity_111]
    exact ⟨O.mul_mem hu.1 hvImpl.1, O.add_mem (O.add_mem (O.mul_mem (O.pow_mem hu.1 _) hvImpl.2)
      (O.mul_mem (O.pow_mem hvImpl.1 _) hu.2)) (O.mul_mem (natCast_mem O _) (O.mul_mem hu.2 hvImpl.2))⟩
  one_mem' := by
    change toFunCoeff (1 : TruncatedWittVectorCarrier p R) ∈ O ∧ coeffInProof_5 (1 : TruncatedWittVectorCarrier p R) ∈ O
    rw [map_one, coeffEqZero_44]
    exact ⟨O.one_mem, O.zero_mem⟩
  add_mem' := by
    intro u v hu hvImpl
    change toFunCoeff u ∈ O ∧ coeffInProof_5 u ∈ O at hu
    change toFunCoeff v ∈ O ∧ coeffInProof_5 v ∈ O at hvImpl
    change toFunCoeff (u + v) ∈ O ∧ coeffInProof_5 (u + v) ∈ O
    rw [map_add, coeffIdentity_50]
    exact ⟨O.add_mem hu.1 hvImpl.1, O.add_mem (O.add_mem hu.2 hvImpl.2) (depMemO hu.1 hvImpl.1)⟩
  zero_mem' := by
    change toFunCoeff (0 : TruncatedWittVectorCarrier p R) ∈ O ∧ coeffInProof_5 (0 : TruncatedWittVectorCarrier p R) ∈ O
    rw [map_zero, coeffEqZero_9]
    exact ⟨O.zero_mem, O.zero_mem⟩
  neg_mem' := by
    intro u hu
    change toFunCoeff u ∈ O ∧ coeffInProof_5 u ∈ O at hu
    change toFunCoeff (-u) ∈ O ∧ coeffInProof_5 (-u) ∈ O
    rw [map_neg, coeffIdentity_102]
    exact ⟨O.neg_mem hu.1, O.sub_mem (O.neg_mem hu.2) (depMemO hu.1 (O.neg_mem hu.1))⟩

theorem subringIffCoeff_2 {O : Subring R} {u : TruncatedWittVectorCarrier p R} :
    u ∈ subringInProof_169 p O ↔ toFunCoeff u ∈ O ∧ coeffInProof_5 u ∈ O := Iff.rfl

omit [Fact p.Prime] in
theorem coeffMemA {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : depInProof_6 p a b ∈ O :=
  depMemO ha hb

theorem subringMembership_69 {O : Subring R} {a : R} (ha : a ∈ O) : lamWittVector a ∈ subringInProof_169 p O := by
  rw [subringIffCoeff_2, aIdentity_47, coeffEqZero_28]
  exact ⟨ha, O.zero_mem⟩

theorem tagMemSubring {O : Subring S} {f : R →+* S} (hf : ∀ a, f a ∈ O) (u : TruncatedWittVectorCarrier p R) :
    tagInProof f u ∈ subringInProof_169 p O := by
  rw [subringIffCoeff_2, tagIdentity_6, coeffIdentity_41]
  exact ⟨hf _, hf _⟩

private theorem evalMemSubring_2 {O : Subring R} {Q : (TruncatedWittVectorCarrier p R)[X]} (hQ : ∀ i, Q.coeff i ∈ subringInProof_169 p O)
    {y : TruncatedWittVectorCarrier p R} (hy : y ∈ subringInProof_169 p O) : Q.eval y ∈ subringInProof_169 p O := by
  rw [eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hQ i) (Subring.pow_mem _ hy _)

variable [CharP R p]

theorem vMemSubring {O : Subring R} {u v : TruncatedWittVectorCarrier p R} (hu : u ∈ subringInProof_169 p O) (h : u * v = 1)
    (hvImpl : toFunCoeff v ∈ O) : v ∈ subringInProof_169 p O := by
  have h0 := congrArg toFunCoeff h
  rw [map_mul, map_one] at h0
  have h1 := congrArg coeffInProof_5 h
  rw [coeffIdentity_48, coeffEqZero_44] at h1
  have hpowImpl : (toFunCoeff u * toFunCoeff v) ^ p = 1 := by rw [h0, one_pow]
  have hv1 : coeffInProof_5 v = -(toFunCoeff v ^ p * (toFunCoeff v ^ p * coeffInProof_5 u)) := by
    linear_combination toFunCoeff v ^ p * h1 - coeffInProof_5 v * hpowImpl
  rw [subringIffCoeff_2] at hu ⊢
  rw [hv1]
  exact ⟨hvImpl, O.neg_mem (O.mul_mem (O.pow_mem hvImpl _) (O.mul_mem (O.pow_mem hvImpl _) hu.2))⟩

theorem evalIdentity_289 (Q : (TruncatedWittVectorCarrier p R)[X]) (y : TruncatedWittVectorCarrier p R) (b : R) :
    Q.eval (y + truncateSurjective b) = Q.eval y + truncateSurjective (toFunCoeff ((derivative Q).eval y) ^ p * b) := by
  have h2 : (truncateSurjective b : TruncatedWittVectorCarrier p R) ^ 2 = 0 := by rw [sq, mulEqZero_28]
  rw [eval_add_of_sq_eq_zero Q y _ h2, mulEqPow_17]

theorem yMemSubring_2 {O : Subring R} {Q : (TruncatedWittVectorCarrier p R)[X]} (hQ : ∀ i, Q.coeff i ∈ subringInProof_169 p O)
    {y : TruncatedWittVectorCarrier p R} (h0 : Q.eval y = 0) (hy : toFunCoeff y ∈ O) {c : R} (hc : c ∈ O)
    (h1 : c * toFunCoeff ((derivative Q).eval y) = 1) : y ∈ subringInProof_169 p O := by
  have logHeightLeFinrank := evalIdentity_289 Q (lamWittVector (toFunCoeff y)) (coeffInProof_5 y)
  rw [coeffEqU, h0] at logHeightLeFinrank
  have hd : toFunCoeff ((derivative Q).eval (lamWittVector (toFunCoeff y))) = toFunCoeff ((derivative Q).eval y) := by
    rw [← eval₂_at_apply, ← eval₂_at_apply, aIdentity_47]
  rw [hd] at logHeightLeFinrank
  have he := congrArg coeffInProof_5 logHeightLeFinrank
  rw [coeffEqZero_9, coeffIdentity_61] at he
  have hE := (subringIffCoeff_2.1 (evalMemSubring_2 hQ (subringMembership_69 (p := p) hy))).2
  have hpowImpl : (c * toFunCoeff ((derivative Q).eval y)) ^ p = 1 := by rw [h1, one_pow]
  have hy1 : coeffInProof_5 y = -(c ^ p * coeffInProof_5 (Q.eval (lamWittVector (toFunCoeff y)))) := by
    linear_combination (-c ^ p) * he - coeffInProof_5 y * hpowImpl
  refine subringIffCoeff_2.2 ⟨hy, ?_⟩
  rw [hy1]
  exact O.neg_mem (O.mul_mem (O.pow_mem hc _) hE)

end Arithmetic.CurveReduction.TruncatedWittVectorCarrier
