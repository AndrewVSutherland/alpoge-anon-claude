module

public import P.DiophantineApplications.PowerSeriesAtPoints.LeSubOfAddLeNatDegreeMul

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace NatDegreeProdOfMonicGeomSumTheory

open Polynomial LeSubOfAddLeDZeroTheory Finset

variable {L α : Type} [Field L] [DecidableEq α] (s : Finset α) (a w : α → L)

def monicXSubC : L[X] := ∏ p ∈ s, (X - C (a p))

def eraseInProof_13 (p : α) : L[X] := ∏ q ∈ s.erase p, (X - C (a q))

def eraseInProof_10 : L[X] := ∑ p ∈ s, C (w p) * eraseInProof_13 s a p

def hermiteInProof_4 (j : ℕ) : L := ∑ p ∈ s, w p * a p ^ j

omit [DecidableEq α] in
theorem natDegreeEqCard_3 : (monicXSubC s a).natDegree = s.card := by
  rw [monicXSubC, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

omit [DecidableEq α] in
theorem monicInProof_18 : (monicXSubC s a).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem eraseIdentity_5 {p : α} (hp : p ∈ s) : (X - C (a p)) * eraseInProof_13 s a p = monicXSubC s a :=
  mul_prod_erase s (fun q => X - C (a q)) hp

theorem eraseCard_3 {p : α} (hp : p ∈ s) (c : L) : SignIdentityWittVectorCondition (C c * eraseInProof_13 s a p) 1 s.card := by
  right
  have h1 : (eraseInProof_13 s a p).natDegree = s.card - 1 := by
    rw [eraseInProof_13, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [card_erase_of_mem hp]
  have h2 := natDegree_C_mul_le c (eraseInProof_13 s a p)
  have h3 := card_pos.2 ⟨p, hp⟩
  omega

theorem eraseCard : SignIdentityWittVectorCondition (eraseInProof_10 s a w) 1 s.card :=
  SignIdentityWittVectorCondition.mprInProof _ _ fun _ hp => eraseCard_3 s a hp _

theorem eraseEqRange (J : ℕ) : X ^ J * eraseInProof_10 s a w =
    monicXSubC s a * ∑ i ∈ range J, C (hermiteInProof_4 s a w (J - 1 - i)) * X ^ i +
      eraseInProof_10 s a (fun p => w p * a p ^ J) := by
  have hg : ∀ p ∈ s, X ^ J * (C (w p) * eraseInProof_13 s a p) = monicXSubC s a *
      (C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i)) + C (w p * a p ^ J) * eraseInProof_13 s a p := by
    intro p hp
    have e := Commute.geom_sum₂_mul (Commute.all (X : L[X]) (C (a p))) J
    rw [← eraseIdentity_5 s a hp, map_mul, map_pow]
    linear_combination (-(C (w p) * eraseInProof_13 s a p)) * e
  have hsum : ∑ p ∈ s, C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i) =
      ∑ i ∈ range J, C (hermiteInProof_4 s a w (J - 1 - i)) * X ^ i := by
    simp only [hermiteInProof_4, mul_sum, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [map_mul, map_pow]
    ring
  rw [eraseInProof_10, mul_sum, sum_congr rfl hg, sum_add_distrib, ← mul_sum, hsum, eraseInProof_10]

theorem natDegreeMulLeNatDegreeXPow {F : L[X]} {J d n : ℕ} (h : SignIdentityWittVectorCondition F (J + d) n) : SignIdentityWittVectorCondition (X ^ J * F) d n := by
  rcases h with rfl | h
  · simp [mvPolynomialInProof_377]
  · right
    have := natDegree_mul_le (p := (X : L[X]) ^ J) (q := F)
    rw [natDegree_X_pow] at this
    omega

theorem eraseCard_2 (d : ℕ) (h : ∀ j, j + 1 < d → hermiteInProof_4 s a w j = 0) :
    SignIdentityWittVectorCondition (eraseInProof_10 s a w) d s.card := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · exact (eraseCard s a w).mono (by omega) le_rfl
  have e := eraseEqRange s a w (d - 1)
  rw [sum_eq_zero fun i hi => by rw [h _ (by simp at hi; omega), map_zero, zero_mul], mul_zero, zero_add] at e
  rcases eq_or_ne (eraseInProof_10 s a w) 0 with h0 | h0
  · exact Or.inl h0
  right
  rcases eraseCard s a (fun p => w p * a p ^ (d - 1)) with h1 | h1
  · exact absurd (e.trans h1) (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0)
  · rw [← e, natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow] at h1
    omega

theorem valueEqZero_720 (d : ℕ) (hF : SignIdentityWittVectorCondition (eraseInProof_10 s a w) d s.card) (j : ℕ) (hj : j + 1 < d) :
    hermiteInProof_4 s a w j = 0 := by
  set J := d - 1
  set G : L[X] := ∑ i ∈ range J, C (hermiteInProof_4 s a w (J - 1 - i)) * X ^ i
  have e := eraseEqRange s a w J
  have elimSym_2 : SignIdentityWittVectorCondition (monicXSubC s a * G) 1 s.card := by
    rw [eq_sub_of_add_eq e.symm]
    exact (natDegreeMulLeNatDegreeXPow (hF.mono (by omega) le_rfl)).intermediateFieldGt (eraseCard s a _)
  have hG : G = 0 := by
    by_contra hG
    rcases elimSym_2 with h | h
    · exact mul_ne_zero (monicInProof_18 s a).ne_zero hG h
    · rw [natDegree_mul (monicInProof_18 s a).ne_zero hG, natDegreeEqCard_3] at h
      omega
  have hc := congrArg (fun q => coeff q (J - 1 - j)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [sum_eq_single (J - 1 - j) (fun b _ hb => if_neg (Ne.symm hb)) (fun hn => by simp at hn; omega),
    if_pos rfl] at hc
  rwa [show J - 1 - (J - 1 - j) = j by omega] at hc

end NatDegreeProdOfMonicGeomSumTheory
end Corollaries.Curves
