module
public import P.SmallPlaneModels.ChartEquations.DerivIdealSheafIteratePowLe

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm MvPolynomial

variable {ι : Type}

private def l1InProof (q : MvPolynomial ι ℤ) : ℕ := ∑ a ∈ q.support, (q.coeff a).natAbs

private theorem coeffIdentity_7 {q : MvPolynomial ι ℤ} {s : Finset (ι →₀ ℕ)} (h : q.support ⊆ s) :
    ∑ a ∈ s, (q.coeff a).natAbs = l1InProof q := by
  refine (Finset.sum_subset h fun a _ ha => ?_).symm
  rw [MvPolynomial.mem_support_iff, not_not] at ha
  simp [ha]

private theorem addBound_126 (p q : MvPolynomial ι ℤ) : l1InProof (p + q) ≤ l1InProof p + l1InProof q := by
  classical
  calc l1InProof (p + q) = ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        (coeffIdentity_7 support_add).symm
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          rw [show (p + q).coeff a = p.coeff a + q.coeff a by simp]
          exact Int.natAbs_add_le _ _
    _ = l1InProof p + l1InProof q := by
        rw [Finset.sum_add_distrib, coeffIdentity_7 Finset.subset_union_left,
          coeffIdentity_7 Finset.subset_union_right]

private theorem sumBound_94 {α : Type*} (s : Finset α) (f : α → MvPolynomial ι ℤ) :
    l1InProof (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1InProof (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1InProof]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (addBound_126 _ _).trans (Nat.add_le_add_left ih _)

private theorem monomialEqNatAbs (m : ι →₀ ℕ) (c : ℤ) : l1InProof (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [l1InProof, hc]
  · simp [l1InProof, support_monomial, hc]

private theorem mulBoundInProof_141 (p q : MvPolynomial ι ℤ) : l1InProof (p * q) ≤ l1InProof p * l1InProof q := by
  have hpq : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp [monomial_mul_monomial]
  rw [hpq]
  calc _ ≤ ∑ a ∈ p.support, l1InProof (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) :=
        sumBound_94 _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, l1InProof (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => sumBound_94 _ _
    _ = ∑ a ∈ p.support, ∑ b ∈ q.support, (p.coeff a).natAbs * (q.coeff b).natAbs := by
        simp [monomialEqNatAbs, Int.natAbs_mul]
    _ = l1InProof p * l1InProof q := by rw [l1InProof, l1InProof, Finset.sum_mul_sum]

private theorem boundedDegree {g h : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded g q) (hgh : g ≤ h) : Bounded h q :=
  ⟨hq.1.trans hgh, hq.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem boundedDegreeTotalDegree_2 (q : MvPolynomial ι ℤ) : Bounded (q.totalDegree + l1InProof q) q :=
  ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩

private theorem boundedDegree_5 {g : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded g q) : Bounded g (-q) := by
  refine ⟨by rw [totalDegree_neg]; exact hq.1, ?_⟩
  simpa [support_neg] using hq.2

private theorem boundedDegree_6 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : Bounded g p) (hq : Bounded h q) :
    Bounded (g + h + 1) (p + q) := by
  refine ⟨(totalDegree_add p q).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)), ?_⟩
  have h1 : 2 ^ g ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ h ≤ 2 ^ (g + h) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (g + h + 1) = 2 ^ (g + h) * 2 := pow_succ _ _
  have := addBound_126 p q
  have := hp.2
  have := hq.2
  unfold l1InProof at *
  omega

private theorem boundedDegree_3 {g h : ℕ} {p q : MvPolynomial ι ℤ} (hp : Bounded g p) (hq : Bounded h q) :
    Bounded (g + h) (p * q) := by
  refine ⟨(totalDegree_mul p q).trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  calc _ = l1InProof (p * q) := rfl
    _ ≤ l1InProof p * l1InProof q := mulBoundInProof_141 p q
    _ ≤ 2 ^ g * 2 ^ h := Nat.mul_le_mul hp.2 hq.2
    _ = 2 ^ (g + h) := (pow_add _ _ _).symm

def sInfBoundedDegree (q : MvPolynomial ι ℤ) : ℕ := sInf {g | Bounded g q}

theorem boundedDegreeIff_2 {g : ℕ} {q : MvPolynomial ι ℤ} : sInfBoundedDegree q ≤ g ↔ Bounded g q := by
  refine ⟨fun h => boundedDegree (Nat.sInf_mem (s := {g | Bounded g q}) ⟨_, boundedDegreeTotalDegree_2 q⟩) h, fun h => Nat.sInf_le h⟩

theorem mvPolynomialEqZero_93 : sInfBoundedDegree (0 : MvPolynomial ι ℤ) = 0 := by
  refine Nat.le_zero.mp (boundedDegreeIff_2.mpr ⟨by simp, by simp⟩)

theorem mvPolynomialEqZero_97 : sInfBoundedDegree (1 : MvPolynomial ι ℤ) = 0 := by
  classical
  refine Nat.le_zero.mp (boundedDegreeIff_2.mpr ⟨by simp, ?_⟩)
  rw [← C_1, support_C]
  simp

theorem leAntisymmBoundedDegreeEq (q : MvPolynomial ι ℤ) : sInfBoundedDegree (-q) = sInfBoundedDegree q := by
  refine le_antisymm (boundedDegreeIff_2.mpr (boundedDegree_5 (boundedDegreeIff_2.mp le_rfl))) ?_
  refine boundedDegreeIff_2.mpr ?_
  simpa using boundedDegree_5 (boundedDegreeIff_2.mp (le_refl (sInfBoundedDegree (-q))))

theorem mulLeAdd_65 (q r : MvPolynomial ι ℤ) : sInfBoundedDegree (q * r) ≤ sInfBoundedDegree q + sInfBoundedDegree r :=
  boundedDegreeIff_2.mpr (boundedDegree_3 (boundedDegreeIff_2.mp le_rfl) (boundedDegreeIff_2.mp le_rfl))

theorem addBound_742 (q r : MvPolynomial ι ℤ) : sInfBoundedDegree (q + r) ≤ sInfBoundedDegree q + sInfBoundedDegree r + 1 :=
  boundedDegreeIff_2.mpr (boundedDegree_6 (boundedDegreeIff_2.mp le_rfl) (boundedDegreeIff_2.mp le_rfl))

variable (ι) in
def mvPolynomialInProof_386 : ProjectiveVarietiesCondition_2 (MvPolynomial ι ℤ) where
  size := sInfBoundedDegree
  size_zero := mvPolynomialEqZero_93
  size_one := mvPolynomialEqZero_97
  sizeIdentity_2 := leAntisymmBoundedDegreeEq
  sizeIdentity := mulLeAdd_65
  sizeLeMax := addBound_742

theorem mvPolynomialIffBoundedDegree {g : ℕ} {q : MvPolynomial ι ℤ} : (mvPolynomialInProof_386 ι).size q ≤ g ↔ Bounded g q :=
  boundedDegreeIff_2

theorem mvPolynomialLeOne_19 (l : ι) : (mvPolynomialInProof_386 ι).size (X l) ≤ 1 := by
  classical
  refine mvPolynomialIffBoundedDegree.mpr ⟨by rw [totalDegree_X], ?_⟩
  rw [X, support_monomial]
  simp

end Arithmetic.CurveReduction
