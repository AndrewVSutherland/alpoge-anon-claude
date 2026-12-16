module

public import P.DiophantineApplications.PowerSeriesAtPoints.LocalRing

@[expose] public section

noncomputable section
namespace Corollaries.Curves
namespace LeSubOfAddLeDZeroTheory

open Polynomial MulEqLinearIndependentSmulTheory CommutesPowerSeriesTheory DerivMulNotMemTheory

section SignIdentityWittVectorCondition

variable {L : Type} [Field L]

def SignIdentityWittVectorCondition (c : L[X]) (d N : ℕ) : Prop := c = 0 ∨ c.natDegree + d ≤ N

theorem mvPolynomialInProof_377 (d N : ℕ) : SignIdentityWittVectorCondition (0 : L[X]) d N := Or.inl rfl

theorem SignIdentityWittVectorCondition.mono {c : L[X]} {d d' N N' : ℕ} (h : SignIdentityWittVectorCondition c d N) (hd : d' ≤ d) (hN : N ≤ N') : SignIdentityWittVectorCondition c d' N' :=
  h.imp id fun h => by omega

theorem SignIdentityWittVectorCondition.add {a b : L[X]} {d N : ℕ} (ha : SignIdentityWittVectorCondition a d N) (hb : SignIdentityWittVectorCondition b d N) : SignIdentityWittVectorCondition (a + b) d N := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  right
  have := (natDegree_add_le a b).trans (max_le (Nat.le_sub_of_add_le ha) (Nat.le_sub_of_add_le hb))
  omega

theorem SignIdentityWittVectorCondition.existsCharZeroIsAlgClosed {a : L[X]} {d N : ℕ} (ha : SignIdentityWittVectorCondition a d N) : SignIdentityWittVectorCondition (-a) d N := by
  rcases ha with rfl | ha
  · simp [mvPolynomialInProof_377]
  · exact Or.inr (by rwa [natDegree_neg])

theorem SignIdentityWittVectorCondition.intermediateFieldGt {a b : L[X]} {d N : ℕ} (ha : SignIdentityWittVectorCondition a d N) (hb : SignIdentityWittVectorCondition b d N) : SignIdentityWittVectorCondition (a - b) d N := by
  rw [sub_eq_add_neg]; exact ha.add hb.existsCharZeroIsAlgClosed

theorem SignIdentityWittVectorCondition.mprInProof {α : Type} (s : Finset α) (f : α → L[X]) {d N : ℕ} (h : ∀ i ∈ s, SignIdentityWittVectorCondition (f i) d N) :
    SignIdentityWittVectorCondition (∑ i ∈ s, f i) d N :=
  Finset.sum_induction _ (fun c => SignIdentityWittVectorCondition c d N) (fun _ _ => SignIdentityWittVectorCondition.add) (mvPolynomialInProof_377 d N) h

theorem SignIdentityWittVectorCondition.pivotInProof {c : L[X]} {d N : ℕ} (Q : L[X]) (h : SignIdentityWittVectorCondition c d N) : SignIdentityWittVectorCondition (Q * c) d (Q.natDegree + N) := by
  rcases h with rfl | h
  · simp [mvPolynomialInProof_377]
  · exact Or.inr (by have := natDegree_mul_le (p := Q) (q := c); omega)

theorem SignIdentityWittVectorCondition.mul {a b : L[X]} {d₁ d₂ N₁ N₂ d : ℕ} (ha : SignIdentityWittVectorCondition a d₁ N₁) (hb : SignIdentityWittVectorCondition b d₂ N₂) (r : L[X])
    (hr : r = 0 ∨ r.natDegree + d ≤ d₁ + d₂) : SignIdentityWittVectorCondition (a * b * r) d (N₁ + N₂) := by
  rcases ha with rfl | ha
  · simp [mvPolynomialInProof_377]
  rcases hb with rfl | hb
  · simp [mvPolynomialInProof_377]
  rcases hr with rfl | hr
  · simp [mvPolynomialInProof_377]
  right
  have h1 := natDegree_mul_le (p := a * b) (q := r)
  have h2 := natDegree_mul_le (p := a) (q := b)
  omega

theorem SignIdentityWittVectorCondition.eqOrNeMvPolynomial {c Q : L[X]} {d N : ℕ} (hQ : Q ≠ 0) (h : SignIdentityWittVectorCondition (Q * c) d (Q.natDegree + N)) :
    SignIdentityWittVectorCondition c d N := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact mvPolynomialInProof_377 d N
  rcases h with h | h
  · exact absurd h (mul_ne_zero hQ hc)
  · rw [natDegree_mul hQ hc] at h
    exact Or.inr (by omega)

end SignIdentityWittVectorCondition

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P)

theorem tableNatDegreeMapEqOfInjective {a b : Fin (𝓑.m + 1) → P.L[X]} {N N' : ℕ} (ha : ∀ l, SignIdentityWittVectorCondition (a l) (𝓑.d l) N)
    (hb : ∀ l, SignIdentityWittVectorCondition (b l) (𝓑.d l) N') (c : Fin (𝓑.m + 1)) : SignIdentityWittVectorCondition (mulEq 𝓑 a b c) (𝓑.d c) (N + N') := by
  refine SignIdentityWittVectorCondition.mprInProof _ _ fun l _ => SignIdentityWittVectorCondition.mprInProof _ _ fun l' _ => SignIdentityWittVectorCondition.mul (ha l) (hb l') _ ?_
  by_cases h : 𝓑.table l l' c = 0
  · left; simp [h]
  · right
    rw [natDegree_map_eq_of_injective (algebraMap k P.L).injective]
    exact 𝓑.hTableLeAdd l l' c h

def subalgebraInProof_93 : Subalgebra P.L Y.E where
  carrier := {f | ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, SignIdentityWittVectorCondition (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = gramEqDet 𝓑 Y.y c}
  mul_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', mulEq 𝓑 c c', fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']; exact tableNatDegreeMapEqOfInjective hc hc' l
    · rw [← mulIdentity_139, ← hf, ← hg, map_mul]; ring
  add_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', fun l => Q' * c l + Q * c' l, fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']
      exact (((hc l).pivotInProof Q').add (((hc' l).pivotInProof Q).mono le_rfl (by omega))).mono le_rfl (by omega)
    · rw [show (fun l => Q' * c l + Q * c' l) = (fun l => Q' * c l) + (fun l => Q * c' l) from rfl, addIdentity_7,
        mulEqAeval_2, mulEqAeval_2, ← hf, ← hg, map_mul]
      ring
  algebraMap_mem' c := ⟨1, one_ne_zero, fun l => if l = 0 then C c else 0, fun l => by
      by_cases h : l = 0
      · subst h; right; simp [𝓑.d_zero]
      · left; simp [h],
    by rw [algebraMapIdentity_97, map_one, one_mul]⟩

theorem natDegreeIdentity_28 {f : Y.E} : f ∈ subalgebraInProof_93 Y ↔ ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, SignIdentityWittVectorCondition (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = gramEqDet 𝓑 Y.y c := Iff.rfl

theorem subalgebraMembership_16 (j : 𝓑.CardCarrier ⊕ ι) {f : Y.E} (hf : f ∈ subalgebraInProof_93 Y) : Y.pd j f ∈ subalgebraInProof_93 Y := by
  obtain ⟨Q, hQ, c, hc, hf⟩ := hf
  refine ⟨Q * Q, mul_ne_zero hQ hQ, fun l => Q * rangeNatDegree_11 (P.pd j) (c l) - rangeNatDegree_11 (P.pd j) Q * c l,
    fun l => ?_, ?_⟩
  · rw [natDegree_mul hQ hQ]
    refine SignIdentityWittVectorCondition.intermediateFieldGt (SignIdentityWittVectorCondition.pivotInProof Q ?_) (((hc l).pivotInProof _).mono le_rfl ?_)
    · rcases hc l with h | h
      · left; rw [h]; ext n; simp [coeffIdentity_185]
      · right; have := natDegreeBound_22 (P.pd j) (c l); omega
    · have := natDegreeBound_22 (P.pd j) Q; omega
  · have e := congrArg (Y.pd j) hf
    rw [Derivation.leibniz, mapSumDerivationGt, aevalIdentity_221, smul_eq_mul, smul_eq_mul] at e
    rw [show (fun l => Q * rangeNatDegree_11 (P.pd j) (c l) - rangeNatDegree_11 (P.pd j) Q * c l) =
      (fun l => Q * rangeNatDegree_11 (P.pd j) (c l)) - (fun l => rangeNatDegree_11 (P.pd j) Q * c l) from rfl, flatMemGt_2,
      mulEqAeval_2, mulEqAeval_2, ← e, ← hf, map_mul]
    ring

end LeSubOfAddLeDZeroTheory
end Corollaries.Curves
