module

public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle2

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Polynomial
open Corollaries.Curves Corollaries.IsSquareCosphericalTheory

variable {K : Type} [Field K]

private lemma evalEqCoeff_17 {R : Type*} [CommSemiring R] {p : R[X]}
    (h : p.natDegree ≤ 1) (x : R) :
    p.eval x = p.coeff 1 * x + p.coeff 0 := by
  rw [eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma evalEvalEqCoeff {Q : K[X][X]} (hQ : DegreeLe Q 1) (x y : K) :
    Q.evalEval x y = (Q.coeff 1).coeff 1 * x * y + (Q.coeff 0).coeff 1 * x +
      (Q.coeff 1).coeff 0 * y + (Q.coeff 0).coeff 0 := by
  rw [evalEval, evalEqCoeff_17 hQ.1, eval_add, eval_mul, eval_C,
    evalEqCoeff_17 (hQ.2 1), evalEqCoeff_17 (hQ.2 0)]
  ring

private lemma coeffDistinct_12 {Q : K[X][X]} (hQ : DegreeLe Q 1) (h0 : Q ≠ 0) :
    ((Q.coeff 1).coeff 1, (Q.coeff 0).coeff 1, (Q.coeff 1).coeff 0, (Q.coeff 0).coeff 0) ≠
      (0, 0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h11Impl, h01Impl, h10Impl, h00Impl⟩ := h
  refine h0 (Polynomial.ext fun i ↦ Polynomial.ext fun j ↦ ?_)
  rw [coeff_zero, coeff_zero]
  rcases lt_or_ge 1 i with hi | hi
  · rw [coeff_eq_zero_of_natDegree_lt (hQ.1.trans_lt hi), coeff_zero]
  rcases lt_or_ge 1 j with hj | hj
  · exact coeff_eq_zero_of_natDegree_lt ((hQ.2 i).trans_lt hj)
  interval_cases i <;> interval_cases j <;> assumption

variable [NumberField K]

private lemma encardIdentity_6 (σ : K ≃ₐ[ℚ] K) (S : Set K) (R : K × K → Prop) :
    {p ∈ (fun z ↦ (z, σ z)) '' S | R p}.encard = {z ∈ S | R (z, σ z)}.encard := by
  have hinj : Function.Injective fun z : K ↦ (z, σ z) := fun _ _ h ↦ congrArg Prod.fst h
  rw [← hinj.encard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hR⟩
    exact ⟨z, ⟨hz, hR⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hR⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hR⟩

private lemma isSquareInProof_3 {σ : K ≃ₐ[ℚ] K} {S : Set K} (hS : CorollariesCondition_28 σ S)
    {p q : K × K} (hp : p ∈ (fun z ↦ (z, σ z)) '' S) (hq : q ∈ (fun z ↦ (z, σ z)) '' S) :
    IsSquare ((p.1 - q.1) * (p.2 - q.2)) := by
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨w, hw, rfl⟩ := hq
  obtain ⟨r, hr⟩ := hS z hz w hw
  exact ⟨r, by rw [← map_sub, hr, sq]⟩

private lemma evalEvalLeAdd (hswap : SwapToEmbeddingCondition) {B n N' : ℕ}
    (valuationCondition_94 : NumberFieldPolynomialCondition_6 n 2 N') {σ : K ≃ₐ[ℚ] K} {S : Set K} (hK : finrank ℚ K = 2)
    (hS : CorollariesCondition_28 σ S) (hB : EncardCondition σ S B) {Q : K[X][X]} (hQ : Irreducible Q)
    (hdegImpl : DegreeLe Q n) :
    {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}.encard ≤ (B + N' : ℕ) := by
  set T := {p ∈ (fun z ↦ (z, σ z)) '' S | Q.evalEval p.1 p.2 = 0}
  obtain ⟨hiff, hss, hirr, heval⟩ := hswap K Q
  have hN' : ((N' : ℕ) : ℕ∞) ≤ (B + N' : ℕ) := by exact_mod_cast Nat.le_add_left N' B
  by_cases h2 : 2 ≤ Q.natDegree
  · exact (valuationCondition_94 K Q T hK hQ h2 hdegImpl (fun p hp ↦ hp.2)
      fun p hp q hq ↦ isSquareInProof_3 hS hp.1 hq.1).trans hN'
  by_cases h2' : 2 ≤ (Bivariate.swap Q).natDegree
  · have coeffInProof_54 : DegreeLe (Bivariate.swap Q) n := ((hswap K _).1 n).2
      ⟨((hiff n).1 hdegImpl).2, by rw [hss]; exact ((hiff n).1 hdegImpl).1⟩
    have hT := valuationCondition_94 K _ (Prod.swap '' T) hK (hirr hQ) h2' coeffInProof_54
      (by rintro _ ⟨p, hp, rfl⟩; rw [Prod.fst_swap, Prod.snd_swap, heval]; exact hp.2)
      (by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        rw [Prod.fst_swap, Prod.snd_swap, Prod.fst_swap, Prod.snd_swap, mul_comm]
        exact isSquareInProof_3 hS hp.1 hq.1)
    rw [Prod.swap_injective.encard_image] at hT
    exact hT.trans hN'
  have hQ1Impl : DegreeLe Q 1 := ((hiff 1).2 ⟨by omega, by omega⟩)
  refine (le_of_eq (encardIdentity_6 σ S _)).trans ?_
  refine le_trans ?_ ((hB _ _ _ _ (coeffDistinct_12 hQ1Impl hQ.ne_zero)).trans
    (by exact_mod_cast Nat.le_add_right B N'))
  refine Set.encard_le_encard fun z hz ↦ ⟨hz.1, ?_⟩
  rw [← hz.2, evalEvalEqCoeff hQ1Impl]

theorem liftCondition_105 : LiftCondition_189 := by
  intro hPowIdentity_9 hswap hBaseChangeIdentity_3 hRangeFilter B n N N' hPolynomialMembership valuationCondition_94 K _ _ σ S hK hS hB
  have hle : ((N : ℕ) : ℕ∞) + (2 * n * (B + N') : ℕ) + 1 = (N + 2 * n * (B + N') + 1 : ℕ) := by
    push_cast; rfl
  rcases le_or_gt S.encard N with hN | hN
  · exact hN.trans (by exact_mod_cast (by omega : N ≤ N + 2 * n * (B + N') + 1))
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, hPdeg, hoff⟩ := hPolynomialMembership K σ S hK hS hB hN
  obtain ⟨hinj, -, liftHlift_3, hHswap_3⟩ := hPowIdentity_9 K σ S a b c hab hac hbc
  set S' := mvPolynomialGtBit a b c '' (S \ {c})
  have hS' : CorollariesCondition_28 σ S' := liftHlift_3 ha hb hc hS
  obtain ⟨G, hG0Impl, hRenameIdentity, errInProof_16⟩ := hBaseChangeIdentity_3 K P n hP0 hPdeg
  have hon : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P = 0}.encard ≤ (2 * n * (B + N') : ℕ) := by
    have h := hRangeFilter K ((fun z ↦ (z, σ z)) '' S') n (B + N')
      (fun Q hQ hdegImpl ↦ evalEvalLeAdd hswap valuationCondition_94 hK hS' (hHswap_3 B hB) hQ hdegImpl) G hG0Impl hRenameIdentity
    rw [encardIdentity_6] at h
    simpa only [errInProof_16] using h
  have hsplit : S' ⊆ {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ∪
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P = 0} := fun z hz ↦
    (em (MvPolynomial.aeval ![z, σ z] P = 0)).elim (fun h ↦ Or.inr ⟨hz, h⟩)
      fun h ↦ Or.inl ⟨hz, h⟩
  calc S.encard = (S \ {c}).encard + 1 := (Set.encard_sdiff_singleton_add_one hc).symm
    _ = S'.encard + 1 := by rw [(hinj.mono fun _ hz ↦ hz.2).encard_image]
    _ ≤ N + (2 * n * (B + N') : ℕ) + 1 := by
      gcongr
      exact (Set.encard_le_encard hsplit).trans
        ((Set.encard_union_le _ _).trans (add_le_add hoff hon))
    _ = (N + 2 * n * (B + N') + 1 : ℕ) := hle

end Corollaries.RationalDistanceSets
