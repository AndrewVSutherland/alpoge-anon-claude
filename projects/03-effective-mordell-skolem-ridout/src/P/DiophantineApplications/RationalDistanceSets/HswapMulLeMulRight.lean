module
public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle2

@[expose] public section

namespace Corollaries.RationalDistanceSets

open Polynomial Corollaries.Curves

variable {K : Type} [Field K]

private lemma natDegreeIdentity_23 {a b : K[X][X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).natDegree + (Bivariate.swap (a * b)).natDegree =
      (a.natDegree + (Bivariate.swap a).natDegree) +
        (b.natDegree + (Bivariate.swap b).natDegree) := by
  have ha' : Bivariate.swap a ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 ha
  have hb' : Bivariate.swap b ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 hb
  rw [map_mul, natDegree_mul ha hb, natDegree_mul ha' hb']
  ring

private lemma oneLeNatDegree_5 {Q : K[X][X]} (hQ : Irreducible Q) :
    1 ≤ Q.natDegree + (Bivariate.swap Q).natDegree := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ : Q.natDegree = 0 ∧ (Bivariate.swap Q).natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h₁, Bivariate.swap_C,
    natDegree_map_eq_of_injective C_injective] at h₂
  rw [eq_C_of_natDegree_eq_zero h₁, eq_C_of_natDegree_eq_zero h₂] at hQ
  have hNeInProof : (Q.coeff 0).coeff 0 ≠ 0 := by
    rintro h0
    simp [h0] at hQ
  exact hQ.not_isUnit (isUnit_C.2 (isUnit_C.2 hNeInProof.isUnit))

private lemma degreeLe_14 (hswap : SwapToEmbeddingCondition) {a b : K[X][X]} {n : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : DegreeLe (a * b) n) : DegreeLe a n ∧ DegreeLe b n := by
  have ha' : Bivariate.swap a ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 ha
  have hb' : Bivariate.swap b ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 hb
  simp only [(hswap K _).1, map_mul, natDegree_mul ha hb, natDegree_mul ha' hb'] at h ⊢
  omega

private lemma evalEvalLeNatDegree (hswap : SwapToEmbeddingCondition) (Z : Set (K × K)) (n N : ℕ)
    (hQ : ∀ Q : K[X][X], Irreducible Q → DegreeLe Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N)
    (G : K[X][X]) (hG : G ≠ 0) (hPolynomialDvdG : DegreeLe G n) :
    {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤
      ((G.natDegree + (Bivariate.swap G).natDegree) * N : ℕ) := by
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hG
  | unit u hu =>
    have hempty : {p ∈ Z | u.evalEval p.1 p.2 = 0} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
      exact (hu.map (evalEvalRingHom p.1 p.2)).ne_zero hp.2
    simp [hempty]
  | mul a i ha hi ih =>
    have hi0Impl := hi.ne_zero
    obtain ⟨hinImpl, han⟩ := degreeLe_14 hswap hi0Impl ha hPolynomialDvdG
    have hsub : {p ∈ Z | (i * a).evalEval p.1 p.2 = 0} ⊆
        {p ∈ Z | i.evalEval p.1 p.2 = 0} ∪ {p ∈ Z | a.evalEval p.1 p.2 = 0} := by
      rintro p ⟨realInProof_45, hp⟩
      rw [evalEval_mul, mul_eq_zero] at hp
      exact hp.imp (fun h ↦ ⟨realInProof_45, h⟩) fun h ↦ ⟨realInProof_45, h⟩
    have hμ := oneLeNatDegree_5 hi
    calc _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ (N : ℕ∞) + ((a.natDegree + (Bivariate.swap a).natDegree) * N : ℕ) :=
        add_le_add (hQ i hi hinImpl) (ih ha han)
      _ ≤ _ := by
        rw [natDegreeIdentity_23 hi0Impl ha]
        norm_cast
        nlinarith

theorem hswapMulLeMulRight : CorollariesCondition_395 := by
  intro hswap K _ Z n N hQ G hG hPolynomialDvdG
  refine (evalEvalLeNatDegree hswap Z n N hQ G hG hPolynomialDvdG).trans ?_
  have h := ((hswap K G).1 n).1 hPolynomialDvdG
  norm_cast
  exact Nat.mul_le_mul_right N (by omega)

end Corollaries.RationalDistanceSets
