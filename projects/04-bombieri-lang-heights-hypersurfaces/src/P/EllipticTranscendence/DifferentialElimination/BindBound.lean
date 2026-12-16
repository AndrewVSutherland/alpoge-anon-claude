import Mathlib
import P.EllipticTranscendence.DifferentialElimination.EvalIff
import P.EllipticTranscendence.DifferentialElimination.LamBind

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsogenyEstimates.TranscendenceMethod.UnusedSimpArgsSumUnivFourTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A IsogenyEstimates.G MvPolynomial

noncomputable section

lemma mvPolynomialEqOne_3 {σ : Type} (s : σ) : l1InProof_2 (X s : MvPolynomial σ ℤ) = 1 := by
  rw [X, MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2]; rfl

lemma mulBoundInProof_434 {σ : Type} (a b c : MvPolynomial σ ℤ) : l1InProof_2 (a * b * c) ≤ l1InProof_2 a * l1InProof_2 b * l1InProof_2 c :=
  (MaxSynthPendingDepthMemZmultiplesTheory.mulBoundInProof_22 _ _).trans (Nat.mul_le_mul_right _ (MaxSynthPendingDepthMemZmultiplesTheory.mulBoundInProof_22 _ _))

lemma subringOnePowLe (i : Fin 4) : l1InProof_2 (subringInProof_8 i) ≤ 6 := by
  have h1 : l1InProof_2 (C 3 * subringInProof_101 i ^ 2) ≤ 3 := by
    refine (MaxSynthPendingDepthMemZmultiplesTheory.mulBoundInProof_22 _ _).trans ?_
    rw [MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialEqNatAbs]
    have := MaxSynthPendingDepthMemZmultiplesTheory.powBoundInProof_328 (subringInProof_101 i) 2
    rw [subringInProof_101, mvPolynomialEqOne_3, one_pow] at this
    rw [subringInProof_101]; simpa using Nat.mul_le_mul_left 3 this
  have h2 : l1InProof_2 (C 2 * subringInProof_80 (castAddInProof_2 i) * subringInProof_101 i) ≤ 2 := by
    refine (mulBoundInProof_434 _ _ _).trans ?_
    rw [MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialEqNatAbs, subringInProof_80, subringInProof_101, mvPolynomialEqOne_3, mvPolynomialEqOne_3]; simp
  have h3 : l1InProof_2 (subringInProof_80 (castAddInProof i)) ≤ 1 := by rw [subringInProof_80, mvPolynomialEqOne_3]
  unfold subringInProof_8
  refine (MaxSynthPendingDepthMemZmultiplesTheory.addBound_72 _ _).trans ?_
  refine (Nat.add_le_add_right (MaxSynthPendingDepthMemZmultiplesTheory.addBound_72 _ _) _).trans ?_
  omega

lemma totalDegreeBound_38 (i : Fin 4) : (subringInProof_8 i).totalDegree ≤ 2 := by
  unfold subringInProof_8 subringInProof_101 subringInProof_80
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C]
    refine (Nat.zero_add _).le.trans ((totalDegree_pow _ _).trans ?_)
    rw [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    rw [totalDegree_C, totalDegree_X, totalDegree_X]
  · rw [totalDegree_X]; omega

lemma derivationSubringEqSubring (v : Fin 4 → ℤ) (P : subringInProof_27) :
    derivationSubring v P = ∑ i, C (v i) * (C 2 * subringInProof_117 i * pderiv (Sum.inl (Fin.castAdd 4 i)) P +
      subringInProof_8 i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) := by
  simp only [derivationSubring, sumIdentity_224, Derivation.smul_apply, derivationInProof_3, Derivation.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, ← eq_intCast C]

lemma derivationSubringLeNatAbs (v : Fin 4 → ℤ) (P : subringInProof_27) :
    l1InProof_2 (derivationSubring v P) ≤ 8 * (∑ i, (v i).natAbs) * P.totalDegree * l1InProof_2 P ∧
      (derivationSubring v P).totalDegree ≤ P.totalDegree + 2 := by
  have hp := IsogenyEstimates.G.pderivSupport
  rw [derivationSubringEqSubring]
  constructor
  · refine (MaxSynthPendingDepthMemZmultiplesTheory.sumBound_61 _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (MaxSynthPendingDepthMemZmultiplesTheory.mulBoundInProof_22 _ _).trans ?_
    rw [MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialEqNatAbs]
    have ha : l1InProof_2 (C 2 * subringInProof_117 i * pderiv (Sum.inl (Fin.castAdd 4 i)) P) ≤
        2 * (P.totalDegree * l1InProof_2 P) := by
      refine (mulBoundInProof_434 _ _ _).trans ?_
      rw [MaxSynthPendingDepthMemZmultiplesTheory.mvPolynomialEqNatAbs, subringInProof_117, mvPolynomialEqOne_3]
      simpa using Nat.mul_le_mul_left 2 (hp _ (Sum.inl (Fin.castAdd 4 i)) P).1
    have hb : l1InProof_2 (subringInProof_8 i * pderiv (Sum.inl (Fin.natAdd 4 i)) P) ≤
        6 * (P.totalDegree * l1InProof_2 P) :=
      (MaxSynthPendingDepthMemZmultiplesTheory.mulBoundInProof_22 _ _).trans
        (Nat.mul_le_mul (subringOnePowLe i) (hp _ (Sum.inl (Fin.natAdd 4 i)) P).1)
    have := Nat.mul_le_mul_left (v i).natAbs ((MaxSynthPendingDepthMemZmultiplesTheory.addBound_72 _ _).trans (Nat.add_le_add ha hb))
    calc (v i).natAbs * l1InProof_2 _ ≤ (v i).natAbs * (2 * (P.totalDegree * l1InProof_2 P) +
          6 * (P.totalDegree * l1InProof_2 P)) := this
      _ = 8 * (v i).natAbs * P.totalDegree * l1InProof_2 P := by ring
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
      rw [totalDegree_C, subringInProof_117, totalDegree_X]
      have := (hp _ (Sum.inl (Fin.castAdd 4 i)) P).2
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have := (hp _ (Sum.inl (Fin.natAdd 4 i)) P).2
      have := totalDegreeBound_38 i
      omega

lemma pderivLeTotalDegree_12 (v : Fin 4 → ℤ) (P : subringInProof_27) (j : ℕ) :
    ((⇑(derivationSubring v))^[j] P).totalDegree ≤ P.totalDegree + 2 * j ∧
      l1InProof_2 ((⇑(derivationSubring v))^[j] P) ≤
        l1InProof_2 P * (8 * (∑ i, (v i).natAbs) * (P.totalDegree + 2 * j)) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := derivationSubringLeNatAbs v ((⇑(derivationSubring v))^[j] P)
    refine ⟨by omega, h1.trans ?_⟩
    set S := 8 * ∑ i, (v i).natAbs
    set Q := (⇑(derivationSubring v))^[j] P
    have hc : S * (P.totalDegree + 2 * j) ≤ S * (P.totalDegree + 2 * (j + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc S * Q.totalDegree * l1InProof_2 Q
        ≤ S * (P.totalDegree + 2 * j) * (l1InProof_2 P * (S * (P.totalDegree + 2 * j)) ^ j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ih.1) ih.2
      _ = l1InProof_2 P * (S * (P.totalDegree + 2 * j)) ^ (j + 1) := by ring
      _ ≤ l1InProof_2 P * (S * (P.totalDegree + 2 * (j + 1))) ^ (j + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)

lemma totalDegreeBound_49 {s : MvPolynomial (Fin 9) ℤ} (h : CastAddCondition s) : l1InProof_2 s ≤ 1 ∧ s.totalDegree ≤ 1 := by
  rcases h with rfl | ⟨j, rfl⟩
  · simp [l1InProof_2]
  · rw [mvPolynomialEqOne_3, totalDegree_X]; simp

lemma bindBound_3 {σ τ : Type} (lam : σ → MvPolynomial τ ℤ)
    (hl : ∀ s, l1InProof_2 (lam s) ≤ 1 ∧ (lam s).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    l1InProof_2 (bind₁ lam P) ≤ l1InProof_2 P ∧ (bind₁ lam P).totalDegree ≤ P.totalDegree := by
  obtain ⟨h1, h2⟩ := IsogenyEstimates.G.lamBind σ τ P lam
  refine ⟨?_, h2 fun i => (hl i).2⟩
  simpa using h1 1 le_rfl fun i => (hl i).1

lemma renameBound_4 (D T : ℕ) (F : MvPolynomial (Fin 4) ℤ) (hdegImpl : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) :
    (rename inrInl_15 F).totalDegree ≤ 4 * D ∧ l1InProof_2 (rename inrInl_15 F) ≤ D ^ 4 * 2 ^ T := by
  have hr : rename inrInl_15 F = bind₁ (fun i => X (inrInl_15 i)) F := by
    have := bind₁_rename (X : Fin 8 ⊕ Fin 9 → subringInProof_27) inrInl_15 F
    rw [bind₁_X_left, AlgHom.id_apply] at this
    exact this
  obtain ⟨hn, hd⟩ := bindBound_3 (fun i => (X (inrInl_15 i) : subringInProof_27))
    (fun s => by rw [mvPolynomialEqOne_3, totalDegree_X]; simp) F
  rw [hr]
  have hm : ∀ m ∈ F.support, ∀ i, m i < D := fun m hm i =>
    lt_of_le_of_lt (monomial_le_degreeOf i hm) (hdegImpl i)
  constructor
  · refine hd.trans ?_
    unfold totalDegree
    refine Finset.sup_le fun m hmem => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    have := hm m hmem
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    omega
  · refine hn.trans ?_
    unfold l1InProof_2
    have hsub : F.support ⊆ (Fintype.piFinset fun _ : Fin 4 => Finset.range D).map
        Finsupp.equivFunOnFinite.symm.toEmbedding := by
      intro m hmem
      rw [Finset.mem_map]
      refine ⟨Finsupp.equivFunOnFinite m, ?_, by simp⟩
      rw [Fintype.mem_piFinset]
      intro i
      simpa using hm m hmem i
    have hcard : F.support.card ≤ D ^ 4 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_map, Fintype.card_piFinset]
      simp
    calc ∑ m ∈ F.support, (F.coeff m).natAbs ≤ ∑ _m ∈ F.support, 2 ^ T := by
          refine Finset.sum_le_sum fun m _ => ?_
          have := hc m
          have h' : ((F.coeff m).natAbs : ℤ) ≤ 2 ^ T := by rw [Int.natCast_natAbs]; exact this
          exact_mod_cast h'
      _ = F.support.card * 2 ^ T := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D ^ 4 * 2 ^ T := Nat.mul_le_mul_right _ hcard

theorem bindBound (D T k : ℕ) (F : MvPolynomial (Fin 4) ℤ) (hdegImpl : ∀ i, F.degreeOf i < D)
    (hc : ∀ m, |F.coeff m| ≤ 2 ^ T) (v : Fin 4 → ℤ) (lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ)
    (hl : ∀ s, CastAddCondition (lam s)) :
    (bind₁ lam ((⇑(derivationSubring v))^[k] (rename inrInl_15 F))).totalDegree ≤ 4 * D + 2 * k ∧
      l1InProof_2 (bind₁ lam ((⇑(derivationSubring v))^[k] (rename inrInl_15 F))) ≤
        D ^ 4 * 2 ^ T * (8 * (∑ i, (v i).natAbs) * (4 * D + 2 * k)) ^ k := by
  obtain ⟨hd0Impl, hn0Impl⟩ := renameBound_4 D T F hdegImpl hc
  obtain ⟨hd1Impl, hn1⟩ := pderivLeTotalDegree_12 v (rename inrInl_15 F) k
  obtain ⟨hn2, hd2Impl⟩ := bindBound_3 lam (fun s => totalDegreeBound_49 (hl s)) ((⇑(derivationSubring v))^[k] (rename inrInl_15 F))
  refine ⟨hd2Impl.trans (by omega), hn2.trans (hn1.trans (Nat.mul_le_mul hn0Impl (Nat.pow_le_pow_left ?_ _)))⟩
  exact Nat.mul_le_mul_left _ (by omega)

end

end IsogenyEstimates.TranscendenceMethod.UnusedSimpArgsSumUnivFourTheory
