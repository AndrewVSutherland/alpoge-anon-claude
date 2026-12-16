import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldLamCondition
import P.EllipticTranscendence.DifferentialElimination.LamBind

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.E

open MvPolynomial IsogenyEstimates.G

namespace IsMaximalOfNeBotKrullDimLEIffTheory

variable {n : ℕ}

theorem isHomogeneousInProof_43 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) : (mvPolynomialDvdAeval j c i).IsHomogeneous 1 := by
  unfold mvPolynomialDvdAeval
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem isHomogeneousInProof_36 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) :
    (mvPolynomialInProof_72 j c i).IsHomogeneous 1 := by
  unfold mvPolynomialInProof_72
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).sub (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem mvPolynomialEqOne_3 (i : Fin n) : l1InProof_2 (X i : MvPolynomial (Fin n) ℤ) = 1 := by
  rw [X, MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2]; rfl

theorem mvPolynomialEqMonomial_22 (a : ℤ) (i : Fin n) :
    (C a * X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) a := by
  rw [X, C_mul_monomial, mul_one]

theorem addBound_626 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    l1InProof_2 (mvPolynomialDvdAeval j c i) ≤ b + 1 := by
  unfold mvPolynomialDvdAeval
  split_ifs
  · calc l1InProof_2 (X i + C (c i : ℤ) * X j)
        ≤ l1InProof_2 (X i : MvPolynomial (Fin n) ℤ) + l1InProof_2 (C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) :=
          MaxSynthPendingDepthMemZmultiplesTheory.addBound_72 _ _
      _ ≤ b + 1 := by
          rw [mvPolynomialEqOne_3, mvPolynomialEqMonomial_22, MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2, Int.natAbs_natCast]
          have := hc i; omega
  · rw [mvPolynomialEqOne_3]; omega

theorem addBound_686 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    l1InProof_2 (mvPolynomialInProof_72 j c i) ≤ b + 1 := by
  unfold mvPolynomialInProof_72
  split_ifs
  · have e : (X i - C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) = X i + C (-(c i : ℤ)) * X j := by
      rw [C_neg, neg_mul, sub_eq_add_neg]
    rw [e]
    calc l1InProof_2 (X i + C (-(c i : ℤ)) * X j)
        ≤ l1InProof_2 (X i : MvPolynomial (Fin n) ℤ) +
            l1InProof_2 (C (-(c i : ℤ)) * X j : MvPolynomial (Fin n) ℤ) := MaxSynthPendingDepthMemZmultiplesTheory.addBound_72 _ _
      _ ≤ b + 1 := by
          rw [mvPolynomialEqOne_3, mvPolynomialEqMonomial_22, MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2, Int.natAbs_neg, Int.natAbs_natCast]
          have := hc i; omega
  · rw [mvPolynomialEqOne_3]; omega

theorem bindEqH_2 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (mvPolynomialDvdAeval j c) (bind₁ (mvPolynomialInProof_72 j c) H) = H := by
  have h : (fun i => bind₁ (mvPolynomialDvdAeval j c) (mvPolynomialInProof_72 j c i)) = X := by
    funext i
    unfold mvPolynomialInProof_72
    split_ifs with hi
    · simp [mvPolynomialDvdAeval, hi]
    · simp [mvPolynomialDvdAeval, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem bindEqH_4 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (mvPolynomialInProof_72 j c) (bind₁ (mvPolynomialDvdAeval j c) H) = H := by
  have h : (fun i => bind₁ (mvPolynomialInProof_72 j c) (mvPolynomialDvdAeval j c i)) = X := by
    funext i
    unfold mvPolynomialDvdAeval
    split_ifs with hi
    · simp [mvPolynomialInProof_72, hi]
    · simp [mvPolynomialInProof_72, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem bindEqTotalDegree_2 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (mvPolynomialDvdAeval j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (lamBind _ _ H _).2 (fun i => (isHomogeneousInProof_43 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (mvPolynomialInProof_72 j c) (bind₁ (mvPolynomialDvdAeval j c) H)).totalDegree := by
          rw [bindEqH_4]
      _ ≤ _ := (lamBind _ _ _ _).2 (fun i => (isHomogeneousInProof_36 j c i).totalDegree_le)

theorem bindEqTotalDegree_3 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (mvPolynomialInProof_72 j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (lamBind _ _ H _).2 (fun i => (isHomogeneousInProof_36 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (mvPolynomialDvdAeval j c) (bind₁ (mvPolynomialInProof_72 j c) H)).totalDegree := by
          rw [bindEqH_2]
      _ ≤ _ := (lamBind _ _ _ _).2 (fun i => (isHomogeneousInProof_43 j c i).totalDegree_le)

theorem homogeneousComponentEqBind_3 (f : Fin n → MvPolynomial (Fin n) ℤ) (hf : ∀ i, (f i).IsHomogeneous 1) (D : ℕ)
    (F : MvPolynomial (Fin n) ℤ) :
    homogeneousComponent D (bind₁ f F) = bind₁ f (homogeneousComponent D F) := by
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum]
  have hk : ∀ k, homogeneousComponent D (bind₁ f (homogeneousComponent k F)) =
      if D = k then bind₁ f (homogeneousComponent k F) else 0 := by
    intro k
    apply homogeneousComponent_of_mem
    have := (homogeneousComponent_isHomogeneous k F).aeval f hf
    rw [one_mul, aeval_eq_bind₁] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  simp_rw [hk]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem evalEqCoeff_28 (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous D) :
    eval (Pi.single j 1) F = F.coeff (Finsupp.single j D) := by
  rw [eval_eq']
  have key : ∀ d ∈ F.support, F.coeff d * ∏ i, (Pi.single j (1 : ℤ) : Fin n → ℤ) i ^ d i =
      if d = Finsupp.single j D then F.coeff d else 0 := by
    intro d hd
    have hdegImpl : ∑ i ∈ d.support, d i = D := (hF.degree_eq_sum_deg_support hd).symm
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [Pi.single_apply, hij, h, Finsupp.single_apply, Ne.symm hij]
    · obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ d i ≠ 0 := by
        by_contra hNeInProof
        simp only [not_exists, not_and, not_not] at hNeInProof
        apply h
        have hd' : d = Finsupp.single j (d j) := by
          ext i
          by_cases hij : i = j
          · rw [hij]; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hij), hNeInProof i hij]
        have h2 : (Finsupp.single j (d j)).degree = D := by
          rw [← hd']; exact hdegImpl
        rw [Finsupp.degree_single] at h2
        rw [hd', h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [Pi.single_apply, hij, hi]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    exact h.symm

theorem coeffEqEval_10 (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) :
    F.coeff (Finsupp.single j D) = eval (Pi.single j 1) (homogeneousComponent D F) := by
  rw [evalEqCoeff_28 j D _ (homogeneousComponent_isHomogeneous D F), coeff_homogeneousComponent,
    if_pos (Finsupp.degree_single _ _)]

theorem evalIdentity_403 (x : Fin n → ℤ) (f : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

theorem bindEqEval_2 (j : Fin n) (c : Fin n → ℕ) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (j' : Fin n) :
    (bind₁ (mvPolynomialDvdAeval j c) F).coeff (Finsupp.single j' D) =
      eval (fun i => eval (Pi.single j' 1) (mvPolynomialDvdAeval j c i)) (homogeneousComponent D F) := by
  rw [coeffEqEval_10, homogeneousComponentEqBind_3 _ (isHomogeneousInProof_43 j c), evalIdentity_403]

theorem evalEqSingle_2 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) :
    (fun i => eval (Pi.single j' 1) (mvPolynomialDvdAeval j c i)) = Pi.single j' 1 := by
  funext i
  unfold mvPolynomialDvdAeval
  split_ifs with hi
  · simp [Pi.single_apply, (hi.trans hj).ne, hj.ne]
  · simp

theorem kIdentity_18 (j : Fin n) (c : Fin n → ℕ) (i k : Fin n) (hk : k ∈ (mvPolynomialDvdAeval j c i).vars) :
    k = i ∨ k = j := by
  classical
  unfold mvPolynomialDvdAeval at hk
  split_ifs at hk
  · rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
    · left; simpa [vars_X] using h
    · right
      have := vars_mul _ _ h
      rw [vars_C, Finset.empty_union, vars_X] at this
      simpa using this
  · left; simpa [vars_X] using hk

theorem bindInProof_7 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ)
    (hL : VarsCoeffCondition j' H) : VarsCoeffCondition j' (bind₁ (mvPolynomialDvdAeval j c) H) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    have := vars_bind₁ (mvPolynomialDvdAeval j c) H hk
    rw [Finset.mem_biUnion] at this
    obtain ⟨i, hi, hk'⟩ := this
    have hi' := hL.1 hi
    simp only [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases kIdentity_18 j c i k hk' with rfl | rfl
    · exact hi'
    · exact hj.le
  · rw [bindEqTotalDegree_2, bindEqEval_2, evalEqSingle_2 j j' hj c, ← coeffEqEval_10]
    exact hL.2

theorem pderivEqBind_2 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    pderiv j' (bind₁ (mvPolynomialDvdAeval j c) H) = bind₁ (mvPolynomialDvdAeval j c) (pderiv j' H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    have hk : pderiv j' (mvPolynomialDvdAeval j c k) = bind₁ (mvPolynomialDvdAeval j c) (pderiv j' (X k)) := by
      unfold mvPolynomialDvdAeval
      by_cases hkj : k = j'
      · subst hkj
        have : ¬ k < j := not_lt.mpr hj.le
        simp [pderiv_X, this]
      · split_ifs with hk
        · simp [pderiv_X, Pi.single_apply, hkj, hj.ne]
        · simp [pderiv_X, Pi.single_apply, hkj]
    simp only [map_mul, pderiv_mul, ih, bind₁_X_right, map_add, hk]

end IsMaximalOfNeBotKrullDimLEIffTheory

open IsMaximalOfNeBotKrullDimLEIffTheory in
theorem isNoetherianNoetherian : MvPolynomialBindCondition := by
  intro n j c b hc H
  exact ⟨bindEqTotalDegree_2 j c H, bindEqTotalDegree_3 j c H,
    (lamBind _ _ H (mvPolynomialDvdAeval j c)).1 (b + 1) (by omega) (addBound_626 j c b hc),
    (lamBind _ _ H (mvPolynomialInProof_72 j c)).1 (b + 1) (by omega) (addBound_686 j c b hc),
    bindEqH_2 j c H, bindEqH_4 j c H,
    fun j' hj => ⟨bindInProof_7 j j' hj c H, pderivEqBind_2 j j' hj c H⟩⟩


namespace IsMaximalOfNeBotKrullDimLEIffTheory

variable {n : ℕ}

noncomputable def mvPolynomialInProof_113 (j : Fin n) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i else if i = j then 1 else 0

def sigmaInProof {L : Type} [Zero L] [One L] (j : Fin n) (x : Fin n → L) : Fin n → L :=
  fun i => if i < j then x i else if i = j then 1 else 0

noncomputable def mvPolynomialInProof_954 {L : Type} [Field L] (j : Fin n) (analyticAtInProof : L) (l1 : Fin n → L) :
    MvPolynomial (Fin n) L :=
  C analyticAtInProof + ∑ i ∈ Finset.univ.filter (fun i => i < j), C (l1 i) * X i

theorem evalEqAnalyticAt {L : Type} [Field L] (j : Fin n) (analyticAtInProof : L) (l1 : Fin n → L) (x : Fin n → L) :
    eval x (mvPolynomialInProof_954 j analyticAtInProof l1) = analyticAtInProof + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * x i := by
  simp [mvPolynomialInProof_954, map_sum]

theorem mvPolynomialNeZero_40 {L : Type} [Field L] (j : Fin n) (analyticAtInProof : L) (l1 : Fin n → L)
    (hl : analyticAtInProof ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) : mvPolynomialInProof_954 j analyticAtInProof l1 ≠ 0 := by
  have key : ∃ x, eval x (mvPolynomialInProof_954 j analyticAtInProof l1) ≠ 0 := by
    by_cases h0 : analyticAtInProof = 0
    · rcases hl with h0Impl | ⟨i, hi, hli⟩
      · exact absurd h0 h0Impl
      · refine ⟨Pi.single i 1, ?_⟩
        rw [evalEqAnalyticAt, h0, zero_add, Finset.sum_eq_single i]
        · simpa using hli
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro hni; simp [hi] at hni
    · exact ⟨0, by rw [evalEqAnalyticAt]; simpa using h0⟩
  obtain ⟨x, hx⟩ := key
  intro h; apply hx; rw [h, map_zero]

theorem mvPolynomialLeOne_29 {L : Type} [Field L] (j : Fin n) (analyticAtInProof : L) (l1 : Fin n → L) :
    (mvPolynomialInProof_954 j analyticAtInProof l1).totalDegree ≤ 1 := by
  unfold mvPolynomialInProof_954
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (isHomogeneous_C_mul_X _ _).totalDegree_le

theorem degBoundInProof_7 {L : Type} [Field L] (p : MvPolynomial (Fin n) ℤ) :
    (map (Int.castRingHom L) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem castRingHomEqEval {L : Type} [CommRing L] (v : Fin n → ℤ) (P : MvPolynomial (Fin n) ℤ) :
    (Int.castRingHom L) (eval v P) = eval (fun i => (v i : L)) (map (Int.castRingHom L) P) := by
  rw [eval_map]
  show (Int.castRingHom L) (eval₂ (RingHom.id ℤ) v P) = _
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

theorem evalIdentity_494 {L : Type} [CommRing L] (j : Fin n) (G : MvPolynomial (Fin n) ℤ)
    (hG : G.vars ⊆ finitePlaceEqFinrank j) (D : ℕ) (x y : Fin n → L) (hxy : ∀ i, i ≤ j → x i = y i) :
    eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
      eval y (map (Int.castRingHom L) (homogeneousComponent D G)) := by
  show eval₂ (RingHom.id L) x _ = eval₂ (RingHom.id L) y _
  apply eval₂_congr
  intro i d hi hd
  apply hxy
  have hd' : G.coeff d ≠ 0 := by
    rw [coeff_map, coeff_homogeneousComponent] at hd
    split_ifs at hd
    · intro h0; apply hd; rw [h0, map_zero]
    · exact absurd (map_zero _) hd
  have hvImpl : i ∈ G.vars := (mem_vars_iff_mem_support i).mpr ⟨d, mem_support_iff.mpr hd', hi⟩
  have := hG hvImpl
  simpa [finitePlaceEqFinrank] using this

theorem evalIdentity_300 {L : Type} [Field L] (F : MvPolynomial (Fin n) L) (D : ℕ)
    (hF : F.IsHomogeneous D) (a : L) (x : Fin n → L) :
    eval (a • x) F = a ^ D * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdegImpl : ∑ i, d i = D := by
    rw [hF.degree_eq_sum_deg_support hd]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem homogeneousComponentNeZero (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) :
    homogeneousComponent G.totalDegree G ≠ 0 := by
  obtain ⟨d, hd, hdegImpl⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_iff_ne_empty.mpr (fun h => hG (support_eq_empty.mp h)))
    (fun s => s.sum fun _ e => e)
  have hdd : d.degree = G.totalDegree := by
    unfold totalDegree; rw [hdegImpl]; rfl
  intro h0
  have : (homogeneousComponent G.totalDegree G).coeff d = G.coeff d := by
    rw [coeff_homogeneousComponent, if_pos hdd]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact (mem_support_iff.mp hd) this.symm

theorem mvPolynomialLeOne_65 (j : Fin n) (i : Fin n) : (mvPolynomialInProof_113 j i).totalDegree ≤ 1 := by
  unfold mvPolynomialInProof_113
  split_ifs
  · rw [totalDegree_X]
  · rw [totalDegree_one]; omega
  · rw [totalDegree_zero]; omega

theorem evalIdentity_486 {L : Type} [Field L] (j : Fin n) (P : MvPolynomial (Fin n) ℤ) (x : Fin n → L) :
    eval x (map (Int.castRingHom L) (bind₁ (mvPolynomialInProof_113 j) P)) = eval (sigmaInProof j x) (map (Int.castRingHom L) P) := by
  rw [eval_map, eval_map]
  show eval₂Hom (Int.castRingHom L) x (bind₁ (mvPolynomialInProof_113 j) P) = _
  rw [eval₂Hom_bind₁]
  show eval₂ (Int.castRingHom L) _ P = eval₂ (Int.castRingHom L) _ P
  congr 1
  funext i
  simp only [mvPolynomialInProof_113, sigmaInProof]
  split_ifs <;> simp

theorem analyticAtIdentity_21 (j : Fin n) (G : MvPolynomial (Fin n) ℤ) (hG0Impl : G ≠ 0) (hG : G.vars ⊆ finitePlaceEqFinrank j)
    (L : Type) [Field L] [CharZero L] (analyticAtInProof : L) (l1 : Fin n → L)
    (hl : analyticAtInProof ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
      analyticAtInProof + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
      VarsCoeffCondition j (bind₁ (mvPolynomialDvdAeval j c) G) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = G.totalDegree := ⟨_, rfl⟩
  rw [← hD]
  have hHomogeneousComponentDistinct : homogeneousComponent D G ≠ 0 := by rw [hD]; exact homogeneousComponentNeZero G hG0Impl
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hAevalGtElim : map (Int.castRingHom L) (bind₁ (mvPolynomialInProof_113 j) (homogeneousComponent D G)) ≠ 0 := by
    intro hQ
    have hallImpl : ∀ x : Fin n → L,
        eval (sigmaInProof j x) (map (Int.castRingHom L) (homogeneousComponent D G)) = 0 := by
      intro x; rw [← evalIdentity_486, hQ, map_zero]
    have hMvPolynomial_30 : (X j : MvPolynomial (Fin n) L) *
        map (Int.castRingHom L) (homogeneousComponent D G) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_X, map_zero]
      by_cases hx : x j = 0
      · rw [hx, zero_mul]
      · have hscImpl : x = (x j) • ((x j)⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
        have e1 : eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
            (x j) ^ D * eval ((x j)⁻¹ • x) (map (Int.castRingHom L) (homogeneousComponent D G)) := by
          conv_lhs => rw [hscImpl]
          exact evalIdentity_300 _ D ((homogeneousComponent_isHomogeneous D G).map _) _ _
        rw [e1, evalIdentity_494 j G hG D _ (sigmaInProof j ((x       j)⁻¹ • x)), hallImpl, mul_zero, mul_zero]
        intro i hi
        simp only [sigmaInProof]
        split_ifs with h1 h2
        · rfl
        · rw [h2]; simp [hx]
        · exact absurd (lt_of_le_of_ne hi h2) h1
    have logMax_19 : map (Int.castRingHom L) (homogeneousComponent D G) = 0 :=
      (mul_eq_zero.mp hMvPolynomial_30).resolve_left (X_ne_zero j)
    apply hHomogeneousComponentDistinct
    apply map_injective (Int.castRingHom L) (Int.cast_injective (α := L))
    rw [logMax_19, map_zero]
  have hp0 : map (Int.castRingHom L) (bind₁ (mvPolynomialInProof_113 j) (homogeneousComponent D G)) * mvPolynomialInProof_954 j analyticAtInProof l1 ≠ 0 :=
    mul_ne_zero hAevalGtElim (mvPolynomialNeZero_40 j analyticAtInProof l1 hl)
  have hpdeg : (map (Int.castRingHom L) (bind₁ (mvPolynomialInProof_113 j) (homogeneousComponent D G)) *
      mvPolynomialInProof_954 j analyticAtInProof l1).totalDegree ≤ D + 1 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (mvPolynomialLeOne_29 j analyticAtInProof l1))
    refine (degBoundInProof_7 _).trans ?_
    refine ((lamBind _ _ _ _).2 (mvPolynomialLeOne_65 j)).trans ?_
    exact (homogeneousComponent_isHomogeneous D G).totalDegree_le
  obtain ⟨S, hSdef⟩ : ∃ S : Finset L, S = (Finset.range (D + 2)).image (Nat.cast : ℕ → L) :=
    ⟨_, rfl⟩
  have hS : S.card = D + 2 := by
    rw [hSdef, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have heightLeFinrank := schwartz_zippel_totalDegree hp0 S
  obtain ⟨f, hf, hfp⟩ : ∃ f ∈ Fintype.piFinset (fun _ : Fin n => S),
      eval f (map (Int.castRingHom L) (bind₁ (mvPolynomialInProof_113 j) (homogeneousComponent D G)) *
        mvPolynomialInProof_954 j analyticAtInProof l1) ≠ 0 := by
    by_contra hNeInProof
    simp only [not_exists, not_and, not_not] at hNeInProof
    rw [Finset.filter_true_of_mem hNeInProof, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hS] at heightLeFinrank
    have hpos : (0 : NNRat) < ((D + 2 : ℕ) : NNRat) := by positivity
    have h1 : (1 : NNRat) ≤ (((map (Int.castRingHom L) (bind₁ (mvPolynomialInProof_113 j) (homogeneousComponent D G)) *
        mvPolynomialInProof_954 j analyticAtInProof l1).totalDegree : ℕ) : NNRat) / ((D + 2 : ℕ) : NNRat) := by
      have hne0 : (((D + 2) ^ n : ℕ) : NNRat) ≠ 0 := by positivity
      push_cast at heightLeFinrank hne0 ⊢
      rw [div_self hne0] at heightLeFinrank
      exact heightLeFinrank
    rw [one_le_div hpos] at h1
    have h2 : D + 2 ≤ (map (Int.castRingHom L) (bind₁ (mvPolynomialInProof_113 j) (homogeneousComponent D G)) *
        mvPolynomialInProof_954 j analyticAtInProof l1).totalDegree := by exact_mod_cast h1
    omega
  have hfSImpl : ∀ i, ∃ a, a < D + 2 ∧ (a : L) = f i := by
    intro i
    have := Fintype.mem_piFinset.mp hf i
    rw [hSdef, Finset.mem_image] at this
    obtain ⟨a, ha, hfaImpl⟩ := this
    exact ⟨a, Finset.mem_range.mp ha, hfaImpl⟩
  choose c0 hc0 hcf using hfSImpl
  rw [map_mul, mul_ne_zero_iff] at hfp
  obtain ⟨hfQImpl, hfl⟩ := hfp
  refine ⟨fun i => if i < j then c0 i else 0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · have := hc0 i; omega
    · omega
  · intro i hi; dsimp only; rw [if_neg (not_lt.mpr hi)]
  · rw [evalEqAnalyticAt] at hfl
    convert hfl using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    dsimp only
    rw [if_pos hi.2, hcf i]
  · refine ⟨?_, ?_⟩
    · intro k hk
      have := vars_bind₁ (mvPolynomialDvdAeval j _) G hk
      rw [Finset.mem_biUnion] at this
      obtain ⟨i, hi, hk'⟩ := this
      have hi' := hG hi
      simp only [finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      rcases kIdentity_18 j _ i k hk' with rfl | rfl
      · exact hi'
      · exact le_rfl
    · rw [bindEqTotalDegree_2, ← hD, bindEqEval_2]
      intro hz
      apply hfQImpl
      rw [evalIdentity_486]
      have hvImpl : sigmaInProof j f = fun i => (((fun i => eval (Pi.single j 1)
          (mvPolynomialDvdAeval j (fun i => if i < j then c0 i else 0) i)) i : ℤ) : L) := by
        funext i
        simp only [sigmaInProof, mvPolynomialDvdAeval]
        by_cases h1 : i < j
        · simp [h1, Pi.single_apply, h1.ne, hcf i]
        · by_cases h2 : i = j
          · simp [h1, h2, Pi.single_apply]
          · simp [h1, h2, Pi.single_apply]
      rw [hvImpl, ← castRingHomEqEval, hz, map_zero]

end IsMaximalOfNeBotKrullDimLEIffTheory

open IsMaximalOfNeBotKrullDimLEIffTheory in
theorem ringHomKer_3 : MvPolynomialVarsCondition := by
  intro n j G hG0Impl hG L _ _ analyticAtInProof l1 hl
  exact analyticAtIdentity_21 j G hG0Impl hG L analyticAtInProof l1 hl

end IsogenyEstimates.E
