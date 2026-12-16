module

public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition

@[expose] public section

noncomputable section

namespace Corollaries

open MvPolynomial IsHomogeneousSquarefreeCondition

namespace FormMvPolynomialHomogeneousFormData

variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d) (β : F)

private def mvPolynomialInProof_993 : MvPolynomial (Fin 2) F :=
  f.form 1 * pderiv 0 (f.form 0) - f.form 0 * pderiv 0 (f.form 1)

private theorem mvPolynomialIsHomogeneous_42 : f.mvPolynomialInProof_993.IsHomogeneous (d + (d - 1)) :=
  ((f.homogeneous 1).mul (f.homogeneous 0).pderiv).sub
    ((f.homogeneous 0).mul (f.homogeneous 1).pderiv)

private theorem aevalIdentity_782 (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval x (f.mvPolynomialInProof_110 β (i + 1)) = aeval (f.algebraicClosureInProof_5 x) (f.mvPolynomialInProof_110 β i) := by
  rw [addEqBind, mvPolynomialEqForm, aeval_bind₁]
  rfl

private theorem aevalIdentity_466 (i : ℕ) (x : Fin 2 → AlgebraicClosure F)
    (hT : aeval (f.algebraicClosureInProof_5 x) (f.mvPolynomialInProof_110 β i) = 0) :
    f.algebraicClosureInProof_5 x 1 * aeval x (pderiv 0 (f.mvPolynomialInProof_110 β (i + 1))) =
        aeval (f.algebraicClosureInProof_5 x) (pderiv 0 (f.mvPolynomialInProof_110 β i)) * aeval x f.mvPolynomialInProof_993 ∧
      f.algebraicClosureInProof_5 x 0 * aeval x (pderiv 0 (f.mvPolynomialInProof_110 β (i + 1))) =
        -(aeval (f.algebraicClosureInProof_5 x) (pderiv 1 (f.mvPolynomialInProof_110 β i)) * aeval x f.mvPolynomialInProof_993) := by
  have h := aevalIdentity_165 (Ψ := f.form) (f.isHomogeneousInProof_16 β i)
    (x := x) (y := f.algebraicClosureInProof_5 x) (fun j => rfl) hT
  have hW : f.algebraicClosureInProof_5 x 1 * aeval x (pderiv 0 (f.form 0)) -
      f.algebraicClosureInProof_5 x 0 * aeval x (pderiv 0 (f.form 1)) = aeval x f.mvPolynomialInProof_993 := by
    simp [mvPolynomialInProof_993, algebraicClosureInProof_5]
  rw [addEqBind, mvPolynomialEqForm]
  rwa [hW] at h

private theorem aevalNeZero_49 {i : ℕ} {a : AlgebraicClosure F}
    (h : f.AevalConditionAevalCondition_3 β (i + 1) a) : aeval ![a, 1] f.mvPolynomialInProof_993 ≠ 0 := by
  intro hV
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  have hy : f.algebraicClosureInProof_5 ![a, 1] ≠ 0 := by simpa using powNeZero_5 f 1 hx
  have hT : aeval (f.algebraicClosureInProof_5 ![a, 1]) (f.mvPolynomialInProof_110 β i) = 0 := by
    rw [← aevalIdentity_782]; exact h.1.1
  obtain ⟨h1, h0⟩ := f.aevalIdentity_466 β i _ hT
  rw [hV, mul_zero] at h1
  rw [hV, mul_zero, neg_zero] at h0
  apply hy
  funext e
  fin_cases e
  · exact (mul_eq_zero.mp h0).resolve_right h.2
  · exact (mul_eq_zero.mp h1).resolve_right h.2

private def polynomialAlgebraicClosure (a : AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  (pNeTotalDegree (f.form 0)).map (algebraMap F _) -
    Polynomial.C a * (pNeTotalDegree (f.form 1)).map (algebraMap F _)

private theorem evalEqAeval_18 (a δ : AlgebraicClosure F) :
    (f.polynomialAlgebraicClosure a).eval δ = aeval ![δ, 1] (f.form 0) - a * aeval ![δ, 1] (f.form 1) := by
  simp [polynomialAlgebraicClosure, Polynomial.eval_map_algebraMap, aevalIdentity_70]

private theorem polynomialEqAeval_14 (a δ : AlgebraicClosure F) :
    (Polynomial.derivative (f.polynomialAlgebraicClosure a)).eval δ =
      aeval ![δ, 1] (pderiv 0 (f.form 0)) - a * aeval ![δ, 1] (pderiv 0 (f.form 1)) := by
  simp [polynomialAlgebraicClosure, Polynomial.derivative_map, polynomialEqPderiv, Polynomial.eval_map_algebraMap,
    aevalIdentity_70]

private theorem aevalDistinct_26 {a δ : AlgebraicClosure F}
    (hδ : (f.polynomialAlgebraicClosure a).IsRoot δ) :
    aeval ![δ, 1] (f.form 1) ≠ 0 ∧
      f.algebraicClosureInProof_5 ![δ, 1] = aeval ![δ, 1] (f.form 1) • ![a, 1] := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rw [evalEqAeval_18, sub_eq_zero] at this
    exact this
  refine ⟨fun hc => ?_, ?_⟩
  · have := f.hXEqZero ![δ, 1] fun e => by fin_cases e <;> simp_all
    simpa using congrFun this 1
  · funext e
    fin_cases e <;> simp [algebraicClosureInProof_5, h0, mul_comm]

private theorem aIdentity_197 {a a' δ : AlgebraicClosure F}
    (h : (f.polynomialAlgebraicClosure a).IsRoot δ) (h' : (f.polynomialAlgebraicClosure a').IsRoot δ) : a = a' := by
  obtain ⟨hc, hy⟩ := f.aevalDistinct_26 h
  obtain ⟨-, hy'⟩ := f.aevalDistinct_26 h'
  have := congrFun (hy.symm.trans hy') 0
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simpa [hc] using this

private theorem aevalDistinctAeval {i : ℕ} {a δ : AlgebraicClosure F}
    (ha : f.AevalConditionAevalCondition_3 β i a)
    (hβ : (f.polynomialAlgebraicClosure a).eval (algebraMap F _ β) ≠ 0)
    (hcrit : ∀ δ, f.AevalCondition_13 β (i + 1) δ → aeval ![δ, 1] f.mvPolynomialInProof_993 ≠ 0)
    (hδ : (f.polynomialAlgebraicClosure a).IsRoot δ) : f.AevalConditionAevalCondition_3 β (i + 1) δ := by
  obtain ⟨hc, hy⟩ := f.aevalDistinct_26 hδ
  have evalEqNatDegree : ∀ s, aeval ![δ, 1] (f.mvPolynomialInProof_110 β (s + 1)) =
      aeval ![δ, 1] (f.form 1) ^ d ^ s * aeval ![a, 1] (f.mvPolynomialInProof_110 β s) := fun s => by
    rw [aevalIdentity_782, hy, aevalEqAlgebraMap_2 (f.isHomogeneousInProof_16 β s)]
  have hOneBound_24 : f.AevalCondition_13 β (i + 1) δ := by
    refine ⟨by rw [evalEqNatDegree, ha.1.1, mul_zero], fun s hs => ?_⟩
    rcases s with _ | s
    · intro h0
      apply hβ
      have : δ = algebraMap F _ β := by simpa [mvPolynomialInProof_110, mvPolynomialInProof_90, sub_eq_zero] using h0
      rw [← this]
      exact hδ
    · rw [evalEqNatDegree]
      exact mul_ne_zero (pow_ne_zero _ hc) (ha.1.2 s (by omega))
  refine ⟨hOneBound_24, fun h0 => ?_⟩
  have hT : aeval (f.algebraicClosureInProof_5 ![δ, 1]) (f.mvPolynomialInProof_110 β i) = 0 := by
    rw [← aevalIdentity_782]
    exact hOneBound_24.1
  have h1 := (f.aevalIdentity_466 β i _ hT).1
  rw [h0, mul_zero, hy,
    aevalEqAlgebraMap_2 ((f.isHomogeneousInProof_16 β i).pderiv)] at h1
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) ha.2) (hcrit δ hOneBound_24) h1.symm

private theorem coeffEqForm (a : AlgebraicClosure F) :
    (f.polynomialAlgebraicClosure a).coeff d = aeval ![1, 0] (f.form 0) - a * aeval ![1, 0] (f.form 1) := by
  have h : ∀ G : MvPolynomial (Fin 2) F,
      aeval ![1, 0] G = algebraMap F (AlgebraicClosure F) (eval ![1, 0] G) := fun G => by
    rw [show (![1, 0] : Fin 2 → AlgebraicClosure F) = algebraMap F _ ∘ ![1, 0] by
      funext e; fin_cases e <;> simp, MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp [polynomialAlgebraicClosure, coeffEqEval_2 (f.homogeneous _), h]

private theorem rootsEqD_2 {a : AlgebraicClosure F}
    (htop : (f.polynomialAlgebraicClosure a).coeff d ≠ 0)
    (hAevalGtElim_2 : ∀ δ, (f.polynomialAlgebraicClosure a).IsRoot δ →
      (Polynomial.derivative (f.polynomialAlgebraicClosure a)).eval δ ≠ 0) :
    (f.polynomialAlgebraicClosure a).roots.Nodup ∧ (f.polynomialAlgebraicClosure a).roots.card = d := by
  classical
  have hle : (f.polynomialAlgebraicClosure a).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map]
      exact natDegreeLeN_7 (f.homogeneous 0)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_map]
      exact natDegreeLeN_7 (f.homogeneous 1)
  have hNeInProof : f.polynomialAlgebraicClosure a ≠ 0 := fun h => htop (by simp [h])
  have hnd : (f.polynomialAlgebraicClosure a).roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun δ => ?_
    rw [Polynomial.count_roots]
    by_contra h
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (t := δ) hNeInProof).1 (by omega)
    exact hAevalGtElim_2 δ this.1 this.2
  rw [IsAlgClosed.card_roots_eq_natDegree]
  exact ⟨hnd, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle htop⟩

private theorem aevalIdentity_550 {a δ : AlgebraicClosure F}
    (hδ : (f.polynomialAlgebraicClosure a).IsRoot δ) :
    aeval ![δ, 1] f.mvPolynomialInProof_993 =
      aeval ![δ, 1] (f.form 1) * (Polynomial.derivative (f.polynomialAlgebraicClosure a)).eval δ := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rwa [evalEqAeval_18, sub_eq_zero] at this
  rw [polynomialEqAeval_14]
  simp only [mvPolynomialInProof_993, map_sub, map_mul, h0]
  ring

private theorem cardBound_242 (hd : 2 ≤ d) {i : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.AevalConditionAevalCondition_3 β i a)
    (hβ : ∀ a ∈ s, (f.polynomialAlgebraicClosure a).eval (algebraMap F _ β) ≠ 0)
    (htop : ∀ a ∈ s, (f.polynomialAlgebraicClosure a).coeff d ≠ 0)
    (hcrit : ∀ δ, f.AevalCondition_13 β (i + 1) δ → aeval ![δ, 1] f.mvPolynomialInProof_993 ≠ 0) :
    ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
      ∀ δ ∈ s', f.AevalConditionAevalCondition_3 β (i + 1) δ := by
  classical
  have oneLeExpExp : ∀ a ∈ s, ∀ δ, (f.polynomialAlgebraicClosure a).IsRoot δ → f.AevalConditionAevalCondition_3 β (i + 1) δ :=
    fun a ha δ hδ => f.aevalDistinctAeval β (hs a ha) (hβ a ha) hcrit hδ
  have hcard : ∀ a ∈ s, (f.polynomialAlgebraicClosure a).roots.toFinset.card = d := fun a ha => by
    obtain ⟨hnd, hc⟩ := f.rootsEqD_2 (htop a ha) fun δ hδ h0 =>
      hcrit δ (oneLeExpExp a ha δ hδ).1 (by rw [f.aevalIdentity_550 hδ, h0, mul_zero])
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  refine ⟨s.biUnion fun a => (f.polynomialAlgebraicClosure a).roots.toFinset, ?_, ?_⟩
  · rw [Finset.card_biUnion, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    · exact Nat.mul_le_mul_left _ hd
    · intro a _ a' _ hNeInProof
      refine Finset.disjoint_left.2 fun δ h h' => hNeInProof ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h h'
      exact f.aIdentity_197 h.2 h'.2
  · intro δ hδ
    obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hδ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h
    exact oneLeExpExp a ha δ h.2

private theorem finCasesFieldSimp {i : ℕ} {x : Fin 2 → AlgebraicClosure F} (hx1 : x 1 ≠ 0)
    (h : f.AevalMvPolynomialCondition_2 β i x) (hOneBound_24 : ∀ s < i, aeval x (f.mvPolynomialInProof_110 β s) ≠ 0) :
    f.AevalConditionAevalCondition_3 β i (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.isHomogeneousInProof_16 β i
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aevalEqAlgebraMap_2 hG] at h0
  rw [hx, aevalEqAlgebraMap_2 hG.pderiv] at hk
  have h0Impl := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine ⟨⟨h0Impl, fun s hs hz => hOneBound_24 s hs ?_⟩, fun hd0Impl => ?_⟩
  · rw [hx, aevalEqAlgebraMap_2 (f.isHomogeneousInProof_16 β s), hz, mul_zero]
  · have he := aevalIdentity_117 hG ![x 0 / x 1, 1]
    rw [h0Impl, mul_zero, hd0Impl, mul_zero, zero_add] at he
    have heImpl : aeval ![x 0 / x 1, 1] (pderiv 1 (f.mvPolynomialInProof_110 β i)) = 0 := by simpa using he
    fin_cases k
    · exact hk (by simp [hd0Impl])
    · exact hk (by simp [heImpl])

private theorem iEqJ_17 {i j : ℕ} {x y : Fin 2 → AlgebraicClosure F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0)
    (hxi : aeval x (f.mvPolynomialInProof_110 β i) = 0) (hxs : ∀ s < i, aeval x (f.mvPolynomialInProof_110 β s) ≠ 0)
    (hyjImpl : aeval y (f.mvPolynomialInProof_110 β j) = 0) (hysImpl : ∀ s < j, aeval y (f.mvPolynomialInProof_110 β s) ≠ 0) :
    i = j := by
  have hx0 : x 0 ≠ 0 := fun h0 => hx (by funext e; fin_cases e <;> simp [h0, hx1])
  have hy0 : y 0 ≠ 0 := fun h0 => hy (by funext e; fin_cases e <;> simp [h0, hy1])
  have hyx : y = (y 0 / x 0) • x := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp [hx1, hy1]
  have key : ∀ s, aeval y (f.mvPolynomialInProof_110 β s) = 0 ↔ aeval x (f.mvPolynomialInProof_110 β s) = 0 := fun s => by
    rw [hyx, aevalEqAlgebraMap_2 (f.isHomogeneousInProof_16 β s), mul_eq_zero,
      or_iff_right (pow_ne_zero _ (div_ne_zero hy0 hx0))]
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hysImpl i h ((key i).2 hxi)
  · exact hxs j h ((key j).1 hyjImpl)

private theorem aIdentity_172 {v : Fin 2 → AlgebraicClosure F} (hvImpl : v ≠ 0)
    {a : AlgebraicClosure F} (h : v 0 - a * v 1 = 0) : a = v 0 / v 1 := by
  have hv1 : v 1 ≠ 0 := fun h1 => hvImpl (by
    funext e
    fin_cases e
    · simpa [h1] using h
    · simpa using h1)
  field_simp
  linear_combination -h

end FormMvPolynomialHomogeneousFormData

namespace EffectiveNumberFieldBounds

open FormMvPolynomialHomogeneousFormData

theorem formInProof_9 : CorollariesCondition_466 := by
  classical
  intro formInProof_12 F _ _ d f β hd mkRep
  choose x hx0 hxs hxf using formInProof_12 F d f β hd mkRep
  have hinf : ∀ i j, x i 1 = 0 → x j 1 = 0 → i = j := fun i j hi hj =>
    f.iEqJ_17 β (hx0 i) (hx0 j) hi hj (hxs i).1 (hxf i) (hxs j).1 (hxf j)
  have hhit : ∀ i, x i 1 ≠ 0 → f.AevalConditionAevalCondition_3 β i (x i 0 / x i 1) := fun i hi =>
    f.finCasesFieldSimp β hi (hxs i) (hxf i)
  have hV : pNeTotalDegree f.mvPolynomialInProof_993 ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x (j + 1) 1 ≠ 0 := by
      by_contra! h
      exact absurd (hinf 1 2 (h 0) (h 1)) (by norm_num)
    intro h
    exact f.aevalNeZero_49 β (hhit _ hj) (by rw [← aevalIdentity_70, h, map_zero])
  have hNeInProof : ∀ v : Fin 2 → AlgebraicClosure F, v ≠ 0 → f.algebraicClosureInProof_5 v ≠ 0 := fun v hvImpl => by
    simpa using powNeZero_5 f 1 hvImpl
  set E : Finset (AlgebraicClosure F) :=
    {f.algebraicClosureInProof_5 ![algebraMap F _ β, 1] 0 / f.algebraicClosureInProof_5 ![algebraMap F _ β, 1] 1,
      f.algebraicClosureInProof_5 ![1, 0] 0 / f.algebraicClosureInProof_5 ![1, 0] 1} ∪
      ((pNeTotalDegree f.mvPolynomialInProof_993).map (algebraMap F (AlgebraicClosure F))).roots.toFinset with hBallIdentity_2
  clear_value E
  have hCardEqCardLe : E.card ≤ 2 * d + 1 := by
    rw [hBallIdentity_2]
    have hdegImpl := natDegreeLeN_7 f.mvPolynomialIsHomogeneous_42
    refine (Finset.card_union_le _ _).trans ?_
    have := (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le (f := algebraMap F
        (AlgebraicClosure F)) (p := pNeTotalDegree f.mvPolynomialInProof_993)))
    have := Finset.card_le_two (a := f.algebraicClosureInProof_5 ![algebraMap F _ β, 1] 0 /
      f.algebraicClosureInProof_5 ![algebraMap F _ β, 1] 1) (b := f.algebraicClosureInProof_5 ![1, 0] 0 / f.algebraicClosureInProof_5 ![1, 0] 1)
    omega
  have hgood : ∀ a, a ∉ E →
      (f.polynomialAlgebraicClosure a).eval (algebraMap F _ β) ≠ 0 ∧ (f.polynomialAlgebraicClosure a).coeff d ≠ 0 := by
    intro a haE
    constructor
    · intro h0
      rw [evalEqAeval_18] at h0
      have := aIdentity_172 (hNeInProof _ fun h => by simpa using congrFun h 1) h0
      exact haE (hBallIdentity_2 ▸ Finset.mem_union_left _ (Finset.mem_insert.2 (Or.inl this)))
    · intro h0
      rw [coeffEqForm] at h0
      have := aIdentity_172 (hNeInProof _ fun h => by simpa using congrFun h 0) h0
      exact haE (hBallIdentity_2 ▸ Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton.2 this)))
  have hAevalMvPolynomial : ∀ δ, aeval ![δ, 1] f.mvPolynomialInProof_993 = 0 → δ ∈ E := fun δ h0 =>
    hBallIdentity_2 ▸ Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2
      ⟨Polynomial.map_ne_zero hV, by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, aevalIdentity_70]; exact h0⟩))
  have hstepImpl : ∀ j, (∀ e ∈ E, ¬ f.AevalCondition_13 β j e) → (∀ e ∈ E, ¬ f.AevalCondition_13 β (j + 1) e) →
      ∀ s : Finset (AlgebraicClosure F), (∀ a ∈ s, f.AevalConditionAevalCondition_3 β j a) →
        ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
          ∀ δ ∈ s', f.AevalConditionAevalCondition_3 β (j + 1) δ := fun j hj hj1 s hs =>
    f.cardBound_242 β hd hs
      (fun a ha => (hgood a fun h => hj a h (hs a ha).1).1)
      (fun a ha => (hgood a fun h => hj a h (hs a ha).1).2)
      (fun δ hδ h0 => hj1 δ (hAevalMvPolynomial δ h0) hδ)
  set supportLeLog := (Finset.range (8 * d + 12)).filter
    fun j => x j 1 = 0 ∨ ∃ e ∈ E, f.AevalCondition_13 β j e with hUnivGtGood
  clear_value supportLeLog
  have hCardEqBy_59 : supportLeLog.card ≤ 2 * d + 2 := by
    have hsub : supportLeLog ⊆ (Finset.range (8 * d + 12)).filter (fun j => x j 1 = 0) ∪
        E.biUnion fun e => (Finset.range (8 * d + 12)).filter fun j => f.AevalCondition_13 β j e := by
      intro j hj
      obtain ⟨hJNeR, h | ⟨e, he, h⟩⟩ := Finset.mem_filter.1 (hUnivGtGood ▸ hj)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hJNeR, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨hJNeR, h⟩⟩)
    have h1 : ((Finset.range (8 * d + 12)).filter fun j => x j 1 = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi j hj =>
        hinf i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    have h2 : (E.biUnion fun e =>
        (Finset.range (8 * d + 12)).filter fun j => f.AevalCondition_13 β j e).card ≤ E.card :=
      by
      refine Finset.card_biUnion_le.trans ?_
      have hle : ∀ e ∈ E,
          ((Finset.range (8 * d + 12)).filter fun j => f.AevalCondition_13 β j e).card ≤ 1 := by
        intro e _
        rw [Finset.card_le_one]
        intro i hi j hj
        exact f.iEqJ_6 β (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      calc _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum hle
        _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨m, hm, hSumEqZero⟩ : ∃ m < 2 * d + 3, ∀ j, 4 * m ≤ j → j < 4 * m + 4 → j ∉ supportLeLog := by
    by_contra! h
    choose j hj1 hj2 hjb using h
    have hsub : Finset.range (2 * d + 3) ⊆ supportLeLog.image (· / 4) := fun m hm' => by
      rw [Finset.mem_range] at hm'
      exact Finset.mem_image.2 ⟨j m hm', hjb m hm', by have := hj1 m hm'; have := hj2 m hm'; omega⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  have hok : ∀ j, 4 * m ≤ j → j < 4 * m + 4 →
      x j 1 ≠ 0 ∧ ∀ e ∈ E, ¬ f.AevalCondition_13 β j e := fun j hj1 hj2 => by
    have hJNeR : j ∈ Finset.range (8 * d + 12) := Finset.mem_range.2 (by omega)
    exact ⟨fun h => hSumEqZero j hj1 hj2 (hUnivGtGood ▸ Finset.mem_filter.2 ⟨hJNeR, Or.inl h⟩),
      fun e he h => hSumEqZero j hj1 hj2 (hUnivGtGood ▸ Finset.mem_filter.2 ⟨hJNeR, Or.inr ⟨e, he, h⟩⟩)⟩
  set i := 4 * m with hi
  obtain ⟨hx1, g0Impl⟩ := hok i le_rfl (by omega)
  have g1 := (hok (i + 1) (by omega) (by omega)).2
  have g2 := (hok (i + 1 + 1) (by omega) (by omega)).2
  have continuousLinearMapInProof := (hok (i + 1 + 1 + 1) (by omega) (by omega)).2
  obtain ⟨s₁, c₁, h₁⟩ := hstepImpl i g0Impl g1 {x i 0 / x i 1} (by simpa using hhit i hx1)
  obtain ⟨s₂, c₂, h₂⟩ := hstepImpl (i + 1) g1 g2 s₁ h₁
  obtain ⟨s₃, c₃, h₃⟩ := hstepImpl (i + 1 + 1) g2 continuousLinearMapInProof s₂ h₂
  rw [Finset.card_singleton] at c₁
  exact ⟨i + 1 + 1 + 1, by omega, s₃, by omega, h₃⟩

end EffectiveNumberFieldBounds

end Corollaries
