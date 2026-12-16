import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldLamCondition
import P.EllipticTranscendence.DifferentialElimination.LamBind

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.E

namespace ConvexHalfSpaceGtIsConstantOrIsTheory

open MvPolynomial IsogenyEstimates.G

section Deriv

variable {n : ℕ}

theorem finsuppMemSupport_9 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (pderiv j g).support) : d + Finsupp.single j 1 ∈ g.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  rw [mem_support_iff]
  intro h
  apply hd
  rw [h, zero_mul]

theorem pderivSubsetVars_3 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).vars ⊆ g.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, hidImpl⟩ := hi
  refine ⟨d + Finsupp.single j 1, finsuppMemSupport_9 hd, ?_⟩
  rw [Finsupp.mem_support_iff] at hidImpl ⊢
  rw [Finsupp.add_apply]
  omega

theorem finsuppEqSum_2 (d : Fin n →₀ ℕ) (j : Fin n) (k : ℕ) :
    ((d + Finsupp.single j k).sum fun _ e => e) = (d.sum fun _ e => e) + k := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem pderivEqZero (j : Fin n) (g : MvPolynomial (Fin n) ℤ) :
    (pderiv j g).totalDegree ≤ g.totalDegree - 1 := by
  refine Finset.sup_le fun d hd => ?_
  have h := le_totalDegree (finsuppMemSupport_9 hd)
  rw [finsuppEqSum_2] at h
  omega

theorem pderivEqTotalDegree_2 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : VarsCoeffCondition j g)
    (h1 : 1 ≤ g.totalDegree) :
    VarsCoeffCondition j (pderiv j g) ∧ (pderiv j g).totalDegree = g.totalDegree - 1 := by
  obtain ⟨hvImpl, hc⟩ := hg
  have hc' : (pderiv j g).coeff (Finsupp.single j (g.totalDegree - 1)) ≠ 0 := by
    rw [coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel h1]
    refine mul_ne_zero hc ?_
    rw [Finsupp.single_eq_same]
    omega
  have hdegImpl : (pderiv j g).totalDegree = g.totalDegree - 1 := by
    refine le_antisymm (pderivEqZero j g) ?_
    have h := le_totalDegree (mem_support_iff.mpr hc')
    rwa [Finsupp.sum_single_index rfl] at h
  refine ⟨⟨(pderivSubsetVars_3 j g).trans hvImpl, ?_⟩, hdegImpl⟩
  rw [hdegImpl]
  exact hc'

theorem totalDegreeIdentity_14 {j : Fin n} {g : MvPolynomial (Fin n) ℤ} (hg : VarsCoeffCondition j g) :
    ∀ k, k ≤ g.totalDegree →
      VarsCoeffCondition j ((⇑(pderiv j))^[k] g) ∧ ((⇑(pderiv j))^[k] g).totalDegree = g.totalDegree - k
  | 0, _ => ⟨hg, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := totalDegreeIdentity_14 hg k (by omega)
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := pderivEqTotalDegree_2 h1 (by omega)
    exact ⟨h3, by omega⟩

theorem pderivLeTotalDegree_12 (j : Fin n) (g : MvPolynomial (Fin n) ℤ) : ∀ k,
    l1InProof_2 ((⇑(pderiv j))^[k] g) ≤ g.totalDegree ^ k * l1InProof_2 g ∧
      ((⇑(pderiv j))^[k] g).totalDegree ≤ g.totalDegree
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h1, h2⟩ := pderivLeTotalDegree_12 j g k
    rw [Function.iterate_succ_apply']
    obtain ⟨h3, h4⟩ := pderivSupport (Fin n) j ((⇑(pderiv j))^[k] g)
    refine ⟨h3.trans ?_, h4.trans h2⟩
    calc ((⇑(pderiv j))^[k] g).totalDegree * l1InProof_2 ((⇑(pderiv j))^[k] g)
        ≤ g.totalDegree * (g.totalDegree ^ k * l1InProof_2 g) := Nat.mul_le_mul h2 h1
      _ = g.totalDegree ^ (k + 1) * l1InProof_2 g := by ring

end Deriv

theorem logHeightLeLog (T : ℕ) (h : 2 ≤ T) : T + 1 + 1 ≤ 2 ^ T := by
  obtain ⟨s, rfl⟩ : ∃ s, T = s + 1 := ⟨T - 1, by omega⟩
  have := @Nat.lt_two_pow_self s
  rw [pow_succ]
  omega

theorem logLePow_3 (δ : ℕ) (hδ : 1024 ≤ δ) : 1024 ≤ δ ^ 20000 :=
  hδ.trans (Nat.le_self_pow (by norm_num) δ)

theorem powBoundInProof_1218 (δ : ℕ) (hδ : 1024 ≤ δ) :
    (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000)) ≤
      2 ^ (δ ^ 50000) := by
  have hT := logLePow_3 δ hδ
  have h2 := logHeightLeLog (δ ^ 20000) (by omega)
  have hPowEqPowAdd_5 : δ ^ 20000 * δ ^ 20000 = δ ^ 40000 := by rw [← pow_add]
  have h1 : δ ^ 20000 ≤ δ ^ 40000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 3 * δ ^ 40000 ≤ δ ^ 50000 :=
    calc 3 * δ ^ 40000 ≤ δ * δ ^ 40000 := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (40000 + 1) := (pow_succ' δ 40000).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (δ ^ 20000) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000))
      ≤ (2 ^ (δ ^ 20000)) ^ (δ ^ 20000) * (2 ^ (δ ^ 20000) * (2 ^ (δ ^ 20000)) ^ (δ ^ 20000)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _))
    _ = 2 ^ (δ ^ 20000 * δ ^ 20000 + (δ ^ 20000 + δ ^ 20000 * δ ^ 20000)) := by
        rw [pow_add, pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem powBoundInProof_1063 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ (δ ^ 50000) := by
  have hT := logLePow_3 δ hδ
  have h2 := logHeightLeLog (δ ^ 20000) (by omega)
  have e1 : δ ^ 20000 * δ = δ ^ (20000 + 1) := (pow_succ δ 20000).symm
  have h4 : δ ≤ δ ^ (20000 + 1) := Nat.le_self_pow (by norm_num) δ
  have h5 : 2 * δ ^ (20000 + 1) ≤ δ ^ 50000 :=
    calc 2 * δ ^ (20000 + 1) ≤ δ * δ ^ (20000 + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = δ ^ (20000 + 1 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ^ δ ≤ 2 ^ δ * (2 ^ (δ ^ 20000)) ^ δ :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _)
    _ = 2 ^ (δ + δ ^ 20000 * δ) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem powBoundInProof_1052 (δ : ℕ) (hδ : 1024 ≤ δ) :
    2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ (δ ^ 50000) := by
  have hT := logLePow_3 δ hδ
  have h2 := logHeightLeLog (δ ^ 20000) (by omega)
  have h5 : δ * δ ^ 20000 ≤ δ ^ 50000 :=
    calc δ * δ ^ 20000 = δ ^ (20000 + 1) := (pow_succ' δ _).symm
      _ ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6Impl : 2 * δ ^ 20000 ≤ δ * δ ^ 20000 := Nat.mul_le_mul_right _ (by omega)
  have h7 : δ ≤ δ ^ 20000 := Nat.le_self_pow (by norm_num) δ
  calc 2 ^ δ * (δ ^ 20000 + 1 + 1) ≤ 2 ^ δ * 2 ^ (δ ^ 20000) := Nat.mul_le_mul le_rfl h2
    _ = 2 ^ (δ + δ ^ 20000) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (δ ^ 50000) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aevalIdentity_410 {F : Type} [Field F] (h1b : MvPolynomialBindCondition) (j : Fin 10) (c : Fin 10 → ℕ) (b : ℕ)
    (hb : ∀ i, c i ≤ b) (ξ : Fin 10 → F) (P : MvPolynomial (Fin 10) ℤ) :
    aeval (fun i => aeval ξ (mvPolynomialInProof_72 j c i)) (bind₁ (mvPolynomialDvdAeval j c) P) = aeval ξ P := by
  rw [aeval_bind₁]
  have hf : (fun i => aeval (fun i => aeval ξ (mvPolynomialInProof_72 j c i)) (mvPolynomialDvdAeval j c i)) = ξ := by
    funext i
    have e := (h1b 10 j c b hb (X i)).2.2.2.2.2.1
    rw [bind₁_X_right] at e
    exact (aeval_bind₁ ξ (mvPolynomialInProof_72 j c) (mvPolynomialDvdAeval j c i)).symm.trans (by rw [e, aeval_X])
  rw [hf]

theorem bindIsHomogeneous_4 {σ : Type} (f : σ → MvPolynomial (Fin 10) ℤ) (φ : MvPolynomial σ ℤ)
    (hφ : φ.IsHomogeneous 1) (hf : ∀ i, (f i).IsHomogeneous 1) : (bind₁ f φ).IsHomogeneous 1 := by
  have h := hφ.eval₂ (algebraMap ℤ (MvPolynomial (Fin 10) ℤ)) f
    (fun r => by rw [algebraMap_eq]; exact isHomogeneous_C _ r) hf
  rw [one_mul] at h
  exact h

theorem isHomogeneousInProof_43 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) : (mvPolynomialDvdAeval j c i).IsHomogeneous 1 := by
  unfold mvPolynomialDvdAeval
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).add h
  · exact isHomogeneous_X ℤ i

theorem isHomogeneousInProof_36 (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    (mvPolynomialInProof_72 j c i).IsHomogeneous 1 := by
  unfold mvPolynomialInProof_72
  split_ifs
  · have h := (isHomogeneous_C (Fin 10) (c i : ℤ)).mul (isHomogeneous_X ℤ j)
    rw [zero_add] at h
    exact (isHomogeneous_X ℤ i).sub h
  · exact isHomogeneous_X ℤ i

theorem mvPolynomialEqOne_3 (i : Fin 10) : l1InProof_2 (X i : MvPolynomial (Fin 10) ℤ) = 1 := by
  rw [X, MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2]
  rfl

theorem filterCondition_6 {F : Type} [Field F] [CharZero F] (δ : ℕ) (ξ : Fin 10 → F) :
    FilterCondition 0 δ ξ := by
  intro G hG hvImpl _
  have hd : G.totalDegree = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs => ?_)
    have hs0 : s = 0 := by
      ext i
      by_contra h
      have hi : i ∈ G.vars := (mem_vars_iff_mem_support i).2 ⟨s, hs, Finsupp.mem_support_iff.mpr h⟩
      have := hvImpl hi
      simp [univFilter_4] at this
    rw [hs0]
    simp
  have hG' := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : G.coeff 0 ≠ 0 := fun h => hG (by rw [hG', h, map_zero])
  rw [hG', aeval_C]
  simpa using hc

theorem polynomialIdentity_2 (h1a : MvPolynomialVarsCondition) (h1b : MvPolynomialBindCondition) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (z δ : ℕ) (hz : z + 1 ≤ 10) (hδ : 1024 ≤ δ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (hS : LamAevalCondition x (z + 1) δ ξ lam mu m) (hm : ∀ j : Fin 10, z + 1 ≤ j.val → l1InProof_2 (m j) ≤ 2 ^ δ)
    (hl : ∀ i, l1InProof_2 (lam i) ≤ 2 ^ δ ∧ l1InProof_2 (mu i) ≤ 2 ^ δ) (hng : ¬ FilterCondition (z + 1) δ ξ) :
    ∃ (finiteIndexInProof : Fin 10 → F) (mvPolynomialInProof_1020 mu' m' : Fin 10 → MvPolynomial (Fin 10) ℤ),
      LamAevalCondition x z (δ ^ 50000) finiteIndexInProof mvPolynomialInProof_1020 mu' m' ∧
        (∀ j : Fin 10, z ≤ j.val → l1InProof_2 (m' j) ≤ 2 ^ (δ ^ 50000)) ∧
        ∀ i, l1InProof_2 (mvPolynomialInProof_1020 i) ≤ 2 ^ (δ ^ 50000) ∧ l1InProof_2 (mu' i) ≤ 2 ^ (δ ^ 50000) := by
  classical
  obtain ⟨-, ⟨hlh, houseInProof_8, hlm, hml⟩, hx, htriImpl, hvan⟩ := hS
  unfold FilterCondition at hng
  push_neg at hng
  obtain ⟨G, hG0Impl, hEqInProof_36, ⟨differentiableAtInProof_33, hPolynomialDvdG⟩, hGξ⟩ := hng
  have hT : AddSubmonoidIsFormCondition δ = δ ^ 20000 := by unfold AddSubmonoidIsFormCondition; rfl
  rw [hT] at differentiableAtInProof_33 hPolynomialDvdG
  have hBind := logLePow_3 δ hδ
  obtain ⟨j0Impl, hj0⟩ : ∃ j0Impl : Fin 10, j0Impl.val = z := ⟨⟨z, by omega⟩, rfl⟩
  have hBaseMembership : G.vars ⊆ finitePlaceEqFinrank j0Impl := by
    intro i hi
    have h := hEqInProof_36 hi
    simp only [univFilter_4, finitePlaceEqFinrank, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    rw [Fin.le_def]
    omega
  obtain ⟨c, hcb, -, -, hlead⟩ := h1a 10 j0Impl G hG0Impl hBaseMembership ℚ 1 0 (Or.inl one_ne_zero)
  have hCoeffDistinct_2 : ∀ i, c i ≤ δ ^ 20000 + 1 := fun i => (hcb i).trans (by omega)
  have E := h1b 10 j0Impl c (δ ^ 20000 + 1) hCoeffDistinct_2
  obtain ⟨finiteIndexInProof, hAevalIffEval⟩ : ∃ finiteIndexInProof : Fin 10 → F, finiteIndexInProof = fun i => aeval ξ (mvPolynomialInProof_72 j0Impl c i) := ⟨_, rfl⟩
  have hvalImpl : ∀ P, aeval finiteIndexInProof (bind₁ (mvPolynomialDvdAeval j0Impl c) P) = aeval ξ P := by
    intro P
    rw [hAevalIffEval]
    exact aevalIdentity_410 h1b j0Impl c _ hCoeffDistinct_2 ξ P
  set H := bind₁ (mvPolynomialDvdAeval j0Impl c) G with hPInProof_3
  have coeffInProof_60 : H.totalDegree = G.totalDegree := (E G).1
  have hHn : l1InProof_2 H ≤ 2 ^ (δ ^ 20000) * (δ ^ 20000 + 1 + 1) ^ (δ ^ 20000) :=
    (E G).2.2.1.trans (Nat.mul_le_mul hPolynomialDvdG (Nat.pow_le_pow_right (by omega) differentiableAtInProof_33))
  have hH0 : aeval finiteIndexInProof H = 0 := by rw [hvalImpl]; exact hGξ
  have hdInProof : aeval finiteIndexInProof ((⇑(pderiv j0Impl))^[H.totalDegree] H) ≠ 0 := by
    obtain ⟨⟨-, hc⟩, hd⟩ := totalDegreeIdentity_14 hlead H.totalDegree le_rfl
    rw [Nat.sub_self] at hd
    rw [hd, Finsupp.single_zero] at hc
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, aeval_C]
    simpa using hc
  have hex : ∃ k, aeval finiteIndexInProof ((⇑(pderiv j0Impl))^[k] H) ≠ 0 := ⟨_, hdInProof⟩
  have hFindSpecIdentity := Nat.find_spec hex
  have hFindEqFindMin_2 : Nat.find hex ≤ H.totalDegree := Nat.find_min' hex hdInProof
  have hFindDistinct : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hFindSpecIdentity
    exact hFindSpecIdentity hH0
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have coreInProof : ¬ (aeval finiteIndexInProof ((⇑(pderiv j0Impl))^[k] H) ≠ 0) := Nat.find_min hex (by omega)
  push_neg at coreInProof
  rw [hk, Function.iterate_succ_apply'] at hFindSpecIdentity
  obtain ⟨hPowBound_81, hdk⟩ := totalDegreeIdentity_14 hlead k (by omega)
  have hPderivEqBy : l1InProof_2 ((⇑(pderiv j0Impl))^[k] H) ≤ 2 ^ (δ ^ 50000) := by
    refine ((pderivLeTotalDegree_12 j0Impl H k).1.trans ?_).trans (powBoundInProof_1218 δ hδ)
    refine Nat.mul_le_mul ?_ hHn
    exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨m', hm'⟩ : ∃ m' : Fin 10 → MvPolynomial (Fin 10) ℤ,
      m' = fun j => if j = j0Impl then (⇑(pderiv j0Impl))^[k] H else bind₁ (mvPolynomialDvdAeval j0Impl c) (m j) :=
    ⟨_, rfl⟩
  have hPderivIdentity : m' j0Impl = (⇑(pderiv j0Impl))^[k] H := by rw [hm']; simp
  have hHmIdentity_2 : ∀ j, j ≠ j0Impl → m' j = bind₁ (mvPolynomialDvdAeval j0Impl c) (m j) := by
    intro j hj
    rw [hm']
    simp [hj]
  have hlt : ∀ j : Fin 10, z ≤ j.val → j ≠ j0Impl → j0Impl < j ∧ z + 1 ≤ j.val := by
    intro j hj hNeInProof
    have : j.val ≠ z := fun h => hNeInProof (Fin.ext (h.trans hj0.symm))
    exact ⟨by rw [Fin.lt_def]; omega, by omega⟩
  have hPowEqLeSelfPow_2 : δ ≤ δ ^ 50000 := Nat.le_self_pow (by norm_num) δ
  have hTleImpl : δ ^ 20000 ≤ δ ^ 50000 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hsq : 2 ^ (δ ^ 50000) ≤ 2 ^ ((δ ^ 50000) ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
  have hmn : ∀ j : Fin 10, z ≤ j.val → l1InProof_2 (m' j) ≤ 2 ^ (δ ^ 50000) := by
    intro j hj
    by_cases hNeInProof : j = j0Impl
    · rw [hNeInProof, hPderivIdentity]
      exact hPderivEqBy
    · rw [hHmIdentity_2 j hNeInProof]
      obtain ⟨-, hdj, -⟩ := htriImpl j (hlt j hj hNeInProof).2
      refine ((E (m j)).2.2.1.trans ?_).trans (powBoundInProof_1063 δ hδ)
      exact Nat.mul_le_mul (hm j (hlt j hj hNeInProof).2) (Nat.pow_le_pow_right (by omega) hdj)
  have hln : ∀ i, l1InProof_2 (bind₁ (mvPolynomialDvdAeval j0Impl c) (lam i)) ≤ 2 ^ (δ ^ 50000) ∧
      l1InProof_2 (bind₁ mu (mvPolynomialInProof_72 j0Impl c i)) ≤ 2 ^ (δ ^ 50000) := by
    intro i
    constructor
    · refine ((E (lam i)).2.2.1.trans ?_).trans (powBoundInProof_1052 δ hδ)
      refine Nat.mul_le_mul (hl i).1 ?_
      exact (Nat.pow_le_pow_right (by omega) (hlh i).1.totalDegree_le).trans (pow_one _).le
    · have e1 : (mvPolynomialInProof_72 j0Impl c i).totalDegree = 1 := by
        have h := (E (X i)).2.1
        rwa [bind₁_X_right, totalDegree_X] at h
      have e2 : l1InProof_2 (mvPolynomialInProof_72 j0Impl c i) ≤ δ ^ 20000 + 1 + 1 := by
        have h := (E (X i)).2.2.2.1
        rwa [bind₁_X_right, totalDegree_X, mvPolynomialEqOne_3, one_mul, pow_one] at h
      have hsub := (lamBind (Fin 10) (Fin 10) (mvPolynomialInProof_72 j0Impl c i) mu).1 (2 ^ δ)
        Nat.one_le_two_pow (fun k => (hl k).2)
      rw [e1, pow_one] at hsub
      refine (hsub.trans ?_).trans (powBoundInProof_1052 δ hδ)
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul le_rfl e2
  refine ⟨finiteIndexInProof, fun i => bind₁ (mvPolynomialDvdAeval j0Impl c) (lam i), fun i => bind₁ mu (mvPolynomialInProof_72 j0Impl c i), m', ?_,
    hmn, hln⟩
  unfold LamAevalCondition LamIsHomogeneousCondition ConstVarSaturationData
  refine ⟨by omega, ⟨fun i => ⟨bindIsHomogeneous_4 _ _ (hlh i).1 (isHomogeneousInProof_43 j0Impl c), (hln i).1.trans hsq⟩,
    fun i => ⟨bindIsHomogeneous_4 _ _ (isHomogeneousInProof_36 j0Impl c i) (fun k => (houseInProof_8 k).1), (hln i).2.trans hsq⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ (mvPolynomialDvdAeval j0Impl c) (lam k)) (mu k')) = mvPolynomialDvdAeval j0Impl c := by
      funext k'
      rw [← bind₁_bind₁, hlm k', bind₁_X_right]
    rw [e]
    have e2 := (E (X i)).2.2.2.2.1
    rwa [bind₁_X_right] at e2
  · intro i
    rw [bind₁_bind₁]
    have e : (fun k' => bind₁ (fun k => bind₁ mu (mvPolynomialInProof_72 j0Impl c k)) (mvPolynomialDvdAeval j0Impl c k')) = mu := by
      funext k'
      have e2 := (E (X k')).2.2.2.2.2.1
      rw [bind₁_X_right] at e2
      rw [← bind₁_bind₁, e2, bind₁_X_right]
    rw [e, hml i]
  · intro i
    rw [hvalImpl]
    exact hx i
  · intro j hj
    refine ⟨?_, ?_, (hmn j hj).trans hsq⟩
    · by_cases hNeInProof : j = j0Impl
      · rw [hNeInProof, hPderivIdentity]
        exact ⟨hPowBound_81, by omega⟩
      · rw [hHmIdentity_2 j hNeInProof]
        obtain ⟨⟨hL, hpos⟩, -, -⟩ := htriImpl j (hlt j hj hNeInProof).2
        exact ⟨((E (m j)).2.2.2.2.2.2 j (hlt j hj hNeInProof).1).1 hL, by rw [(E (m j)).1]; exact hpos⟩
    · by_cases hNeInProof : j = j0Impl
      · rw [hNeInProof, hPderivIdentity, hdk]
        omega
      · rw [hHmIdentity_2 j hNeInProof, (E (m j)).1]
        exact (htriImpl j (hlt j hj hNeInProof).2).2.1.trans hPowEqLeSelfPow_2
  · intro j hj
    by_cases hNeInProof : j = j0Impl
    · rw [hNeInProof, hPderivIdentity]
      exact ⟨coreInProof, hFindSpecIdentity⟩
    · rw [hHmIdentity_2 j hNeInProof, ((E (m j)).2.2.2.2.2.2 j (hlt j hj hNeInProof).1).2, hvalImpl, hvalImpl]
      exact hvan j (hlt j hj hNeInProof).2

theorem sizeBound (h1a : MvPolynomialVarsCondition) (h1b : MvPolynomialBindCondition) {F : Type} [Field F] [CharZero F] (x : Fin 10 → F)
    (K : ℕ) (hK : 1024 ≤ K) :
    ∀ z : ℕ, z ≤ 10 → ∀ δ : ℕ, K ≤ δ → δ ≤ K ^ (50000 ^ (10 - z)) →
      ∀ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        LamAevalCondition x z δ ξ lam mu m → (∀ j : Fin 10, z ≤ j.val → l1InProof_2 (m j) ≤ 2 ^ δ) →
        (∀ i, l1InProof_2 (lam i) ≤ 2 ^ δ ∧ l1InProof_2 (mu i) ≤ 2 ^ δ) →
        ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
          ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
            LamAevalCondition x z δ ξ lam mu m ∧ FilterCondition z δ ξ ∧
              (∀ j : Fin 10, z ≤ j.val → l1InProof_2 (m j) ≤ 2 ^ δ) ∧
              ∀ i, l1InProof_2 (lam i) ≤ 2 ^ δ ∧ l1InProof_2 (mu i) ≤ 2 ^ δ := by
  intro z
  induction z with
  | zero =>
    intro _ δ hSqrtIdentity_2 hδ ξ lam mu m hS hm hl
    rw [Nat.sub_zero] at hδ
    exact ⟨0, δ, hSqrtIdentity_2, hδ, ξ, lam, mu, m, hS, filterCondition_6 δ ξ, hm, hl⟩
  | succ z ih =>
    intro hz δ hSqrtIdentity_2 hδ ξ lam mu m hS hm hl
    by_cases hg : FilterCondition (z + 1) δ ξ
    · exact ⟨z + 1, δ, hSqrtIdentity_2, hδ.trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by norm_num) (by omega))), ξ, lam, mu, m, hS, hg, hm, hl⟩
    · obtain ⟨finiteIndexInProof, mvPolynomialInProof_1020, mu', m', hS', hm', hl'⟩ :=
        polynomialIdentity_2 h1a h1b x z δ hz (hK.trans hSqrtIdentity_2) ξ lam mu m hS hm hl hg
      refine ih (by omega) (δ ^ 50000) (hSqrtIdentity_2.trans (Nat.le_self_pow (by norm_num) δ)) ?_
        finiteIndexInProof mvPolynomialInProof_1020 mu' m' hS' hm' hl'
      have e : 10 - z = 10 - (z + 1) + 1 := by omega
      calc δ ^ 50000 ≤ (K ^ (50000 ^ (10 - (z + 1)))) ^ 50000 := Nat.pow_le_pow_left hδ _
        _ = K ^ (50000 ^ (10 - z)) := by
          rw [e, pow_succ (50000 : ℕ) (10 - (z + 1)), pow_mul]

end ConvexHalfSpaceGtIsConstantOrIsTheory

open MvPolynomial IsogenyEstimates.G

theorem oneLeTwoPowSizeBound (h1a : MvPolynomialVarsCondition) (h1b : MvPolynomialBindCondition) : AlgebraicNumbersCondition := by
  intro F _ _ x K hK
  have hsq : 1 ≤ 2 ^ (K ^ 2) := Nat.one_le_two_pow
  have hK1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  refine ConvexHalfSpaceGtIsConstantOrIsTheory.sizeBound h1a h1b x K hK 10 le_rfl K le_rfl ?_ x (fun i => X i) (fun i => X i)
    (fun _ => 0) ?_ ?_ ?_
  · rw [Nat.sub_self, pow_zero, pow_one]
  · unfold LamAevalCondition LamIsHomogeneousCondition ConstVarSaturationData
    refine ⟨le_rfl, ⟨fun i => ⟨isHomogeneous_X ℤ i, ?_⟩, fun i => ⟨isHomogeneous_X ℤ i, ?_⟩,
      fun i => bind₁_X_right _ _, fun i => bind₁_X_right _ _⟩, fun i => aeval_X _ _,
      fun j hj => absurd hj (by have := j.isLt; omega),
      fun j hj => absurd hj (by have := j.isLt; omega)⟩
    · rw [ConvexHalfSpaceGtIsConstantOrIsTheory.mvPolynomialEqOne_3]; exact hsq
    · rw [ConvexHalfSpaceGtIsConstantOrIsTheory.mvPolynomialEqOne_3]; exact hsq
  · intro j hj
    exact absurd hj (by have := j.isLt; omega)
  · intro i
    rw [ConvexHalfSpaceGtIsConstantOrIsTheory.mvPolynomialEqOne_3]
    exact ⟨hK1, hK1⟩

end IsogenyEstimates.E
