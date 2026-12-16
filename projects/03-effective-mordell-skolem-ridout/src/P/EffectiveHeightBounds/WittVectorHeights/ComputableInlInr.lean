module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition2
import P.EffectiveHeightBounds.WittVectorHeights.ToAlgebra

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module

section Local

variable {K : Type*} [Field K] {σ : Type*}

private lemma natAbsIsNonarchimedean_2 (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ |(c : ℝ)| := by
  have hn : ∀ m : ℕ, v (m : K) ≤ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      push_cast
      calc v ((m : K) + 1) ≤ v (m : K) + v 1 := v.add_le _ _
        _ ≤ m + 1 := by rw [v.map_one]; linarith
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using hn m

private lemma supportLeProd [Fintype σ] (v : AbsoluteValue K ℝ) {x : σ → K} {ρ : σ → ℝ}
    (hρ : ∀ i, v (x i) ≤ ρ i) (d : σ →₀ ℕ) :
    v (∏ i ∈ d.support, x i ^ d i) ≤ ∏ i, ρ i ^ d i := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i ∈ d.support, v (x i) ^ d i ≤ ∏ i ∈ d.support, ρ i ^ d i := by
        gcongr with i hi
        exact hρ i
    _ = ∏ i, ρ i ^ d i := Finset.prod_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])

private lemma aevalLeSupport_4 (v : AbsoluteValue K ℝ) (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ}
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) :
    v (aeval x G) ≤ (∑ d ∈ G.support, |(G.coeff d : ℝ)|) * β := by
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  exact mul_le_mul (natAbsIsNonarchimedean_2 v _) (h d hd) (v.nonneg _) (abs_nonneg _)

private lemma aevalBound_2 {v : AbsoluteValue K ℝ} (hvImpl : IsNonarchimedean v)
    (G : MvPolynomial σ ℤ) (x : σ → K) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) : v (aeval x G) ≤ β := by
  rw [aeval_def, eval₂_eq]
  refine hvImpl.apply_sum_le.trans (Real.iSup_le (fun d => ?_) hβ)
  rw [map_mul, algebraMap_int_eq, Int.coe_castRingHom]
  have h1 : v ((G.coeff d : ℤ) : K) ≤ 1 :=
    hvImpl.apply_intCast_le_one (by simp) (by simp) (fun a => v.map_neg a)
  exact (mul_le_mul h1 (h d d.prop) (v.nonneg _) zero_le_one).trans_eq (one_mul β)

end Local

section NumberFieldFinrankCondition_13

open AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

private lemma admissibleAbsValuesNonarchAbsVal {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| Function.ne_iff.mp hx
  suffices (fun v : nonarchAbsVal (K := K) ↦
      ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert this using 2 with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty ι := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  exact Function.HasFiniteMulSupport.iSup fun j => hasFiniteMulSupport j.prop

private lemma nonarchAbsValMulHeight {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι → K}
    (hx : x ≠ 0) (z : ι' → K) (k : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hExpBound_8 : ∀ v ∈ archAbsVal (K := K), ∀ j, v (z j) ≤ B * (⨆ i, v (x i)) ^ k)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), ∀ j, v (z j) ≤ (⨆ i, v (x i)) ^ k) :
    mulHeight z ≤ B ^ totalWeight K * mulHeight x ^ k := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ (one_le_mulHeight x))
  have := (Function.ne_iff.mp hz).nonempty
  have subgroupRingAut := admissibleAbsValuesNonarchAbsVal hx
  have TopIsAlgebraicCondition := admissibleAbsValuesNonarchAbsVal hz
  rw [Height.mulHeight_eq hz, Height.mulHeight_eq hx, mul_pow, ← mul_assoc]
  have e1 : B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k =
      ((archAbsVal (K := K)).map fun v => B * (⨆ i, v (x i)) ^ k).prod := by
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate]
    rfl
  have hA : ((archAbsVal (K := K)).map fun v => ⨆ j, v (z j)).prod ≤
      B ^ totalWeight K * ((archAbsVal (K := K)).map fun v => ⨆ i, v (x i)).prod ^ k := by
    rw [e1]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _)
      fun v hvImpl => Real.iSup_le (hExpBound_8 v hvImpl) (mul_nonneg (zero_le_one.trans hB)
        (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  have hN : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ j, v.val (z j) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)) ^ k := by
    rw [finprod_pow subgroupRingAut]
    exact finprod_le_finprod₀ TopIsAlgebraicCondition (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _) (subgroupRingAut.pow k)
      fun v => Real.iSup_le (hnon v.val v.prop) (pow_nonneg
        (Real.iSup_nonneg_of_nonnegHomClass v.val _) _)
  exact mul_le_mul hA hN (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (pow_nonneg
      (Multiset.prod_map_nonneg fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) _))

end NumberFieldFinrankCondition_13

section Norm

variable {σ τ : Type*}

private def supportCoeff_2 (G : MvPolynomial σ ℤ) : ℝ := ∑ d ∈ G.support, |(G.coeff d : ℝ)|

private lemma supportCoeffNonneg_5 (G : MvPolynomial σ ℤ) : 0 ≤ supportCoeff_2 G :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma supportCoeffEqCoeff (G : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : G.support ⊆ s) : supportCoeff_2 G = ∑ d ∈ s, |(G.coeff d : ℝ)| :=
  Finset.sum_subset hs fun d _ hd => by rw [MvPolynomial.notMem_support_iff.mp hd]; simp

private lemma supportCoeffBound_6 (G H : MvPolynomial σ ℤ) :
    supportCoeff_2 (G + H) ≤ supportCoeff_2 G + supportCoeff_2 H := by
  classical
  rw [supportCoeffEqCoeff G (Finset.subset_union_left (s₂ := H.support)),
    supportCoeffEqCoeff H (Finset.subset_union_right (s₁ := G.support)),
    supportCoeffEqCoeff (G + H) support_add, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [show (G + H).coeff d = G.coeff d + H.coeff d by simp]
  push_cast
  exact abs_add_le _ _

private lemma supportCoeffBound_4 {ι : Type*} (s : Finset ι) (G : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, G i) ≤ ∑ i ∈ s, supportCoeff_2 (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_6 _ _).trans (add_le_add le_rfl ih)

private lemma supportCoeffLeNatAbs_3 (m : σ →₀ ℕ) (a : ℤ) :
    supportCoeff_2 (monomial m a) ≤ |(a : ℝ)| := by
  classical
  rw [supportCoeffEqCoeff _ support_monomial_subset]
  simp

private lemma supportCoeffBound_8 (G H : MvPolynomial σ ℤ) :
    supportCoeff_2 (G * H) ≤ supportCoeff_2 G * supportCoeff_2 H := by
  conv_lhs => rw [G.as_sum, H.as_sum, Finset.sum_mul_sum]
  refine (supportCoeffBound_4 _ _).trans ?_
  rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun d _ => (supportCoeffBound_4 _ _).trans
    (Finset.sum_le_sum fun e _ => ?_)
  rw [monomial_mul_monomial]
  refine (supportCoeffLeNatAbs_3 _ _).trans (le_of_eq ?_)
  push_cast
  rw [abs_mul]

private lemma supportCoeffBound_11 (f : σ → τ) (G : MvPolynomial σ ℤ) :
    supportCoeff_2 (rename f G) ≤ supportCoeff_2 G := by
  conv_lhs => rw [G.as_sum, map_sum]
  refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact supportCoeffLeNatAbs_3 _ _

private lemma supportCoeffLeOne (s : σ) (i : ℕ) : supportCoeff_2 (X s ^ i : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  simpa using supportCoeffLeNatAbs_3 (Finsupp.single s i) (1 : ℤ)

private lemma supportCoeffBound_37 (w : σ → ℕ) (m : ℕ)
    (G : MvPolynomial σ ℤ) : supportCoeff_2 (weightedHomogeneousComponent w m G) ≤ supportCoeff_2 G := by
  have hs : (weightedHomogeneousComponent w m G).support ⊆ G.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd
    · exact MvPolynomial.mem_support_iff.mpr hd
    · exact absurd rfl hd
  rw [supportCoeffEqCoeff _ hs, supportCoeff_2]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private lemma supportCoeffLeCard_2 [Fintype σ] (G : MvPolynomial σ ℤ) {M D : ℕ}
    (hc : ∀ d, |G.coeff d| ≤ M) (hd : ∀ d ∈ G.support, ∀ i, d i ≤ D) :
    supportCoeff_2 G ≤ M * (D + 1) ^ Fintype.card σ := by
  classical
  let S : Finset (σ →₀ ℕ) := (Fintype.piFinset fun _ : σ => Finset.range (D + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding
  have hS : G.support ⊆ S := by
    intro d hDLeCard
    simp only [S, Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset, Finset.mem_range,
      Finsupp.equivFunOnFinite_apply]
    exact fun i => Nat.lt_succ_of_le (hd d hDLeCard i)
  have hcard : S.card = (D + 1) ^ Fintype.card σ := by simp [S, Fintype.card_piFinset]
  calc supportCoeff_2 G ≤ ∑ _d ∈ S, (M : ℝ) := by
        rw [supportCoeffEqCoeff G hS]
        exact Finset.sum_le_sum fun d _ => by exact_mod_cast hc d
    _ = M * (D + 1) ^ Fintype.card σ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

private lemma totalDegreeBound {G : MvPolynomial σ ℤ} {d : σ →₀ ℕ} (hd : d ∈ G.support)
    (i : σ) : d i ≤ G.totalDegree :=
  (Finsupp.le_degree i d).trans (le_totalDegree hd)

end Norm

section Cone

variable (𝒞 : Cone)

private lemma finsuppEqInl (d : 𝒞.θ ⊕ 𝒞.η →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ => 1) 𝒞.wt) d =
      ∑ a, d (.inl a) + ∑ b, d (.inr b) * 𝒞.wt b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [smul_eq_mul]

private lemma inrEqSupportCoeff (b : 𝒞.η) (q : Polynomial (MvPolynomial 𝒞.θ ℤ))
    (hq : q.Monic) (evalRenameInProof : q.eval₂ (rename Sum.inl).toRingHom (X (.inr b)) ∈ 𝒞.I) :
    ∃ R : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, X (.inr b) ^ q.natDegree + R ∈ 𝒞.I ∧
      R.IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (q.natDegree * 𝒞.wt b) ∧
      (∀ d ∈ R.support, d (.inr b) < q.natDegree ∧ ∀ b', b' ≠ b → d (.inr b') = 0) ∧
      supportCoeff_2 R ≤ ∑ i ∈ Finset.range q.natDegree, supportCoeff_2 (q.coeff i) := by
  classical
  set ω : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt with hω
  set n := q.natDegree
  set E := q.eval₂ (rename Sum.inl).toRingHom (X (.inr b) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
  have hInrMvPolynomial : (X (.inr b) ^ n : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ).IsWeightedHomogeneous ω
      (n * 𝒞.wt b) := by
    rw [X_pow_eq_monomial]
    apply isWeightedHomogeneous_monomial
    simp [ω, Finsupp.weight_apply, Finsupp.sum_single_index]
  have hE : E - X (.inr b) ^ n =
      ∑ i ∈ Finset.range n, rename Sum.inl (q.coeff i) * X (.inr b) ^ i := by
    have h := congrArg
      (Polynomial.eval₂ (rename Sum.inl).toRingHom (X (.inr b) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ))
      hq.as_sum
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h
    rw [show E = _ from h, add_sub_cancel_left]
    rfl
  refine ⟨weightedHomogeneousComponent ω (n * 𝒞.wt b) (E - X (.inr b) ^ n), ?_,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_, ?_⟩
  · have := 𝒞.submoduleIdentity E evalRenameInProof (n * 𝒞.wt b)
    rwa [show E = (E - X (.inr b) ^ n) + X (.inr b) ^ n by ring, map_add,
      hInrMvPolynomial.weightedHomogeneousComponent_same, add_comm] at this
  · intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    split_ifs at hd with hw
    · rw [hE, coeff_sum] at hd
      obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [X_pow_eq_monomial, coeff_mul_monomial'] at hNeInProof
      split_ifs at hNeInProof with hle
      · have hmem : d - Finsupp.single (Sum.inr b) i ∈ (rename Sum.inl (q.coeff i)).support :=
          MvPolynomial.mem_support_iff.mpr (by simpa using hNeInProof)
        rw [support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hmem
        obtain ⟨u, -, hu⟩ := hmem
        have key : ∀ b', d (.inr b') - Finsupp.single (Sum.inr b) i (.inr b') = 0 := fun b' => by
          rw [← Finsupp.tsub_apply, ← hu, Finsupp.mapDomain_of_notMem_range]
          simp
        have hib : i ≤ d (.inr b) := by simpa using hle (Sum.inr b)
        have hinImpl : i < n := Finset.mem_range.mp hi
        refine ⟨?_, fun b' hb' => ?_⟩
        · have := key b
          simp at this
          omega
        · have := key b'
          simpa [Finsupp.single_apply, Ne.symm hb'] using this
      · exact absurd rfl hNeInProof
    · exact absurd rfl hd
  · refine (supportCoeffBound_37 _ _ _).trans ?_
    rw [hE]
    refine (supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (supportCoeffBound_8 _ _).trans ?_
    calc supportCoeff_2 (rename Sum.inl (q.coeff i)) * supportCoeff_2 (X (Sum.inr b) ^ i :
          MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ≤ supportCoeff_2 (q.coeff i) * 1 :=
          mul_le_mul (supportCoeffBound_11 _ _) (supportCoeffLeOne _ _) (supportCoeffNonneg_5 _)
            (supportCoeffNonneg_5 _)
      _ = supportCoeff_2 (q.coeff i) := mul_one _

end Cone

section Bounds

variable (𝒞 : Cone) {K : Type*} [Field K]

private lemma maxBound_11 (v : AbsoluteValue K ℝ) {κ : ℝ} (x : 𝒞.θ ⊕ 𝒞.η → K) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ : ∀ a, v (x (.inl a)) ≤ μ) (b : 𝒞.η) (n : ℕ)
    (R : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (hR0Impl : aeval x (X (.inr b) ^ n + R) = 0)
    (hIsWeightedHomogeneousGtOne : R.IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (n * 𝒞.wt b))
    (hRs : ∀ d ∈ R.support, d (.inr b) < n ∧ ∀ b', b' ≠ b → d (.inr b') = 0)
    (hsum : ∀ β, 0 ≤ β → (∀ d ∈ R.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
      v (aeval x R) ≤ κ * β) :
    v (x (.inr b)) ≤ max 1 κ * μ ^ 𝒞.wt b := by
  set w := 𝒞.wt b
  set eisensteinSeriesUpperHalfPlane := v (x (.inr b)) with hyv
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    have hR : R = 0 := by
      rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      have := (hRs d hd).1
      omega
    simp [hR, hn] at hR0Impl
  have hy : eisensteinSeriesUpperHalfPlane ^ n = v (aeval x R) := by
    rw [map_add, map_pow, aeval_X, add_eq_zero_iff_eq_neg] at hR0Impl
    rw [hyv, ← map_pow, hR0Impl, AbsoluteValue.map_neg]
  by_cases hle : eisensteinSeriesUpperHalfPlane ≤ μ ^ w
  · exact hle.trans (le_mul_of_one_le_left (pow_nonneg hμ0 _) (le_max_left _ _))
  rw [not_le] at hle
  have hy0 : 0 < eisensteinSeriesUpperHalfPlane := lt_of_le_of_lt (pow_nonneg hμ0 _) hle
  have htermImpl : ∀ d ∈ R.support, v (∏ i ∈ d.support, x i ^ d i) ≤ μ ^ w * eisensteinSeriesUpperHalfPlane ^ (n - 1) := by
    intro d hd
    obtain ⟨hk, hzeroImpl⟩ := hRs d hd
    have hwt : ∑ a, d (.inl a) + d (.inr b) * w = n * w := by
      have := hIsWeightedHomogeneousGtOne (MvPolynomial.mem_support_iff.mp hd)
      rw [finsuppEqInl] at this
      rw [← this, Fintype.sum_eq_single b (fun b' hb' => by rw [hzeroImpl b' hb', zero_mul])]
    let ρ : 𝒞.θ ⊕ 𝒞.η → ℝ := Sum.elim (fun _ => μ) (fun b' => v (x (.inr b')))
    refine (supportLeProd v (ρ := ρ) (fun i => ?_) d).trans ?_
    · cases i with
      | inl a => exact hμ a
      | inr b' => exact le_rfl
    rw [Fintype.prod_sum_type, Fintype.prod_eq_single b (fun b' hb' => by simp [hzeroImpl b' hb'])]
    simp only [ρ, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum]
    set k := d (.inr b)
    have hs : ∑ a, d (.inl a) = w * (n - k) := by
      rw [Nat.mul_sub, mul_comm w n, mul_comm w k]
      omega
    obtain ⟨j, hj⟩ : ∃ j, n - k = j + 1 := ⟨n - k - 1, by omega⟩
    rw [hs, pow_mul, hj, pow_succ', mul_assoc]
    gcongr
    calc (μ ^ w) ^ j * eisensteinSeriesUpperHalfPlane ^ k ≤ eisensteinSeriesUpperHalfPlane ^ j * eisensteinSeriesUpperHalfPlane ^ k := by gcongr
      _ = eisensteinSeriesUpperHalfPlane ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have h1 := hsum _ (mul_nonneg (pow_nonneg hμ0 _) (pow_nonneg hy0.le _)) htermImpl
  rw [← hy] at h1
  have h2 : eisensteinSeriesUpperHalfPlane * eisensteinSeriesUpperHalfPlane ^ (n - 1) ≤ (κ * μ ^ w) * eisensteinSeriesUpperHalfPlane ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
    linarith
  have h3 := le_of_mul_le_mul_right h2 (pow_pos hy0 _)
  exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hμ0 _))

private lemma aevalLeTotalDegree_5 (v : AbsoluteValue K ℝ) {κ c μ : ℝ} (hc : 1 ≤ c) (hμ0 : 0 ≤ μ)
    (x : 𝒞.θ ⊕ 𝒞.η → K) (hμ : ∀ a, v (x (.inl a)) ≤ μ)
    (hy : ∀ b, v (x (.inr b)) ≤ c * μ ^ 𝒞.wt b) (f : 𝒞.Φ)
    (hsum : ∀ β, 0 ≤ β → (∀ d ∈ (𝒞.W f).support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
      v (aeval x (𝒞.W f)) ≤ κ * β) :
    v (aeval x (𝒞.W f)) ≤ κ * (c ^ (𝒞.W f).totalDegree * μ ^ 𝒞.k₁) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine hsum _ (by positivity) fun d hd => ?_
  let ρ : 𝒞.θ ⊕ 𝒞.η → ℝ := Sum.elim (fun _ => μ) (fun b => c * μ ^ 𝒞.wt b)
  refine (supportLeProd v (ρ := ρ) (fun i => ?_) d).trans ?_
  · cases i with
    | inl a => exact hμ a
    | inr b => exact hy b
  have hwt := (𝒞.hIsWeightedHomogeneousGt f) (MvPolynomial.mem_support_iff.mp hd)
  rw [finsuppEqInl] at hwt
  have hdegImpl := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at hdegImpl
  rw [Fintype.prod_sum_type]
  simp only [ρ, Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← pow_mul]
  have e : ∑ b, 𝒞.wt b * d (.inr b) = ∑ b, d (.inr b) * 𝒞.wt b :=
    Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [e]
  calc μ ^ (∑ a, d (.inl a)) * (c ^ (∑ b, d (.inr b)) * μ ^ (∑ b, d (.inr b) * 𝒞.wt b))
      = c ^ (∑ b, d (.inr b)) * μ ^ 𝒞.k₁ := by rw [← hwt, pow_add]; ring
    _ ≤ c ^ (𝒞.W f).totalDegree * μ ^ 𝒞.k₁ := by
      gcongr
      omega

end Bounds

private lemma mulHeightIdentity {L L' ι : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] [Finite ι] (t : ι → L) :
    mulHeight (fun a => algebraMap L L' (t a)) = mulHeight t ^ finrank L L' := by
  let e := Finite.equivFin ι
  have h1 : (fun a => algebraMap L L' (t a)) =
      (fun i => algebraMap L L' ((t ∘ e.symm) i)) ∘ e := by
    funext a
    simp
  rw [h1, mulHeight_comp_equiv, Arithmetic.Roth.Subspace.heightIdentity, mulHeight_comp_equiv]

private lemma logHeightBound_58 (𝒞 : Cone) (n : 𝒞.η → ℕ)
    (R : 𝒞.η → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (hRI : ∀ b, X (.inr b) ^ n b + R b ∈ 𝒞.I)
    (hIsWeightedHomogeneousGtOne : ∀ b, (R b).IsWeightedHomogeneous (Sum.elim (fun _ => 1) 𝒞.wt) (n b * 𝒞.wt b))
    (hRs : ∀ b, ∀ d ∈ (R b).support, d (.inr b) < n b ∧ ∀ b', b' ≠ b → d (.inr b') = 0)
    {c B : ℝ} (hc : 1 ≤ c) (hB : 1 ≤ B) (supportCoeff_37 : ∀ b, supportCoeff_2 (R b) ≤ c)
    (supportCoeff_38 : ∀ f, supportCoeff_2 (𝒞.W f) * c ^ (𝒞.W f).totalDegree ≤ B)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.elimAlgebraMap t y) G = 0) :
    logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / finrank ℚ L' ≤
      𝒞.k₁ * logHeight t / finrank ℚ L + Real.log B := by
  set x := 𝒞.elimAlgebraMap t y with hx
  set t' : 𝒞.θ → L' := fun a => algebraMap L L' (t a) with ht'
  set z : 𝒞.Φ → L' := fun f => aeval x (𝒞.W f) with hz
  have hloc : ∀ (v : AbsoluteValue L' ℝ) (κ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → ℝ) (c' : ℝ),
      1 ≤ c' → (∀ b, κ (R b) ≤ c') →
      (∀ G β, 0 ≤ β → (∀ d ∈ G.support, v (∏ i ∈ d.support, x i ^ d i) ≤ β) →
        v (aeval x G) ≤ κ G * β) →
      ∀ f, v (z f) ≤ κ (𝒞.W f) * (c' ^ (𝒞.W f).totalDegree * (⨆ a, v (t' a)) ^ 𝒞.k₁) := by
    intro v κ c' hc' hFinrankNeNe_2 hsum f
    have hμ0 : 0 ≤ ⨆ a, v (t' a) := Real.iSup_nonneg_of_nonnegHomClass v _
    have hμ : ∀ a, v (x (.inl a)) ≤ ⨆ a, v (t' a) := fun a => Finite.le_ciSup (fun a => v (t' a)) a
    have hy : ∀ b, v (x (.inr b)) ≤ c' * (⨆ a, v (t' a)) ^ 𝒞.wt b := fun b =>
      (maxBound_11 𝒞 v x hμ0 hμ b (n b) (R b) (hI _ (hRI b)) (hIsWeightedHomogeneousGtOne b) (hRs b) (hsum (R b))).trans
        (mul_le_mul_of_nonneg_right (max_le hc' (hFinrankNeNe_2 b)) (pow_nonneg hμ0 _))
    exact aevalLeTotalDegree_5 𝒞 v hc' hμ0 x hμ hy f (hsum (𝒞.W f))
  have hExpBound_8 : ∀ v : AbsoluteValue L' ℝ, ∀ f, v (z f) ≤ B * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by
    intro v f
    have h := hloc v supportCoeff_2 c hc supportCoeff_37 (fun G β _ h => aevalLeSupport_4 v G x h) f
    have hμ0 : 0 ≤ ⨆ a, v (t' a) := Real.iSup_nonneg_of_nonnegHomClass v _
    calc v (z f) ≤ supportCoeff_2 (𝒞.W f) * (c ^ (𝒞.W f).totalDegree * (⨆ a, v (t' a)) ^ 𝒞.k₁) := h
      _ = (supportCoeff_2 (𝒞.W f) * c ^ (𝒞.W f).totalDegree) * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by ring
      _ ≤ B * (⨆ a, v (t' a)) ^ 𝒞.k₁ := by gcongr; exact supportCoeff_38 f
  have hnon : ∀ v : AbsoluteValue L' ℝ, IsNonarchimedean v → ∀ f,
      v (z f) ≤ (⨆ a, v (t' a)) ^ 𝒞.k₁ := by
    intro v hvImpl f
    have h := hloc v (fun _ => 1) 1 le_rfl (fun _ => le_rfl)
      (fun G β hβ h => by rw [one_mul]; exact aevalBound_2 hvImpl G x hβ h) f
    simpa using h
  have algebraMapInProof_150 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hFinrankEqFinrankPos_2 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have hLogBound_43 : 0 ≤ Real.log B := Real.log_nonneg hB
  by_cases ht : t = 0
  · have h0 : ∀ v : AbsoluteValue L' ℝ, (⨆ a, v (t' a)) ^ 𝒞.k₁ ≤ 1 := by
      intro v
      have : ∀ a, v (t' a) = 0 := fun a => by simp [ht', ht]
      simp only [this, Real.iSup_const_zero]
      exact pow_le_one₀ le_rfl zero_le_one
    have h := nonarchAbsValMulHeight (x := fun _ : Unit => (1 : L'))
      (fun h => one_ne_zero (congr_fun h ())) z 0 hB
      (fun v _ f => by simpa using (hExpBound_8 v f).trans (mul_le_of_le_one_right (by linarith) (h0 v)))
      (fun v hvImpl f => by
        simpa using (hnon v (AdmissibleAbsValues.isNonarchimedean v hvImpl) f).trans (h0 v))
    rw [pow_zero, mul_one, totalWeight_eq_finrank] at h
    have hzlImpl : logHeight z ≤ finrank ℚ L' * Real.log B := by
      rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
      exact Real.log_le_log (mulHeight_pos _) h
    rw [ht, logHeight_zero, mul_zero, zero_div, zero_add, div_le_iff₀ hFinrankEqFinrankPos_2]
    linarith
  · have hMulNeZeroDistinct_3 : t' ≠ 0 := fun h => ht (funext fun a =>
      (algebraMap L L').injective (by simpa [ht'] using congr_fun h a))
    have h := nonarchAbsValMulHeight hMulNeZeroDistinct_3 z 𝒞.k₁ hB (fun v _ f => hExpBound_8 v f)
      (fun v hvImpl f => hnon v (AdmissibleAbsValues.isNonarchimedean v hvImpl) f)
    rw [totalWeight_eq_finrank, ht', mulHeightIdentity] at h
    have hzlImpl : logHeight z ≤
        finrank ℚ L' * Real.log B + 𝒞.k₁ * (finrank L L' * logHeight t) := by
      rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
      calc _ ≤ Real.log (B ^ finrank ℚ L' * (mulHeight t ^ finrank L L') ^ 𝒞.k₁) :=
            Real.log_le_log (mulHeight_pos _) h
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
            Real.log_pow]
    rw [div_le_iff₀ hFinrankEqFinrankPos_2]
    have e : (𝒞.k₁ * logHeight t / finrank ℚ L + Real.log B) * finrank ℚ L' =
        finrank ℚ L' * Real.log B + 𝒞.k₁ * (finrank L L' * logHeight t) := by
      rw [hfin]
      field_simp
      ring
    linarith

private def arithmeticAbelianHeights_282 (N : ℕ) : ℕ :=
  1 + N * (N + 1) ^ (2 * N) * (1 + N * (N * (N + 1) ^ (2 * N))) ^ N

private theorem primrecGtPow : Primrec₂ fun a n : ℕ => a ^ n :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem computableInProof_78 : Computable arithmeticAbelianHeights_282 := by
  have ha : Primrec fun N : ℕ => N * (N + 1) ^ (2 * N) :=
    Primrec.nat_mul.comp Primrec.id (primrecGtPow.comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  exact (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp ha
    (primrecGtPow.comp (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.id ha)) Primrec.id))).to_comp

public theorem computableInlInr : ComputableCondition_55 := by
  refine ⟨arithmeticAbelianHeights_282, computableInProof_78, ?_⟩
  intro 𝒞 N hN L L' _ _ _ _ _ t y hI
  obtain ⟨-, q, -, -, -, hq, hθ, hη, -, -, -, -, hW, -, -⟩ := hN
  choose R hRI hIsWeightedHomogeneousGtOne hRs hRA using fun b => inrEqSupportCoeff 𝒞 b (q b) (hq b).1 (hq b).2.1
  set a : ℝ := N * (N + 1) ^ (2 * N) with ha
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1 : ℝ) ≤ N + 1 := by linarith
  have ha0 : 0 ≤ a := by positivity
  have hqA : ∀ b k, supportCoeff_2 ((q b).coeff k) ≤ a := by
    intro b k
    obtain ⟨hdegImpl, hcoefImpl⟩ := (hq b).2.2.2 k
    refine (supportCoeffLeCard_2 _ (M := N) (D := N) hcoefImpl
      (fun d hd i => (totalDegreeBound hd i).trans hdegImpl)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by omega)) inlInr
  have hAMembership : ∀ f, supportCoeff_2 (𝒞.W f) ≤ a := by
    intro f
    refine (supportCoeffLeCard_2 _ (M := N) (D := N) (hW f).2
      (fun d hd i => (totalDegreeBound hd i).trans (hW f).1)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by rw [Fintype.card_sum]; omega)) inlInr
  set c : ℝ := 1 + N * a with submoduleInProof_696
  have hc : 1 ≤ c := by linarith [mul_nonneg inlInr ha0]
  have supportCoeff_37 : ∀ b, supportCoeff_2 (R b) ≤ c := by
    intro b
    refine (hRA b).trans ?_
    calc ∑ i ∈ Finset.range (q b).natDegree, supportCoeff_2 ((q b).coeff i)
        ≤ ∑ _i ∈ Finset.range (q b).natDegree, a := Finset.sum_le_sum fun i _ => hqA b i
      _ = (q b).natDegree * a := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ N * a := by gcongr; exact_mod_cast (hq b).2.2.1
      _ ≤ c := by linarith
  have hBeq : (arithmeticAbelianHeights_282 N : ℝ) = 1 + a * c ^ N := by
    rw [submoduleInProof_696, ha, arithmeticAbelianHeights_282]
    push_cast
    ring
  have cardInProof_126 : 0 ≤ a * c ^ N := mul_nonneg ha0 (pow_nonneg (zero_le_one.trans hc) N)
  have hB : 1 ≤ (arithmeticAbelianHeights_282 N : ℝ) := by rw [hBeq]; linarith
  have supportCoeff_38 : ∀ f, supportCoeff_2 (𝒞.W f) * c ^ (𝒞.W f).totalDegree ≤ arithmeticAbelianHeights_282 N := by
    intro f
    rw [hBeq]
    have := mul_le_mul (hAMembership f) (pow_le_pow_right₀ hc (hW f).1)
      (pow_nonneg (zero_le_one.trans hc) _) ha0
    linarith
  have h := logHeightBound_58 𝒞 (fun b => (q b).natDegree) R hRI hIsWeightedHomogeneousGtOne hRs hc hB supportCoeff_37
    supportCoeff_38 L L' t y hI
  have differentiableOnEqExp : Real.log (arithmeticAbelianHeights_282 N) ≤ arithmeticAbelianHeights_282 N :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  linarith

end Arithmetic.AbelianHeights
