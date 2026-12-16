import Mathlib
import P.EllipticTranscendence.DifferentialElimination.Reduce
import P.EllipticTranscendence.DifferentialElimination.LamBind
import P.EllipticTranscendence.DifferentialElimination.CardEqT

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.E.RelAddMonoidAlgebraTheory

open MvPolynomial IsogenyEstimates.G

noncomputable section

theorem cardDistinct_5 {ι J : Type} [Fintype J] (h : ℕ) (Ψ : J → ι →₀ ℤ) (k₀ : J)
    (hn : ∀ k, supportNatAbs (Ψ k) ≤ 2 ^ h)
    (hex : ∃ v : J → ℚ, v k₀ ≠ 0 ∧ ∀ x : ι, ∑ k, v k * (Ψ k x : ℚ) = 0) :
    ∃ w : J → ℤ, w k₀ ≠ 0 ∧ (∀ k, |w k| ≤ 2 ^ (Fintype.card J * (2 * h + Fintype.card J))) ∧
      ∀ x : ι, ∑ k, w k * Ψ k x = 0 := by
  classical
  let e := Fintype.equivFin J
  obtain ⟨v, hv0Impl, hvImpl⟩ := hex
  obtain ⟨w, hw0, hwb, hw⟩ := IsogenyEstimates.G.hnormUniv ι (Fintype.card J) h (fun i => Ψ (e.symm i)) (e k₀)
    (fun i => hn _) ⟨fun i => v (e.symm i), by simpa using hv0Impl, fun x => by
      show ∑ i, v (e.symm i) * (Ψ (e.symm i) x : ℚ) = 0
      rw [Equiv.sum_comp e.symm (fun k => v k * (Ψ k x : ℚ))]; exact hvImpl x⟩
  refine ⟨fun k => w (e k), hw0, fun k => hwb _, fun x => ?_⟩
  have h2 := Equiv.sum_comp e (fun i => w i * Ψ (e.symm i) x)
  simp only [Equiv.symm_apply_apply] at h2
  rw [h2]; exact hw x

def finsuppOnFinset {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
  Finsupp.onFinset ((Finset.range T).sigma fun i => (P.coeff i).support)
    (fun x => if x.1 < T then (P.coeff x.1).coeff x.2 else 0) (by
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_range]
      split_ifs at hx with h
      · exact ⟨h, mem_support_iff.mpr hx⟩
      · exact absurd rfl hx)

theorem coeffIdentity_394 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ))
    (x : (_ : ℕ) × (Fin n →₀ ℕ)) :
    finsuppOnFinset T P x = if x.1 < T then (P.coeff x.1).coeff x.2 else 0 := by
  unfold finsuppOnFinset; rw [Finsupp.onFinset_apply]

theorem rangeBound_66 {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    supportNatAbs (finsuppOnFinset T P) ≤ ∑ i ∈ Finset.range T, l1InProof_2 (P.coeff i) := by
  classical
  unfold supportNatAbs l1InProof_2
  calc ∑ x ∈ (finsuppOnFinset T P).support, ((finsuppOnFinset T P) x).natAbs
      ≤ ∑ x ∈ (Finset.range T).sigma (fun i => (P.coeff i).support), ((finsuppOnFinset T P) x).natAbs :=
        Finset.sum_le_sum_of_subset (by unfold finsuppOnFinset; exact Finsupp.support_onFinset_subset)
    _ = ∑ i ∈ Finset.range T, ∑ c ∈ (P.coeff i).support, ((P.coeff i).coeff c).natAbs := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro c _
        rw [coeffIdentity_394, if_pos (Finset.mem_range.mp hi)]

theorem mvPolynomialEqZero_38 {n : ℕ} : l1InProof_2 (0 : MvPolynomial (Fin n) ℤ) = 0 := by simp [l1InProof_2]

theorem rangeLeSupport {n : ℕ} (T : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∑ i ∈ Finset.range T, l1InProof_2 (P.coeff i) ≤ ∑ i ∈ P.support, l1InProof_2 (P.coeff i) := by
  classical
  calc ∑ i ∈ Finset.range T, l1InProof_2 (P.coeff i)
      ≤ ∑ i ∈ Finset.range T ∪ P.support, l1InProof_2 (P.coeff i) :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ i ∈ P.support, l1InProof_2 (P.coeff i) := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        rw [Polynomial.notMem_support_iff.mp hx, mvPolynomialEqZero_38]

theorem polynomialBound_68 {n : ℕ} (T : ℕ) (p : MvPolynomial (Fin n) ℤ) :
    supportNatAbs (finsuppOnFinset T (Polynomial.C p)) ≤ l1InProof_2 p := by
  refine le_trans (rangeBound_66 T _) (le_trans (rangeLeSupport T _) ?_)
  refine le_trans (Finset.sum_le_sum_of_subset (Polynomial.support_C_subset p)) ?_
  simp

theorem polynomialLeSupport {n : ℕ} (T i' : ℕ) (s : Fin n →₀ ℕ)
    (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    supportNatAbs (finsuppOnFinset T (Polynomial.monomial i' (monomial s 1) * P)) ≤
      ∑ k ∈ P.support, l1InProof_2 (P.coeff k) := by
  refine le_trans (rangeBound_66 T _) ?_
  have htermImpl : ∀ i, l1InProof_2 ((Polynomial.monomial i' (monomial s 1) * P).coeff i) ≤
      if i' ≤ i then l1InProof_2 (P.coeff (i - i')) else 0 := by
    intro i
    rw [polynomialEqCoeff_4]
    split_ifs
    · refine le_trans (MaxSynthPendingDepthMemZmultiplesTheory.mulBoundInProof_22 _ _) ?_
      rw [MaxSynthPendingDepthMemZmultiplesTheory.monomialEqNatAbs_2]; simp
    · simp [mvPolynomialEqZero_38]
  refine le_trans (Finset.sum_le_sum fun i _ => htermImpl i) ?_
  calc ∑ i ∈ Finset.range T, (if i' ≤ i then l1InProof_2 (P.coeff (i - i')) else 0)
      ≤ ∑ i ∈ Finset.range (i' + T), (if i' ≤ i then l1InProof_2 (P.coeff (i - i')) else 0) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
    _ = ∑ k ∈ Finset.range T, l1InProof_2 (P.coeff k) := by
        rw [Finset.sum_range_add]
        rw [Finset.sum_eq_zero (fun i hi => if_neg (by simp at hi; omega)), zero_add]
        apply Finset.sum_congr rfl
        intro k _
        rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    _ ≤ _ := rangeLeSupport T P

def subalgebraPowerSeries {n : ℕ} (z0 T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) :
    Finset ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) :=
  (univFilter_8 (n := n) z0 ×ˢ Finset.range T).sigma supp

def polynomialMvPolynomial_85 {R : Type} [CommRing R] {n : ℕ} (T : ℕ) (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ))
    (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R) (j : Fin n) : Polynomial (MvPolynomial (Fin n) R) :=
  ∑ i ∈ Finset.range T, Polynomial.monomial i (∑ s ∈ supp (j, i), monomial s (a ⟨(j, i), s⟩))

theorem polynomialIdentity_124 {R : Type} [CommRing R] {n : ℕ} (i' i : ℕ) (s c : Fin n →₀ ℕ) (r : R)
    (P : Polynomial (MvPolynomial (Fin n) R)) :
    ((Polynomial.monomial i' (monomial s r) * P).coeff i).coeff c =
      r * ((Polynomial.monomial i' (monomial s 1) * P).coeff i).coeff c := by
  rw [polynomialEqCoeff_4, polynomialEqCoeff_4]
  split_ifs
  · rw [coeff_monomial_mul', coeff_monomial_mul']; split_ifs <;> simp
  · simp

theorem sumMemUnivFilter {R : Type} [CommRing R] {n : ℕ} (z0 T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) R)) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((∑ j ∈ univFilter_8 (n := n) z0, polynomialMvPolynomial_85 T supp a j * Q j).coeff i).coeff c =
      ∑ t ∈ subalgebraPowerSeries z0 T supp,
        a t * ((Polynomial.monomial t.1.2 (monomial t.2 1) * Q t.1.1).coeff i).coeff c := by
  rw [subalgebraPowerSeries, Finset.sum_sigma, Finset.sum_product]
  simp only [polynomialMvPolynomial_85, map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro s _
  exact polynomialIdentity_124 _ _ _ _ _ _

theorem suppIdentity_29 {R : Type} [CommRing R] {n : ℕ} (T : ℕ)
    (supp : Fin n × ℕ → Finset (Fin n →₀ ℕ)) (a : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → R)
    (j : Fin n) (k : ℕ) :
    (polynomialMvPolynomial_85 T supp a j).coeff k =
      if k < T then ∑ s ∈ supp (j, k), monomial s (a ⟨(j, k), s⟩) else 0 := by
  simp [polynomialMvPolynomial_85, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

theorem supportEqCoeff {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (m : Fin n →₀ ℕ) :
    (∑ s ∈ S, monomial s (b s)).coeff m = if m ∈ S then b m else 0 := by
  simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']

theorem monomialLeB {R : Type} [CommRing R] {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (b : (Fin n →₀ ℕ) → R) (B : ℕ) (hS : ∀ s ∈ S, s.degree ≤ B) :
    (∑ s ∈ S, monomial s (b s)).totalDegree ≤ B := by
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun s hs => ?_)
  exact le_trans (totalDegree_monomial_le _ _) (hS s hs)

theorem supportLeTotalDegree {R : Type} [CommSemiring R] {n : ℕ} (p : MvPolynomial (Fin n) R) (B : ℕ)
    (h : p.totalDegree ≤ B) : p.support.card ≤ (B + 1) ^ n := by
  classical
  have : (Fintype.piFinset fun _ : Fin n => Finset.range (B + 1)).card = (B + 1) ^ n := by simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun s : Fin n →₀ ℕ => (fun k => s k : Fin n → ℕ))
  · intro s hs
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro k; have := totalDegreeBound_17 hs k; omega
  · intro s _ t _ hst
    exact Finsupp.ext (fun k => congrFun hst k)

theorem coeffIdentity_351 {S : Type} [CommSemiring S] (P Q R : Polynomial S) (i : ℕ)
    (h : ∀ k ≤ i, P.coeff k = Q.coeff k) : (P * R).coeff i = (Q * R).coeff i := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [h x.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega)]

theorem polynomialIdentity_182 {R : Type} [CommRing R] {n : ℕ} {I : Type} [Fintype I] (v : I → R)
    (Ψ : I → MvPolynomial (Fin n) R) (i : ℕ) (c : Fin n →₀ ℕ) :
    ((Polynomial.C (∑ ι, v ι • Ψ ι)).coeff i).coeff c =
      ∑ ι, v ι * ((Polynomial.C (Ψ ι)).coeff i).coeff c := by
  simp only [Polynomial.coeff_C]
  split_ifs
  · simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul]
  · simp

theorem relCoeff_2 (n z0 T' ω D0Impl h : ℕ) (Rel : Fin n → Polynomial (MvPolynomial (Fin n) ℤ))
    (I : Type) [Fintype I] (Ψ : I → MvPolynomial (Fin n) ℤ)
    (hL : ∀ j : Fin n, z0 ≤ j.val → TotalDegreeCondition_2 j ((Rel j).coeff 0))
    (hω : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ ω * i)
    (hΨ : ∀ ι, (Ψ ι).totalDegree ≤ D0Impl)
    (hTotalDegreeLeN_2 : ∀ ι, l1InProof_2 (Ψ ι) ≤ 2 ^ h)
    (idealAbsNorm_16 : ∀ j : Fin n, z0 ≤ j.val → ∑ i ∈ (Rel j).support, l1InProof_2 ((Rel j).coeff i) ≤ 2 ^ h)
    (hcard : T' * (∏ j ∈ univFilter_8 (n := n) z0, ((Rel j).coeff 0).totalDegree) *
      (D0Impl + ω * T' + 1) ^ z0 < Fintype.card I) :
    ∃ v : I → ℤ, v ≠ 0 ∧ (∀ ι, |v ι| ≤ 2 ^ ((Fintype.card I + n * T' * (D0Impl + ω * T' + 1) ^ n) *
        (2 * h + (Fintype.card I + n * T' * (D0Impl + ω * T' + 1) ^ n)))) ∧
      ∃ A : Fin n → Polynomial (MvPolynomial (Fin n) ℤ),
        (∀ j i, ((A j).coeff i).totalDegree ≤ D0Impl + ω * i) ∧
        (∀ j i mon, |((A j).coeff i).coeff mon| ≤
          2 ^ ((Fintype.card I + n * T' * (D0Impl + ω * T' + 1) ^ n) *
            (2 * h + (Fintype.card I + n * T' * (D0Impl + ω * T' + 1) ^ n)))) ∧
        ∀ i < T', (Polynomial.C (∑ ι, v ι • Ψ ι) - ∑ j ∈ univFilter_8 (n := n) z0, A j * Rel j).coeff i = 0 := by
  classical
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hTotalDegreeIdentity_5 : ∀ p : MvPolynomial (Fin n) ℤ, (φ p).totalDegree = p.totalDegree := by
    intro p; unfold MvPolynomial.totalDegree; rw [support_map_of_injective p hinj]
  let polynomialMvPolynomial_101 : Fin n → Polynomial (MvPolynomial (Fin n) ℚ) := fun j => (Rel j).map φ
  let mvPolynomialInProof_1051 : I → MvPolynomial (Fin n) ℚ := fun ι => φ (Ψ ι)
  have hLamIdentity_4 : ∀ j : Fin n, z0 ≤ j.val → TotalDegreeCondition_2 j ((polynomialMvPolynomial_101 j).coeff 0) := by
    intro j hj
    obtain ⟨⟨hvImpl, hc⟩, hd⟩ := hL j hj
    simp only [polynomialMvPolynomial_101, Polynomial.coeff_map]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [vars_map_of_injective _ hinj]; exact hvImpl
    · rw [hTotalDegreeIdentity_5, coeff_map]; simpa using hc
    · rw [hTotalDegreeIdentity_5]; exact hd
  have hCoeffEqBy_2 : ∀ j : Fin n, z0 ≤ j.val → ∀ i, 1 ≤ i → ((polynomialMvPolynomial_101 j).coeff i).totalDegree ≤ ω * i := by
    intro j hj i hi; simp only [polynomialMvPolynomial_101, Polynomial.coeff_map, hTotalDegreeIdentity_5]; exact hω j hj i hi
  have hAevalIdentity_58 : ∀ ι, (mvPolynomialInProof_1051 ι).totalDegree ≤ D0Impl := by intro ι; simp only [mvPolynomialInProof_1051, hTotalDegreeIdentity_5]; exact hΨ ι
  have hIdealSpan_2 : T' * (∏ j ∈ univFilter_8 (n := n) z0, ((polynomialMvPolynomial_101 j).coeff 0).totalDegree) *
      (D0Impl + ω * T' + 1) ^ z0 < Fintype.card I := by
    simp only [polynomialMvPolynomial_101, Polynomial.coeff_map, hTotalDegreeIdentity_5]; exact hcard
  obtain ⟨subIffIdeal, hValuationDistinct_26, subalgebraInProof_20, hSubalgebraRelCoeff_2, hSubalgebraRelCoeff⟩ := relCoeff ℚ n z0 T' ω D0Impl polynomialMvPolynomial_101 I mvPolynomialInProof_1051 hLamIdentity_4 hCoeffEqBy_2 hAevalIdentity_58 hIdealSpan_2
  obtain ⟨ι₀, hInjectiveEqAlgebraMap_2⟩ := Function.ne_iff.mp hValuationDistinct_26
  let supp : Fin n × ℕ → Finset (Fin n →₀ ℕ) := fun p => ((subalgebraInProof_20 p.1).coeff p.2).support
  let subgroupInProof_10 := subalgebraPowerSeries z0 T' supp
  let col : I ⊕ subgroupInProof_10 → ((_ : ℕ) × (Fin n →₀ ℕ)) →₀ ℤ :=
    Sum.elim (fun ι => finsuppOnFinset T' (Polynomial.C (Ψ ι)))
      (fun t => finsuppOnFinset T' (Polynomial.monomial t.1.1.2 (monomial t.1.2 1) * Rel t.1.1.1))
  have hmemT : ∀ t ∈ subgroupInProof_10, z0 ≤ t.1.1.val ∧ t.1.2 < T' ∧ t.2 ∈ supp t.1 := by
    intro t ht
    simp only [subgroupInProof_10, subalgebraPowerSeries, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, jMemUnivFilter] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2⟩
  have hn : ∀ k, supportNatAbs (col k) ≤ 2 ^ h := by
    rintro (ι | t)
    · exact le_trans (polynomialBound_68 T' _) (hTotalDegreeLeN_2 ι)
    · exact le_trans (polynomialLeSupport T' _ _ _) (idealAbsNorm_16 _ (hmemT t.1 t.2).1)
  let aMembership : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℚ := fun t => ((subalgebraInProof_20 t.1.1).coeff t.1.2).coeff t.2
  let aevalIff_2 : I ⊕ subgroupInProof_10 → ℚ := Sum.elim subIffIdeal (fun t => -aMembership t.1)
  have hcast : ∀ (P : Polynomial (MvPolynomial (Fin n) ℤ)) (i : ℕ) (c : Fin n →₀ ℕ),
      (((P.coeff i).coeff c : ℤ) : ℚ) = ((P.map φ).coeff i).coeff c := by
    intro P i c; simp [φ, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have hPolynomialMvPolynomial_5 : ∀ (i' : ℕ) (s : Fin n →₀ ℕ) (P : Polynomial (MvPolynomial (Fin n) ℤ)),
      (Polynomial.monomial i' (monomial s 1) * P).map φ = Polynomial.monomial i' (monomial s 1) * P.map φ := by
    intro i' s P; simp [φ, Polynomial.map_mul, Polynomial.map_monomial, MvPolynomial.map_monomial]
  have hrel : ∀ x, ∑ k, aevalIff_2 k * ((col k x : ℤ) : ℚ) = 0 := by
    rintro ⟨i, c⟩
    rw [Fintype.sum_sum_type]
    simp only [aevalIff_2, col, Sum.elim_inl, Sum.elim_inr, coeffIdentity_394]
    by_cases hi : i < T'
    · simp only [if_pos hi, hcast, hPolynomialMvPolynomial_5, Polynomial.map_C]
      rw [Finset.sum_coe_sort subgroupInProof_10 (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => -aMembership t *
        ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℚ)) * Polynomial.map φ (Rel t.1.1)).coeff i).coeff c)]
      have hA' : ((∑ j ∈ univFilter_8 (n := n) z0, polynomialMvPolynomial_85 T' supp aMembership j * polynomialMvPolynomial_101 j).coeff i) =
          ((∑ j ∈ univFilter_8 (n := n) z0, subalgebraInProof_20 j * polynomialMvPolynomial_101 j).coeff i) := by
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl; intro j _
        apply coeffIdentity_351; intro k hk
        rw [suppIdentity_29, if_pos (by omega)]
        exact support_sum_monomial_coeff _
      have hE := congrArg (fun p => p.coeff c) (hSubalgebraRelCoeff i hi)
      simp only [Polynomial.coeff_sub, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hE
      rw [← hA', sumMemUnivFilter, polynomialIdentity_182] at hE
      simp only [neg_mul, Finset.sum_neg_distrib]
      simpa [mvPolynomialInProof_1051, polynomialMvPolynomial_101, subgroupInProof_10, sub_eq_add_neg] using hE
    · simp [if_neg hi]
  obtain ⟨w, hw0, hwb, hw⟩ := cardDistinct_5 h col (Sum.inl ι₀) hn ⟨aevalIff_2, by simpa [aevalIff_2] using hInjectiveEqAlgebraMap_2, hrel⟩
  let xIdentity_32 : ((_ : Fin n × ℕ) × (Fin n →₀ ℕ)) → ℤ :=
    fun x => if hx : x ∈ subgroupInProof_10 then w (Sum.inr ⟨x, hx⟩) else 0
  have hXIdentityEqInr : ∀ t : subgroupInProof_10, xIdentity_32 t.1 = w (Sum.inr t) := fun t => by simp [xIdentity_32, t.2]
  have hJImpl : Fintype.card (I ⊕ subgroupInProof_10) ≤ Fintype.card I + n * T' * (D0Impl + ω * T' + 1) ^ n := by
    rw [Fintype.card_sum, Fintype.card_coe]
    apply Nat.add_le_add_left
    simp only [subgroupInProof_10, subalgebraPowerSeries]
    rw [Finset.card_sigma]
    calc ∑ p ∈ univFilter_8 (n := n) z0 ×ˢ Finset.range T', (supp p).card
        ≤ ∑ p ∈ univFilter_8 (n := n) z0 ×ˢ Finset.range T', (D0Impl + ω * T' + 1) ^ n := by
          apply Finset.sum_le_sum; intro p hp
          rw [Finset.mem_product, Finset.mem_range] at hp
          apply supportLeTotalDegree
          exact le_trans (hSubalgebraRelCoeff_2 p.1 p.2) (by have := Nat.mul_le_mul_left ω (le_of_lt hp.2); omega)
      _ = (univFilter_8 (n := n) z0).card * T' * (D0Impl + ω * T' + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
      _ ≤ n * T' * (D0Impl + ω * T' + 1) ^ n := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact le_trans (Finset.card_le_univ _) (by simp)
  have hbound : ∀ k, |w k| ≤ 2 ^ ((Fintype.card I + n * T' * (D0Impl + ω * T' + 1) ^ n) *
      (2 * h + (Fintype.card I + n * T' * (D0Impl + ω * T' + 1) ^ n))) := fun k =>
    le_trans (hwb k) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hJImpl (by omega)))
  refine ⟨fun ι => w (Sum.inl ι), ?_, fun ι => hbound _,
    polynomialMvPolynomial_85 T' supp (fun x => -xIdentity_32 x), ?_, ?_, ?_⟩
  · intro hvImpl; exact hw0 (by simpa using congrFun hvImpl ι₀)
  · intro j i
    rw [suppIdentity_29]
    split_ifs
    · exact monomialLeB _ _ _ (fun s hs => le_trans (le_totalDegree hs) (hSubalgebraRelCoeff_2 j i))
    · simp
  · intro j i mon
    rw [suppIdentity_29]
    split_ifs
    · rw [supportEqCoeff]
      split_ifs
      · rw [abs_neg]
        by_cases hx : (⟨(j, i), mon⟩ : (_ : Fin n × ℕ) × (Fin n →₀ ℕ)) ∈ subgroupInProof_10
        · simp only [xIdentity_32, dif_pos hx]; exact hbound _
        · simp only [xIdentity_32, dif_neg hx, abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, abs_zero]; positivity
  · intro i hi
    ext c
    have hG := hw ⟨i, c⟩
    rw [Fintype.sum_sum_type] at hG
    simp only [col, Sum.elim_inl, Sum.elim_inr, coeffIdentity_394, if_pos hi, ← hXIdentityEqInr] at hG
    rw [Finset.sum_coe_sort subgroupInProof_10 (fun t : (_ : Fin n × ℕ) × (Fin n →₀ ℕ) => xIdentity_32 t *
      ((Polynomial.monomial t.1.2 (monomial t.2 (1 : ℤ)) * Rel t.1.1).coeff i).coeff c)] at hG
    rw [Polynomial.coeff_sub, MvPolynomial.coeff_sub, polynomialIdentity_182, sumMemUnivFilter]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hG

end

end IsogenyEstimates.E.RelAddMonoidAlgebraTheory

namespace IsogenyEstimates.E

theorem relHcard_3 : IsogenyEstimates.E.RelPolynomialCondition_2 := by
  intro n z0 T' ω D0Impl h Rel I _ Ψ hL hω hΨ hTotalDegreeLeN_2 idealAbsNorm_16 hcard
  exact IsogenyEstimates.E.RelAddMonoidAlgebraTheory.relCoeff_2 n z0 T' ω D0Impl h Rel I Ψ hL hω hΨ hTotalDegreeLeN_2 idealAbsNorm_16 hcard

end IsogenyEstimates.E
