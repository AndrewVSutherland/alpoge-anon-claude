module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_11
open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def finsuppEquivFunOnFinite {ι : Type} [Fintype ι] {k : ℕ} (α : ι → Fin k) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (α l : ℕ)

private lemma injectiveInProof_127 {ι : Type} [Fintype ι] {k : ℕ} :
    Function.Injective (finsuppEquivFunOnFinite (ι := ι) (k := k)) := by
  intro α β h
  funext l
  exact Fin.ext (by simpa [finsuppEquivFunOnFinite] using congrArg (fun s : ι →₀ ℕ => s l) h)

private lemma aevalEqProd_10 {F ι : Type} [Field F] [Fintype ι] (y : ι → MvPolynomial ι F)
    {k : ℕ} (α : ι → Fin k) :
    aeval y (monomial (finsuppEquivFunOnFinite α) (1 : F)) = ∏ l, y l ^ (α l : ℕ) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppEquivFunOnFinite]

private lemma constantCoeffMemIdeal {F ι : Type} [Field F] (y : ι → MvPolynomial ι F) {m : ℕ}
    (hm : 1 ≤ m) (hy : ∀ l, (y l).IsHomogeneous m) {a : MvPolynomial ι F}
    (ha : a ∈ Algebra.adjoin F (Set.range y)) :
    a - C (constantCoeff a) ∈ Ideal.span (Set.range y) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h0 : constantCoeff (y l) = 0 := by
      rw [constantCoeff_eq]
      exact (hy l).coeff_eq_zero (fun h => by simp at h; omega)
    simpa [h0] using Ideal.subset_span (Set.mem_range_self l)
  | algebraMap r => simp [algebraMap_eq]
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 1
    simp only [map_add]
    ring
  | mul x z _ _ hx hz =>
    convert add_mem (Ideal.mul_mem_right z _ hx) (Ideal.mul_mem_left _ (C (constantCoeff x)) hz) using 1
    simp only [map_mul]
    ring

private lemma pNeNatDegree_7 {F ι : Type} [Field F] [Fintype ι] (y : ι → MvPolynomial ι F) {m : ℕ}
    (hy : ∀ l, (y l).IsHomogeneous m) (hind : AlgebraicIndependent F y) (b : ι) :
    ∃ P : Polynomial (Algebra.adjoin F (Set.range y)), P ≠ 0 ∧
      P.natDegree < (Fintype.card ι * m + 1) ^ Fintype.card ι ∧
      Polynomial.aeval (X b : MvPolynomial ι F) P = 0 := by
  classical
  set n := Fintype.card ι with hn
  set D := (n * m + 1) ^ n with hD
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨b⟩
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  set T := D - 1 + n * (D * m) with hT
  let v : Fin D × (ι → Fin (D + 1)) → MvPolynomial ι F :=
    fun k => (∏ l, y l ^ (k.2 l : ℕ)) * X b ^ (k.1 : ℕ)
  have hTotalDegreeEqBy_5 : ∀ k, (v k).totalDegree ≤ T := by
    intro k
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have h1 : (∏ l, y l ^ (k.2 l : ℕ)).totalDegree ≤ n * (D * m) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ l, (y l ^ (k.2 l : ℕ)).totalDegree ≤ ∑ _l : ι, D * m := by
            refine Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans ?_
            exact Nat.mul_le_mul (by omega) (hy l).totalDegree_le
        _ = n * (D * m) := by simp [hn]
    have h2 : (k.1 : ℕ) ≤ D - 1 := by omega
    omega
  let φ : MvPolynomial ι F →ₗ[F] ((ι → Fin (T + 1)) → F) := LinearMap.pi fun t => lcoeff F (finsuppEquivFunOnFinite t)
  have hcard : Module.finrank F ((ι → Fin (T + 1)) → F) < Fintype.card (Fin D × (ι → Fin (D + 1))) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← hn]
    have coefficientNormInProof : T + 1 = D * (n * m + 1) := by
      have : T + 1 = D + n * (D * m) := by omega
      rw [this]; ring
    rw [coefficientNormInProof, mul_pow, ← hD]
    calc D ^ n * D = D * D ^ n := mul_comm _ _
      _ < D * (D + 1) ^ n := mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by omega)) (by omega)
  have hDepPos_3 : ¬ LinearIndependent F (φ ∘ v) := fun h => (h.fintype_card_le_finrank).not_gt hcard
  obtain ⟨g, hg, mvPolynomialInProof, hk0Impl⟩ := Fintype.not_linearIndependent_iff.1 hDepPos_3
  have hQ : ∑ k, g k • v k = 0 := by
    have hφ : φ (∑ k, g k • v k) = 0 := by simpa [map_sum] using hg
    suffices h : ∀ s, (∑ k, g k • v k).coeff s = 0 by ext s; rw [h]; simp
    intro s
    by_cases hs : ∀ l, s l ≤ T
    · have := congrFun hφ (fun l => ⟨s l, by have := hs l; omega⟩)
      have constantZeroNumberField : finsuppEquivFunOnFinite (fun l => (⟨s l, by have := hs l; omega⟩ : Fin (T + 1))) = s := by
        ext l; simp [finsuppEquivFunOnFinite]
      simpa [φ, constantZeroNumberField] using this
    · push_neg at hs
      obtain ⟨l, hl⟩ := hs
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [coeff_smul, coeff_eq_zero_of_totalDegree_lt
        ((hTotalDegreeEqBy_5 k).trans_lt (hl.trans_le (Finsupp.le_degree l s))), smul_zero]
  let q : Fin D → MvPolynomial ι F :=
    fun i => ∑ α : ι → Fin (D + 1), g (i, α) • monomial (finsuppEquivFunOnFinite α) (1 : F)
  let P : Polynomial (Algebra.adjoin F (Set.range y)) :=
    ∑ i : Fin D, Polynomial.monomial (i : ℕ) (hind.aevalEquiv (q i))
  have hcoeff : P.coeff mvPolynomialInProof.1 = hind.aevalEquiv (q mvPolynomialInProof.1) := by
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj]
    simp
  have hq0Impl : q mvPolynomialInProof.1 ≠ 0 := by
    intro h
    have := congrArg (fun p : MvPolynomial ι F => p.coeff (finsuppEquivFunOnFinite mvPolynomialInProof.2)) h
    simp only [q, coeff_sum, coeff_smul, coeff_monomial, injectiveInProof_127.eq_iff] at this
    simp at this
    exact hk0Impl this
  refine ⟨P, fun h => hq0Impl ?_, ?_, ?_⟩
  · have := hcoeff
    rw [h, Polynomial.coeff_zero] at this
    exact hind.aevalEquiv.injective (by rw [← this, map_zero])
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := D - 1) _ _ fun i _ =>
      (Polynomial.natDegree_monomial_le _).trans (by have := i.isLt; omega)) (by omega)
  · have htermImpl : ∀ i : Fin D, Polynomial.aeval (X b : MvPolynomial ι F)
        (Polynomial.monomial (i : ℕ) (hind.aevalEquiv (q i))) = ∑ α : ι → Fin (D + 1), g (i, α) • v (i, α) := by
      intro i
      rw [Polynomial.aeval_monomial, AlgebraicIndependent.algebraMap_aevalEquiv]
      simp only [q, map_sum, map_smul, aevalEqProd_10, Finset.sum_mul, smul_mul_assoc, v]
    rw [map_sum, Finset.sum_congr rfl fun i _ => htermImpl i,
      ← Fintype.sum_prod_type' (f := fun i α => g (i, α) • v (i, α))]
    exact hQ

private lemma minpolyMemIdeal {F ι : Type} [Field F] (y : ι → MvPolynomial ι F) {m : ℕ}
    (hm : 1 ≤ m) (hy : ∀ l, (y l).IsHomogeneous m) (b : ι)
    (hint : IsIntegral (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F)) :
    X b ^ (minpoly (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F)).natDegree ∈
      Ideal.span (Set.range y) := by
  classical
  set p := minpoly (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F) with hp
  set d := p.natDegree with hd
  let c : ℕ → MvPolynomial ι F := fun i => ((p.coeff i : Algebra.adjoin F (Set.range y)) : MvPolynomial ι F)
  have hJImpl : (Ideal.span (Set.range y)).IsHomogeneous (homogeneousSubmodule ι F) :=
    Ideal.homogeneous_span _ _ (by
      rintro _ ⟨l, rfl⟩
      exact ⟨m, (mem_homogeneousSubmodule m _).2 (hy l)⟩)
  have hsum : ∑ i ∈ Finset.range (d + 1), c i * X b ^ i = 0 := by
    have := minpoly.aeval (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F)
    rw [Polynomial.aeval_eq_sum_range] at this
    simpa [c, Algebra.smul_def] using this
  have hcd : (C (constantCoeff (c d)) : MvPolynomial ι F) = 1 := by
    have hmonImpl : p.Monic := minpoly.monic hint
    simp [c, hd, hmonImpl.coeff_natDegree, hmonImpl.leadingCoeff]
  have hsplit : ∀ i, homogeneousComponent d (c i * X b ^ i) =
      (if d = i then C (constantCoeff (c i)) * X b ^ i else 0) +
        homogeneousComponent d ((c i - C (constantCoeff (c i))) * X b ^ i) := by
    intro i
    rw [← homogeneousComponent_of_mem (m := d)
      ((mem_homogeneousSubmodule i _).2 (isHomogeneous_C_mul_X_pow _ _ _)), ← map_add]
    congr 1
    ring
  have hX : X b ^ d + ∑ i ∈ Finset.range (d + 1),
      homogeneousComponent d ((c i - C (constantCoeff (c i))) * X b ^ i) = 0 := by
    have h0 := congrArg (homogeneousComponent d) hsum
    rw [map_zero, map_sum, Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib] at h0
    simpa [hcd] using h0
  rw [eq_neg_of_add_eq_zero_left hX]
  exact neg_mem (Ideal.sum_mem _ fun i _ => homogeneousComponent_mem_of_mem hJImpl
    (Ideal.mul_mem_right _ _ (constantCoeffMemIdeal y hm hy (p.coeff i).2)) d)

theorem oneLeCard_7 {F ι : Type} [Field F] [Fintype ι] (y : ι → MvPolynomial ι F) {m : ℕ}
    (hm : 1 ≤ m) (hy : ∀ l, (y l).IsHomogeneous m) (hind : AlgebraicIndependent F y) (b : ι)
    (hint : IsIntegral (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F)) :
    ∃ N, 1 ≤ N ∧ N ≤ (Fintype.card ι * m + 1) ^ Fintype.card ι ∧ X b ^ N ∈ Ideal.span (Set.range y) := by
  classical
  obtain ⟨P, hP0, hPdeg, hP⟩ := pNeNatDegree_7 y hy hind b
  haveI : UniqueFactorizationMonoid (Algebra.adjoin F (Set.range y)) :=
    hind.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hP
  have hle := Polynomial.natDegree_le_of_dvd hdvd hP0
  exact ⟨_, minpoly.natDegree_pos hint, by omega, minpolyMemIdeal y hm hy b hint⟩

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_11
