module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition4

@[expose] public section

namespace Corollaries

open PowerSeries

private theorem mvPolynomialIdentity_392 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    mvPolynomialInProof_214 D b = ∑ k, MvPolynomial.monomial
      (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) (b k) := by
  unfold mvPolynomialInProof_214
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private theorem coeffIdentity_164 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) :
    (mvPolynomialInProof_214 D b).coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) = b k := by
  rw [mvPolynomialIdentity_392, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
  · simp [MvPolynomial.coeff_monomial]
  · intro k' _ hk'
    rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun h => ?_
    exfalso
    apply hk'
    have h0 : (k'.1 : ℕ) = k.1 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 : (k'.2 : ℕ) = k.2 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem dBound_14 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (mvPolynomialInProof_214 D b).support) (i : Fin 2) : m i ≤ D := by
  classical
  rw [mvPolynomialIdentity_392] at hm
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hk' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hk)
  subst hk'
  have h1 := k.1.is_lt
  have h2 := k.2.is_lt
  fin_cases i <;> simp <;> omega

private theorem degreeOfLeD_2 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (i : Fin 2) : (mvPolynomialInProof_214 D b).degreeOf i ≤ D :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm => dBound_14 D b hm i

private theorem totalDegreeLeMul_9 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (mvPolynomialInProof_214 D b).totalDegree ≤ 2 * D := by
  unfold mvPolynomialInProof_214
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  have h3 := k.1.is_lt
  have h4 := k.2.is_lt
  omega

private theorem valueNeZero_510 {D : ℕ} {b : Fin (D + 1) × Fin (D + 1) → ℚ} (hb : b ≠ 0) :
    mvPolynomialInProof_214 D b ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
  intro h
  apply hk
  rw [← coeffIdentity_164 D b k, h]
  simp

private theorem hIdentity_12 {D : ℕ} {H : MvPolynomial (Fin 2) ℚ}
    (hH : ∀ i, H.degreeOf i ≤ D) : ∃ b, H = mvPolynomialInProof_214 D b := by
  refine ⟨fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)), ?_⟩
  ext m
  have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext i
    fin_cases i <;> simp
  by_cases h : m 0 ≤ D ∧ m 1 ≤ D
  · have := coeffIdentity_164 D
      (fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)))
      (⟨m 0, by omega⟩, ⟨m 1, by omega⟩)
    rw [hm]
    exact this.symm
  · have h1 : m ∉ H.support := fun hs => h ⟨(MvPolynomial.monomial_le_degreeOf 0 hs).trans (hH 0),
      (MvPolynomial.monomial_le_degreeOf 1 hs).trans (hH 1)⟩
    have h2 : m ∉ (mvPolynomialInProof_214 D fun k =>
        H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ))).support := fun hs =>
      h ⟨dBound_14 D _ hs 0, dBound_14 D _ hs 1⟩
    rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

private theorem degreeOfIdentity_2 {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) : (f * g).degreeOf 0 = f.degreeOf 0 + g.degreeOf 0 := by
  rw [← MvPolynomial.natDegree_finSuccEquiv, ← MvPolynomial.natDegree_finSuccEquiv,
    ← MvPolynomial.natDegree_finSuccEquiv, map_mul, Polynomial.natDegree_mul]
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hf
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hg

private theorem degreeOfIdentity {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (i : Fin 2) :
    (f * g).degreeOf i = f.degreeOf i + g.degreeOf i := by
  fin_cases i
  · exact degreeOfIdentity_2 hf hg
  · have hr : ∀ q : MvPolynomial (Fin 2) K,
        q.degreeOf 1 = (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q).degreeOf 0 := by
      intro q
      have := MvPolynomial.degreeOf_rename_of_injective (p := q)
        (Equiv.swap (0 : Fin 2) 1).injective 1
      rw [Equiv.swap_apply_right] at this
      exact this.symm
    have hinj := MvPolynomial.rename_injective (R := K) _ (Equiv.swap (0 : Fin 2) 1).injective
    simp only [Fin.mk_one, Fin.isValue]
    rw [hr, hr f, hr g, map_mul]
    exact degreeOfIdentity_2 ((map_ne_zero_iff _ hinj).mpr hf) ((map_ne_zero_iff _ hinj).mpr hg)

private theorem degreeOfBound {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hfg : f ∣ g) (hg : g ≠ 0) (i : Fin 2) : f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨t, rfl⟩ := hfg
  rw [degreeOfIdentity (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

private theorem mvPolynomialLeDegreeOf {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial.map f q).degreeOf i ≤ q.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem mvPolynomialLeTotalDegree {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) : (MvPolynomial.map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem totalDegreePos_4 {K : Type} [Field K] {q : MvPolynomial (Fin 2) K}
    (hq : Irreducible q) : 0 < q.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  apply hq.not_isUnit
  rw [h0]
  have hc : q.coeff 0 ≠ 0 := by
    intro hc
    rw [hc, map_zero] at h0
    exact hq.ne_zero h0
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private theorem fNeMvPolynomial_2 {K : Type} [Field K] (B : MvPolynomial (Fin 2) K) :
    ∀ F : MvPolynomial (Fin 2) K, F ≠ 0 →
      ∃ G H : MvPolynomial (Fin 2) K, ∃ n : ℕ, F = G * H ∧ G ∣ B ^ n ∧ IsRelPrime H B := by
  intro F
  induction hN : F.totalDegree using Nat.strong_induction_on generalizing F with
  | _ N ih =>
  intro hF
  by_cases hrel : IsRelPrime F B
  · exact ⟨1, F, 0, (one_mul F).symm, by simp, hrel⟩
  · obtain ⟨d, hHcoordEachIdentity, hdB, hdu⟩ : ∃ d, d ∣ F ∧ d ∣ B ∧ ¬ IsUnit d := by
      by_contra hNeInProof
      apply hrel
      intro d hHcoordEachIdentity hdB
      by_contra hdu
      exact hNeInProof ⟨d, hHcoordEachIdentity, hdB, hdu⟩
    have hd0Impl : d ≠ 0 := by
      rintro rfl
      exact hF (zero_dvd_iff.mp hHcoordEachIdentity)
    obtain ⟨q, hq, hNatDegreeStrictBound⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd0Impl
    obtain ⟨F', rfl⟩ := hNatDegreeStrictBound.trans hHcoordEachIdentity
    have hF' : F' ≠ 0 := right_ne_zero_of_mul hF
    have hdegImpl := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hF'
    have hpos := totalDegreePos_4 hq
    obtain ⟨G, H, n, hGH, branchInProof_26, independentInProof_2⟩ := ih F'.totalDegree (by omega) F' rfl hF'
    refine ⟨q * G, H, n + 1, by rw [hGH, mul_assoc], ?_, independentInProof_2⟩
    rw [pow_succ']
    exact mul_dvd_mul (hNatDegreeStrictBound.trans hdB) branchInProof_26

private theorem powDvdH_2 {K : Type} [Field K] {g h : K⟦X⟧} {M N c : ℕ}
    (hgh : (X : K⟦X⟧) ^ M ∣ g * h) (hg : g ≠ 0) (hc : order g ≤ c) (hNM : N + c ≤ M) :
    (X : K⟦X⟧) ^ N ∣ h := by
  by_cases hh : h = 0
  · rw [hh]
    exact dvd_zero _
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  apply coeff_of_lt_order
  have h1 : (M : ℕ∞) ≤ order (g * h) := nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hgh)
  rw [order_mul] at h1
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hg)
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hh)
  rw [← ha, ← he] at h1
  rw [← ha] at hc
  rw [← he]
  have h2 : M ≤ a + e := by exact_mod_cast h1
  have h3 : a ≤ c := by exact_mod_cast hc
  exact_mod_cast (by omega : m < e)

private theorem mvPolynomialNeOrder {K : Type} [Field K] {v : Fin 2 → K⟦X⟧}
    (hvImpl : ∀ (A : MvPolynomial (Fin 2) K) (δ : ℕ), Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
      (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval v A → MvPolynomial.aeval v A = 0)
    {B' : MvPolynomial (Fin 2) K} (hB' : B' ≠ 0) {δ₀ : ℕ} (hδ₀ : ∀ i, B'.degreeOf i ≤ δ₀) (n : ℕ) :
    ∀ R : MvPolynomial (Fin 2) K, R ∣ B' ^ n → MvPolynomial.aeval v R ≠ 0 →
      order (MvPolynomial.aeval v R) ≤ (60 * δ₀ * R.totalDegree : ℕ) := by
  intro R
  induction hN : R.totalDegree using Nat.strong_induction_on generalizing R with
  | _ N ih =>
  intro hAlgebraMapMemO hR
  have hR0Impl : R ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  by_cases hu : IsUnit R
  · have hcu := PowerSeries.isUnit_iff_constantCoeff.mp (hu.map (MvPolynomial.aeval v))
    have h0 : order (MvPolynomial.aeval v R) = 0 := by
      by_contra hNeInProof
      exact hcu.ne_zero (order_ne_zero_iff_constCoeff_eq_zero.mp hNeInProof)
    rw [h0]
    exact bot_le
  · obtain ⟨q, hq, s, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hR0Impl
    have hs0 : s ≠ 0 := right_ne_zero_of_mul hR0Impl
    rw [map_mul] at hR ⊢
    have hMvPolynomialNeLeftNeZeroOfMul : MvPolynomial.aeval v q ≠ 0 := left_ne_zero_of_mul hR
    have hMvPolynomialNeRightNeZeroOfMul_3 : MvPolynomial.aeval v s ≠ 0 := right_ne_zero_of_mul hR
    have hdegImpl := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hs0
    have hpos := totalDegreePos_4 hq
    have coeffInProof_55 : q ∣ B' :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_of_dvd_pow
        (dvd_of_mul_right_dvd hAlgebraMapMemO)
    have hPolynomialIntegral : ∀ i, q.degreeOf i ≤ δ₀ := fun i => (degreeOfBound coeffInProof_55 hB' i).trans (hδ₀ i)
    have hδ : ∀ i, q.degreeOf i ≤ max (q.degreeOf 0) (q.degreeOf 1) := by
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hMaxEqMaxLe_8 : max (q.degreeOf 0) (q.degreeOf 1) ≤ δ₀ := max_le (hPolynomialIntegral 0) (hPolynomialIntegral 1)
    have hOneIdentity_18 : max (q.degreeOf 0) (q.degreeOf 1) ≤ q.totalDegree :=
      max_le (MvPolynomial.degreeOf_le_totalDegree q 0) (MvPolynomial.degreeOf_le_totalDegree q 1)
    have hOrderBound_2 : order (MvPolynomial.aeval v q) ≤
        (60 * max (q.degreeOf 0) (q.degreeOf 1) ^ 2 : ℕ) := by
      by_contra hlt
      rw [not_le] at hlt
      apply hMvPolynomialNeLeftNeZeroOfMul
      apply hvImpl q _ hq hδ
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      apply coeff_of_lt_order
      exact lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp hm) hlt
    have hords := ih s.totalDegree (by omega) s rfl (dvd_of_mul_left_dvd hAlgebraMapMemO) hMvPolynomialNeRightNeZeroOfMul_3
    rw [order_mul]
    refine (add_le_add hOrderBound_2 hords).trans ?_
    rw [← Nat.cast_add, Nat.cast_le, ← hN, hdegImpl]
    have hsq : max (q.degreeOf 0) (q.degreeOf 1) ^ 2 ≤ δ₀ * q.totalDegree := by
      rw [sq]
      exact Nat.mul_le_mul hMaxEqMaxLe_8 hOneIdentity_18
    nlinarith

private theorem uNeZero_4 {K : Type} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    {j₀ : ℤ} {u : K} (h : CorollariesCondition_14 p j₀ u) : u ≠ 0 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rintro rfl
  obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := h
  · have h1 : ((a : K) + b * θ) ^ 4 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b * θ) * h2 + (b : K) ^ 2 * hθ
  · have h1 : ((a : K) + b * θ) ^ 6 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 - a * b + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b - b * θ) * h2 + (b : K) ^ 2 * hθ

private theorem powerSeriesEqMvPolynomial_4 {E L : Type} [Field E] [CharZero E] [Field L] [CharZero L]
    (ι : E →+* L) (v : Fin 2 → E⟦X⟧) (Q : MvPolynomial (Fin 2) ℚ) :
    PowerSeries.map ι (MvPolynomial.aeval v Q) =
      MvPolynomial.aeval (fun i => PowerSeries.map ι (v i)) Q := by
  have h : (PowerSeries.map ι).comp (algebraMap ℚ E⟦X⟧) = algebraMap ℚ L⟦X⟧ := Subsingleton.elim _ _
  induction Q using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact RingHom.congr_fun h q
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private theorem powerSeriesIdentity_79 {E L : Type} [Field E] [Field L] (ι : E →+* L) (j₀ : ℤ) (φ : E⟦X⟧) :
    (fun i => PowerSeries.map ι (![C (j₀ : E) + X, C (j₀ : E) + φ] i)) =
      ![C (j₀ : L) + X, C (j₀ : L) + PowerSeries.map ι φ] := by
  funext i
  fin_cases i <;> simp

private theorem mvPolynomialNeZero_64 (hcoefImpl : PolynomialNatDegreeCondition_3) (degreeOfInProof_3 : MvPolynomialPrimeCondition_3)
    {p : ℕ} (hp : p.Prime) (hPBound : 5 ≤ p) {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728)
    {E : Type} [Field E] [CharZero E] (w : E) (hw : w ≠ 0) (xIdentity_15 : E →+* ℂ)
    (hmcImpl : CorollariesCondition_14 p j₀ (xIdentity_15 w))
    {K : Type} [Field K] [CharZero K] (hMap_305 : E →+* K) {φ : K⟦X⟧} (lmulCharpoly_4 : PowerSeriesCoeffCondition (j₀ : K) (hMap_305 w) φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  obtain ⟨P, -, hP⟩ := hcoefImpl j₀ hj
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E⟦X⟧, ∀ n, coeff n ψ =
      Polynomial.aeval w (P n) / ((6 * (3 * n + 1).factorial : ℕ) : E) ^ (100 * n) :=
    ⟨PowerSeries.mk _, fun n => coeff_mk _ _⟩
  have hcoe : ∀ (L : Type) [Field L] [CharZero L] (ι : E →+* L) (n : ℕ),
      coeff n (PowerSeries.map ι ψ) =
        Polynomial.aeval (ι w) (P n) / ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) := by
    intro L _ _ ι n
    rw [coeff_map, hψ, map_div₀, map_pow, map_natCast]
    congr 1
    exact (Polynomial.aeval_algHom_apply ι.toIntAlgHom w (P n)).symm
  have hNeInProof : ∀ (L : Type) [Field L] [CharZero L] (n : ℕ),
      ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) ≠ 0 :=
    fun L _ _ n => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))
  have hmapImpl : PowerSeries.map hMap_305 ψ = φ := by
    have hc := (hP K (hMap_305 w) φ ((map_ne_zero hMap_305).mpr hw)).mp lmulCharpoly_4
    ext n
    rw [hcoe K hMap_305 n, div_eq_iff (hNeInProof K n), ← hc n, mul_comm]
  have hXIdentityEqBy : PowerSeriesCoeffCondition ((j₀ : ℤ) : ℂ) (xIdentity_15 w) (PowerSeries.map xIdentity_15 ψ) := by
    refine (hP ℂ (xIdentity_15 w) _ ((map_ne_zero xIdentity_15).mpr hw)).mpr fun n => ?_
    rw [hcoe ℂ xIdentity_15 n, mul_div_cancel₀ _ (hNeInProof ℂ n)]
  intro h0
  have hE : MvPolynomial.aeval ![C (j₀ : E) + X, C (j₀ : E) + ψ] Q = 0 := by
    apply PowerSeries.map_injective hMap_305 hMap_305.injective
    rw [map_zero, powerSeriesEqMvPolynomial_4, powerSeriesIdentity_79, hmapImpl, h0]
  have hC := congrArg (PowerSeries.map xIdentity_15) hE
  rw [powerSeriesEqMvPolynomial_4, powerSeriesIdentity_79, map_zero] at hC
  have hQc : MvPolynomial.map (algebraMap ℚ ℂ) Q ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne hQ
  apply degreeOfInProof_3 p j₀ (xIdentity_15 w) (PowerSeries.map xIdentity_15 ψ) (MvPolynomial.map (algebraMap ℚ ℂ) Q) hp hPBound hmcImpl
    hXIdentityEqBy hQc ((mvPolynomialLeDegreeOf _ Q 1).trans hQp)
  rw [MvPolynomial.aeval_map_algebraMap]
  exact hC

private theorem mvPolynomialNeZero_62 (hcoefImpl : PolynomialNatDegreeCondition_3) (degreeOfInProof_3 : MvPolynomialPrimeCondition_3)
    {p : ℕ} (hp : p.Prime) (hPBound : 5 ≤ p) {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {u : K}
    {φ : K⟦X⟧} (hm : CorollariesCondition_14 p j₀ u) (lmulCharpoly_4 : PowerSeriesCoeffCondition (j₀ : K) u φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  have hu := uNeZero_4 hp hm
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hua⟩ | ⟨rfl, hθ, hab, hua⟩⟩ := hm
  · have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg x]
    have : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    let hMap_305 : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let xIdentity_15 : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) Complex.I (by simp)
    let w : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 4 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 2
    have complexInProof_8 : hMap_305 w = u := by
      simp only [w, hMap_305, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← complexInProof_8, h, map_zero]
    refine mvPolynomialNeZero_64 hcoefImpl degreeOfInProof_3 hp hPBound (Or.inr rfl) w hw xIdentity_15 ?_ hMap_305
      (complexInProof_8 ▸ lmulCharpoly_4) hQ hQp
    refine ⟨a, b, Complex.I, Or.inl ⟨rfl, by simp, hab, ?_⟩⟩
    simp only [w, xIdentity_15, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp
  · have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg (2 * x + 1)]
    have : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
      have h3 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
      refine ⟨Complex.exp (2 * Real.pi * Complex.I / 3), ?_⟩
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h3
      linear_combination h3
    let hMap_305 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let xIdentity_15 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) ω (by simpa using hω)
    let w : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 6 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 3
    have complexInProof_8 : hMap_305 w = u := by
      simp only [w, hMap_305, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← complexInProof_8, h, map_zero]
    refine mvPolynomialNeZero_64 hcoefImpl degreeOfInProof_3 hp hPBound (Or.inl rfl) w hw xIdentity_15 ?_ hMap_305
      (complexInProof_8 ▸ lmulCharpoly_4) hQ hQp
    refine ⟨a, b, ω, Or.inr ⟨rfl, hω, hab, ?_⟩⟩
    simp only [w, xIdentity_15, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp

private def corollariesInProof_482 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem powBoundInProof_1425 (k : ℕ) (hk : 5 ≤ k) : 2 * 10 ^ 8 ≤ corollariesInProof_482 k := by
  unfold corollariesInProof_482
  have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 2 * 10 ^ 8 ≤ 2 ^ 2 ^ 5 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private theorem powLeP_4 {p : ℕ} (hp : corollariesInProof_4 ≤ p) : 2 * 10 ^ 8 ≤ p := by
  have h : corollariesInProof_4 = corollariesInProof_482 160 := rfl
  rw [h] at hp
  have := powBoundInProof_1425 160 (by norm_num)
  omega

theorem hcoefHmult : MvPolynomialPrimeCondition_14 := by
  intro hcoefImpl degreeOfInProof_3 hmult pairInProof_27 hmat p B hp hpc hB hAevalEqMulLeMulRight_2
  have hPBound_5 := powLeP_4 hpc
  obtain ⟨A, -, hA⟩ := hmat hcoefImpl pairInProof_27 p (2 * 10 ^ 8) (8 * 10 ^ 15) hp hpc (by norm_num)
    (by norm_num)
  obtain ⟨b, hb0Impl, hMem_21⟩ : ∃ b : Fin (2 * 10 ^ 8 + 1) × Fin (2 * 10 ^ 8 + 1) → ℚ,
      b ≠ 0 ∧ Matrix.mulVec (A.map (Int.cast : ℤ → ℚ)) b = 0 := by
    have hkerImpl := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (A.map (Int.cast : ℤ → ℚ)).mulVecLin) (by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
        simp only [Fintype.card_prod, Fintype.card_fin]
        norm_num)
    obtain ⟨b, hb, hb0Impl⟩ := (Submodule.ne_bot_iff _).mp hkerImpl
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb
    exact ⟨b, hb0Impl, hb⟩
  have hF0 := valueNeZero_510 hb0Impl
  have hDegreeOf := (hA b).mp hMem_21
  obtain ⟨G, H, n, hDegreeOf_2, branchInProof_26, independentInProof_2⟩ :=
    fNeMvPolynomial_2 B (mvPolynomialInProof_214 (2 * 10 ^ 8) b) hF0
  have hG0Impl : G ≠ 0 := left_ne_zero_of_mul (hDegreeOf_2 ▸ hF0)
  have errInProof_15 : G ∣ mvPolynomialInProof_214 (2 * 10 ^ 8) b := ⟨H, hDegreeOf_2⟩
  have hunitInProof_7 : H ∣ mvPolynomialInProof_214 (2 * 10 ^ 8) b := ⟨G, by rw [hDegreeOf_2, mul_comm]⟩
  obtain ⟨b', hb'⟩ := hIdentity_12 fun i =>
    (degreeOfBound hunitInProof_7 hF0 i).trans (degreeOfLeD_2 _ b i)
  refine ⟨b', ?_, hb' ▸ independentInProof_2⟩
  rw [← hb']
  intro K _ _ j₀ u φ hm lmulCharpoly_4
  have tagInProof_11 := hDegreeOf K j₀ u φ hm lmulCharpoly_4
  rw [hDegreeOf_2, map_mul] at tagInProof_11
  have inlInProof_58 : G.degreeOf 1 ≤ p :=
    ((degreeOfBound errInProof_15 hF0 1).trans (degreeOfLeD_2 _ b 1)).trans hPBound_5
  have hGK := mvPolynomialNeZero_62 hcoefImpl degreeOfInProof_3 hp (by omega) hm lmulCharpoly_4 hG0Impl inlInProof_58
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, ⟨h, -⟩ | ⟨h, -⟩⟩ := hm
    · exact Or.inr h
    · exact Or.inl h
  have hu := uNeZero_4 hp hm
  have hB' : MvPolynomial.map (algebraMap ℚ K) B ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ K).injective).ne hB
  have hMvPolynomialAeval_2 : MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ]
      (MvPolynomial.map (algebraMap ℚ K) G) ≠ 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hGK
  have hordImpl := mvPolynomialNeOrder (fun A δ hA hδ => hmult K j₀ u φ A δ hj hu lmulCharpoly_4 hA hδ) hB'
    (δ₀ := 10 ^ 5) (fun i => ((mvPolynomialLeDegreeOf _ B i).trans (hAevalEqMulLeMulRight_2 i).le)) n
    (MvPolynomial.map (algebraMap ℚ K) G)
    (by rw [← map_pow]; exact map_dvd _ branchInProof_26) hMvPolynomialAeval_2
  rw [MvPolynomial.aeval_map_algebraMap] at hordImpl
  have coeffInProof_52 : (MvPolynomial.map (algebraMap ℚ K) G).totalDegree ≤ 2 * (2 * 10 ^ 8) :=
    ((mvPolynomialLeTotalDegree _ G).trans (MvPolynomial.totalDegree_le_of_dvd_of_isDomain errInProof_15 hF0)).trans
      (totalDegreeLeMul_9 _ b)
  refine powDvdH_2 tagInProof_11 hGK (hordImpl.trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_left _ coeffInProof_52))) ?_
  norm_num

end Corollaries
