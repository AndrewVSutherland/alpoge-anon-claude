module
public import P.EffectiveHeightBounds.WittMinpolySplitting.ArithmeticAbelianHeightsCondition
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MonomialOrder

variable {σ : Type*}

private def CoeffCondition_35 {R J : Type*} [CommSemiring R] (d : J → σ →₀ ℕ)
    (r : MvPolynomial σ R) : Prop :=
  ∀ c j, d j ≤ c → r.coeff c = 0

private lemma CoeffCondition_35.intermediateFieldGt {R J : Type*} [CommRing R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : CoeffCondition_35 d a) (hb : CoeffCondition_35 d b) :
    CoeffCondition_35 d (a - b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma CoeffCondition_35.add {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : CoeffCondition_35 d a) (hb : CoeffCondition_35 d b) :
    CoeffCondition_35 d (a + b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma CoeffCondition_35.smul {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : CoeffCondition_35 d a) (c : R) :
    CoeffCondition_35 d (c • a) := fun e j h => by simp [ha e j h]

private lemma CoeffCondition_35.map {R S J : Type*} [CommSemiring R] [CommSemiring S]
    {d : J → σ →₀ ℕ} {a : MvPolynomial σ R} (ha : CoeffCondition_35 d a) (φ : R →+* S) :
    CoeffCondition_35 d (MvPolynomial.map φ a) := fun e j h => by simp [coeff_map, ha e j h]

private lemma coeffConditionMonomial {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {n : σ →₀ ℕ} (hn : ∀ j, ¬ d j ≤ n) (c : R) : CoeffCondition_35 d (monomial n c) := by
  classical
  intro e j h
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd h (hn j)

private lemma CoeffCondition_35.cBound_24 {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : CoeffCondition_35 d a) {c : σ →₀ ℕ} (hc : c ∈ a.support) (j : J) :
    ¬ d j ≤ c := fun h => (mem_support_iff.1 hc) (ha c j h)

private lemma mvPolynomialEqDegree_3 {R J : Type*} [CommRing R] [Fintype J]
    (m : MonomialOrder σ) {g : J → MvPolynomial σ R} (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (f : MvPolynomial σ R) :
    ∃ q : J → MvPolynomial σ R, ∃ r, f = ∑ j, q j * g j + r ∧
      (∀ j, m.degree (g j * q j) ≼[m] m.degree f) ∧
        CoeffCondition_35 (fun j => m.degree (g j)) r := by
  classical
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hg f
  refine ⟨fun j => q j, r, ?_, hq, fun c j h => ?_⟩
  · rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [smul_eq_mul]
  · by_contra hc
    exact hr c (mem_support_iff.2 hc) j h

private lemma rEqZero_13 {R K J κ : Type*} [CommRing R] [Field K] [Finite J]
    (φ : R →+* K) (m : MonomialOrder σ) (G : κ → MvPolynomial σ R)
    (g : J → MvPolynomial σ R) (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (hgIImpl : ∀ j, g j ∈ Ideal.span (Set.range G))
    (hR : ∀ v ∈ Ideal.span (Set.range G), CoeffCondition_35 (fun j => m.degree (g j)) v → v = 0)
    {r : MvPolynomial σ K} (hr : r ∈ Ideal.span (Set.range fun k => map φ (G k)))
    (hred : CoeffCondition_35 (fun j => m.degree (g j)) r) : r = 0 := by
  classical
  have := Fintype.ofFinite J
  set d : J → σ →₀ ℕ := fun j => m.degree (g j) with hd
  have hdivImpl : ∀ n : σ →₀ ℕ, ∃ s : MvPolynomial σ R,
      monomial n 1 - s ∈ Ideal.span (Set.range G) ∧ CoeffCondition_35 d s := by
    intro n
    obtain ⟨q, s, hf, -, hs⟩ := mvPolynomialEqDegree_3 m hg (monomial n (1 : R))
    refine ⟨s, ?_, hs⟩
    rw [hf, add_sub_cancel_right]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hgIImpl j)
  choose s hsIImpl hSMemR using hdivImpl
  have hMonomialIdentity_4 : ∀ n, (∀ j, ¬ d j ≤ n) → s n = monomial n 1 := by
    intro n hn
    have h0 := hR _ (hsIImpl n) ((coeffConditionMonomial hn 1).intermediateFieldGt (hSMemR n))
    exact (sub_eq_zero.1 h0).symm
  let T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R := (basisMonomials σ R).constr R s
  let π : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
    (basisMonomials σ K).constr K fun n => map φ (s n)
  have hT : ∀ n c, T (monomial n c) = c • s n := by
    intro n c
    have : monomial n c = c • (basisMonomials σ R n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have hπ : ∀ n c, π (monomial n c) = c • map φ (s n) := by
    intro n c
    have : monomial n c = c • (basisMonomials σ K n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have numberFieldHouse_2 : ∀ v, π (map φ v) = map φ (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [map_monomial, hπ, hT, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have hCoeffConditionEqBy_9 : ∀ v, CoeffCondition_35 d (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [hT]; exact (hSMemR n).smul c
    | add a b ha hb => rw [map_add]; exact ha.add hb
  have hTsub : ∀ v, v - T v ∈ Ideal.span (Set.range G) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c - T (monomial n c) = C c * (monomial n 1 - s n) := by
        rw [hT, mul_sub, C_mul_monomial, mul_one, smul_eq_C_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (hsIImpl n)
    | add a b ha hb =>
      have : a + b - T (a + b) = (a - T a) + (b - T b) := by rw [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ ha hb
  have hT0Impl : ∀ v ∈ Ideal.span (Set.range G), T v = 0 := by
    intro v hvImpl
    refine hR _ ?_ (hCoeffConditionEqBy_9 v)
    have := Ideal.sub_mem _ hvImpl (hTsub v)
    rwa [sub_sub_cancel] at this
  have hMulIdentity_390 : ∀ k a, π (a * map φ (G k)) = 0 := by
    intro k a
    induction a using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c * map φ (G k) = c • map φ (monomial n 1 * G k) := by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      rw [this, map_smul, numberFieldHouse_2,
        hT0Impl _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)), map_zero, smul_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  have hMulIdentity_30 : ∀ x ∈ Ideal.span (Set.range fun k => map φ (G k)), ∀ a, π (a * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact hMulIdentity_390 k
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have hNormEqBy_3 : π r = r := by
    conv_rhs => rw [r.as_sum]
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hπ, hMonomialIdentity_4 n (hred.cBound_24 hn), map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
  rw [← hNormEqBy_3, ← one_mul r, hMulIdentity_30 r hr]

private lemma degreeIdentity_17 {R S : Type*} [CommSemiring R] [CommSemiring S] (m : MonomialOrder σ)
    (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.degree (map φ f) = m.degree f := by
  apply m.toSyn.injective
  apply le_antisymm
  · exact m.degree_le_iff.2 fun c hc => m.le_degree (support_map_subset _ _ hc)
  · exact m.le_degree (by rwa [mem_support_iff, coeff_map])

private lemma leadingCoeffIdentity_4 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (m : MonomialOrder σ) (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
  rw [MonomialOrder.leadingCoeff, degreeIdentity_17 m φ hf, coeff_map, MonomialOrder.leadingCoeff]

private lemma degreeBoundInProof_11 {F : Type*} [Field F] [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) :
    ∃ (s : Finset (σ →₀ ℕ)) (g : s → MvPolynomial σ F), (∀ j, g j ∈ I) ∧
      (∀ j, m.leadingCoeff (g j) = 1) ∧
      ∀ v ∈ I, v ≠ 0 → ∃ j, m.degree (g j) ≤ m.degree v := by
  classical
  set S : Set (σ →₀ ℕ) := {d | ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d} with hS
  set M : Set (σ →₀ ℕ) := {d | d ∈ S ∧ ∀ e ∈ S, e ≤ d → e = d} with hM
  have hanti : IsAntichain (· ≤ ·) M := fun a ha b hb hab hle => hab (hb.2 a ha.1 hle)
  have hfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  have hminImpl : ∀ d ∈ S, ∃ e ∈ M, e ≤ d := by
    intro d hd
    obtain ⟨e, ⟨triMapIntCastEq, hed⟩, hminImpl⟩ :=
      wellFounded_lt.has_min {e | e ∈ S ∧ e ≤ d} ⟨d, hd, le_rfl⟩
    refine ⟨e, ⟨triMapIntCastEq, fun x hx hxe => ?_⟩, hed⟩
    by_contra hNeInProof
    exact hminImpl x ⟨hx, hxe.trans hed⟩ (lt_of_le_of_ne hxe hNeInProof)
  have hvImpl : ∀ d : hfin.toFinset, ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d := fun d =>
    ((hfin.mem_toFinset.1 d.2).1)
  choose v hSupportEqBy_2 hv0Impl hValuationPolynomial using hvImpl
  have hlc : ∀ d, m.leadingCoeff (v d) ≠ 0 := fun d => m.leadingCoeff_ne_zero_iff.2 (hv0Impl d)
  have hdegImpl : ∀ d, m.degree (C (m.leadingCoeff (v d))⁻¹ * v d) = m.degree (v d) := by
    intro d
    rw [m.degree_mul (by simpa using hlc d) (hv0Impl d), m.degree_C, zero_add]
  refine ⟨hfin.toFinset, fun d => C (m.leadingCoeff (v d))⁻¹ * v d,
    fun d => I.mul_mem_left _ (hSupportEqBy_2 d), fun d => ?_, fun w hw hw0 => ?_⟩
  · rw [m.leadingCoeff_mul, MonomialOrder.leadingCoeff, m.degree_C, coeff_zero_C,
      inv_mul_cancel₀ (hlc d)]
  · obtain ⟨e, hOneLeMul_6, hIsIntegralIdentity_3⟩ := hminImpl _ ⟨w, hw, hw0, rfl⟩
    refine ⟨⟨e, hfin.mem_toFinset.2 hOneLeMul_6⟩, ?_⟩
    rw [hdegImpl, hValuationPolynomial]
    exact hIsIntegralIdentity_3

private lemma denEqMul {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (((D / q.den : ℕ) : ℤ) : ℚ) * q.num = D * q := by
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Int.cast_natCast, Nat.cast_div h hq]
  nth_rewrite 3 [← Rat.num_div_den q]
  field_simp

private lemma mvPolynomialEqAlgebraMap {J κ : Type*} [Finite J] [Finite κ]
    (b : J → κ → MvPolynomial σ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : J → κ → MvPolynomial σ ℤ,
      ∀ j k, map (Int.castRingHom ℚ) (B j k) = C (D : ℚ) * b j k := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite κ
  set s : Finset ℚ := Finset.univ.biUnion fun j => Finset.univ.biUnion fun k =>
    (b j k).support.image (b j k).coeff with hs
  refine ⟨∏ q ∈ s, q.den, Finset.prod_pos fun q _ => q.den_pos, fun j k =>
    ∑ n ∈ (b j k).support, monomial n
      ((((∏ q ∈ s, q.den) / ((b j k).coeff n).den : ℕ) : ℤ) * ((b j k).coeff n).num),
    fun j k => ?_⟩
  conv_rhs => rw [(b j k).as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, Int.cast_mul]
  congr 1
  apply denEqMul
  apply Finset.dvd_prod_of_mem
  simp only [hs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨j, k, n, hn, rfl⟩

private lemma algebraMapLeTotalDegree {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial σ R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private lemma mvPolynomialEqCastRingHom_4 [LinearOrder σ] [WellFoundedGT σ] [Finite σ] {κ : Type*}
    [Fintype κ] (G : κ → MvPolynomial σ ℤ) : ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial σ K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial σ K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i) := by
  classical
  set m : MonomialOrder σ := MonomialOrder.degLex
  set SubsemiringDepSubringCondition : κ → MvPolynomial σ ℚ := fun k => map (Int.castRingHom ℚ) (G k) with hGLeLam
  obtain ⟨s, g, hgIImpl, hg1, hDerivativeIdentity_2⟩ := degreeBoundInProof_11 m (Ideal.span (Set.range SubsemiringDepSubringCondition))
  have hb : ∀ j, ∃ b : κ → MvPolynomial σ ℚ, ∑ k, b k * SubsemiringDepSubringCondition k = g j := fun j =>
    Ideal.mem_span_range_iff_exists_fun.1 (hgIImpl j)
  choose b hb using hb
  obtain ⟨D, hD, B, hB⟩ := mvPolynomialEqAlgebraMap b
  set R := Localization.Away (D : ℤ)
  have hQMembership_2 : IsUnit ((Int.castRingHom ℚ) (D : ℤ)) := by
    simpa using (Nat.cast_ne_zero.2 hD.ne' : (D : ℚ) ≠ 0)
  set ψ : R →+* ℚ := IsLocalization.Away.lift (D : ℤ) hQMembership_2 with hψ
  have finsuppSingle_55 : ψ.comp (algebraMap ℤ R) = Int.castRingHom ℚ := RingHom.ext_int _ _
  have injectiveInProof_269 : Function.Injective ψ := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (D : ℤ))]
    intro x y
    have hinj : Function.Injective (algebraMap ℤ R) :=
      IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors
        (show (D : ℤ) ≠ 0 by exact_mod_cast hD.ne'))
    rw [hinj.eq_iff, hψ, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    simp
  set u : R := IsLocalization.Away.invSelf (D : ℤ)
  have hIsUnitEqMatrix : ψ u * D = 1 := by
    have := congrArg ψ (IsLocalization.Away.mul_invSelf (S := R) (D : ℤ))
    rw [map_mul, map_one, hψ, IsLocalization.Away.lift_eq] at this
    simpa [mul_comm] using this
  set hAckBound : s → κ → MvPolynomial σ R := fun j k => C u * map (algebraMap ℤ R) (B j k) with finiteIndexInProof_16
  set subalgebraInProof_2 : κ → MvPolynomial σ R := fun k => map (algebraMap ℤ R) (G k) with emptyInProof_10
  set matrixGeneralLinearGroup_2 : s → MvPolynomial σ R := fun j => ∑ k, hAckBound j k * subalgebraInProof_2 k with hMulBound_24
  have hBallMembership_8 : ∀ j k, map ψ (hAckBound j k) = b j k := by
    intro j k
    rw [finiteIndexInProof_16, map_mul, map_C, map_map, finsuppSingle_55, hB, ← mul_assoc, ← C_mul, hIsUnitEqMatrix, C_1, one_mul]
  have hPowerSeriesIdentity_11 : ∀ k, map ψ (subalgebraInProof_2 k) = SubsemiringDepSubringCondition k := fun k => by rw [emptyInProof_10, hGLeLam, map_map, finsuppSingle_55]
  have hAevalIdentity_22 : ∀ j, map ψ (matrixGeneralLinearGroup_2 j) = g j := by
    intro j
    rw [hMulBound_24, ← hb j, map_sum]
    simp only [map_mul, hBallMembership_8, hPowerSeriesIdentity_11]
  have hLeadingCoeffIdentity_3 : ∀ j, ψ (m.leadingCoeff (matrixGeneralLinearGroup_2 j)) = 1 := by
    intro j
    have hNeInProof : matrixGeneralLinearGroup_2 j ≠ 0 := by
      intro hz
      have := hg1 j
      rw [← hAevalIdentity_22 j, hz, map_zero, m.leadingCoeff_zero] at this
      exact zero_ne_one this
    have h0 : ψ (m.leadingCoeff (matrixGeneralLinearGroup_2 j)) ≠ 0 := by
      rw [← map_zero ψ]
      exact fun h => (m.leadingCoeff_ne_zero_iff.2 hNeInProof) (injectiveInProof_269 h)
    have h := hg1 j
    rw [← hAevalIdentity_22 j, leadingCoeffIdentity_4 m ψ h0] at h
    exact h
  have hFinrankIdentity_12 : ∀ j, m.degree (g j) = m.degree (matrixGeneralLinearGroup_2 j) := fun j => by
    rw [← hAevalIdentity_22 j, degreeIdentity_17 m ψ (by rw [hLeadingCoeffIdentity_3 j]; exact one_ne_zero)]
  have hLeadingCoeffEqMapOne : ∀ j, m.leadingCoeff (matrixGeneralLinearGroup_2 j) = 1 := fun j => injectiveInProof_269 (by rw [hLeadingCoeffIdentity_3 j, map_one])
  have hR : ∀ v ∈ Ideal.span (Set.range subalgebraInProof_2), CoeffCondition_35 (fun j => m.degree (matrixGeneralLinearGroup_2 j)) v → v = 0 := by
    intro v hvImpl hred
    have hValuationLtOne_3 : map ψ v ∈ Ideal.span (Set.range SubsemiringDepSubringCondition) := by
      have hle : Ideal.span (Set.range subalgebraInProof_2) ≤
          (Ideal.span (Set.range SubsemiringDepSubringCondition)).comap (MvPolynomial.map ψ) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_comap]
        rw [hPowerSeriesIdentity_11]
        exact Ideal.subset_span ⟨k, rfl⟩
      exact hle hvImpl
    by_contra hv0Impl
    have hSymIdentity_2 : map ψ v ≠ 0 := fun h => hv0Impl (map_injective ψ injectiveInProof_269 (by rw [h, map_zero]))
    obtain ⟨j, hj⟩ := hDerivativeIdentity_2 _ hValuationLtOne_3 hSymIdentity_2
    have primeCondition_25 := hred.map ψ (m.degree (map ψ v)) j
      (show m.degree (matrixGeneralLinearGroup_2 j) ≤ _ by rw [← hFinrankIdentity_12]; exact hj)
    exact (m.degree_mem_support_iff _).2 hSymIdentity_2 |> mem_support_iff.1 <| primeCondition_25
  refine ⟨Finset.univ.sup fun matrixIdentityEqToP : s × κ => (hAckBound matrixIdentityEqToP.1 matrixIdentityEqToP.2).totalDegree, D,
    fun p _ hp K _ _ f hf => ?_⟩
  have algebraMapInProof_152 : IsUnit ((Int.castRingHom K) (D : ℤ)) := by
    rw [eq_intCast, Int.cast_natCast, isUnit_iff_ne_zero]
    intro h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd hD h0) (not_le.2 hp)
  set φ : R →+* K := IsLocalization.Away.lift (D : ℤ) algebraMapInProof_152 with hφ
  have hφc : φ.comp (algebraMap ℤ R) = Int.castRingHom K := RingHom.ext_int _ _
  have hSubalgebraEqCastRingHom : ∀ k, map φ (subalgebraInProof_2 k) = map (Int.castRingHom K) (G k) := fun k => by
    rw [emptyInProof_10, map_map, hφc]
  have hLeadingCoeffEqMapOne_2 : ∀ j, φ (m.leadingCoeff (matrixGeneralLinearGroup_2 j)) = 1 := fun j => by rw [hLeadingCoeffEqMapOne, map_one]
  have hAlgebraMapIdentity_33 : ∀ j, m.degree (map φ (matrixGeneralLinearGroup_2 j)) = m.degree (matrixGeneralLinearGroup_2 j) := fun j =>
    degreeIdentity_17 m φ (by rw [hLeadingCoeffEqMapOne_2]; exact one_ne_zero)
  have hAlgebraMapNeMapNeZeroIff : ∀ j, m.leadingCoeff (map φ (matrixGeneralLinearGroup_2 j)) = 1 := fun j => by
    rw [leadingCoeffIdentity_4 m φ (by rw [hLeadingCoeffEqMapOne_2]; exact one_ne_zero), hLeadingCoeffEqMapOne_2]
  obtain ⟨q, r, hMonomialOrder_3, hPolynomialIntegral, hMonomialOrder_2⟩ :=
    mvPolynomialEqDegree_3 m (g := fun j => map φ (matrixGeneralLinearGroup_2 j))
      (fun j => by rw [hAlgebraMapNeMapNeZeroIff]; exact isUnit_one) f
  have hIK : Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) =
      Ideal.span (Set.range fun k => map φ (subalgebraInProof_2 k)) := by
    simp only [hSubalgebraEqCastRingHom]
  have hToNatIdentity : ∀ j, map φ (matrixGeneralLinearGroup_2 j) = ∑ k, map φ (hAckBound j k) * map (Int.castRingHom K) (G k) := by
    intro j
    rw [hMulBound_24, map_sum]
    simp only [map_mul, hSubalgebraEqCastRingHom]
  have hMonomialOrder : ∀ j,
      map φ (matrixGeneralLinearGroup_2 j) ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) := by
    intro j
    rw [hToNatIdentity]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hr0 : r = 0 := by
    apply rEqZero_13 φ m subalgebraInProof_2 matrixGeneralLinearGroup_2 (fun j => by rw [hLeadingCoeffEqMapOne]; exact isUnit_one)
      (fun j => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
      hR
    · rw [← hIK]
      have hr : r = f - ∑ j, q j * map φ (matrixGeneralLinearGroup_2 j) := by rw [hMonomialOrder_3]; ring
      rw [hr]
      exact Ideal.sub_mem _ hf (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hMonomialOrder j))
    · intro c j h
      exact hMonomialOrder_2 c j (show m.degree (map φ (matrixGeneralLinearGroup_2 j)) ≤ c by rw [hAlgebraMapIdentity_33]; exact h)
  refine ⟨fun k => ∑ j, q j * map φ (hAckBound j k), fun k => ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · by_cases hq0Impl : q j = 0
      · simp [hq0Impl]
      have hg0 : map φ (matrixGeneralLinearGroup_2 j) ≠ 0 := by
        intro h0
        have := hAlgebraMapNeMapNeZeroIff j
        rw [h0, m.leadingCoeff_zero] at this
        exact zero_ne_one this
      have h1 := degLex_totalDegree_monotone (hPolynomialIntegral j)
      rw [totalDegree_mul_of_isDomain hg0 hq0Impl] at h1
      omega
    · exact (algebraMapLeTotalDegree φ _).trans
        (Finset.le_sup (f := fun matrixIdentityEqToP : s × κ => (hAckBound matrixIdentityEqToP.1 matrixIdentityEqToP.2).totalDegree) (Finset.mem_univ (j, k)))
  · rw [hMonomialOrder_3, hr0, add_zero]
    simp only [Finset.sum_mul, hToNatIdentity, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

public theorem existsWellFoundedGT : MvPolynomialPrimeCondition_18 := by
  intro ι κ _ _ G
  obtain ⟨_, _⟩ := exists_wellFoundedGT ι
  exact mvPolynomialEqCastRingHom_4 G

end Arithmetic.AbelianHeights
