import P.PointedCurveHeights.SmoothPlaneCurves.Submodule
import P.PointedCurveHeights.SmoothPlaneCurves.PNeTotalDegree
import P.PointedCurveHeights.SmoothPlaneCurves.MvPowerSeries

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfXPowOfNeIteCondEqFalseTheory

open Arithmetic.MilnorWood.PlaneCurves Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreesDefDomainTheory
  Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.CoeffMulSingleAddCoeffOrderTopNeTheory

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

variable {δ : ℕ} {G : SubfieldWittVectorCondition K} {X : Fin 3 → K⸨X⸩} {E : ℕ → SubfieldWittVectorCondition K}

private lemma hahnSeriesMemSubalgebra (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (N a k : ℕ) (hk : k < δ) (c : K) :
    HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) ∈
      Subalgebra.toSubmodule (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range ⊔
        Subalgebra.toSubmodule (subalgebraInProof_168 X) ⊔ Submodule.span K (Set.range (hahnSeriesSingle_4 δ X)) := by
  have hs : ∀ i : ℕ, HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ i = HahnSeries.single ((i : ℤ) - N) 1 := by
    intro i
    rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
    congr 1
    · ring_nf
    · simp
  rcases le_or_gt N a with h | h
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
    refine ⟨C c * MvPolynomial.X 0 ^ (a - N) * MvPolynomial.X 2 ^ k, ?_⟩
    have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
    rw [e1, hs, show ((a : ℤ) - N) = ((a - N : ℕ) : ℤ) by omega]
    have : HahnSeries.single (((a - N : ℕ) : ℤ)) (1 : K) = X 0 ^ (a - N) := by
      rw [hP.2.2.2.1, HahnSeries.single_pow]; simp
    rw [this]
    simp
  rcases le_or_gt (a + k) N with h' | h'
  ·
    refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
    refine ⟨N - a, C c * MvPolynomial.X 2 ^ k * MvPolynomial.X 1 ^ (N - a - k), ?_, ?_⟩
    · have h1 := (isHomogeneous_C (Fin 3) c).mul ((isHomogeneous_X_pow (R := K) 2 k).mul
        (isHomogeneous_X_pow (R := K) 1 (N - a - k)))
      rw [mul_assoc]
      convert h1 using 1
      omega
    · have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) *
          X 0 ^ (N - a) = algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ (a + (N - a))) *
            X 2 ^ k := by ring
      rw [e1, hs, show ((a + (N - a) : ℕ) : ℤ) - N = 0 by omega]
      simp [hP.2.2.2.2.1]
  ·
    refine Submodule.mem_sup_right ?_
    have hmem : (⟨k, N - a⟩ : (_ : ℕ) × ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (mvPolynomialLeCard δ).symm ⟨_, hmem⟩
    have hι : (mvPolynomialLeCard δ ι : (_ : ℕ) × ℕ) = ⟨k, N - a⟩ := by simp [ι]
    have : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
        algebraMap K K⸨X⸩ c * hahnSeriesSingle_4 δ X ι := by
      rw [hahnSeriesSingle_4, hι]
      dsimp only
      have e1 : HahnSeries.single (-(N : ℤ)) (1 : K) * (algebraMap K K⸨X⸩ c * X 0 ^ a * X 2 ^ k) =
          algebraMap K K⸨X⸩ c * (HahnSeries.single (-(N : ℤ)) (1 : K) * X 0 ^ a) * X 2 ^ k := by ring
      rw [e1, hs, show ((a : ℤ) - N) = -(((N - a : ℕ) : ℤ)) by omega]
      ring
    rw [this, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ι))

lemma subalgebraBound_27 (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) :
    Subalgebra.toSubmodule (subalgebraInProof_146 X) ≤ Subalgebra.toSubmodule (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range ⊔
      Subalgebra.toSubmodule (subalgebraInProof_168 X) ⊔
      Submodule.span K (Set.range (hahnSeriesSingle_4 δ X)) := by
  rintro q ⟨N, F, hF⟩
  have hδ : 0 < δ := DomainOrderTopSingleLeTheory_2.valuePos_91 hP
  obtain ⟨subfieldInProof_4, hdegImpl, hF0⟩ := DomainOrderTopSingleLeTheory_2.sNeFractionalIdeal hP hδ F
  have hF' : aeval X F = q * X 0 ^ N := hF
  have hq : q = HahnSeries.single (-(N : ℤ)) (1 : K) * aeval X subfieldInProof_4 := by
    rw [hF0, hF', mul_left_comm, hahnSeriesEqOne_2 hP, mul_one]
  have hsum : aeval X subfieldInProof_4 = ∑ m ∈ subfieldInProof_4.support, algebraMap K K⸨X⸩ (subfieldInProof_4.coeff m) * X 0 ^ m 0 * X 2 ^ m 2 := by
    conv_lhs => rw [subfieldInProof_4.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three, hP.2.2.2.2.1, one_pow, mul_one, mul_assoc]
  rw [hq, hsum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  exact hahnSeriesMemSubalgebra hP N (m 0) (m 2) ((degreeOf_lt_iff hδ).mp hdegImpl m hm) _

private lemma leadingCoeffIdentity_2 (y : K⸨X⸩) (n : ℕ) : (y ^ n).leadingCoeff = y.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.leadingCoeff_mul, ih, pow_succ]

private lemma coeffEqLeadingCoeff (y : K⸨X⸩) (n : ℕ) : (y ^ n).coeff (n • y.order) = y.leadingCoeff ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := HahnSeries.coeff_mul_order_add_order (y ^ n) y
    rw [HahnSeries.order_pow] at h
    rw [pow_succ, succ_nsmul, h, leadingCoeffIdentity_2, pow_succ]

private lemma powerSeriesIdentity_6 (c : K) (x : K⸨X⸩) (a : ℤ) :
    (algebraMap K K⸨X⸩ c * x).coeff a = c * x.coeff a := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  simp

private lemma notIsIntegral_2 {y : K⸨X⸩} (hy : y ≠ 0) (ho : y.order < 0) : ¬ IsIntegral K y := by
  rintro ⟨p, hpmImpl, hpy⟩
  set n := p.natDegree
  have hsum : (Polynomial.aeval y p).coeff (n • y.order) = y.leadingCoeff ^ n := by
    rw [Polynomial.aeval_eq_sum_range,
      Finset.sum_congr rfl (fun i _ => Algebra.smul_def (p.coeff i) (y ^ i)),
      HahnSeries.coeff_sum, Finset.sum_eq_single n]
    · rw [powerSeriesIdentity_6, hpmImpl.coeff_natDegree, one_mul, coeffEqLeadingCoeff]
    · intro i hi hinImpl
      have hlt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hinImpl
      rw [powerSeriesIdentity_6, HahnSeries.coeff_eq_zero_of_lt_order, mul_zero]
      rw [HahnSeries.order_pow, nsmul_eq_mul, nsmul_eq_mul]
      have : (i : ℤ) < n := by exact_mod_cast hlt
      nlinarith
    · intro h
      exact absurd (Finset.self_mem_range_succ n) h
  have h0 : (Polynomial.aeval y p) = 0 := hpy
  rw [h0, HahnSeries.coeff_zero] at hsum
  exact pow_ne_zero n (HahnSeries.leadingCoeff_ne_zero.mpr hy) hsum.symm

lemma notLinearIndependentGenus
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • genusInProof_4 δ E n) = 0 →
      ∃ y ∈ funcGtCardIdentity X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    ¬ Module.Finite K (funcGtCardIdentity X) := by
  intro hfin
  have hDepPos_3 : ¬ LinearIndependent K (fun i : Fin (genusImpl δ + 1) => genusInProof_4 δ E i) := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  obtain ⟨w, hw, i0, hi0Impl⟩ := Fintype.not_linearIndependent_iff.mp hDepPos_3
  let f : ℕ → K := fun n => if h : n < genusImpl δ + 1 then w ⟨n, h⟩ else 0
  have hf : ∀ n, f n ≠ 0 → n ∈ Finset.range (genusImpl δ + 1) := by
    intro n hn
    by_contra h
    exact hn (dif_neg (fun h' => h (Finset.mem_range.mpr h')))
  let c : ℕ →₀ K := Finsupp.onFinset (Finset.range (genusImpl δ + 1)) f hf
  have hc : (c.sum fun n a => a • genusInProof_4 δ E n) = 0 := by
    rw [show c = Finsupp.onFinset _ f hf from rfl, Finsupp.onFinset_sum (g := fun n (a : K) => a • genusInProof_4 δ E n) hf (fun _ => zero_smul K _), ← hw,
      ← Fin.sum_univ_eq_sum_range (fun n => f n • genusInProof_4 δ E n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, dif_pos i.2, Fin.eta]
  obtain ⟨y, hy, hyc⟩ := h1 c hc
  have hy0 : y.coeff (-((i0 : ℕ) + 1 : ℕ) : ℤ) ≠ 0 := by
    rw [hyc]
    show f i0 ≠ 0
    simpa only [f, dif_pos i0.2] using hi0Impl
  have hyneImpl : y ≠ 0 := fun h => hy0 (by simp [h])
  have ho : y.order < 0 :=
    (HahnSeries.order_le_of_coeff_ne_zero hy0).trans_lt (by omega)
  have hint : IsIntegral K (⟨y, hy⟩ : funcGtCardIdentity X) := IsIntegral.of_finite K _
  obtain ⟨p, hpmImpl, hp⟩ := hint
  refine notIsIntegral_2 hyneImpl ho ⟨p, hpmImpl, ?_⟩
  have h2 : ((Polynomial.aeval (⟨y, hy⟩ : funcGtCardIdentity X) p : funcGtCardIdentity X) : K⸨X⸩) = 0 := by
    rw [Polynomial.aeval_def, hp]
    rfl
  rw [Polynomial.aeval_subalgebra_coe] at h2
  exact h2


lemma singleMemSubmodule_10 (hK : FamCardCondition) (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hE : DegreeOfAevalCondition δ X E) (ι : Fin (genusImpl δ))
    (h : hahnSeriesSingle_4 δ X ι ∈ submoduleInProof_437 X E) :
    Pi.single ι 1 ∈ Submodule.span K (Set.range (genusInProof_4 δ E)) := by
  have hδ := DomainOrderTopSingleLeTheory_2.valuePos_91 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  obtain ⟨a, ha, p, hp, hap⟩ := Submodule.mem_sup.mp h
  obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  rw [Subalgebra.mem_toSubmodule] at hr hx
  obtain ⟨n₀, H, hH, hxH⟩ := hx
  have hmem := (mvPolynomialLeCard δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  set jjImpl := (mvPolynomialLeCard δ ι).1.2 with hjj
  set kkImpl := (mvPolynomialLeCard δ ι).1.1 with hkkImpl
  set L := c.support.sup id + δ + 1 with hL
  have hOneLeLog_2 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  have hsL : ∀ m : ℕ, m ≤ L → HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ L = X 0 ^ (L - m) := by
    intro m hm
    conv_lhs => rw [show L = m + (L - m) by omega]
    rw [pow_add, ← mul_assoc, hahnSeriesEqOne_2 hP, one_mul]
  set F : SubfieldWittVectorCondition K := MvPolynomial.X 0 ^ (L - jjImpl) * MvPolynomial.X 2 ^ kkImpl -
    ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hsum : (r + x) * X 0 ^ L = aeval X F := by
    rw [hrx, eq_sub_of_add_eq hap]
    rw [hF, map_sub, map_mul, map_pow, map_pow, aeval_X, aeval_X, map_sum, sub_mul, Finsupp.sum,
      Finset.sum_mul, hahnSeriesSingle_4, mul_comm (HahnSeries.single _ _) _, mul_assoc, hsL jjImpl (by omega),
      mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hA : algebraMap K K⸨X⸩ (c n) * hahnSeriesSingle_5 X E n * X 0 ^ L =
        aeval X (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n)) := by
      rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, hahnSeriesSingle_5, ← hsL (n + 1) (hOneLeLog_2 n hn)]
      ring
    refine Eq.trans ?_ hA
    congr 1
  have coreInProof_96 : degreeOf 2 F < δ := by
    rw [hF]
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 3) ≠ 0), zero_add]
      refine lt_of_le_of_lt (degreeOf_pow_le _ _ _) ?_
      rw [degreeOf_X, if_pos rfl, mul_one]
      exact hmem.1
    · refine Finset.sum_induction _ (fun P : SubfieldWittVectorCondition K => degreeOf 2 P < δ) (fun a b ha hb =>
        lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
      intro n _
      exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _)
        (DomainOrderTopSingleLeTheory_2.degreeOfStrictBound (hE n).1 _)
  have hvan := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (hjL : j ≤ L) =>
    DomainOrderTopSingleLeTheory_2.supportFilterEqZero_3 hK hP coreInProof_96 hr hH hxH hsum hj hjk hjL
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨c, ?_⟩
  funext ι'
  have hmemImpl := (mvPolynomialLeCard δ ι').2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmemImpl
  have h0 := hvan hmemImpl.2.1 hmemImpl.2.2 (by omega : (mvPolynomialLeCard δ ι').1.2 ≤ L)
  rw [hF, DomainOrderTopSingleLeTheory_2.supportFilterIdentity_4, DomainOrderTopSingleLeTheory_2.supportFilterIdentity,
    DomainOrderTopSingleLeTheory_2.supportFilterIdentity_3, X_pow_eq_monomial, DomainOrderTopSingleLeTheory.monomialIdentity_16,
    sub_eq_zero] at h0
  rw [Finsupp.sum, Finset.sum_apply]
  have key : ∑ n ∈ c.support, supportFilter_2 (C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n))
      (L - (mvPolynomialLeCard δ ι').1.2) (mvPolynomialLeCard δ ι').1.1 = ∑ n ∈ c.support, (c n • genusInProof_4 δ E n) ι' := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have := hOneLeLog_2 n hn
    rw [DomainOrderTopSingleLeTheory_2.supportFilterIdentity_2, DomainOrderTopSingleLeTheory_2.supportFilterIdentity_3, Pi.smul_apply,
      smul_eq_mul, genusInProof_4]
    congr 1
    by_cases hjn : (mvPolynomialLeCard δ ι').1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key, ← h0, Pi.single_apply]
  have hiff : ι' = ι ↔ (mvPolynomialLeCard δ ι').1.2 = jjImpl ∧ (mvPolynomialLeCard δ ι').1.1 = kkImpl := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h1⟩
      apply (mvPolynomialLeCard δ).injective
      apply Subtype.ext
      exact Sigma.ext h1 (heq_of_eq (by simpa [h1] using h2))
  by_cases hι : ι' = ι
  · rw [if_pos hι, if_pos (by omega), if_pos (by simp; have := hiff.mp hι; omega)]
  · rw [if_neg hι]
    split_ifs with h3 h4
    · exfalso; apply hι; apply hiff.mpr
      simp at h4
      omega
    · rfl
    · rfl

theorem submoduleEqTop_14 (hB : IsHomogeneousEvalCondition_3) (hK : FamCardCondition) (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hE : DegreeOfAevalCondition δ X E)
    (h1 : ∀ c : ℕ →₀ K, (c.sum fun n a => a • genusInProof_4 δ E n) = 0 →
      ∃ y ∈ funcGtCardIdentity X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    Submodule.span K (Set.range (genusInProof_4 δ E)) = ⊤ := by
  have hle := FiniteDefMapQTheory.wLeZ (Subalgebra.toSubmodule (subalgebraInProof_146 X)) (submoduleInProof_437 X E) (funcGtCardIdentity X)
    (Set.range (hahnSeriesSingle_4 δ X)) (Set.finite_range _)
    (by rintro _ ⟨ι, rfl⟩; exact subalgebraMembership_13 hP ι)
    (by
      refine (subalgebraBound_27 hP).trans (sup_le_sup_right ?_ _)
      exact sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left))
    (submoduleLeSubalgebra hP)
    (fun f hf q hq => mulMemSubalgebra hB hP hf hq)
    (fun f hf q hq => mulMemSubmodule_16 hB hP hE hf hq)
    (fun f hf rEqZero q hq => mulMemSubmodule_15 hB hP hf rEqZero hq)
    (notLinearIndependentGenus h1)
  rw [eq_top_iff]
  intro v _
  rw [show v = ∑ ι, v ι • Pi.single ι (1 : K) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _
    (singleMemSubmodule_10 hK hP hE ι (hle (subalgebraMembership_13 hP ι)))

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfXPowOfNeIteCondEqFalseTheory
