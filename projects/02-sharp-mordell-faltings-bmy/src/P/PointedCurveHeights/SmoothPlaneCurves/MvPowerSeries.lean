import P.PointedCurveHeights.SmoothPlaneCurves.PNeTotalDegree

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DomainOrderTopSingleLeTheory

open Arithmetic.MilnorWood.PlaneCurves Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreesDefDomainTheory
  Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DomainOrderTopSingleLeTheory_2

variable {R : Type} [CommRing R]

private lemma algebraMapEqHahnSeries (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma withTopLeOrderTop {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma withTopLeAeval {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMapEqHahnSeries]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


private lemma withTopLeOrderTop_3 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma withTopLeOrderTop_2 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma aevalIdentity_189 {δ : ℕ} {G : SubfieldWittVectorCondition R} {X : Fin 3 → R⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : SubfieldWittVectorCondition R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have hordImpl : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := withTopLeOrderTop (withTopLeOrderTop_2 hP) (n + 1)
    have h2 := withTopLeAeval (withTopLeOrderTop_3 hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) hordImpl)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def hahnSeriesSingle_2 (X : Fin 3 → D⸨X⸩) (E : ℕ → SubfieldWittVectorCondition D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma powEqAeval_5 {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → SubfieldWittVectorCondition D)
    (n : ℕ) : hahnSeriesSingle_2 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [hahnSeriesSingle_2, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma coeffIdentity_155 {δ : ℕ} {G : SubfieldWittVectorCondition D} {X : Fin 3 → D⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X)
    {E : ℕ → SubfieldWittVectorCondition D} (hE : DegreeOfAevalCondition δ X E) (n m : ℕ) :
    (hahnSeriesSingle_2 X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [hahnSeriesSingle_2, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [aevalIdentity_189 hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma powMemAeval {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → SubfieldWittVectorCondition D} (hE : DegreeOfAevalCondition δ X E) (n : ℕ) :
    hahnSeriesSingle_2 X E n * X 2 ^ (n + 1) ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : hahnSeriesSingle_2 X E n * X 2 ^ (n + 1) = w := by
    rw [hahnSeriesSingle_2, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw


lemma aevalIdentityIsHomogeneous_3 {P : SubfieldWittVectorCondition R} {M : ℕ}
    (h : ∀ i k, M < i + k → supportFilter_2 P i k = 0) : (aevalIdentity_19 M P).IsHomogeneous M := by
  intro d hd
  have hd' := mem_support_iff.mpr hd
  obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd')
  have hMemSingletonIdentity_2 := Finset.mem_singleton.mp (support_monomial_subset hdm)
  rw [hMemSingletonIdentity_2] at hd
  rw [aevalIdentityEqSupportFilter] at hd
  have hle : m 0 + m 2 ≤ M := by
    by_contra hlt
    exact hd (h _ _ (by omega))
  rw [hMemSingletonIdentity_2]
  have := subfieldEqD (D := M) hle
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact this

lemma monomialIdentity_16 (t : Fin 3 →₀ ℕ) (a : R) (i k : ℕ) :
    supportFilter_2 (monomial t a) i k = if t 0 = i ∧ t 2 = k then a else 0 := by
  rw [supportFilterEqCoeff, monomialIdentity_10, coeff_monomial]
  by_cases h : t 0 = i ∧ t 2 = k
  · rw [if_pos, if_pos h]
    rw [h.1, h.2]
  · rw [if_neg, if_neg h]
    intro he
    apply h
    have h0 := DFunLike.congr_fun he 0
    have h2 := DFunLike.congr_fun he 2
    simp at h0 h2
    exact ⟨h0, h2⟩

def wittVector_29 (L : ℕ) (F : SubfieldWittVectorCondition R) : SubfieldWittVectorCondition R :=
  ∑ m ∈ F.support.filter (fun m => L ≤ m 0), monomial (m - Finsupp.single 0 L) (F.coeff m)

lemma wittVectorEqAdd_4 (L : ℕ) (F : SubfieldWittVectorCondition R) (i k : ℕ) :
    supportFilter_2 (wittVector_29 L F) i k = supportFilter_2 F (i + L) k := by
  rw [wittVector_29, supportFilterIdentity]
  simp only [monomialIdentity_16, Finsupp.tsub_apply, Finsupp.single_apply]
  rw [Finset.sum_filter, supportFilter_2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, tsub_zero]
  by_cases h1 : L ≤ m 0 <;> by_cases h2 : m 2 = k <;> by_cases h3 : m 0 = i + L <;> simp [h1, h2, h3] <;> omega

def mvPowerSeries_5 (L : ℕ) (F : SubfieldWittVectorCondition R) : SubfieldWittVectorCondition R := F - MvPolynomial.X 0 ^ L * wittVector_29 L F

lemma ifNegIfPosLt (L : ℕ) (F : SubfieldWittVectorCondition R) (i k : ℕ) :
    supportFilter_2 (mvPowerSeries_5 L F) i k = if i < L then supportFilter_2 F i k else 0 := by
  rw [mvPowerSeries_5, supportFilterIdentity_4, supportFilterIdentity_3, wittVectorEqAdd_4]
  by_cases h : i < L
  · rw [if_neg (by omega), if_pos h, sub_zero]
  · rw [if_pos (by omega), if_neg h, Nat.sub_add_cancel (by omega), sub_self]

lemma valueEqZero_1240 {F : SubfieldWittVectorCondition R} {δ : ℕ} (hF : degreeOf 2 F < δ) {i k : ℕ} (hk : δ ≤ k) :
    supportFilter_2 F i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, -, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := monomial_le_degreeOf 2 hm
  omega

theorem coeffIdentity_245 (hB : IsHomogeneousEvalCondition_3) (hK : FamCardCondition) {δ : ℕ} {G : SubfieldWittVectorCondition D}
    {X : Fin 3 → D⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {E : ℕ → SubfieldWittVectorCondition D} (hE : DegreeOfAevalCondition δ X E) (c : ℕ →₀ D)
    (h0 : (c.sum fun n a => a • genusInProof_4 δ E n) = 0) :
    ∃ y ∈ funcGtCardIdentity X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n := by
  have hδ := valuePos_91 hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  set L := c.support.sup id + δ + 1 with hL
  have hOneLeLog_2 : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * hahnSeriesSingle_2 X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hOverEqArithmetic : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← powEqAeval_5 hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := hOneLeLog_2 n hn; omega, pow_add]
    ring
  have hWcImpl : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, algebraMapEqHahnSeries, HahnSeries.coeff_single_mul, sub_zero,
      coeffIdentity_155 hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  have hAevalEqMvPolynomial_2 : ∀ i, X i ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hCommuteIdentity : W * X 2 ^ L ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := by
    rw [hW, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := hOneLeLog_2 n hn; omega, pow_add,
      ← mul_assoc (hahnSeriesSingle_2 X E n)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
      (powMemAeval hs hE n) (Subalgebra.pow_mem _ (hAevalEqMvPolynomial_2 2) _))
  have coreInProof_96 : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : SubfieldWittVectorCondition D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (degreeOfStrictBound (hE n).1 _)
  have hSupportFilterIdentity : ∀ i k, i < L → L < i + k → supportFilter_2 F i k = 0 := by
    intro i k hi hik
    by_cases hk : δ ≤ k
    · exact valueEqZero_1240 coreInProof_96 hk
    have hmem : (⟨k, L - i⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (mvPolynomialLeCard δ).symm ⟨_, hmem⟩
    have hι : mvPolynomialLeCard δ ι = ⟨_, hmem⟩ := by simp [ι]
    have hvalImpl := congrFun h0 ι
    rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at hvalImpl
    have hjL : (mvPolynomialLeCard δ ι).1.2 ≤ L := by rw [hι]; dsimp only; omega
    have key : supportFilter_2 F (L - (mvPolynomialLeCard δ ι).1.2) (mvPolynomialLeCard δ ι).1.1 =
        ∑ n ∈ c.support, (c n • genusInProof_4 δ E n) ι := by
      rw [hF, supportFilterIdentity]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := hOneLeLog_2 n hn
      rw [supportFilterIdentity_2, supportFilterIdentity_3, Pi.smul_apply, smul_eq_mul, genusInProof_4]
      congr 1
      by_cases hjn : (mvPolynomialLeCard δ ι).1.2 ≤ n + 1
      · rw [if_pos (by omega), if_pos hjn]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hjn]
    rw [hvalImpl, hι] at key
    simpa [show L - (L - i) = i by omega] using key
  set a := aeval X (wittVector_29 L F) with ha
  have haS : a ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := ⟨wittVector_29 L F, rfl⟩
  set B := aevalIdentity_19 L (mvPowerSeries_5 L F) with hBdefImpl
  have hIsHomogeneousEqBy_4 : B.IsHomogeneous L := by
    apply aevalIdentityIsHomogeneous_3
    intro i k hik
    rw [ifNegIfPosLt]
    split_ifs with hi
    · exact hSupportFilterIdentity i k hi hik
    · rfl
  refine ⟨W - a, ?_, ?_⟩
  · have hyL : (W - a) * X 0 ^ L = aeval X B := by
      rw [hBdefImpl, aevalIdentity_38 h1, mvPowerSeries_5, sub_mul, hOverEqArithmetic, ha, map_sub, map_mul, map_pow, aeval_X]
      ring
    have hyz : (W - a) * X 2 ^ L ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := by
      rw [sub_mul]
      exact Subalgebra.sub_mem _ hCommuteIdentity (Subalgebra.mul_mem _ haS (Subalgebra.pow_mem _ (hAevalEqMvPolynomial_2 2) _))
    obtain ⟨P, hP0⟩ := hyz
    have hCoeffNePowNeZero : aeval X P = (W - a) * X 2 ^ L := hP0
    obtain ⟨P0, hOrderTop_9, hOrderTop_8⟩ := sNeFractionalIdeal hP hδ P
    obtain ⟨LatticeSubmoduleCondition, hAevalGtElim, hFrameIdentity_5, hOrderTop_6⟩ := isHomogeneousEqAeval_2 hP hδ
      (hIsHomogeneousEqBy_4.mul (isHomogeneous_X_pow (2 : Fin 3) L))
    have hdiff : aeval X (MvPolynomial.X 0 ^ L * P0 - LatticeSubmoduleCondition) = 0 := by
      rw [map_sub, map_mul, map_pow, aeval_X, hOrderTop_8, hCoeffNePowNeZero, hOrderTop_6, map_mul, map_pow, aeval_X, ← hyL]
      ring
    have hdegImpl : degreeOf 2 (MvPolynomial.X 0 ^ L * P0 - LatticeSubmoduleCondition) < δ :=
      lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (degreeOfStrictBound hOrderTop_9 _) hFrameIdentity_5)
    have hIsHomogeneousEqAevalIdentity : (aevalIdentity_19 L P0).IsHomogeneous L := by
      apply aevalIdentityIsHomogeneous_3
      intro i k hik
      have := supportFilterEqZero hK hP hdegImpl hdiff (i + L) k
      rw [supportFilterIdentity_4, supportFilterIdentity_3, if_pos (by omega), Nat.add_sub_cancel,
        supportFilterEqZero_2 hAevalGtElim (by omega), sub_zero] at this
      exact this
    have hreg : RelIndexCondition X (W - a) :=
      (StepProofs.SubmoduleFieldSubmoduleOfCarrier.CMulEqSmulOfPowerSeriesCTheory.mvPolynomialIff_6 (by rw [hs]; simp) (by rw [h1]; simp)
        (hz 0 le_rfl) _).mpr ⟨⟨L, B, hIsHomogeneousEqBy_4, hyL⟩, ⟨L, aevalIdentity_19 L P0, hIsHomogeneousEqAevalIdentity,
          by rw [aevalIdentity_38 h1, hOrderTop_8, hCoeffNePowNeZero]⟩⟩
    exact (((hB δ D G hP.1).2 _ X ρ hρ).1 _).mpr hreg
  · intro n
    rw [HahnSeries.coeff_sub, hWcImpl]
    have hneg : HahnSeries.coeff a (-((n + 1 : ℕ) : ℤ)) = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le ?_ (withTopLeAeval (withTopLeOrderTop_3 hP) _)
      exact_mod_cast (by omega : (-((n + 1 : ℕ) : ℤ)) < 0)
    rw [hneg, sub_zero]

theorem sumIffCoeff (hB : IsHomogeneousEvalCondition_3) (hK : FamCardCondition) {δ : ℕ} {G : SubfieldWittVectorCondition D}
    {X : Fin 3 → D⸨X⸩} (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {E : ℕ → SubfieldWittVectorCondition D} (hE : DegreeOfAevalCondition δ X E) (c : ℕ →₀ D) :
    (c.sum fun n a => a • genusInProof_4 δ E n) = 0 ↔
      ∃ y ∈ funcGtCardIdentity X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n :=
  ⟨coeffIdentity_245 hB hK hP hE c,
    fun ⟨_, hy, hc⟩ => sumEqZero_22 hB hK hP hE c hy hc⟩

end Domain

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DomainOrderTopSingleLeTheory
