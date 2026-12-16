import P.PointedCurveHeights.SmoothPlaneCurves.ToFunMapOne
import P.PointedCurveHeights.SmoothPlaneCurves.MkQMkQApply
import P.PointedCurveHeights.SmoothPlaneCurves.AevalDistinct
import P.PointedCurveHeights.SmoothPlaneCurves.RangeAeval
import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomialIff

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.CoeffMulSingleAddCoeffOrderTopNeTheory

open Arithmetic.MilnorWood.PlaneCurves Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreesDefDomainTheory

variable {K : Type} [Field K]

attribute [local instance 2000] Algebra.toModule

def subalgebraInProof_168 (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {y | ∃ (n : ℕ) (H : SubfieldWittVectorCondition K), H.IsHomogeneous n ∧ y * X 0 ^ n = aeval X H}
  mul_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', hHImpl, hb⟩
    refine ⟨n + m, H * H', hH.mul hHImpl, ?_⟩
    rw [map_mul, ← ha, ← hb]; ring
  one_mem' := ⟨0, 1, isHomogeneous_one _ _, by simp⟩
  add_mem' := by
    rintro a b ⟨n, H, hH, ha⟩ ⟨m, H', hHImpl, hb⟩
    refine ⟨n + m, H * MvPolynomial.X 0 ^ m + H' * MvPolynomial.X 0 ^ n, ?_, ?_⟩
    · exact (hH.mul (isHomogeneous_X_pow _ _)).add (by
        simpa [add_comm] using hHImpl.mul (isHomogeneous_X_pow 0 n))
    · simp only [map_add, map_mul, map_pow, aeval_X, ← ha, ← hb]; ring
  zero_mem' := ⟨0, 0, isHomogeneous_zero _ _ _, by simp⟩
  algebraMap_mem' c := ⟨0, C c, isHomogeneous_C _ c, by simp⟩

def subalgebraInProof_146 (X : Fin 3 → K⸨X⸩) : Subalgebra K K⸨X⸩ where
  carrier := {q | ∃ N : ℕ, q * X 0 ^ N ∈ (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range}
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, show a * b * (X 0 ^ n * X 0 ^ m) = (a * X 0 ^ n) * (b * X 0 ^ m) by ring]
    exact Subalgebra.mul_mem _ ha hb
  one_mem' := ⟨0, by simpa using Subalgebra.one_mem _⟩
  add_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    have hX : X 0 ∈ (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range := ⟨MvPolynomial.X 0, aeval_X _ _⟩
    refine ⟨n + m, ?_⟩
    rw [show (a + b) * X 0 ^ (n + m) = (a * X 0 ^ n) * X 0 ^ m + (b * X 0 ^ m) * X 0 ^ n by ring]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha (Subalgebra.pow_mem _ hX _))
      (Subalgebra.mul_mem _ hb (Subalgebra.pow_mem _ hX _))
  zero_mem' := ⟨0, by simpa using Subalgebra.zero_mem _⟩
  algebraMap_mem' c := ⟨0, by simpa using Subalgebra.algebraMap_mem _ c⟩

def hahnSeriesSingle_5 (X : Fin 3 → K⸨X⸩) (E : ℕ → SubfieldWittVectorCondition K) (n : ℕ) : K⸨X⸩ :=
  HahnSeries.single (-(n + 1 : ℕ) : ℤ) 1 * aeval X (E n)

def hahnSeriesSingle_4 (δ : ℕ) (X : Fin 3 → K⸨X⸩) (ι : Fin (genusImpl δ)) : K⸨X⸩ :=
  HahnSeries.single (-((mvPolynomialLeCard δ ι).1.2 : ℤ)) 1 * X 2 ^ (mvPolynomialLeCard δ ι).1.1

def submoduleInProof_437 (X : Fin 3 → K⸨X⸩) (E : ℕ → SubfieldWittVectorCondition K) : Submodule K K⸨X⸩ :=
  Subalgebra.toSubmodule (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range ⊔ Subalgebra.toSubmodule (subalgebraInProof_168 X) ⊔
    Submodule.span K (Set.range (hahnSeriesSingle_5 X E))

variable {δ : ℕ} {G : SubfieldWittVectorCondition K} {X : Fin 3 → K⸨X⸩} {E : ℕ → SubfieldWittVectorCondition K}

lemma hahnSeriesEqOne_2 (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (j : ℕ) :
    HahnSeries.single (-(j : ℤ)) (1 : K) * X 0 ^ j = 1 := by
  rw [hP.2.2.2.1, HahnSeries.single_pow, HahnSeries.single_mul_single]
  simp

lemma isHomogeneousEqAeval_6 (hB : IsHomogeneousEvalCondition_3) (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {f : K⸨X⸩} (hf : f ∈ funcGtCardIdentity X) :
    (∃ (n : ℕ) (H : SubfieldWittVectorCondition K), H.IsHomogeneous n ∧ f * X 0 ^ n = aeval X H) ∧
      ∃ (n : ℕ) (H : SubfieldWittVectorCondition K), H.IsHomogeneous n ∧ f * X 2 ^ n = aeval X H := by
  obtain ⟨hG, -, -, hClosedBallMembership, hX1, ρ, hρ⟩ := hP
  rw [((hB δ K G hG).2 _ _ _ hρ).1 f] at hf
  refine (CMulEqSmulOfPowerSeriesCTheory.mvPolynomialIff_6 (by simp [hClosedBallMembership]) (by simp [hX1]) ?_ f).mp hf
  simpa using (hρ.2.1 2).1

lemma subalgebraBound_30 (hB : IsHomogeneousEvalCondition_3) (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) : funcGtCardIdentity X ≤ subalgebraInProof_168 X :=
  fun _ hf => (isHomogeneousEqAeval_6 hB hP hf).1

lemma aevalLeSubalgebra : (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range ≤ subalgebraInProof_146 X :=
  fun q hq => ⟨0, by simpa using hq⟩

lemma subalgebraBound_24 : subalgebraInProof_168 X ≤ subalgebraInProof_146 X := by
  rintro q ⟨n, H, -, h⟩
  exact ⟨n, H, h.symm⟩

private lemma algebraMapEqHahnSeries (c : K) : algebraMap K K⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma withTopLeOrderTop {x : K⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : K))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma withTopLeOrderTop_4 {x : K⸨X⸩} {a : ℤ} (h : ∀ i < a, x.coeff i = 0) :
    (a : WithTop ℤ) ≤ x.orderTop := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  exact HahnSeries.coeff_orderTop_ne hg.symm (h g (by rw [← hg] at hlt; exact_mod_cast hlt))

private lemma withTopLeOrderTop_6 (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨-, -, -, hClosedBallMembership, hX1, ρ, hρ⟩ := hP
  intro i
  apply withTopLeOrderTop_4
  intro m hm
  fin_cases i
  · simp [hClosedBallMembership, HahnSeries.coeff_single, show m ≠ 1 by omega]
  · simp [hX1, HahnSeries.coeff_one, show m ≠ 0 by omega]
  · exact (hρ.2.1 2).2 m hm

private lemma withTopLeAeval (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (F : SubfieldWittVectorCondition K) :
    ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMapEqHahnSeries]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (withTopLeOrderTop_6 hP i)

lemma aevalEqZero_187 (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (F : SubfieldWittVectorCondition K) {m : ℤ} (hm : m < 0) : (aeval X F).coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hm) (withTopLeAeval hP F))

lemma aevalIdentity_189 (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hE : DegreeOfAevalCondition δ X E) (n : ℕ) {i : ℤ} (hi : i ≤ n) :
    (aeval X (E n)).coeff i = if i = 0 then 1 else 0 := by
  obtain ⟨-, ⟨u, ⟨U, rfl⟩, hu⟩, -, -⟩ := hE n
  have h2 : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * aeval X U).orderTop := by
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 : ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
      obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
      apply withTopLeOrderTop_4
      intro m hm
      rcases lt_or_eq_of_le (show m ≤ 0 by omega) with h | h
      · exact (hρ.2.1 2).2 m h
      · subst h; simpa using (hρ.2.1 2).1
    have := add_le_add (withTopLeOrderTop h1 (n + 1)) (withTopLeAeval hP U)
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz : (X 2 ^ (n + 1) * aeval X U).coeff i = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by push_cast; exact_mod_cast (by omega : i < n + 1)) h2)
  have := congrArg (fun x : K⸨X⸩ => x.coeff i) hu
  simp only [HahnSeries.coeff_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [hz, sub_eq_zero] at this
  rw [← this, HahnSeries.coeff_one]
  split_ifs <;> rfl

lemma subalgebraMembership_13 (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (ι : Fin (genusImpl δ)) : hahnSeriesSingle_4 δ X ι ∈ subalgebraInProof_146 X := by
  refine ⟨(mvPolynomialLeCard δ ι).1.2, MvPolynomial.X 2 ^ (mvPolynomialLeCard δ ι).1.1, ?_⟩
  rw [hahnSeriesSingle_4, mul_comm (HahnSeries.single _ _), mul_assoc, hahnSeriesEqOne_2 hP, mul_one]
  simp

lemma powEqAeval_18 (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (n : ℕ) :
    hahnSeriesSingle_5 X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [hahnSeriesSingle_5, mul_comm (HahnSeries.single _ _), mul_assoc, hahnSeriesEqOne_2 hP, mul_one]

lemma submoduleLeSubalgebra (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) : submoduleInProof_437 X E ≤ Subalgebra.toSubmodule (subalgebraInProof_146 X) := by
  refine sup_le (sup_le ?_ ?_) ?_
  · exact fun q hq => aevalLeSubalgebra hq
  · exact fun q hq => subalgebraBound_24 hq
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, E n, (powEqAeval_18 hP n).symm⟩

lemma qMemSubalgebra (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hE : DegreeOfAevalCondition δ X E) {q : K⸨X⸩} (hq : q ∈ subalgebraInProof_146 X)
    {N : ℕ} (hz : q * X 2 ^ N ∈ (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range) :
    q ∈ Subalgebra.toSubmodule (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range ⊔
      Submodule.span K (Set.range (hahnSeriesSingle_5 X E)) := by
  obtain ⟨inlInr_2, hq0Impl⟩ := hq
  set S := (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hPowEqHahnSeries : ∀ k : ℕ, X 0 ^ k = HahnSeries.single (k : ℤ) 1 := fun k => by
    rw [hP.2.2.2.1, HahnSeries.single_pow, one_pow]; simp
  set L := max inlInr_2 N
  set v := q - ∑ n ∈ Finset.range inlInr_2, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * hahnSeriesSingle_5 X E n with hvdef
  have hz2 : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    obtain ⟨-, -, -, -, -, ρ, hρ⟩ := hP
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · subst h; simpa using (hρ.2.1 2).1
  have hqc : ∀ m : ℤ, m < -(inlInr_2 : ℤ) → q.coeff m = 0 := by
    intro m hm
    obtain ⟨F, hF⟩ := hq0Impl
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hF
    have h := aevalEqZero_187 hP F (m := m + inlInr_2) (by omega)
    rw [hF, hPowEqHahnSeries, HahnSeries.coeff_mul_single_add, mul_one] at h
    exact h
  have hpc : ∀ (n : ℕ) (m : ℤ), m < 0 → (hahnSeriesSingle_5 X E n).coeff m = if m = -(n + 1 : ℕ) then 1 else 0 := by
    intro n m hm
    rw [hahnSeriesSingle_5, HahnSeries.coeff_single_mul, one_mul, aevalIdentity_189 hP hE n (by push_cast; omega)]
    push_cast
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  have hvImpl : v ∈ S := by
    obtain ⟨-, hu, hw, ht⟩ := hE L
    refine OrderTopNegOrderTopSingleLeTheory.rangeAeval hP.2.2.2.1 hP.2.2.2.2.1 hz2 (N := inlInr_2) (M := L + 1)
      (by omega) (AlgHom.mem_range_self _ _) hu hw ht ?_ ?_ ?_
    · intro m hm
      rw [hvdef, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
      simp only [algebraMapEqHahnSeries, HahnSeries.coeff_single_mul, sub_zero, hpc _ m hm, mul_ite, mul_one,
        mul_zero]
      by_cases hmN : -(inlInr_2 : ℤ) ≤ m
      · rw [Finset.sum_eq_single_of_mem (-m - 1).toNat (by simp; omega)]
        · rw [if_pos (by omega), show (-(((-m - 1).toNat + 1 : ℕ) : ℤ)) = m by omega, sub_self]
        · intro b _ hb
          rw [if_neg (by omega)]
      · rw [hqc m (by omega), Finset.sum_eq_zero (fun b hb => by
          rw [if_neg (by simp at hb; omega)]), sub_zero]
    · rw [hvdef, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ hq0Impl (Subalgebra.sum_mem _ fun n hn => ?_)
      have hn' : n + 1 ≤ inlInr_2 := by simp at hn; omega
      rw [mul_assoc, show X 0 ^ inlInr_2 = X 0 ^ (n + 1) * X 0 ^ (inlInr_2 - (n + 1)) by
        rw [← pow_add]; congr 1; omega, ← mul_assoc (hahnSeriesSingle_5 X E n), powEqAeval_18 hP]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) (Subalgebra.pow_mem _ (hX 0) _))
    · rw [hvdef, sub_mul, Finset.sum_mul]
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.sum_mem _ fun n hn => ?_)
      · rw [show X 2 ^ (L + 1) = X 2 ^ N * X 2 ^ (L + 1 - N) by
          rw [← pow_add]; congr 1; omega, ← mul_assoc]
        exact Subalgebra.mul_mem _ hz (Subalgebra.pow_mem _ (hX 2) _)
      · have hltImpl : n ≤ L := by simp at hn; omega
        obtain ⟨-, -, ⟨w, hwS, hw⟩, -⟩ := hE n
        have hAevalEqPow : hahnSeriesSingle_5 X    E n * X 2 ^ (n + 1) = w := by
          rw [hahnSeriesSingle_5, mul_assoc,   mul_comm (aeval X (E n)), hw, ← mul_assoc,
            hahnSeriesEqOne_2 hP,             one_mul]
        rw [mul_assoc, show X 2     ^ (L + 1) = X 2 ^ (n + 1) * X 2 ^ (L - n) by
          rw [← pow_add]; congr     1; omega, ← mul_assoc (hahnSeriesSingle_5 X E n), hAevalEqPow]
        exact Subalgebra.mul_mem    _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.mul_mem _     hwS (Subalgebra.pow_mem _ (hX 2) _))
  have hqv : q = v + ∑ n ∈ Finset.range inlInr_2, algebraMap K K⸨X⸩ (q.coeff (-(n + 1 : ℕ) : ℤ)) * hahnSeriesSingle_5 X E n := by
    rw [hvdef]; ring
  rw [hqv]
  refine Submodule.add_mem _ (Submodule.mem_sup_left hvImpl) (Submodule.mem_sup_right ?_)
  exact Submodule.sum_mem _ fun n _ => by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))

lemma mulMemSubalgebra (hB : IsHomogeneousEvalCondition_3) (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {f : K⸨X⸩} (hf : f ∈ funcGtCardIdentity X)
    {q : K⸨X⸩} (hq : q ∈ subalgebraInProof_146 X) : f * q ∈ subalgebraInProof_146 X :=
  Subalgebra.mul_mem _ (subalgebraBound_24 (subalgebraBound_30 hB hP hf)) hq

lemma powMemAeval_2 (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hE : DegreeOfAevalCondition δ X E) (n : ℕ) :
    hahnSeriesSingle_5 X E n * X 2 ^ (n + 1) ∈ (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range := by
  obtain ⟨-, -, ⟨w, hwS, hw⟩, -⟩ := hE n
  rw [hahnSeriesSingle_5, mul_assoc, mul_comm (aeval X (E n)), hw, ← mul_assoc, hahnSeriesEqOne_2 hP, one_mul]
  exact hwS

lemma mulMemSubmodule_16 (hB : IsHomogeneousEvalCondition_3) (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) (hE : DegreeOfAevalCondition δ X E)
    {f : K⸨X⸩} (hf : f ∈ funcGtCardIdentity X) {q : K⸨X⸩} (hq : q ∈ submoduleInProof_437 X E) : f * q ∈ submoduleInProof_437 X E := by
  obtain ⟨-, rootsInProof, PowLePowRightOneLeTwoCondition, -, hfz⟩ := isHomogeneousEqAeval_6 hB hP hf
  have key : ∀ x ∈ subalgebraInProof_146 X, ∀ M : ℕ, x * X 2 ^ M ∈ (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range →
      f * x ∈ submoduleInProof_437 X E := by
    intro x hx M hAevalEqRange
    have h := qMemSubalgebra hP hE (mulMemSubalgebra hB hP hf hx) (N := rootsInProof + M) (by
      rw [pow_add, show f * x * (X 2 ^ rootsInProof * X 2 ^ M) = (f * X 2 ^ rootsInProof) * (x * X 2 ^ M) by ring, hfz]
      exact Subalgebra.mul_mem _ (AlgHom.mem_range_self _ _) hAevalEqRange)
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
    rw [← hab]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ha)) (Submodule.mem_sup_right hb)
  suffices h : submoduleInProof_437 X E ≤ (submoduleInProof_437 X E).comap (LinearMap.mulLeft K f) from h hq
  refine sup_le (sup_le ?_ ?_) ?_
  · intro a ha
    exact key a (aevalLeSubalgebra ha) 0 (by simpa using ha)
  · intro b hb
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      (Subalgebra.mul_mem _ (subalgebraBound_30 hB hP hf) hb))
  · rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact key _ (submoduleLeSubalgebra hP (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self n))))
      (n + 1)
      (powMemAeval_2 hP hE n)

private lemma pEqPolynomial (N : Polynomial K) (hN : N ≠ 0) :
    ∃ (m : ℕ) (c : K) (h : Polynomial K), c ≠ 0 ∧ N = Polynomial.X ^ m * (Polynomial.C c + Polynomial.X * h) := by
  induction hd : N.natDegree using Nat.strong_induction_on generalizing N with
  | _ d ih =>
    by_cases h0 : N.coeff 0 = 0
    · have hN' : N = Polynomial.X * N.divX := by
        have := Polynomial.X_mul_divX_add N
        rw [h0, map_zero, add_zero] at this
        exact this.symm
      have hdivImpl : N.divX ≠ 0 := fun h => hN (by rw [hN', h, mul_zero])
      have hlt : N.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hd]
        have : N.natDegree ≠ 0 := by
          intro hz
          rw [Polynomial.natDegree_eq_zero] at hz
          obtain ⟨a, ha⟩ := hz
          rw [← ha, Polynomial.coeff_C_zero] at h0
          exact hN (by rw [← ha, h0, map_zero])
        omega
      obtain ⟨m, c, h, hc, he⟩ := ih _ hlt N.divX hdivImpl rfl
      exact ⟨m + 1, c, h, hc, by rw [hN', he, pow_succ]; ring⟩
    · exact ⟨0, N.coeff 0, N.divX, h0, by rw [pow_zero, one_mul, add_comm, Polynomial.X_mul_divX_add]⟩

lemma mulMemSubmodule_15 (hB : IsHomogeneousEvalCondition_3) (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {f : K⸨X⸩} (hf : f ∈ funcGtCardIdentity X)
    (rEqZero : f ≠ 0) {q : K⸨X⸩} (hq : q ∈ subalgebraInProof_146 X) :
    ∃ q' ∈ subalgebraInProof_146 X, f * q' - q ∈ submoduleInProof_437 X E := by
  obtain ⟨⟨n, F, -, hFMemIntermediateField⟩, -⟩ := isHomogeneousEqAeval_6 hB hP hf
  obtain ⟨L, hqL⟩ := hq
  have hClosedBallMembership : X 0 ≠ 0 := by
    rw [hP.2.2.2.1]; exact HahnSeries.single_ne_zero one_ne_zero
  have hF0 : aeval X F ≠ 0 := by rw [← hFMemIntermediateField]; exact mul_ne_zero rEqZero (pow_ne_zero _ hClosedBallMembership)
  obtain ⟨f', hAevalDistinctAlgHom, N, hN, linkInProof_3⟩ := NatDegreeDivXEqNatDegreeTsubOneEqTheory.aevalDistinct_7 hP (AlgHom.mem_range_self _ F) hF0
  obtain ⟨m, c, h, hc, rfl⟩ := pEqPolynomial N hN
  set S := (aeval X : SubfieldWittVectorCondition K →ₐ[K] K⸨X⸩).range
  have hX : ∀ i, X i ∈ S := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hSumMemRange_2 : Polynomial.aeval (X 0) h ∈ S := by
    have : Algebra.adjoin K {X 0} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hX 0))
    exact this (Polynomial.aeval_mem_adjoin_singleton K (X 0))
  set t : K⸨X⸩ := -(X 0 * Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹ with htdef
  have htS : t ∈ S := Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (hX 0) hSumMemRange_2))
    (Subalgebra.algebraMap_mem _ _)
  have hct : algebraMap K K⸨X⸩ c * (1 - t) = algebraMap K K⸨X⸩ c + X 0 * Polynomial.aeval (X 0) h := by
    have hcc : algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    rw [htdef]
    linear_combination (X 0 * Polynomial.aeval (X 0) h) * hcc
  have hHahnSeriesIdentity_16 : HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m = 1 := hahnSeriesEqOne_2 hP m
  set P : K⸨X⸩ := ∑ i ∈ Finset.range L, t ^ i
  have errInProof_14 : P ∈ S := Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ htS _
  refine ⟨f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1, ?_, ?_⟩
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ⟨L, hqL⟩) ⟨m, by rw [hHahnSeriesIdentity_16]; exact Subalgebra.one_mem _⟩
    exact aevalLeSubalgebra (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hAevalDistinctAlgHom
      (Subalgebra.pow_mem _ (hX 0) _)) (Subalgebra.algebraMap_mem _ _)) errInProof_14)
  · have hmainImpl : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) - q =
        -(t ^ L * q) := by
      have h1 : f * (f' * X 0 ^ n * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1) =
          (aeval X F * f') * algebraMap K K⸨X⸩ c⁻¹ * P * q * HahnSeries.single (-(m : ℤ)) 1 := by
        rw [← hFMemIntermediateField]; ring
      rw [h1, linkInProof_3]
      simp only [map_mul, map_pow, Polynomial.aeval_X, map_add, Polynomial.aeval_C]
      rw [← hct]
      have hgeom : (1 - t) * P = 1 - t ^ L := by
        rw [show (1 - t) * P = -((∑ i ∈ Finset.range L, t ^ i) * (t - 1)) by simp only [P]; ring, geom_sum_mul]
        ring
      calc X 0 ^ m * (algebraMap K K⸨X⸩ c * (1 - t)) * algebraMap K K⸨X⸩ c⁻¹ * P * q *
            HahnSeries.single (-(m : ℤ)) 1 - q
          = (HahnSeries.single (-(m : ℤ)) (1 : K) * X 0 ^ m) *
              (algebraMap K K⸨X⸩ c * algebraMap K K⸨X⸩ c⁻¹) * ((1 - t) * P) * q - q := by ring
        _ = -(t ^ L * q) := by
          rw [hHahnSeriesIdentity_16, ← map_mul, mul_inv_cancel₀ hc, map_one, hgeom]; ring
    rw [hmainImpl]
    refine Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
    obtain ⟨F', hF'⟩ := hqL
    have eNNRealOfReal_9 : t ^ L = X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L := by
      rw [← mul_pow]; congr 1; rw [htdef]; ring
    show t ^ L * q ∈ S
    rw [eNNRealOfReal_9, show X 0 ^ L * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L * q =
      (q * X 0 ^ L) * (-(Polynomial.aeval (X 0) h) * algebraMap K K⸨X⸩ c⁻¹) ^ L by ring]
    exact Subalgebra.mul_mem _ ⟨F', hF'⟩ (Subalgebra.pow_mem _ (Subalgebra.mul_mem _
      (Subalgebra.neg_mem _ hSumMemRange_2) (Subalgebra.algebraMap_mem _ _)) _)

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.CoeffMulSingleAddCoeffOrderTopNeTheory
