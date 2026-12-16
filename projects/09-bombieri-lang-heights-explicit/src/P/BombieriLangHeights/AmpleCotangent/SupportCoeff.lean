import P.BombieriLangHeights.AmpleCotangent.NumberFieldLogHeightCondition
import P.BombieriLangHeights.AmpleCotangent.InductionOnEmpty
import P.BombieriLangHeights.AmpleCotangent.SumIdentity

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial

namespace AbsoluteValueCardCondition

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem supportBound (p p' : MvPolynomial σ K) : l1InProof v (p + p') ≤ l1InProof v p + l1InProof v p' := by
  classical
  have hsum : ∀ (r : MvPolynomial σ K) (S : Finset (σ →₀ ℕ)), r.support ⊆ S →
      l1InProof v r = ∑ μ ∈ S, v (r.coeff μ) :=
    fun r S h => Finset.sum_subset h fun μ _ hμ => by rw [notMem_support_iff.mp hμ, map_zero]
  rw [hsum _ _ support_add, hsum p _ Finset.subset_union_left, hsum p' _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

theorem supportBound_2 {α : Type} (s : Finset α) (f : α → MvPolynomial σ K) :
    l1InProof v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1InProof v (f i) :=
  Finset.le_sum_of_subadditive _ (by simp [l1InProof]) (supportBound v) _ _

theorem mulBoundInProof_498 (c : K) (p : MvPolynomial σ K) : l1InProof v (C c * p) ≤ v c * l1InProof v p := by
  have hsub : (C c * p).support ⊆ p.support := fun μ hμ =>
    mem_support_iff.mpr (right_ne_zero_of_mul (by simpa only [coeff_C_mul] using mem_support_iff.mp hμ))
  calc l1InProof v (C c * p) ≤ ∑ μ ∈ p.support, v ((C c * p).coeff μ) := by
        unfold l1InProof
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => v.nonneg _
    _ = v c * l1InProof v p := by simp only [coeff_C_mul, map_mul, l1InProof, Finset.mul_sum]

theorem mvPolynomialLeNatAbs_3 (c : K) : l1InProof v (C c : MvPolynomial σ K) ≤ v c := by
  have honeImpl : l1InProof v (1 : MvPolynomial σ K) ≤ 1 := by
    simpa using (inductionOnEmpty_3 K v σ ℕ ∅ fun _ => 1).1
  calc l1InProof v (C c : MvPolynomial σ K) = l1InProof v (C c * 1) := by rw [mul_one]
    _ ≤ v c * l1InProof v (1 : MvPolynomial σ K) := mulBoundInProof_498 v c          1
    _ ≤ v c := mul_le_of_le_one_right (v.nonneg c) honeImpl

theorem mvPolynomialBound_31 (c : K) : supportCoeff_5 v (C c : MvPolynomial σ K) ≤ v c := by
  classical
  refine Real.iSup_le (fun μ => ?_) (v.nonneg c)
  rw [coeff_C]
  split_ifs <;> simp

theorem coeffBound_22 (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ supportCoeff_5 v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact Real.iSup_nonneg fun _ => v.nonneg _

theorem powBoundInProof_294 (p : MvPolynomial σ K) (k : ℕ) : l1InProof v (p ^ k) ≤ l1InProof v p ^ k := by
  simpa using (inductionOnEmpty_3 K v σ ℕ (Finset.range k) fun _ => p).1

theorem powBoundInProof_1072 (hvImpl : IsNonarchimedean v) (p : MvPolynomial σ K) (k : ℕ) :
    supportCoeff_5 v (p ^ k) ≤ supportCoeff_5 v p ^ k := by
  simpa using (inductionOnEmpty_3 K v σ ℕ (Finset.range k) fun _ => p).2 hvImpl

theorem supportLeTotalDegree {τ : Type} [Fintype τ] (p : MvPolynomial (τ ⊕ τ) K) (d : ℕ)
    (h : ∀ μ ∈ p.support, ∀ x, μ x ≤ d) : p.support.card ≤ (d + 1) ^ (2 * Fintype.card τ) := by
  classical
  have hmaps : Set.MapsTo (fun μ : (τ ⊕ τ) →₀ ℕ => (μ : τ ⊕ τ → ℕ)) (p.support : Set ((τ ⊕ τ) →₀ ℕ))
      ((Fintype.piFinset fun _ : τ ⊕ τ => Finset.range (d + 1)) : Set (τ ⊕ τ → ℕ)) := by
    intro μ hμ
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun x => Finset.mem_range.mpr (Nat.lt_succ_of_le (h μ (Finset.mem_coe.mp hμ) x))
  have hinj : Set.InjOn (fun μ : (τ ⊕ τ) →₀ ℕ => (μ : τ ⊕ τ → ℕ)) p.support :=
    fun μ _ ν _ hμν => DFunLike.coe_injective hμν
  calc p.support.card ≤ (Fintype.piFinset fun _ : τ ⊕ τ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = (d + 1) ^ (2 * Fintype.card τ) := by simp [Fintype.card_piFinset, Fintype.card_sum, two_mul]

open Classical in
theorem mvPolynomialBound_10 {τ : Type} (Λ : Set τ) (z : τ → K) {q : ℕ} (y : Fin q → τ → K) (b l : τ)
    (hΛ : ∀ l ∈ Λ, z l ≠ 0) (hy : ∀ j, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) :
    l1InProof v ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) ≤
        q * v (z b) ^ (if l ∈ Λ then 0 else 1) ∧
      supportCoeff_5 v ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) ≤
        v (z b) ^ (if l ∈ Λ then 0 else 1) := by
  set u : K := if l ∈ Λ then (z l)⁻¹ else 1
  have hform : ((if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j : MvPolynomial (Fin q) K) =
      ∑ j, C (u * y j l) * X j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u]
    split_ifs <;> simp [C_mul, mul_assoc]
  have hcoeff : ∀ j, v (u * y j l) ≤ v (z b) ^ (if l ∈ Λ then 0 else 1) := fun j => by
    have hj := hy j
    simp only [u]
    split_ifs at hj ⊢ with hl
    · rw [map_mul, map_inv₀, pow_zero]
      exact (inv_mul_le_one₀ (v.pos (hΛ l hl))).mpr hj
    · rw [one_mul, pow_one]
      exact hj
  rw [hform]
  refine ⟨(AbsoluteValueMvPolynomialCondition_3.mvPolynomialLeSum_2 v _).trans ?_, AbsoluteValueMvPolynomialCondition_3.mvPolynomialLeB_2 v _ (by positivity) hcoeff⟩
  calc ∑ j, v (u * y j l) ≤ ∑ _j : Fin q, v (z b) ^ (if l ∈ Λ then 0 else 1) := Finset.sum_le_sum fun j _ => hcoeff j
    _ = q * v (z b) ^ (if l ∈ Λ then 0 else 1) := by simp

end AbsoluteValueCardCondition

open AbsoluteValueCardCondition

theorem supportCoeff_24 : AbsoluteValueCardCondition := by
  intro F _ v n τ _ Λ s z q y b b' a hτ hm hW hz hΛ hy
  classical
  set P := s.σ (a, b')
  set S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
  set V := v (z b)
  let g : τ ⊕ τ → MvPolynomial (Fin q) F :=
    Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ => v.nonneg _
  have hV0 : 0 ≤ V := v.nonneg _
  have hRangeEqSumNonneg : ∀ p : MvPolynomial (Fin q) F, 0 ≤ l1InProof v p := fun _ => Finset.sum_nonneg fun _ _ => v.nonneg _
  have hISupNonnegIdentity : ∀ p : MvPolynomial (Fin q) F, 0 ≤ supportCoeff_5 v p := fun _ => Real.iSup_nonneg fun _ => v.nonneg _
  have hcSImpl : ∀ μ ∈ P.support, v (P.coeff μ) ≤ S := fun μ hμ =>
    le_ciSup (f := fun p : Σ i, (s.σ i).support => v ((s.σ p.1).coeff p.2)) (Set.finite_range _).bddAbove
      ⟨(a, b'), ⟨μ, hμ⟩⟩
  have hexpImpl : aevalInProof_2 s z y b' a = ∑ μ ∈ P.support, C (P.coeff μ) * ∏ x, g x ^ μ x := by
    rw [aevalInProof_2, aeval_def, eval₂_eq', algebraMap_eq]
  have hdegImpl : ∀ μ ∈ P.support, ∑ l, μ (Sum.inl l) + ∑ l, (if l ∈ Λ then 0 else 1) * μ (Sum.inr l) = s.W ∧
      ∑ l, μ (Sum.inr l) = s.m := by
    intro μ hμ
    have h := s.homogeneous (a, b') (mem_support_iff.mp hμ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum] at h1 h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  have hmono : ∀ μ ∈ P.support, l1InProof v (∏ x, g x ^ μ x) ≤ (q : ℝ) ^ s.m * V ^ s.W ∧
      (IsNonarchimedean v → supportCoeff_5 v (∏ x, g x ^ μ x) ≤ V ^ s.W) := by
    intro μ hμ
    obtain ⟨hW', hm'⟩ := hdegImpl μ hμ
    have htan := fun l => mvPolynomialBound_10 v Λ z y b l hΛ fun j => hy j l
    have hpowImpl : ∀ k : τ → ℕ, (∏ l, ((q : ℝ) * V ^ (if l ∈ Λ then 0 else 1)) ^ k l) =
        (q : ℝ) ^ (∑ l, k l) * V ^ (∑ l, (if l ∈ Λ then 0 else 1) * k l) := by
      intro k
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul]
    have hPrimeFactorsIdentity : ∀ k : τ → ℕ, (∏ l, (V ^ (if l ∈ Λ then 0 else 1)) ^ k l) =
        V ^ (∑ l, (if l ∈ Λ then 0 else 1) * k l) := by
      intro k
      simp only [Finset.prod_pow_eq_pow_sum, ← pow_mul]
    refine ⟨?_, fun hvImpl => ?_⟩
    · calc l1InProof v (∏ x, g x ^ μ x) ≤ ∏ x, l1InProof v (g x ^ μ x) :=
            (inductionOnEmpty_3 F v (Fin q) (τ ⊕ τ) Finset.univ _).1
        _ ≤ ∏ x, l1InProof v (g x) ^ μ x :=
            Finset.prod_le_prod₀ (fun _ _ => hRangeEqSumNonneg _) fun x _ => powBoundInProof_294 v _ _
        _ = (∏ l, l1InProof v (g (Sum.inl l)) ^ μ (Sum.inl l)) *
              ∏ l, l1InProof v (g (Sum.inr l)) ^ μ (Sum.inr l) := Fintype.prod_sum_type _
        _ ≤ (∏ l, V ^ μ (Sum.inl l)) * ∏ l, ((q : ℝ) * V ^ (if l ∈ Λ then 0 else 1)) ^ μ (Sum.inr l) := by
            refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hRangeEqSumNonneg _) _) fun l _ => ?_)
              (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hRangeEqSumNonneg _) _) fun l _ => ?_)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (hRangeEqSumNonneg _) _)
              (Finset.prod_nonneg fun _ _ => pow_nonneg hV0 _)
            · exact pow_le_pow_left₀ (hRangeEqSumNonneg _) ((mvPolynomialLeNatAbs_3 v _).trans (hz l)) _
            · exact pow_le_pow_left₀ (hRangeEqSumNonneg _) (htan l).1 _
        _ = (q : ℝ) ^ s.m * V ^ s.W := by
            rw [hpowImpl, Finset.prod_pow_eq_pow_sum, hm', ← hW', pow_add]
            ring
    · calc supportCoeff_5 v (∏ x, g x ^ μ x) ≤ ∏ x, supportCoeff_5 v (g x ^ μ x) :=
            (inductionOnEmpty_3 F v (Fin q) (τ ⊕ τ) Finset.univ _).2 hvImpl
        _ ≤ ∏ x, supportCoeff_5 v (g x) ^ μ x :=
            Finset.prod_le_prod₀ (fun _ _ => hISupNonnegIdentity _) fun x _ => powBoundInProof_1072 v hvImpl _ _
        _ = (∏ l, supportCoeff_5 v (g (Sum.inl l)) ^ μ (Sum.inl l)) *
              ∏ l, supportCoeff_5 v (g (Sum.inr l)) ^ μ (Sum.inr l) := Fintype.prod_sum_type _
        _ ≤ (∏ l, V ^ μ (Sum.inl l)) * ∏ l, (V ^ (if l ∈ Λ then 0 else 1)) ^ μ (Sum.inr l) := by
            refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hISupNonnegIdentity _) _) fun l _ => ?_)
              (Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hISupNonnegIdentity _) _) fun l _ => ?_)
              (Finset.prod_nonneg fun _ _ => pow_nonneg (hISupNonnegIdentity _) _)
              (Finset.prod_nonneg fun _ _ => pow_nonneg hV0 _)
            · exact pow_le_pow_left₀ (hISupNonnegIdentity _) ((mvPolynomialBound_31 v _).trans (hz l)) _
            · exact pow_le_pow_left₀ (hISupNonnegIdentity _) (htan l).2 _
        _ = V ^ s.W := by
            rw [hPrimeFactorsIdentity, Finset.prod_pow_eq_pow_sum, ← hW', pow_add]
  have hbound : ∀ μ ∈ P.support, ∀ x, μ x ≤ 2 * n := by
    intro μ hμ x
    obtain ⟨hW', hm'⟩ := hdegImpl μ hμ
    cases x with
    | inl l =>
      have := Finset.single_le_sum (f := fun l => μ (Sum.inl l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
    | inr l =>
      have := Finset.single_le_sum (f := fun l => μ (Sum.inr l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      omega
  have hcard : (P.support.card : ℝ) ≤ (2 * n + 1) ^ (2 * n) := by
    have h := supportLeTotalDegree P (2 * n) hbound
    have h' : (2 * n + 1) ^ (2 * Fintype.card τ) ≤ (2 * n + 1) ^ (2 * n) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h.trans h'
  rw [hexpImpl]
  refine ⟨?_, fun hvImpl => ?_⟩
  · calc l1InProof v (∑ μ ∈ P.support, C (P.coeff μ) * ∏ x, g x ^ μ x)
        ≤ ∑ μ ∈ P.support, l1InProof v (C (P.coeff μ) * ∏ x, g x ^ μ x) := supportBound_2 v _ _
      _ ≤ ∑ _μ ∈ P.support, S * ((q : ℝ) ^ s.m * V ^ s.W) := Finset.sum_le_sum fun μ hμ =>
          (mulBoundInProof_498 v _ _).trans (mul_le_mul (hcSImpl μ hμ) (hmono μ hμ).1 (hRangeEqSumNonneg _) hS0)
      _ = P.support.card * (S * ((q : ℝ) ^ s.m * V ^ s.W)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * n + 1) ^ (2 * n) * (S * ((q : ℝ) ^ s.m * V ^ s.W)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * n + 1) ^ (2 * n) * q ^ s.m * S * V ^ s.W := by ring
  · have hB : 0 ≤ S * V ^ s.W := by positivity
    refine Real.iSup_le (fun ν => ?_) hB
    rw [coeff_sum]
    simp only [coeff_C_mul]
    refine Finset.sum_induction _ (fun x => v x ≤ S * V ^ s.W) (fun x x' hx hx' => (hvImpl x x').trans (max_le hx hx'))
      (by rw [map_zero]; exact hB) fun μ hμ => ?_
    rw [map_mul]
    exact mul_le_mul (hcSImpl μ hμ) ((coeffBound_22 v _ _).trans ((hmono μ hμ).2 hvImpl)) (v.nonneg _) hS0

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
