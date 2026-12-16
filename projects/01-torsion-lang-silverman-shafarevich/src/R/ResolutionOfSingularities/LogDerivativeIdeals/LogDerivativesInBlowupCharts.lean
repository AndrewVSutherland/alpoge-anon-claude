import Mathlib
import R.ResolutionOfSingularities.LogDerivativeIdeals.EtaleCoordinates
import R.ResolutionOfSingularities.LogDerivativeIdeals.DerivativesInBlowupCharts
import R.ResolutionOfSingularities.LogDerivativeIdeals.DerivIdealIterate
import R.ResolutionOfSingularities.LogDerivativeIdeals.LogDerivativeIdeal

namespace FunctorialResolution
namespace EtaleCoordinates_3

private theorem finset_sum_derivation_apply {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {μ : Type*} (u : Finset μ) (D : μ → Derivation R A A) (x : A) :
    (∑ j ∈ u, D j) x = ∑ j ∈ u, (D j) x := by
  classical
  refine Finset.induction_on u ?_ ?_
  · simp
  · intro b t hb ih
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih]
    simp

private theorem smul_derivation_apply {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (a : A) (D : Derivation R A A) (x : A) : (a • D) x = a * D x := by
  simp

variable (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
  (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
  [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
  (S₁ : Type*) [CommRing S₁] [Algebra k S₁] [Algebra (MvPolynomial ι k) S₁]
  [IsScalarTower k (MvPolynomial ι k) S₁] [Algebra.FormallyEtale (MvPolynomial ι k) S₁]
  (φ : S →ₐ[k] S₁) (T : Finset ι) (s : ι)

theorem partialDeriv_mem_sup_of_span_pow_mul_eq_map
    (hinImpl : ∀ i ∈ T, i ≠ s → φ (coordImpl k ι S i) = coordImpl k ι S₁ i * coordImpl k ι S₁ s)
    (hs : φ (coordImpl k ι S s) = coordImpl k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coordImpl k ι S i) = coordImpl k ι S₁ i)
    (hnzd : coordImpl k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (hiTImpl : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (L L' : Ideal S₁) (c : ℕ)
    (hJImpl : Ideal.span {coordImpl k ι S₁ s ^ (c + 1)} * L = Ideal.map φ J)
    (hD : Ideal.map φ (derivIdeal k J) ≤ Ideal.span {coordImpl k ι S₁ s ^ c} * L')
    (g : S₁) (hg : g ∈ L) :
    partialDeriv k ι S₁ i g ∈ L ⊔ L' := by
  have hmapspan : Ideal.span (⇑φ '' (J : Set S)) = Ideal.map φ J := by
    rw [← Ideal.map_span, Ideal.span_eq]
  have hgen : ∀ x ∈ (⇑φ '' (J : Set S)),
      partialDeriv k ι S₁ i x ∈ Ideal.span {coordImpl k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rintro _ ⟨f, hf, rfl⟩
    have h1 : partialDeriv k ι S₁ i (φ f)
        = coordImpl k ι S₁ s * φ (partialDeriv k ι S i f) :=
      partialDeriv_map_of_mem k ι S S₁ φ T s hinImpl hs hout i hiTImpl his f
    have h2 : φ (partialDeriv k ι S i f) ∈ Ideal.map φ (derivIdeal k J) :=
      Ideal.mem_map_of_mem φ
        (derivation_apply_mem_derivIdeal k J (partialDeriv k ι S i) (SetLike.mem_coe.mp hf))
    obtain ⟨z, hz, hzeq⟩ := Ideal.mem_span_singleton_mul.mp (hD h2)
    rw [h1, ← hzeq]
    exact Ideal.mem_span_singleton_mul.mpr ⟨z, Submodule.mem_sup_right hz, by ring⟩
  have hGT : Ideal.span (⇑φ '' (J : Set S))
      ≤ Ideal.span {coordImpl k ι S₁ s ^ (c + 1)} * (L ⊔ L') := by
    rw [hmapspan, ← hJImpl]
    exact Ideal.mul_mono_right le_sup_left
  have hmem : coordImpl k ι S₁ s ^ (c + 1) * g ∈ Ideal.span (⇑φ '' (J : Set S)) := by
    rw [hmapspan, ← hJImpl]
    exact Ideal.mem_span_singleton_mul.mpr ⟨g, hg, rfl⟩
  have key := derivation_apply_mem_of_mem_span (partialDeriv k ι S₁ i) hGT hgen hmem
  have hDy : partialDeriv k ι S₁ i (coordImpl k ι S₁ s) = 0 :=
    partialDeriv_coord_of_ne k ι S₁ i s his
  have hDypow : partialDeriv k ι S₁ i (coordImpl k ι S₁ s ^ (c + 1)) = 0 := by
    rw [Derivation.leibniz_pow, hDy, smul_zero, smul_zero]
  have hexpImpl : partialDeriv k ι S₁ i (coordImpl k ι S₁ s ^ (c + 1) * g)
      = coordImpl k ι S₁ s ^ (c + 1) * partialDeriv k ι S₁ i g := by
    rw [Derivation.leibniz, hDypow, smul_zero, add_zero, smul_eq_mul]
  rw [hexpImpl] at key
  obtain ⟨w, hw, hweqImpl⟩ := Ideal.mem_span_singleton_mul.mp key
  have hnz : coordImpl k ι S₁ s ^ (c + 1) ∈ nonZeroDivisors S₁ := pow_mem hnzd (c + 1)
  have h0 : (partialDeriv k ι S₁ i g - w) * coordImpl k ι S₁ s ^ (c + 1) = 0 := by
    linear_combination -hweqImpl
  have h1 : partialDeriv k ι S₁ i g - w = 0 :=
    (mem_nonZeroDivisors_iff.mp hnz).2 _ h0
  have h2 : partialDeriv k ι S₁ i g = w := by
    have h3 := congrArg (fun t => t + w) h1
    simpa using h3
  rw [h2]
  exact hw

theorem map_logDerivIdeal_le_span_pow_mul [Fintype ι]
    (hinImpl : ∀ i ∈ T, i ≠ s → φ (coordImpl k ι S i) = coordImpl k ι S₁ i * coordImpl k ι S₁ s)
    (hs : φ (coordImpl k ι S s) = coordImpl k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coordImpl k ι S i) = coordImpl k ι S₁ i)
    (hsTImpl : s ∈ T) (hnzd : coordImpl k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (hiTImpl : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ) (hm : 1 ≤ m)
    (hJImpl : Ideal.map φ J ≤ Ideal.span {coordImpl k ι S₁ s ^ m} * J₁) :
    Ideal.map φ (logDerivIdeal k (Ideal.span {coordImpl k ι S i}) J)
      ≤ Ideal.span {coordImpl k ι S₁ s ^ (m - 1)}
          * logDerivIdeal k (Ideal.span {coordImpl k ι S₁ i}) J₁ := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hJmem : ∀ f ∈ J, ∃ f₁ ∈ J₁, φ f = coordImpl k ι S₁ s ^ (e + 1) * f₁ := by
    intro f hf
    obtain ⟨f₁, hf₁, hfe⟩ := Ideal.mem_span_singleton_mul.mp (hJImpl (Ideal.mem_map_of_mem φ hf))
    exact ⟨f₁, hf₁, hfe.symm⟩
  have htan : ∀ j : ι, j ≠ i →
      partialDeriv k ι S₁ j ∈ tangentDerivations k (Ideal.span {coordImpl k ι S₁ i}) := by
    intro j hj
    rw [mem_tangentDerivations_span_singleton]
    rw [partialDeriv_coord_of_ne k ι S₁ j i hj]
    exact Submodule.zero_mem _
  have htanmul : (coordImpl k ι S₁ i) • partialDeriv k ι S₁ i
      ∈ tangentDerivations k (Ideal.span {coordImpl k ι S₁ i}) :=
    smul_mem_tangentDerivations k (Ideal.span {coordImpl k ι S₁ i})
      (Ideal.subset_span (Set.mem_singleton _)) (partialDeriv k ι S₁ i)
  rw [Ideal.map_le_iff_le_comap, logDerivIdeal_le_iff]
  refine ⟨?_, ?_⟩
  · intro f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := hJmem f hf
    refine Ideal.mem_span_singleton_mul.mpr ⟨coordImpl k ι S₁ s * f₁, ?_, ?_⟩
    · exact le_logDerivIdeal k (Ideal.span {coordImpl k ι S₁ i}) J₁ (J₁.mul_mem_left _ hf₁)
    · rw [hfe]; ring
  · intro D hD f hf
    rw [Ideal.mem_comap]
    obtain ⟨f₁, hf₁, hfe⟩ := hJmem f hf
    have hpd : ∀ j : ι, j ≠ i →
        partialDeriv k ι S₁ j f₁ ∈ logDerivIdeal k (Ideal.span {coordImpl k ι S₁ i}) J₁ := by
      intro j hj
      exact derivation_apply_mem_logDerivIdeal k (Ideal.span {coordImpl k ι S₁ i}) J₁
        (partialDeriv k ι S₁ j) (htan j hj) hf₁
    have hpdi : coordImpl k ι S₁ i * partialDeriv k ι S₁ i f₁
        ∈ logDerivIdeal k (Ideal.span {coordImpl k ι S₁ i}) J₁ := by
      have h := derivation_apply_mem_logDerivIdeal k (Ideal.span {coordImpl k ι S₁ i}) J₁
        ((coordImpl k ι S₁ i) • partialDeriv k ι S₁ i) htanmul hf₁
      rwa [smul_derivation_apply] at h
    have hDi : D (coordImpl k ι S i) ∈ Ideal.span {coordImpl k ι S i} :=
      (mem_tangentDerivations_span_singleton k (coordImpl k ι S i) D).mp hD
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hDi
    have hDf : φ (D f) = ∑ j : ι, φ (D (coordImpl k ι S j)) * φ (partialDeriv k ι S j f) := by
      have h0 : D f = ∑ j : ι, D (coordImpl k ι S j) * partialDeriv k ι S j f := by
        conv_lhs => rw [eq_sum_smul_partialDeriv k ι S D]
        rw [finset_sum_derivation_apply]
        exact Finset.sum_congr rfl (fun j _ => smul_derivation_apply _ _ _)
      rw [h0, map_sum]
      exact Finset.sum_congr rfl (fun j _ => map_mul φ _ _)
    rw [hDf]
    refine Ideal.sum_mem _ ?_
    intro j _
    by_cases hji : j = i
    · rw [hji]
      have h1 : φ (partialDeriv k ι S i f)
          = coordImpl k ι S₁ s ^ e * partialDeriv k ι S₁ i f₁ :=
        map_partialDeriv_eq_pow_mul_of_mem k ι S S₁ φ T s hinImpl hs hout hnzd i hiTImpl his f f₁ e hfe
      have h2 : φ (D (coordImpl k ι S i)) = φ a * (coordImpl k ι S₁ i * coordImpl k ι S₁ s) := by
        rw [← ha, map_mul, hinImpl i hiTImpl his]
      rw [h1, h2]
      exact Ideal.mem_span_singleton_mul.mpr
        ⟨φ a * coordImpl k ι S₁ s * (coordImpl k ι S₁ i * partialDeriv k ι S₁ i f₁),
          Ideal.mul_mem_left _ _ hpdi, by ring⟩
    · have hkeyImpl : φ (partialDeriv k ι S j f)
          ∈ Ideal.span {coordImpl k ι S₁ s ^ e}
              * logDerivIdeal k (Ideal.span {coordImpl k ι S₁ i}) J₁ := by
        by_cases hjT : j ∈ T
        · by_cases hjs : j = s
          · rw [hjs]
            have h1 := map_partialDeriv_self_eq_pow_mul k ι S S₁ φ T s hinImpl hs hout hsTImpl hnzd f f₁ e hfe
            have hbrImpl : coordImpl k ι S₁ s * partialDeriv k ι S₁ s f₁ + ((e + 1 : ℕ) : S₁) * f₁
                - ∑ l ∈ T.erase s, coordImpl k ι S₁ l * partialDeriv k ι S₁ l f₁
                ∈ logDerivIdeal k (Ideal.span {coordImpl k ι S₁ i}) J₁ := by
              refine Ideal.sub_mem _ (Ideal.add_mem _ ?_ ?_) ?_
              · exact Ideal.mul_mem_left _ _ (hpd s his.symm)
              · exact Ideal.mul_mem_left _ _
                  (le_logDerivIdeal k (Ideal.span {coordImpl k ι S₁ i}) J₁ hf₁)
              · refine Ideal.sum_mem _ ?_
                intro l _
                by_cases hli : l = i
                · rw [hli]; exact hpdi
                · exact Ideal.mul_mem_left _ _ (hpd l hli)
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, hbrImpl, rfl⟩
          · have h1 :=
              map_partialDeriv_eq_pow_mul_of_mem k ι S S₁ φ T s hinImpl hs hout hnzd j hjT hjs f f₁ e hfe
            rw [h1]
            exact Ideal.mem_span_singleton_mul.mpr ⟨_, hpd j hji, rfl⟩
        · have h1 :=
            map_partialDeriv_eq_pow_mul_of_notMem k ι S S₁ φ T s hinImpl hs hout hsTImpl j hjT f f₁ e hfe
          rw [h1]
          exact Ideal.mem_span_singleton_mul.mpr
            ⟨coordImpl k ι S₁ s * partialDeriv k ι S₁ j f₁,
              Ideal.mul_mem_left _ _ (hpd j hji), by ring⟩
      exact Ideal.mul_mem_left _ _ hkeyImpl

theorem map_logDerivIdealIterate_le_span_pow_mul [Fintype ι]
    (hinImpl : ∀ i ∈ T, i ≠ s → φ (coordImpl k ι S i) = coordImpl k ι S₁ i * coordImpl k ι S₁ s)
    (hs : φ (coordImpl k ι S s) = coordImpl k ι S₁ s)
    (hout : ∀ i ∉ T, φ (coordImpl k ι S i) = coordImpl k ι S₁ i)
    (hsTImpl : s ∈ T) (hnzd : coordImpl k ι S₁ s ∈ nonZeroDivisors S₁)
    (i : ι) (hiTImpl : i ∈ T) (his : i ≠ s)
    (J : Ideal S) (J₁ : Ideal S₁) (m : ℕ)
    (hJImpl : Ideal.map φ J ≤ Ideal.span {coordImpl k ι S₁ s ^ m} * J₁)
    (j : ℕ) (hj : j ≤ m) :
    Ideal.map φ (logDerivIdealIterate k (Ideal.span {coordImpl k ι S i}) j J)
      ≤ Ideal.span {coordImpl k ι S₁ s ^ (m - j)}
          * logDerivIdealIterate k (Ideal.span {coordImpl k ι S₁ i}) j J₁ := by
  revert hj
  induction j with
  | zero =>
      intro _
      rw [logDerivIdealIterate_zero, logDerivIdealIterate_zero, Nat.sub_zero]
      exact hJImpl
  | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := map_logDerivIdeal_le_span_pow_mul k ι S S₁ φ T s hinImpl hs hout hsTImpl hnzd i hiTImpl his
        (logDerivIdealIterate k (Ideal.span {coordImpl k ι S i}) j J)
        (logDerivIdealIterate k (Ideal.span {coordImpl k ι S₁ i}) j J₁) (m - j) (by omega) h1
      rw [logDerivIdealIterate_succ, logDerivIdealIterate_succ]
      have hsub : m - j - 1 = m - (j + 1) := by omega
      rwa [hsub] at h2

end EtaleCoordinates_3
end FunctorialResolution
