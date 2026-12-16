import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.BirationalValuations.FinitePlaceLeFinrank
import P.ArithmeticHyperbolicity.BirationalValuations.HeightLeMult

noncomputable section

open NumberField Module

namespace Arithmetic.BombieriLang.IsSomeDetEqZeroOfColumnEqZeroTheory

theorem logEqPosLog {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (S : Finset ι) (g : ι → F) :
    Real.log (∏ a ∈ S, max 1 (w (g a))) = ∑ a ∈ S, Real.posLog (w (g a)) := by
  rw [Real.log_prod fun a _ ↦ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne']
  exact Finset.sum_congr rfl fun a _ ↦ (Real.posLog_eq_log_max_one (w.nonneg _)).symm

theorem logLePosLog {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {x : F} (hx : 1 < w x) :
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ Real.posLog (w x) := by
  have hx0 : 0 < w x := one_pos.trans hx
  have hinv : w x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hx
  have hle := CiSupLeHasFiniteMulSupportTheory.idealBound_7 w hinv
  rw [map_inv₀] at hle
  have hN : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal :=
    one_pos.trans (CiSupLeHasFiniteMulSupportTheory.idealStrictBound w)
  rw [Real.posLog_eq_log (by rw [abs_of_pos hx0]; exact hx.le)]
  exact Real.log_le_log hN ((inv_le_inv₀ hx0 hN).mp hle)

private lemma supportGtFinitePlace {F : Type} [Field F] [NumberField F] (z : F) :
    (fun w : FinitePlace F ↦ Real.posLog (w z)).support.Finite := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  refine (FinitePlace.hasFiniteMulSupport hz).subset fun w hw h ↦ hw ?_
  simp [h]

theorem heightLeInfinitePlace {F ι : Type} [Field F] [NumberField F] {n : ℕ} (x : Fin (n + 1) → F) (hx : x 0 ≠ 0)
    (A : InfinitePlace F → ℝ) (AddSubgroupMatrixWIdentityData : FinitePlace F → ℝ) (supportInProof_11 : AddSubgroupMatrixWIdentityData.support.Finite) (S : Finset ι) (y : ι → F)
    (T : Finset F) (L E m : ℝ) (hL : 0 ≤ L) (hE : 0 ≤ E) (hm : 0 ≤ m)
    (hinf : ∀ v : InfinitePlace F, Real.log (⨆ i, v (x i)) ≤ L + E * ∑ a ∈ S, Real.posLog (v (y a)) + m * A v)
    (hfin : ∀ w : FinitePlace F, Real.log (⨆ i, w (x i)) ≤
      m * AddSubgroupMatrixWIdentityData w + (E + m) * ∑ a ∈ S, Real.posLog (w (y a)) + m * ∑ c ∈ T, Real.posLog (w c)) :
    Height.logHeight x ≤ m * (∑ v : InfinitePlace F, v.mult * A v + ∑ᶠ w, AddSubgroupMatrixWIdentityData w) +
      (L + E + m) * (finrank ℚ F + ∑ a ∈ S, Height.logHeight₁ (y a) + ∑ c ∈ T, Height.logHeight₁ c) := by
  classical
  have hx' : x ≠ 0 := fun h ↦ hx (by simp [h])
  let U : Finset (FinitePlace F) := supportInProof_11.toFinset ∪ S.biUnion (fun a ↦ (supportGtFinitePlace (y a)).toFinset) ∪
    T.biUnion (fun c ↦ (supportGtFinitePlace c).toFinset)
  have hTU : AddSubgroupMatrixWIdentityData.support ⊆ U := fun w hw ↦ by simp [U, hw]
  have hyU : ∀ a ∈ S, (fun w : FinitePlace F ↦ Real.posLog (w (y a))).support ⊆ U := fun a ha w hw ↦ by
    simp only [U, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
      Set.Finite.coe_toFinset]
    exact Or.inl (Or.inr ⟨a, ha, hw⟩)
  have hcU : ∀ c ∈ T, (fun w : FinitePlace F ↦ Real.posLog (w c)).support ⊆ U := fun c hc w hw ↦ by
    simp only [U, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
      Set.Finite.coe_toFinset]
    exact Or.inr ⟨c, hc, hw⟩
  let B : FinitePlace F → ℝ := fun w ↦
    m * AddSubgroupMatrixWIdentityData w + (E + m) * ∑ a ∈ S, Real.posLog (w (y a)) + m * ∑ c ∈ T, Real.posLog (w c)
  have hBUImpl : B.support ⊆ U := by
    intro w hw
    by_contra h
    apply hw
    have h1 : AddSubgroupMatrixWIdentityData w = 0 := Function.notMem_support.mp fun h' ↦ h (hTU h')
    have h2 : ∀ a ∈ S, Real.posLog (w (y a)) = 0 := fun a ha ↦
      Function.notMem_support.mp fun h' ↦ h (hyU a ha h')
    have h3 : ∀ c ∈ T, Real.posLog (w c) = 0 := fun c hc ↦
      Function.notMem_support.mp fun h' ↦ h (hcU c hc h')
    simp [B, h1, Finset.sum_eq_zero h2, Finset.sum_eq_zero h3]
  have hmainImpl := CiSupLeHasFiniteMulSupportTheory.heightLeMult hx'
    (fun v ↦ L + E * ∑ a ∈ S, Real.posLog (v (y a)) + m * A v) B (U.finite_toSet.subset hBUImpl) hinf hfin
  rw [finsum_eq_sum_of_support_subset B hBUImpl] at hmainImpl
  rw [finsum_eq_sum_of_support_subset AddSubgroupMatrixWIdentityData hTU]
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  set I : F → ℝ := fun z ↦ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z)
  set J : F → ℝ := fun z ↦ ∑ w ∈ U, Real.posLog (w z)
  have hI0 : ∀ z, 0 ≤ I z := fun z ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hJ0Impl : ∀ z, 0 ≤ J z := fun z ↦ Finset.sum_nonneg fun w _ ↦ Real.posLog_nonneg
  have hh : ∀ z, (fun w : FinitePlace F ↦ Real.posLog (w z)).support ⊆ U →
      Height.logHeight₁ z = I z + J z := fun z hz ↦ by
    rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset _ hz]
  rw [Finset.sum_congr rfl fun a ha ↦ hh (y a) (hyU a ha), Finset.sum_congr rfl fun c hc ↦ hh c (hcU c hc),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (L + E * ∑ a ∈ S, Real.posLog (v (y a)) + m * A v) =
      L * finrank ℚ F + E * ∑ a ∈ S, I (y a) + m * ∑ v : InfinitePlace F, v.mult * A v := by
    have hIS : ∑ a ∈ S, I (y a) = ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ a ∈ S, Real.posLog (v (y a)) := by
      simp only [I, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hIS, ← hd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have e2 : ∑ w ∈ U, B w = m * ∑ w ∈ U, AddSubgroupMatrixWIdentityData w + (E + m) * ∑ a ∈ S, J (y a) + m * ∑ c ∈ T, J c := by
    simp only [B, J, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := U) (t := S), Finset.sum_comm (s := U) (t := T)]
  rw [e1, e2] at hmainImpl
  have hd0Impl : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have s1 := Finset.sum_nonneg fun a (_ : a ∈ S) ↦ hI0 (y a)
  have s2 := Finset.sum_nonneg fun a (_ : a ∈ S) ↦ hJ0Impl (y a)
  have s3Impl := Finset.sum_nonneg fun c (_ : c ∈ T) ↦ hI0 c
  have s4Impl := Finset.sum_nonneg fun c (_ : c ∈ T) ↦ hJ0Impl c
  nlinarith [mul_nonneg hL s1, mul_nonneg hL s2, mul_nonneg hL s3Impl, mul_nonneg hL s4Impl, mul_nonneg hE s3Impl,
    mul_nonneg hE s4Impl, mul_nonneg hm s1, mul_nonneg hm s3Impl, mul_nonneg hE hd0Impl, mul_nonneg hm hd0Impl, mul_nonneg hL s4Impl]

end Arithmetic.BombieriLang.IsSomeDetEqZeroOfColumnEqZeroTheory
