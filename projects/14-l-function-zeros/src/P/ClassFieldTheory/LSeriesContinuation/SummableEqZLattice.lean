import Mathlib
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.ExpConjIdentity
import P.ClassFieldTheory.LSeriesContinuation.UnitAddTorusMFourierCoeff
import P.ClassFieldTheory.LSeriesContinuation.Summable
import P.ClassFieldTheory.LSeriesContinuation.ExpEqVolume
import P.ClassFieldTheory.LSeriesContinuation.BasisOfFractionalIdealIdentity
import P.ClassFieldTheory.LSeriesContinuation.ContinuousConjIdentity

namespace DeductionImpl.LSeriesContinuation.AddSubmonoidIsFormCondition

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem integrableInProof_12 (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ)
    (hc : 0 < c) (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) : Integrable g := by
  have h : Integrable (fun z : mixedSpace K ↦ Real.exp (-c * ‖z‖ ^ 2)) := by
    refine (integrable_fun_norm_addHaar (volume : Measure (mixedSpace K))
      (f := fun y : ℝ ↦ Real.exp (-c * y ^ 2))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_sq hc
      (s := ((Module.finrank ℝ (mixedSpace K) - 1 : ℕ) : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (mixedSpace K) - 1); linarith)
    refine this.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_natCast]
  exact (h.const_mul C).mono' hg.aestronglyMeasurable (ae_of_all _ hgd)

private theorem conjIdentityIdentity_10 (x y : mixedSpace K) : conjIdentity K x y = conjIdentity K y x := by
  unfold conjIdentity
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm (x.2 _)]

private theorem conjIdentityEqZero_2 (y : mixedSpace K) : conjIdentity K 0 y = 0 := by
  simp [conjIdentity]

private theorem injectiveInProof_160 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K) :
    Function.Injective fun k : ι → ℤ ↦ ∑ j, (k j : ℚ) • v j := by
  intro k k' h
  have h' : v.equivFun.symm (fun j ↦ (k j : ℚ)) = v.equivFun.symm (fun j ↦ (k' j : ℚ)) := by
    simpa [Module.Basis.equivFun_symm_apply] using h
  funext j
  exact_mod_cast congrFun (v.equivFun.symm.injective h') j

private noncomputable def equivOfBijective_9 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) : (ι → ℤ) ≃ S :=
  Equiv.ofBijective (fun k ↦ ⟨∑ j, (k j : ℚ) • v j, (hS _).2 ⟨k, rfl⟩⟩)
    ⟨fun k k' h ↦ injectiveInProof_160 v (congrArg Subtype.val h),
     fun x ↦ by obtain ⟨k, hk⟩ := (hS x).1 x.2; exact ⟨k, Subtype.ext hk.symm⟩⟩

private theorem sumIdentity_772 {ι : Type*} [Fintype ι] (v : Module.Basis ι ℚ K)
    (S : Set K) (hS : ∀ x, x ∈ S ↔ ∃ k : ι → ℤ, x = ∑ j, (k j : ℚ) • v j) (k : ι → ℤ) :
    ((equivOfBijective_9 v S hS k : S) : K) = ∑ j, (k j : ℚ) • v j := rfl

private theorem basisOfFractionalIdealIdentity_2 (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0) (x : K) :
    x ∈ (M : Set K) ↔ ∃ k : Module.Free.ChooseBasisIndex ℤ (Units.mk0 M hM) → ℤ,
      x = ∑ j, (k j : ℚ) • basisOfFractionalIdeal K (Units.mk0 M hM) j := by
  rw [← show x ∈ ((Units.mk0 M hM : FractionalIdeal (𝓞 K)⁰ K) : Set K) ↔ x ∈ (M : Set K) from
    Iff.rfl, ← mem_span_basisOfFractionalIdeal, Submodule.mem_span_range_iff_exists_fun]
  simp_rw [← Int.cast_smul_eq_zsmul ℚ]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private theorem mixedEmbeddingIdentity_5 {ι : Type*} [Fintype ι] (v : ι → K) (k : ι → ℤ) :
    mixedEmbedding K (∑ j, (k j : ℚ) • v j) = ∑ j, (k j : ℝ) • mixedEmbedding K (v j) := by
  simp only [map_sum, Int.cast_smul_eq_zsmul, map_zsmul]

private theorem traceIdentity_64 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℚ K) (i : ι) (k : ι → ℤ) :
    Algebra.trace ℚ K (v i * ∑ j, (k j : ℚ) • v.traceDual j) = k i := by
  simp [Finset.mul_sum, mul_smul_comm, map_sum, Module.Basis.trace_mul_traceDual]

private noncomputable def mixedSpaceInProof_7 {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) :
    (ι → ℝ) →ₗ[ℝ] mixedSpace K where
  toFun t := ∑ j, t j • w j
  map_add' s t := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a t := by simp [Finset.smul_sum, smul_smul]

private theorem mixedSpaceEqSum {ι : Type*} [Fintype ι] (w : ι → mixedSpace K) (t : ι → ℝ) :
    mixedSpaceInProof_7 w t = ∑ j, t j • w j := rfl

theorem summableEqZLattice (M : FractionalIdeal (𝓞 K)⁰ K) (hM : M ≠ 0)
    (g : mixedSpace K → ℂ) (hg : Continuous g) (C c : ℝ) (hc : 0 < c)
    (hgd : ∀ z, ‖g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2))
    (hNormLeExp_2 : ∀ z, ‖expConjIdentity K g z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) (r : K) :
    (Summable fun m : (M : Set K) ↦ g (mixedEmbedding K (r + m))) ∧
    (Summable fun b : DeductionImpl.LSeriesContinuation.hspanLinearMap (M : Set K) ↦ expConjIdentity K g (mixedEmbedding K b)) ∧
    ∑' m : (M : Set K), g (mixedEmbedding K (r + m)) =
      ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ∑' b : DeductionImpl.LSeriesContinuation.hspanLinearMap (M : Set K), expConjIdentity K g (mixedEmbedding K b) *
          exp (((2 * Real.pi * ((Algebra.trace ℚ K (r * b) : ℚ) : ℝ) : ℝ) : ℂ) * I) := by
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 M hM with hJImpl
  set wittVector_5 := basisOfFractionalIdeal K J with hValueEqZero_18
  set e := fractionalIdealLatticeBasis K J with he
  set cd := wittVector_5.traceDual with hcd
  have heImpl : ∀ i, e i = mixedEmbedding K (wittVector_5 i) := fun i ↦ fractionalIdealLatticeBasis_apply K J i
  set aEqB_32 := equivOfBijective_9 wittVector_5 (M : Set K) (basisOfFractionalIdealIdentity_2 M hM) with wittVector_137
  set natTheorGt := equivOfBijective_9 cd (DeductionImpl.LSeriesContinuation.hspanLinearMap (M : Set K)) (basisOfFractionalIdealIdentity M hM)
    with mixedSpaceInProof_8
  set β : (Module.Free.ChooseBasisIndex ℤ J → ℤ) → mixedSpace K :=
    fun k ↦ mixedEmbedding K (∑ j, (k j : ℚ) • cd j) with hAddIdentity_9
  set ψ := mixedSpaceInProof_7 (fun j ↦ mixedEmbedding K (cd j)) with hDerivativeEqPow
  have naturalInProof_69 : ∀ k, ψ (fun i ↦ (k i : ℝ)) = β k := by
    intro k
    simp only [hDerivativeEqPow, mixedSpaceEqSum, hAddIdentity_9, mixedEmbeddingIdentity_5]
  have hLamMembership_2 : ∀ t i, conjIdentity K (ψ t) (e i) = t i := by
    intro t i
    have h := conjIdentityIdentity_2 (K := K) 0 (e i) t (fun j ↦ mixedEmbedding K (cd j))
    rw [zero_add, conjIdentityEqZero_2, zero_add] at h
    rw [hDerivativeEqPow, mixedSpaceEqSum, h]
    simp only [heImpl, conjIdentityEqTrace, hcd, Module.Basis.trace_traceDual_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  have injectiveInProof_269 : Function.Injective ψ := by
    intro t t' h
    funext i
    rw [← hLamMembership_2 t i, ← hLamMembership_2 t' i, h]
  have effectiveForm_25 : ∀ k i, conjIdentity K (e i) (β k) = k i := by
    intro k i
    rw [heImpl, hAddIdentity_9, conjIdentityEqTrace, hcd, traceIdentity_64]
    simp
  have hgi : Integrable g := integrableInProof_12 g hg C c hc hgd
  set F : (Module.Free.ChooseBasisIndex ℤ J → ℝ) → ℂ :=
    fun t ↦ g (mixedEmbedding K r + ∑ i, t i • e i) with hArgIdentity
  have hFc : Continuous F :=
    hg.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).smul continuous_const))
  obtain ⟨C', hC'⟩ := normLeProd e.equivFun.symm.toLinearMap
    e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
  have hclosureImpl : ∀ t, ‖F t‖ ≤ C' * ∏ i, ((1 + |t i|) ^ 2)⁻¹ := by
    intro t
    simpa [hArgIdentity, Module.Basis.equivFun_symm_apply] using hC' t
  have hsF : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖F (fun i ↦ (k i : ℝ))‖ := by
    have := summableInProof_5 e.equivFun.symm.toLinearMap
      e.equivFun.symm.injective C c hc (mixedEmbedding K r) g hgd
    simpa [hArgIdentity, Module.Basis.equivFun_symm_apply] using this
  have hSDistinct : Summable fun k : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦ ‖expConjIdentity K g (β k)‖ := by
    have := summableInProof_5 ψ injectiveInProof_269 C c hc 0 (expConjIdentity K g) hNormLeExp_2
    simp only [zero_add, naturalInProof_69] at this
    exact this
  set integralIdentity : ℝ := (volume (ZSpan.fundamentalDomain e)).toReal with integralIdentityVolume
  have hint : ∀ n : Module.Free.ChooseBasisIndex ℤ J → ℤ,
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) =
        (integralIdentity : ℂ)⁻¹ * exp (((2 * Real.pi * conjIdentity K (mixedEmbedding K r) (β n) : ℝ) : ℂ) * I) *
          expConjIdentity K g (β n) := by
    intro n
    exact expEqVolume e g hgi (mixedEmbedding K r) (β n) n (effectiveForm_25 n)
  have hs : Summable fun n : Module.Free.ChooseBasisIndex ℤ J → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) := by
    simp_rw [hint]
    refine Summable.of_norm_bounded (hSDistinct.mul_left ‖(integralIdentity : ℂ)⁻¹‖) fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hP := expInProof_87 F hFc C' hclosureImpl hs 0
  simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one] at hP
  have iteratedDerivInProof_2 : ∀ k, g (mixedEmbedding K (r + (aEqB_32 k : K))) = F (fun i ↦ (k i : ℝ)) := by
    intro k
    rw [wittVector_137, sumIdentity_772, map_add, mixedEmbeddingIdentity_5, hArgIdentity]
    simp only [heImpl]
  have hvol : integralIdentity = ZLattice.covolume (mixedEmbedding.idealLattice K J) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice K J),
      measureReal_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [← aEqB_32.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, iteratedDerivInProof_2] using hsF
  · rw [← natTheorGt.summable_iff]
    refine Summable.of_norm ?_
    simpa only [Function.comp_apply, mixedSpaceInProof_8, sumIdentity_772, hAddIdentity_9] using hSDistinct
  · rw [← aEqB_32.tsum_eq, ← natTheorGt.tsum_eq]
    simp only [iteratedDerivInProof_2]
    rw [hP, ← hvol, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hint]
    simp only [hAddIdentity_9, conjIdentityEqTrace]
    rw [mul_assoc, mul_comm (cexp _)]
    rfl

end DeductionImpl.LSeriesContinuation.AddSubmonoidIsFormCondition
