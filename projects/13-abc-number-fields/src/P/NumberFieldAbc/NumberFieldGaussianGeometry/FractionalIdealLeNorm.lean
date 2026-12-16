import P.NumberFieldAbc.NumberFieldGaussianGeometry.InfinitePlaceIsReal

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private def mixedSpaceInProof_2 (z : mixedSpace F) : mixedSpace F :=
  (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)

private theorem innerEqMixedSpace (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) =
        infinitePlaceIsReal_3 F (mixedSpaceInProof_2 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [infinitePlaceIsReal_3, mixedSpaceInProof_2, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring

private theorem addIdentity_440 (u u' v : mixedSpace F) :
    infinitePlaceIsReal_3 F (u + u') v = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u' v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem addIdentity_528 (u v v' : mixedSpace F) :
    infinitePlaceIsReal_3 F u (v + v') = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u v' := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re,
    Finset.sum_add_distrib]
  ring

private theorem mulIdentity_829 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F (c • u) v = c * infinitePlaceIsReal_3 F u v := by
  simp only [infinitePlaceIsReal_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

private theorem mulIdentity_427 (u x v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (x * v) = infinitePlaceIsReal_3 F (x * u) v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf

omit [NumberField F] in
private theorem injectiveMixedSpace : Function.Injective (mixedSpaceInProof_2 (F := F)) := by
  intro z z' h
  simp only [mixedSpaceInProof_2, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this

private theorem mulCommEq (u v : mixedSpace F) : infinitePlaceIsReal_3 F u v = infinitePlaceIsReal_3 F v u := by
  simp only [infinitePlaceIsReal_3, mul_comm]

private theorem valueEqZero_698 (u : mixedSpace F) : infinitePlaceIsReal_3 F u 0 = 0 := by
  simp [infinitePlaceIsReal_3]

private theorem normEqInfinitePlace_4 (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem euclideanLeNorm (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (mixedSpaceInProof_2 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [normEqInfinitePlace_4, normEqInfinitePlace_4 z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [mixedSpaceInProof_2, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
private theorem mulIdentity_660 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (c • v) = c * infinitePlaceIsReal_3 F u v := by
  rw [mulCommEq, mulIdentity_829, mulCommEq]

theorem fractionalIdealLeNorm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε)
    (y : withLpEuclidean F) (hy : y ≠ 0)
    (hSpanGtWithLp : ArithmeticAllDegreesFormCondition_5 (Submodule.span ℤ
        (Set.range fun p : 𝓞 F × 𝓞 F => mvPolynomialDvdAeval F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖mvPolynomialDvdAeval F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := mixedSpaceInProof_2 (e y₁)
  set q := mixedSpaceInProof_2 (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (mvPolynomialDvdAeval F x ε (a, b)) =
      infinitePlaceIsReal_3 F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + infinitePlaceIsReal_3 F (ε⁻¹ • q)
          (mixedEmbedding F b) := by
    intro a b
    have hs : mvPolynomialDvdAeval F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a),
        e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, innerEqMixedSpace, innerEqMixedSpace]
    change infinitePlaceIsReal_3 F p _ + infinitePlaceIsReal_3 F q _ = _
    simp only [addIdentity_440, addIdentity_528, mulIdentity_829, mulIdentity_660]
    rw [mulIdentity_427 q x]
    ring
  have hmem : ∀ a b : 𝓞 F, mvPolynomialDvdAeval F x ε ((a : F), (b : F)) ∈
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPolynomialDvdAeval F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := mixedEmbeddingEqU (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  obtain ⟨β, hβ, integerInProof_18⟩ := mixedEmbeddingEqU (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [integerInProof_18, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have hsizeInProof_3 : mvPolynomialDvdAeval F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : mvPolynomialDvdAeval F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β,
      hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have hq0Impl : q = mixedSpaceInProof_2 (e 0) := by simp [hq, hα0, mixedSpaceInProof_2]; rfl
    have hp0 : p = mixedSpaceInProof_2 (e 0) := by simp [hp, hα0, h2, mixedSpaceInProof_2]; rfl
    have hy1 : y₁ = 0 := e.injective (injectiveMixedSpace hp0)
    have hy2 : y₂ = 0 := e.injective (injectiveMixedSpace hq0Impl)
    apply hy
    have hyyImpl : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [hyyImpl, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hsizeInProof_3, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := euclideanLeNorm y₁
    have h2 := euclideanLeNorm y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]

end Arithmetic.AllDegreesForm
