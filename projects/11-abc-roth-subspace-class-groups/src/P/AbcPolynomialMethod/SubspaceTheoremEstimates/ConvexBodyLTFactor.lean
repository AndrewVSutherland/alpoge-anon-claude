import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa38
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa32
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth.Subspace
open _root_.NumberField NumberField.mixedEmbedding

namespace SpanFinsetEqZeroLtOfLeOfLtTheory

variable {K : Type} [Field K] [NumberField K]

theorem discrBound : 1 ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

def minkowskiBoundToReal_2 (K : Type) [Field K] [NumberField K] : ℝ := (minkowskiBound K 1).toReal

def convexBodyLTFactorInProof (K : Type) [Field K] [NumberField K] : ℝ :=
  (minkowskiBoundToReal_2 K + 1) / (convexBodyLTFactor K : ℝ)

theorem infinitePlaceIdentity_9 : minkowskiBoundToReal_2 K =
    (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by
  rw [minkowskiBoundToReal_2, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Int.norm_eq_abs]

theorem finrankBound_59 : minkowskiBoundToReal_2 K ≤ 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by
  rw [infinitePlaceIdentity_9]
  have h1 : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by
      norm_num)
  calc (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K
      ≤ 1 * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by gcongr
    _ = 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by ring

theorem valueNonneg_246 : 0 ≤ minkowskiBoundToReal_2 K := ENNReal.toReal_nonneg

theorem convexBodyLTFactorPos : 0 < (convexBodyLTFactor K : ℝ) := by
  have := convexBodyLTFactor_ne_zero K
  positivity

theorem valuePos_165 : 0 < convexBodyLTFactorInProof K := by
  unfold convexBodyLTFactorInProof
  have := convexBodyLTFactorPos (K := K)
  have := valueNonneg_246 (K := K)
  positivity

theorem expBound_120 : convexBodyLTFactorInProof K ≤
    Real.exp (((Module.finrank ℚ K : ℝ) + 1) * (1 + Real.log |(discr K : ℝ)|)) := by
  have hD1 := discrBound (K := K)
  set D := |(discr K : ℝ)| with hD
  set e := Module.finrank ℚ K with he
  have hfac : (1 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := by
    exact_mod_cast one_le_convexBodyLTFactor K
  have hm0 := valueNonneg_246 (K := K)
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hsq : √D ≤ D := by
    calc √D ≤ √(D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq (by linarith)
  have hp : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h1 : convexBodyLTFactorInProof K ≤ minkowskiBoundToReal_2 K + 1 := div_le_self (by linarith) hfac
  have h2 : minkowskiBoundToReal_2 K + 1 ≤ 2 ^ (e + 1) * D := by
    have := finrankBound_59 (K := K)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ e)]
  have h3 : (2 : ℝ) ^ (e + 1) ≤ Real.exp ((e : ℝ) + 1) := by
    have h2InProof_5 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (e + 1) ≤ Real.exp 1 ^ (e + 1) := pow_le_pow_left₀ (by norm_num) h2InProof_5 _
      _ = Real.exp ((e : ℝ) + 1) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have h4 : D ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
    calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
          nlinarith
  calc convexBodyLTFactorInProof K ≤ 2 ^ (e + 1) * D := h1.trans h2
    _ ≤ Real.exp ((e : ℝ) + 1) * Real.exp (((e : ℝ) + 1) * Real.log D) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (((e : ℝ) + 1) * (1 + Real.log D)) := by
        rw [← Real.exp_add]
        ring_nf

theorem minkowskiBoundEqENNReal_2 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp [mul_assoc]

theorem fractionalIdealPos (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    (map_ne_zero _).mpr I.ne_zero
  have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  exact_mod_cast this

theorem infinitePlaceDistinct_2 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (f : InfinitePlace K → NNReal)
    (h : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (minkowskiBoundToReal_2 K + 1) ≤ (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      ∀ w : InfinitePlace K, w a < f w := by
  apply exists_ne_zero_mem_ideal_lt
  rw [minkowskiBoundEqENNReal_2, convexBodyLT_volume]
  have hfin : minkowskiBound K 1 = ENNReal.ofReal (minkowskiBoundToReal_2 K) :=
    (ENNReal.ofReal_toReal (minkowskiBound_lt_top K 1).ne).symm
  have hN := fractionalIdealPos I
  rw [hfin, ← ENNReal.ofReal_mul hN.le]
  rw [show (convexBodyLTFactor K : ENNReal) * ((∏ w, f w ^ w.mult : NNReal) : ENNReal) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) by
    rw [show (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult =
        ((convexBodyLTFactor K * ∏ w, f w ^ w.mult : NNReal) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_mul, convexBodyLTFactor]]
  have hlt : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      minkowskiBoundToReal_2 K <
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (minkowskiBoundToReal_2 K + 1) := by nlinarith
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt' h (lt_of_le_of_lt (by
    have := valueNonneg_246 (K := K); positivity) hlt))]
  exact lt_of_lt_of_le hlt h

theorem aNeInfinitePlace (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (g : InfinitePlace K → ℝ) (hg : ∀ w, 0 < g w) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧ ∀ w : InfinitePlace K,
      w a * g w < (convexBodyLTFactorInProof K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
          ∏ w, g w ^ w.mult) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set X := convexBodyLTFactorInProof K *
    (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      ∏ w, g w ^ w.mult with hX
  have hN := fractionalIdealPos I
  have hK := valuePos_165 (K := K)
  have hG : 0 < ∏ w, g w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hg w) _)
  have hXPos : 0 < X := mul_pos (mul_pos hK hN) hG
  set ρ := X ^ ((Module.finrank ℚ K : ℝ)⁻¹) with hMaxSqrtEqMax
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hXPos _
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hNatDegreeStrictBound_2 : ρ ^ Module.finrank ℚ K = X := Real.rpow_inv_natCast_pow hXPos.le hd
  have hcondImpl : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      (minkowskiBoundToReal_2 K + 1) ≤
      (convexBodyLTFactor K : ℝ) * ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult := by
    have hprodImpl : ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult =
        convexBodyLTFactorInProof K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
      simp_rw [Real.coe_toNNReal _ (div_pos hρ (hg _)).le, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hNatDegreeStrictBound_2, hX]
      field_simp
    rw [hprodImpl]
    apply le_of_eq
    have := convexBodyLTFactorPos (K := K)
    unfold convexBodyLTFactorInProof
    field_simp
  obtain ⟨a, ha, ha0, hw⟩ := infinitePlaceDistinct_2 I (fun w => (ρ / g w).toNNReal) hcondImpl
  refine ⟨a, ha, ha0, fun w => ?_⟩
  have := hw w
  rw [Real.coe_toNNReal _ (div_pos hρ (hg w)).le] at this
  rwa [lt_div_iff₀ (hg w)] at this

theorem aDistinct_6 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      |((Algebra.norm ℚ a : ℚ) : ℝ)| ≤ convexBodyLTFactorInProof K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  obtain ⟨a, ha, ha0, hw⟩ := aNeInfinitePlace I (fun _ => 1) (fun _ => one_pos)
  refine ⟨a, ha, ha0, ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one] at hw
  have hN := fractionalIdealPos I
  have hK := valuePos_165 (K := K)
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h1 : ∏ w : InfinitePlace K, w a ^ w.mult ≤
      ∏ w : InfinitePlace K, ((convexBodyLTFactorInProof K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ)) ^
          ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w a) _)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg w a) (hw w).le _)
  rw [InfinitePlace.prod_eq_abs_norm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.rpow_inv_natCast_pow (mul_pos hK hN).le hd] at h1
  rw [← Rat.cast_abs]
  exact h1

theorem submoduleIff_16 {n : ℕ} (x : Fin n → K) (z : K) :
    z ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ↔
      ∃ c : Fin n → 𝓞 K, ∑ i, c i • x i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  show z ∈ Submodule.span (𝓞 K) (x '' ↑(Finset.univ : Finset (Fin n))) ↔ _
  rw [Finset.coe_univ, Set.image_univ]

theorem fractionalIdealMembership {n : ℕ} (x : Fin n → K) (i : Fin n) :
    x i ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x :=
  (submoduleIff_16 x _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

theorem fractionalIdealNeZero_2 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ≠ 0 := by
  rw [Ne, FractionalIdeal.spanFinset_eq_zero]
  intro h
  exact hx (funext fun i => h i (Finset.mem_univ i))

omit [NumberField K] in
theorem infiniteNormPos_2 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (w.pos_iff.2 hj)
    (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove j)

omit [NumberField K] in
theorem infiniteNormIdentity_3 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (t : K) :
    infiniteNorm w (t • x) = w t * infiniteNorm w x := by
  unfold infiniteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem finiteNormIdentity_2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (t : K) :
    finiteNorm v (t • x) = v t * finiteNorm v x := by
  unfold finiteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem finiteNormNonneg {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg (fun _ => apply_nonneg v _)

theorem finiteNormCons_2 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

theorem algebraMapLeOne_16 (v : FinitePlace K) (c : 𝓞 K) : v (algebraMap (𝓞 K) K c) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal c

theorem sumLeFiniteNorm {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (c : Fin n → 𝓞 K) :
    v (∑ i, c i • x i) ≤ finiteNorm v x := by
  classical
  have key : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i • x i) ≤ finiteNorm v x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [finiteNormNonneg]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine le_trans (FinitePlace.add_le v _ _) (max_le ?_ ih)
      rw [Algebra.smul_def, map_mul]
      calc v (algebraMap (𝓞 K) K (c j)) * v (x j) ≤ 1 * v (x j) :=
            mul_le_mul_of_nonneg_right (algebraMapLeOne_16 v _) (apply_nonneg _ _)
        _ = v (x j) := one_mul _
        _ ≤ finiteNorm v x := finiteNormCons_2 v x j
  exact key Finset.univ

theorem mulSupportGtFiniteNorm {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => finiteNorm v x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hsub : Function.mulSupport (fun v : FinitePlace K => finiteNorm v x) ⊆
      ⋃ i : {i : Fin n // x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K => v (x i.1)) := by
    intro v hvImpl
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hnot
    apply hvImpl
    have h1 : ∀ i, v (x i) ≤ 1 := by
      intro i
      by_cases hi : x i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · exact (hnot ⟨i, hi⟩).le
    apply le_antisymm (Real.iSup_le h1 zero_le_one)
    rw [← hnot ⟨j, hj⟩]
    exact finiteNormCons_2 v x j
  exact Set.Finite.subset (Set.finite_iUnion (fun i => FinitePlace.hasFiniteMulSupport i.2)) hsub

theorem oneLeNorm_13 {n : ℕ} (x : Fin n → K) (c : Fin n → 𝓞 K)
    (hz : ∑ i, c i • x i ≠ 0) :
    1 ≤ |((Algebra.norm ℚ (∑ i, c i • x i) : ℚ) : ℝ)| * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hz
  have hpf := prod_abs_eq_one hz
  rw [InfinitePlace.prod_eq_abs_norm] at hpf
  rw [← hpf, Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hz) (fun v => apply_nonneg v _)
    (mulSupportGtFiniteNorm x hx) (fun v => sumLeFiniteNorm v x c)

theorem isIntegralDistinct_7 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧ (∀ w : InfinitePlace K,
      w μ * infiniteNorm w x ≤ (convexBodyLTFactorInProof K ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
      0 < relativeLogHeight x := by
  set a := FractionalIdeal.spanFinset (𝓞 K) Finset.univ x with ha
  have ha0 : a ≠ 0 := fractionalIdealNeZero_2 x hx
  set auImpl : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := Units.mk0 a ha0 with hau
  set mulIdentity_60 : ℝ := (FractionalIdeal.absNorm a : ℝ) with mulIdentityFractionalIdeal
  have hNa : 0 < mulIdentity_60 := fractionalIdealPos auImpl
  set P : ℝ := ∏ᶠ v : FinitePlace K, finiteNorm v x with hPdef
  have hP : 0 ≤ P := finprod_nonneg (fun v => finiteNormNonneg v x)
  set m : InfinitePlace K → ℝ := fun w => infiniteNorm w x with hMEqAdd
  have hm : ∀ w, 0 < m w := fun w => infiniteNormPos_2 w x hx
  have hG : 0 < ∏ w, m w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hm w) _)
  have hK := valuePos_165 (K := K)
  have h1 : 1 ≤ convexBodyLTFactorInProof K * mulIdentity_60 * P := by
    obtain ⟨z, hz, hz0Impl, integerInProof_16⟩ := aDistinct_6 auImpl
    obtain ⟨c, rfl⟩ := (submoduleIff_16 x z).1 hz
    exact (oneLeNorm_13 x c hz0Impl).trans (mul_le_mul_of_nonneg_right integerInProof_16 hP)
  have hPosOfMulPosRightIdentity : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (mul_pos hK hNa).le
  have hLinearMapEqInfEqRight : relativeLogHeight x = (∏ w, m w ^ w.mult) * P := rfl
  obtain ⟨t, ht, ht0Impl, htwImpl⟩ := aNeInfinitePlace auImpl⁻¹ m hm
  have hSubringIdentity_4 : (FractionalIdeal.absNorm
      ((auImpl⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) = mulIdentity_60⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
    rfl
  rw [hSubringIdentity_4] at htwImpl
  set X := convexBodyLTFactorInProof K * mulIdentity_60⁻¹ * ∏ w, m w ^ w.mult with hX
  have hXPos : 0 < X := mul_pos (mul_pos hK (inv_pos.2 hNa)) hG
  have hXLeMax : X ≤ convexBodyLTFactorInProof K ^ 2 * relativeLogHeight x := by
    rw [hLinearMapEqInfEqRight]
    have hinv : mulIdentity_60⁻¹ ≤ convexBodyLTFactorInProof K * P := by
      rw [inv_eq_one_div, div_le_iff₀ hNa]
      calc 1 ≤ convexBodyLTFactorInProof K * mulIdentity_60 * P := h1
        _ = convexBodyLTFactorInProof K * P * mulIdentity_60 := by ring
    calc X = convexBodyLTFactorInProof K * (∏ w, m w ^ w.mult) * mulIdentity_60⁻¹ := by rw [hX]; ring
      _ ≤ convexBodyLTFactorInProof K * (∏ w, m w ^ w.mult) * (convexBodyLTFactorInProof            K * P) :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hK hG).le
      _ = convexBodyLTFactorInProof K ^ 2 * ((∏ w, m w ^ w.mult) * P) := by ring
  have hint : ∀ i, IsIntegral ℤ (t * x i) := by
    intro i
    have hmem : t * x i ∈ ((auImpl⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (auImpl : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul ht (fractionalIdealMembership x i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at hmem
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  refine ⟨t, ht0Impl, hint, fun w => ?_, by rw [hLinearMapEqInfEqRight]; exact mul_pos hG hPosOfMulPosRightIdentity⟩
  exact (htwImpl w).le.trans (Real.rpow_le_rpow hXPos.le hXLeMax (by positivity))

end SpanFinsetEqZeroLtOfLeOfLtTheory

theorem logDiscr_8 : NumberFieldFinrankCondition_41 kappa36 := by
  intro n d K _ _ hd x hx
  subst hd
  obtain ⟨μ, hμ0, hint, hw, hR⟩ := SpanFinsetEqZeroLtOfLeOfLtTheory.isIntegralDistinct_7 x hx
  set s : ℝ := 1 + Real.log |(discr K : ℝ)| with hs
  set κ := SpanFinsetEqZeroLtOfLeOfLtTheory.convexBodyLTFactorInProof K with hLogIdentity_6
  have hValueNonneg_22 : 0 < κ := SpanFinsetEqZeroLtOfLeOfLtTheory.valuePos_165
  have hD1 := SpanFinsetEqZeroLtOfLeOfLtTheory.discrBound (K := K)
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg hD1
    rw [hs]
    linarith
  have hExpIdentity_8 : κ ≤ Real.exp (((Module.finrank ℚ K : ℝ) + 1) * s) :=
    SpanFinsetEqZeroLtOfLeOfLtTheory.expBound_120
  have hC : ((kappa36 (Module.finrank ℚ K) : ℕ) : ℝ) * s =
      ((Module.finrank ℚ K : ℝ) + 1) * s + ((Module.finrank ℚ K : ℝ) + 1) * s := by
    simp only [kappa36]
    push_cast
    ring
  have hCardBound_13 : κ ^ 2 ≤ Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := by
    rw [hC, Real.exp_add, sq]
    exact mul_le_mul hExpIdentity_8 hExpIdentity_8 hValueNonneg_22.le (Real.exp_pos _).le
  have hE1 : 1 ≤ Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have hd1Impl : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  refine ⟨μ, hμ0, hint, fun w => ?_, ?_⟩
  · rw [SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormIdentity_3, Real.exp_add]
    have hRelativeLogHeightEqExp : relativeLogHeight x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Real.exp (affineHeight x) := by
      rw [Real.rpow_def_of_pos hR]
      unfold affineHeight
      rw [div_eq_mul_inv]
    have hNNRealIdentity_3 : (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := by
      calc (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
          ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s)) ^
              ((Module.finrank ℚ K : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hCardBound_13 (by positivity)
        _ ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hE1 (inv_le_one_of_one_le₀ hd1Impl)
        _ = Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) := Real.rpow_one _
    calc w μ * infiniteNorm w x ≤ (κ ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := hw w
      _ = relativeLogHeight x ^ ((Module.finrank ℚ K : ℝ)⁻¹) * (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hR.le, mul_comm]
      _ ≤ Real.exp (affineHeight x) * Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
          mul_le_mul (le_of_eq hRelativeLogHeightEqExp) hNNRealIdentity_3 (by positivity) (Real.exp_pos _).le
  · have hfin : ∏ᶠ v : FinitePlace K, finiteNorm v (μ • x) =
        (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
      simp_rw [SpanFinsetEqZeroLtOfLeOfLtTheory.finiteNormIdentity_2]
      exact finprod_mul_distrib (f := fun v : FinitePlace K => v μ)
        (g := fun v : FinitePlace K => finiteNorm v x) (FinitePlace.hasFiniteMulSupport hμ0)
        (SpanFinsetEqZeroLtOfLeOfLtTheory.mulSupportGtFiniteNorm x hx)
    have hpf := prod_abs_eq_one hμ0
    have hG0Impl : 0 < ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormPos_2 w x hx) _
    have hP0 : 0 ≤ ∏ᶠ v : FinitePlace K, finiteNorm v x :=
      finprod_nonneg fun v => SpanFinsetEqZeroLtOfLeOfLtTheory.finiteNormNonneg v x
    have hq0Impl : 0 ≤ ∏ᶠ v : FinitePlace K, v μ := finprod_nonneg fun v => apply_nonneg v μ
    have hRelativeLogHeightEqInfinitePlace_2 : relativeLogHeight x = (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm v x := rfl
    have hMulBound_25 : (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
        κ ^ 2 * relativeLogHeight x := by
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
          = ∏ w : InfinitePlace K, (w μ * infiniteNorm w x) ^ w.mult := by
            rw [← Finset.prod_mul_distrib]
            simp_rw [mul_pow]
        _ ≤ ∏ w : InfinitePlace K, ((κ ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (mul_nonneg (apply_nonneg _ _)
                (SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormPos_2 w x hx).le) _)
              (fun w _ => pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _)
                (SpanFinsetEqZeroLtOfLeOfLtTheory.infiniteNormPos_2 w x hx).le) (hw w) _)
        _ = κ ^ 2 * relativeLogHeight x := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              Real.rpow_inv_natCast_pow (mul_pos (pow_pos hValueNonneg_22 2) hR).le Module.finrank_pos.ne']
    have hNle : ∏ w : InfinitePlace K, w μ ^ w.mult ≤ κ ^ 2 * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
      refine le_of_mul_le_mul_right ?_ hG0Impl
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
          ≤ κ ^ 2 * relativeLogHeight x := hMulBound_25
        _ = κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm v x) *
            ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult := by rw [hRelativeLogHeightEqInfinitePlace_2]; ring
    have hE : Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2 ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s))⁻¹ * κ ^ 2
          ≤ (Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s))⁻¹ *
              Real.exp ((kappa36 (Module.finrank ℚ K) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left hCardBound_13 (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hfin]
    calc Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s))
        = Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) *
            ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) := by
          rw [hpf, mul_one]
      _ ≤ Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) *
            (κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNle hq0Impl) (Real.exp_pos _).le
      _ = (Real.exp (-((kappa36 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2) *
            ((∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) := by ring
      _ ≤ 1 * ((∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hP0 hq0Impl)
      _ = (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm v x := by ring

end ExplicitBounds.SubspaceTheorem
