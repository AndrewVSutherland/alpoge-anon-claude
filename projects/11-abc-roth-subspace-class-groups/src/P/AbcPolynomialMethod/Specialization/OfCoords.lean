import P.AbcPolynomialMethod.PowerBasisCoordinates.PolynomialMvPolynomial
import P.AbcPolynomialMethod.Specialization.ArithmeticSubmoduleMatrix
import P.AbcPolynomialMethod.Specialization.CardKey

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open NumberField Module Polynomial
open ExplicitBounds.AbsNormFinrankPosTheory (mulLeAdd_3 addLeMax_5 houseCanonicalEmbeddingEq endInProof_5 powLeMul arithmeticEqLog)
open DiscrNeZeroZsmulEqMulTheory (explicitBounds_13 NumberFieldPolynomialFinrankEqNull)

variable {F : Type} [Field F] [NumberField F]

def ofCoords {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

def addSubgroupInProof_25 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem ofCoordsEqSum {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    ofCoords θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

omit [NumberField F] in
theorem addIdentity_168 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ addSubgroupInProof_25 y w ↔
      ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  simp [addSubgroupInProof_25, funext_iff]

theorem ofCoordsLeAdd {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ}
    (hE : 0 ≤ E) (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) :
    Arithmetic.modularFormCard.varLocalHeight (ofCoords θ m i) ≤ E + d * Arithmetic.modularFormCard.varLocalHeight θ + d := by
  have h := sumLeLog Finset.univ (fun a : Fin d => m (i, a) • θ ^ (a : ℕ))
    (add_nonneg hE (mul_nonneg d.cast_nonneg (valueNonneg_7 θ))) fun a _ => by
      have := mul_le_mul_of_nonneg_right (Nat.cast_le.2 a.isLt.le) (valueNonneg_7 θ)
      linarith [addBound_42 (m (i, a)) (θ ^ (a : ℕ)), eBound_5 hE (hm a),
        powLeMul θ a]
  rwa [Finset.card_univ, Fintype.card_fin] at h

private theorem primitiveElementConstantBound {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co) (a : ℕ) :
    Arithmetic.modularFormCard.varLocalHeight (polynomialMvPolynomial_36 f θ a) ≤
      (d + 1) * explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F + d := by
  have hθ : Arithmetic.modularFormCard.varLocalHeight θ ≤ explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F := hT.lBound_3
  have hK : 0 ≤ (d + 1) * (explicitBounds_13 d : ℝ) * Arithmetic.modularFormCard.logDiscr F :=
    mul_nonneg (by positivity) (by linarith [oneBound_5 (F := F)])
  have h := sumLeLog (Finset.range (f.natDegree - a)) (fun i => f.coeff (a + 1 + i) • θ ^ i)
    (B := (d + 1) * explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F) hK fun i hi => by
      rw [Finset.mem_range, hT.natDegree_eq] at hi
      have := mul_le_mul (Nat.cast_le.2 (by omega : i ≤ d)) hθ (valueNonneg_7 θ) d.cast_nonneg
      have : Arithmetic.intLogHeight (f.coeff (a + 1 + i)) ≤ explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F :=
        hT.hArithmeticBound_2 (a + 1 + i)
      linarith [addBound_42 (f.coeff (a + 1 + i)) (θ ^ i), powLeMul θ i]
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.natDegree_eq]; exact_mod_cast d.sub_le a
  rw [Finset.card_range] at h
  exact h.trans (by linarith)

theorem submoduleMatrixCore {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumberFieldPolynomialFinrankEqNull F d θ f Δ co) {μ : Type} [Fintype μ]
    (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B) (hY : ∀ i, Arithmetic.modularFormCard.varLocalHeight (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B *
        Real.exp (Y + (d + 1) * explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F) < w)
    (finsuppSingle_53 : Real.log B + (d + 1) * explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, Arithmetic.modularFormCard.varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    ArithmeticSubmoduleMatrixCondition_5 ((addSubgroupInProof_25 y w).comap (ofCoords (d := d) θ)) w B := by
  classical
  intro l hl hdivImpl
  have hD := oneBound_5 (F := F)
  have hθ : Arithmetic.modularFormCard.varLocalHeight θ ≤ explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F := hT.lBound_3
  have integerInProof_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : 0 ≤ (d + 1) * (explicitBounds_13 d : ℝ) * Arithmetic.modularFormCard.logDiscr F :=
    mul_nonneg (by positivity) (by linarith)
  have hcoImpl : ∀ (j : Fin d) (p : μ × Fin d),
      |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤
        Real.exp (Y + (d + 1) * explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F) := by
    intro j p
    refine (expBound_31 _).trans (Real.exp_le_exp.2 ?_)
    have : Arithmetic.intLogHeight (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ Arithmetic.modularFormCard.varLocalHeight (θ ^ (j : ℕ) * y p.1) +
        explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F :=
      hT.arithmeticLeLog_2 _ _
    have := mul_le_mul (Nat.cast_le.2 j.isLt.le) hθ (valueNonneg_7 θ) d.cast_nonneg
    linarith [mulLeAdd_3 (θ ^ (j : ℕ)) (y p.1), powLeMul θ j, hY p.1]
  have hvan : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    refine Int.eq_zero_of_abs_lt_dvd (hdivImpl _ ?_) ?_
    · rw [AddSubgroup.mem_comap, addIdentity_168]
      refine ⟨Δ * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [ofCoordsEqSum, Pi.zero_apply, mul_zero, add_zero, mul_assoc, hT.mulEqSupport]
    · have : |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| < w := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
        calc ∑ p, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
            ≤ ∑ _p : μ × Fin d, (B : ℝ) *
                Real.exp (Y + (d + 1) * explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F) := by
              gcongr with p
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hl p) (hcoImpl j p) (abs_nonneg _) (by positivity)
          _ = _ := by simp [mul_assoc]
      exact_mod_cast this
  obtain ⟨hsum, hNeInProof⟩ := sumDistinct_3 hT y l hvan
  by_contra hAlgebraMapNeZero
  refine hNeInProof hAlgebraMapNeZero (hrel _ (fun i => ?_) hsum)
  have h := sumLeLog Finset.univ (fun a : Fin d => l (i, a) • polynomialMvPolynomial_36 f θ a)
    (B := Real.log B + ((d + 1) * explicitBounds_13 d * Arithmetic.modularFormCard.logDiscr F + d))
    (by linarith [Real.log_nonneg integerInProof_17, (d.cast_nonneg : (0 : ℝ) ≤ d)]) fun a _ => by
      linarith [addBound_42 (l (i, a)) (polynomialMvPolynomial_36 f θ a), primitiveElementConstantBound hT a,
        logBound_84 integerInProof_17 (by exact_mod_cast hl (i, a))]
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

theorem injectiveNeZero {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ)
    (hvImpl : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => ofCoords θ (v (e k)) i).det ≠ 0 := by
  classical
  let φ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hφ : ∀ m i, φ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := fun m i => by simp [φ]
  have hinj : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot'.2 fun m hm => funext fun p => by
    have h := congrFun hm p.1
    rw [hφ, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.1 hind (fun a => m (p.1, a)) h p.2
  let r : μ × Fin d → (μ → F) := fun b => φ fun p => (v b p : ℚ)
  have hr : LinearIndependent ℚ r := by
    refine LinearIndependent.map' ?_ φ hinj
    have h : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.2 hvImpl
    exact Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    simp [Module.finrank_pi_fintype, hd, Fintype.card_prod, mul_comm]
  have hspanImpl : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := fun z =>
    Submodule.span_le_restrictScalars ℚ F _
      (by rw [hr.span_eq_top_of_card_eq_finrank' hcard]; trivial)
  obtain ⟨s, hs, hspan', hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) :=
    Basis.mk hli (by rw [Subtype.range_coe, hspan']; exact fun z _ => hspanImpl z)
  let e₀ : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  choose e he using fun k : μ => hs (e₀.symm k).2
  have hdetImpl := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp _ e₀.symm.injective))
  refine ⟨e, fun h0 => hdetImpl.ne_zero ?_⟩
  have hmat : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => ofCoords θ (v (e k)) i) =
      Matrix.of fun k => ((e₀.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp [ofCoordsEqSum, r, hφ, Rat.smul_def, zsmul_eq_mul]
  have h1 := congrArg (algebraMap (𝓞 F) F) h0
  rw [RingHom.map_det, hmat, map_zero] at h1
  exact h1

theorem matrixNeArithmetic (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
      0 ≤ L → (∀ i, Arithmetic.modularFormCard.varLocalHeight (y i) ≤ Y) → L + Y + C * Arithmetic.modularFormCard.logDiscr F ≤ Real.log w →
      (∀ c : μ → 𝓞 F, (∀ i, Arithmetic.modularFormCard.varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
          Arithmetic.modularFormCard.varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * Arithmetic.modularFormCard.logDiscr F ∧
          Arithmetic.modularFormCard.varLocalHeight (t b) ≤ 2 * Real.log w ∧ Arithmetic.modularFormCard.varLocalHeight (v b i) ≤ 2 * Real.log w := by
  classical
  obtain ⟨addSubgroupInProof_2, hCr⟩ := mNeArithmetic_2 d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (explicitBounds_13 d : ℝ)
  set C₁ : ℝ := (d + 1) * K + 2 * d + M + 2 with hC₁
  set C₂ : ℝ := max addSubgroupInProof_2 0
  refine ⟨C₁ + d * K + 3 * M + 2 * d + C₂ + 3, fun F _ _ hd y w L Y hL hY hw hrel => ?_⟩
  set C : ℝ := C₁ + d * K + 3 * M + 2 * d + C₂ + 3 with hC
  set D : ℝ := Arithmetic.modularFormCard.logDiscr F
  have hD1 : 1 ≤ D := oneBound_5
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hM0Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hCD : C * D = C₁ * D + d * K * D + 3 * M * D + 2 * d * D + C₂ * D + 3 * D := by
    rw [hC]; ring
  have hAddEqBy_50 : (d + 1) * K * D + (2 * d + M + 2) ≤ C₁ * D := by
    rw [hC₁]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d + M + 2) (sub_nonneg.2 hD1)]
  have hMulEqLeTrans_16 : 0 ≤ C₁ * D := le_trans (by positivity) hAddEqBy_50
  have algebraMapInProof_159 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right hM0Impl hD1
  have hDBound : (d : ℝ) ≤ d * D := le_mul_of_one_le_right hd0Impl hD1
  have hMulEqMulNonneg_12 : 0 ≤ d * K * D := by positivity
  have hAddSubgroupEqMulLeMulOfNonnegRight : addSubgroupInProof_2 * D ≤ C₂ * D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have hMulEqMulNonneg_35 : 0 ≤ C₂ * D := mul_nonneg (le_max_right _ _) (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, by simp, isEmptyElim⟩
  have hY0Impl : 0 ≤ Y := (valueNonneg_7 (y i₀)).trans (hY i₀)
  have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h => by simp [h] at hw; linarith
  have hLogLeR : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have differentiableOnEqExp : 0 ≤ Real.log w := Real.log_nonneg hLogLeR
  set B : ℕ := ⌊Real.exp (L - C₁ * D)⌋₊
  obtain hB0 | hB1 := Nat.eq_zero_or_pos B
  ·
    have locInProof_62 : L < C₁ * D := by
      have := Nat.floor_eq_zero.1 hB0
      rw [← Real.exp_zero, Real.exp_lt_exp] at this
      linarith
    have valuationInProof_86 : Arithmetic.modularFormCard.varLocalHeight (w : 𝓞 F) = Real.log w := by
      have := arithmeticEqLog (F := F) w
      rwa [Int.cast_natCast, logIdentity_3 hw1] at this
    refine ⟨0, fun b i => (1 : Matrix μ μ (𝓞 F)) b i, ?_, fun b i => ?_⟩
    · have : (Matrix.of fun b i => (0 : μ → 𝓞 F) b * y i + w * (1 : Matrix μ μ (𝓞 F)) b i) =
          (w : 𝓞 F) • (1 : Matrix μ μ (𝓞 F)) := by
        ext b i
        simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ (by exact_mod_cast (by omega : w ≠ 0))
    · obtain rfl | h := eq_or_ne b i
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_eq, mul_one, valuationInProof_86, valueEqZero_33,
          endInProof_5]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.one_apply_ne h, mul_zero, valueEqZero_33]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  have integerInProof_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBle : (B : ℝ) ≤ Real.exp (L - C₁ * D) := Nat.floor_le (Real.exp_pos _).le
  have hExpEqLtFloorAddOne : Real.exp (L - C₁ * D) < B + 1 := Nat.lt_floor_add_one _
  obtain ⟨θ, f, Δ, co, hT⟩ := existsPolynomial F d hd
  have hθ : Arithmetic.modularFormCard.varLocalHeight θ ≤ K * D := hT.lBound_3
  have hsize : (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) < w := calc
    _ ≤ Real.exp M * Real.exp (L - C₁ * D) * Real.exp (Y + (d + 1) * K * D) := by
        gcongr
        linarith [Real.add_one_le_exp (M : ℝ)]
    _ = Real.exp (M + (L - C₁ * D) + (Y + (d + 1) * K * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp (Real.log w) := Real.exp_lt_exp.2 (by linarith)
    _ = w := Real.exp_log (by linarith)
  have finsuppSingle_53 : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by
    linarith [(Real.log_le_iff_le_exp (by linarith)).2 hBle]
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (addSubgroupInProof_25 y w).comap (ofCoords (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, addIdentity_168, map_zsmul]
    exact ⟨0, ofCoords θ m, fun i => by simp⟩
  obtain ⟨v, hNInProof_3, hdetImpl, hAlgOfSizeIdentity_4⟩ := cardKey
    arithmeticSubmoduleMatrix_8 (μ × Fin d) _ w B (by omega) hB1 hU
    (submoduleMatrixCore hT y w B hB1 hY hsize finsuppSingle_53 hrel)
  rw [← hM] at hAlgOfSizeIdentity_4
  obtain ⟨e, he⟩ := injectiveNeZero (NormEmbeddingLeHousePowerBasisTheory.linearIndependentGtPow_3 d θ
      hT.linearIndependent) hd v hdetImpl
  choose P U hP using fun k => (addIdentity_168 y w _).1 (AddSubgroup.mem_comap.1 (hNInProof_3 (e k)))
  choose T hentryInProof hentryInProof_2 using fun k => hCr F hd (P k) w (by exact_mod_cast (by omega : w ≠ 0))
  choose Q hQ using hentryInProof
  have hentry : ∀ k i, T k * y i + w * (U k i + Q k * y i) = ofCoords θ (v (e k)) i := by
    intro k i
    rw [← hP k i]
    linear_combination (-(y i)) * (by simpa using hQ k : P k - T k = w * Q k)
  have hsq : √((M : ℝ) / B) ≤ Real.exp (M + (C₁ * D - L) / 2) := by
    rw [show (M : ℝ) + (C₁ * D - L) / 2 = (2 * M + (C₁ * D - L)) / 2 by ring, Real.exp_half]
    gcongr
    rw [div_le_iff₀ (by linarith), Real.exp_add]
    have hu := Real.exp_pos (C₁ * D - L)
    have huv : Real.exp (C₁ * D - L) * Real.exp (L - C₁ * D) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 1 ≤ 2 * (Real.exp (C₁ * D - L) * B) := by
      linarith [mul_lt_mul_of_pos_left hExpEqLtFloorAddOne hu, mul_le_mul_of_nonneg_left integerInProof_17 hu.le]
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * (M : ℝ)))
      (by positivity : 0 ≤ Real.exp (C₁ * D - L) * B), mul_le_mul_of_nonneg_left h2 hM0Impl]
  have hOfCoordsEqBy : ∀ k i,
      Arithmetic.modularFormCard.varLocalHeight (ofCoords θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have hdescInProof_2 : ∀ p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C₁ * D - L) / 2) := by
      intro p
      refine (hAlgOfSizeIdentity_4 (e k) p).trans ?_
      rw [show Real.log w + 2 * M + (C₁ * D - L) / 2 = Real.log w + M + (M + (C₁ * D - L) / 2)
        by ring, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), mul_assoc]
      gcongr
      exact Real.add_one_le_exp _
    have := ofCoordsLeAdd θ (v (e k)) i (by linarith) fun a => hdescInProof_2 (i, a)
    have := mul_le_mul_of_nonneg_left hθ hd0Impl
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, by simpa only [hentry] using he, fun k i => ?_⟩
  have coefficientNormInProof : Arithmetic.modularFormCard.varLocalHeight (T k) ≤ Real.log w + addSubgroupInProof_2 * D := by simpa only [logIdentity_3 hw1] using hentryInProof_2 k
  have submoduleMatrix_214 : Arithmetic.modularFormCard.varLocalHeight (T k * y i) ≤ Real.log w + addSubgroupInProof_2 * D + Y := by
    linarith [mulLeAdd_3 (T k) (y i), hY i]
  refine ⟨by rw [hentry]; linarith [hOfCoordsEqBy k i], by linarith, ?_⟩
  have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = ofCoords θ (v (e k)) i + -(T k * y i) := by
    rw [← hentry]; ring
  have h1 := mulBoundInProof_52 hw1 (U k i + Q k * y i)
  have h2 := addLeMax_5 (ofCoords θ (v (e k)) i) (-(T k * y i))
  rw [houseCanonicalEmbeddingEq, ← hsub] at h2
  have h3 : max (Arithmetic.modularFormCard.varLocalHeight (ofCoords θ (v (e k)) i)) (Arithmetic.modularFormCard.varLocalHeight (T k * y i)) ≤
      2 * Real.log w - 1 :=
    max_le (by linarith [hOfCoordsEqBy k i]) (by linarith)
  linarith

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
