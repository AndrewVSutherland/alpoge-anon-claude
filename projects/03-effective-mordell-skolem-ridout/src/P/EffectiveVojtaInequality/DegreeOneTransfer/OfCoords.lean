module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.PolynomialMvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.NumberFieldHeightOneSpectrum_3
open NumberField Module Polynomial
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

variable {F : Type} [Field F] [NumberField F]

def ofCoords {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

omit [NumberField F] in
theorem ofCoordsEqSum {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    ofCoords θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

def addSubgroupInProof_25 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem addIdentity_168 {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ addSubgroupInProof_25 y w ↔ ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  unfold addSubgroupInProof_25
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    exact ⟨t, v, fun i => congrFun h i⟩
  · rintro ⟨t, v, h⟩
    exact ⟨⟨t, v⟩, funext h⟩

theorem eBound_5 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) : intLogHeight n ≤ E := by
  have := logBound_84 (Real.one_le_exp hE) h
  rwa [Real.log_exp] at this

section Laws
variable (bGt : NumberFieldMaxCondition)
include bGt

theorem mulBoundInProof_52 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) : varLocalHeight x ≤ varLocalHeight ((w : 𝓞 F) * x) := by
  have h0 := valueNonneg_7 bGt ((w : 𝓞 F) * x)
  rw [infinitePlaceIff bGt x h0]
  intro σ
  have h1 := (infinitePlaceIff bGt ((w : 𝓞 F) * x) h0).mp le_rfl σ
  have h2 : σ (((w : 𝓞 F) * x : 𝓞 F) : F) = w * σ (x : F) := by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have h3 : 0 ≤ σ (x : F) := by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have h4 : σ (x : F) ≤ w * σ (x : F) := le_mul_of_one_le_left h3 (by exact_mod_cast hw)
  linarith

theorem ofCoordsLeAdd {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) : varLocalHeight (ofCoords θ m i) ≤ E + d * varLocalHeight θ + d := by
  rw [ofCoordsEqSum]
  have hValuePos_26 := valueNonneg_7 bGt θ
  have htermImpl : ∀ a ∈ (Finset.univ : Finset (Fin d)), varLocalHeight (m (i, a) • θ ^ (a : ℕ)) ≤ E + d * varLocalHeight θ := by
    intro a _
    have h1 := addBound_42 bGt (m (i, a)) (θ ^ (a : ℕ))
    have h2 := eBound_5 hE (hm a)
    have h3 := powLeMul bGt θ a
    have h4 : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) hValuePos_26
    linarith
  have hnn : 0 ≤ E + d * varLocalHeight θ := by
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hValuePos_26
    linarith
  have h := sumLeLog bGt Finset.univ _ hnn htermImpl
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem primitiveElementConstantBound {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumberFieldPolynomialRankNullData F d θ f Δ co) (a : ℕ) : varLocalHeight (polynomialMvPolynomial_36 f θ a) ≤ (d + 1) * primitiveElementConstant d * logDiscr F + d := by
  unfold polynomialMvPolynomial_36
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hθ : varLocalHeight θ ≤ primitiveElementConstant d * logDiscr F := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have htermImpl : ∀ i ∈ Finset.range (f.natDegree - a),
      varLocalHeight (f.coeff (a + 1 + i) • θ ^ i) ≤ (d + 1) * primitiveElementConstant d * logDiscr F := by
    intro i hi
    rw [Finset.mem_range, hT.hNatDegreeEqD] at hi
    have h1 := addBound_42 bGt (f.coeff (a + 1 + i)) (θ ^ i)
    have h2 : intLogHeight (f.coeff (a + 1 + i)) ≤ primitiveElementConstant d * logDiscr F := hT.hCoeffLePrimitiveElementConstant (a + 1 + i)
    have h3 := powLeMul bGt θ i
    have h4 : (i : ℝ) * varLocalHeight θ ≤ d * (primitiveElementConstant d * logDiscr F) :=
      mul_le_mul (by exact_mod_cast (by omega : i ≤ d)) hθ hValuePos_26 (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ (d + 1) * (primitiveElementConstant d : ℝ) * logDiscr F :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
  have h := sumLeLog bGt _ _ hnn htermImpl
  rw [Finset.card_range] at h
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.hNatDegreeEqD]; exact_mod_cast Nat.sub_le d a
  linarith

theorem submoduleMatrixCore {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : NumberFieldPolynomialRankNullData F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B)
    (hY : ∀ i, varLocalHeight (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) < w)
    (finsuppSingle_53 : Real.log B + (d + 1) * primitiveElementConstant d * logDiscr F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    WittVectorMethod.Core.ArithmeticSubmoduleMatrixCondition_5 ((addSubgroupInProof_25 y w).comap (ofCoords (d := d) θ)) w B := by
  classical
  intro l hl hdivImpl
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hθ : varLocalHeight θ ≤ primitiveElementConstant d * logDiscr F := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have integerInProof_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hvan : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    have hmem : (fun p : μ × Fin d => co (θ ^ (j : ℕ) * y p.1) p.2) ∈
        (addSubgroupInProof_25 y w).comap (ofCoords (d := d) θ) := by
      rw [AddSubgroup.mem_comap, addIdentity_168]
      refine ⟨(Δ : 𝓞 F) * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [ofCoordsEqSum, Pi.zero_apply, mul_zero, add_zero]
      show (Δ : 𝓞 F) * θ ^ (j : ℕ) * y i = ∑ a : Fin d, co (θ ^ (j : ℕ) * y i) a • θ ^ (a : ℕ)
      rw [← hT.coord]
      ring
    have hRangeNotMem := hdivImpl _ hmem
    apply Int.eq_zero_of_abs_lt_dvd hRangeNotMem
    have hm : ∀ p : μ × Fin d,
        |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤ Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) := by
      intro p
      refine (expBound_31 _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : intLogHeight (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ varLocalHeight (θ ^ (j : ℕ) * y p.1) + primitiveElementConstant d * logDiscr F :=
        hT.hLogBound_22 (θ ^ (j : ℕ) * y p.1) p.2
      have h2 := mulLeAdd_3 bGt (θ ^ (j : ℕ)) (y p.1)
      have h3 := powLeMul bGt θ j
      have h4 : (j : ℝ) * varLocalHeight θ ≤ d * (primitiveElementConstant d * logDiscr F) :=
        mul_le_mul (by exact_mod_cast j.isLt.le) hθ hValuePos_26 (Nat.cast_nonneg _)
      have h5 := hY p.1
      linarith
    have hsum : |((∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 : ℤ) : ℝ)| < w := by
      push_cast
      refine lt_of_le_of_lt ?_ hsize
      calc |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
          ≤ ∑ p : μ × Fin d, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : μ × Fin d, (B : ℝ) * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hl p) (hm p) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact_mod_cast hsum
  obtain ⟨hRangeEqSumNonneg, hNeInProof⟩ := sumDistinct_3 hT y l hvan
  by_contra hAlgebraMapNeZero
  apply hNeInProof hAlgebraMapNeZero
  apply hrel _ _ hRangeEqSumNonneg
  intro i
  have htermImpl : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight (l (i, a) • polynomialMvPolynomial_36 f θ a) ≤ Real.log B + ((d + 1) * primitiveElementConstant d * logDiscr F + d) := by
    intro a _
    have h1 := addBound_42 bGt (l (i, a)) (polynomialMvPolynomial_36 f θ a)
    have h2 : intLogHeight (l (i, a)) ≤ Real.log B := logBound_84 integerInProof_17 (by exact_mod_cast hl (i, a))
    have h3 := primitiveElementConstantBound bGt hT a
    linarith
  have hnn : 0 ≤ Real.log B + ((d + 1) * primitiveElementConstant d * logDiscr F + d) := by
    have h1 := Real.log_nonneg integerInProof_17
    have h2 : 0 ≤ (d + 1) * (primitiveElementConstant d : ℝ) * logDiscr F :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := sumLeLog bGt Finset.univ _ hnn htermImpl
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

end Laws

theorem injectiveNeZero {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ) (hvImpl : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => ofCoords θ (v (e k)) i).det ≠ 0 := by
  classical
  let φQ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have hMvPolynomialIdentity_23 : ∀ m i, φQ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := by
    intro m i
    simp [φQ]
  have hinj : Function.Injective φQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    funext p
    have h := congrFun hm p.1
    rw [hMvPolynomialIdentity_23, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.mp hind (fun a => m (p.1, a)) h p.2
  let q : μ × Fin d → μ × Fin d → ℚ := fun b p => (v b p : ℚ)
  have hq : LinearIndependent ℚ q := by
    have h1 : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.mpr hvImpl
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1))
  let r : μ × Fin d → (μ → F) := fun b => φQ (q b)
  have hr : LinearIndependent ℚ r := hq.map' φQ (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd, Fintype.card_prod,
      Fintype.card_fin]
  have hspanQ : Submodule.span ℚ (Set.range r) = ⊤ := hr.span_eq_top_of_card_eq_finrank' hcard
  have hValueEqBy : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := by
    intro z
    have hz : z ∈ Submodule.span ℚ (Set.range r) := by rw [hspanQ]; trivial
    exact Submodule.span_le_restrictScalars ℚ F (Set.range r) hz
  obtain ⟨s, hs, hspanImpl, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) := Basis.mk hli (by
    rw [Subtype.range_coe, hspanImpl]
    intro z _
    exact hValueEqBy z)
  let e0 : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  have hmem : ∀ k : μ, ∃ b, r b = ((e0.symm k : s) : μ → F) := fun k => hs (e0.symm k).2
  choose e he using hmem
  refine ⟨e, ?_⟩
  have linearIndependentInProof_54 : LinearIndependent F (fun k : μ => ((e0.symm k : s) : μ → F)) := hli.comp _ e0.symm.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp linearIndependentInProof_54
  have hMatrixIdentity_5 := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmat : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => ofCoords θ (v (e k)) i) =
      Matrix.of fun k => ((e0.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ofCoordsEqSum, map_sum,
      map_pow, r, hMvPolynomialIdentity_23, q, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_intCast]
  intro h0
  apply hMatrixIdentity_5.ne_zero
  have h1 : (algebraMap (𝓞 F) F) (Matrix.of fun k i => ofCoords θ (v (e k)) i).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, hmat] at h1
  exact h1

theorem addSubgroupResidue (bGt : NumberFieldMaxCondition) (indep : WittVectorMethod.Core.AddSubgroupMatrixCondition_5)
    (residue : NumberFieldFinrankCondition_126) : NumberFieldFinrankCondition_202 := by
  intro d μ _ _
  classical
  obtain ⟨addSubgroupInProof_2, hCr⟩ := residue d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (primitiveElementConstant d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with hcomapImpl
  set maxAddSubgroup_2 : ℝ := max addSubgroupInProof_2 0 with maxAddSubgroup
  refine ⟨C1 + d * K + 3 * M + 2 * d + maxAddSubgroup_2 + 3, ?_⟩
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + maxAddSubgroup_2 + 3 with hC
  set D : ℝ := logDiscr F with denInProof_12
  have hD : 1 ≤ D := oneBound_5 bGt
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hM0Impl : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hLeMaxRightIdentity_2 : 0 ≤ maxAddSubgroup_2 := le_max_right _ _
  have hAddSubgroupEqLeMaxLeft : addSubgroupInProof_2 ≤ maxAddSubgroup_2 := le_max_left _ _
  have hAddEqBy_26 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [hcomapImpl]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have hMulEqBy_32 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D by linarith)
    linarith
  have hMulEqAdd_4 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + maxAddSubgroup_2 * D + 3 * D := by rw [hC]; ring
  have algebraMapInProof_159 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right hM0Impl hD
  have hDBound : (d : ℝ) ≤ d * D := le_mul_of_one_le_right hd0Impl hD
  have hMulEqMulNonneg_12 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg hd0Impl hK0) (by linarith)
  have hAddSubgroupEqMulLeMulOfNonnegRight : addSubgroupInProof_2 * D ≤ maxAddSubgroup_2 * D := mul_le_mul_of_nonneg_right hAddSubgroupEqLeMaxLeft (by linarith)
  have hMulEqMulNonneg_15 : 0 ≤ maxAddSubgroup_2 * D := mul_nonneg hLeMaxRightIdentity_2 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have hY0Impl : 0 ≤ Y := (valueNonneg_7 bGt (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have hLogLeR : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hExpEqExpLog_2 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have valuationInProof_86 : varLocalHeight (w : 𝓞 F) = Real.log w := by
    have := arithmeticEqLog bGt (F := F) (w : ℤ)
    rwa [Int.cast_natCast, logIdentity_3 hw1] at this
  have hLogNonneg : 0 ≤ Real.log w := Real.log_nonneg hLogLeR
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with hBdefImpl
  rcases Nat.eq_zero_or_pos B with hB0 | hToRealEqENNReal_2
  ·
    have locInProof_62 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag : (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases hbiImpl : b = i
        · simp [hbiImpl]
        · simp [hbiImpl, Matrix.diagonal_apply_ne _ hbiImpl]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases hbiImpl : b = i
        · rw [if_pos hbiImpl, zero_mul, zero_add, mul_one, valuationInProof_86]
          linarith
        · rw [if_neg hbiImpl, zero_mul, zero_add, mul_zero, valueEqZero_33 bGt]
          linarith
      · rw [valueEqZero_33 bGt]
        linarith
      · by_cases hbiImpl : b = i
        · rw [if_pos hbiImpl, endInProof_5 bGt]
          linarith
        · rw [if_neg hbiImpl, valueEqZero_33 bGt]
          linarith
  have hB1 : 1 ≤ B := hToRealEqENNReal_2
  have integerInProof_17 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBle : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have hExpEqLtFloorAddOne : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have hLogBound_43 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr hBle
  obtain ⟨θ, f, Δ, co, hT⟩ := arithmeticInProof_88 F d hd
  have hθ : varLocalHeight θ ≤ K * D := hT.hθ
  have hValuePos_26 := valueNonneg_7 bGt θ
  have hind := NormMulLeNormSumLeTheory.linearIndependentGtPow_4 d θ hT.indep
  have finsuppSingle_53 : Real.log B + (d + 1) * primitiveElementConstant d * logDiscr F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 hBle (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant d * logDiscr F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := hExpEqExpLog_2
  have hBGtIdentity_4 := submoduleMatrixCore bGt hT y w B hB1 hY hsize finsuppSingle_53 hrel
  have hU : ∀ m : μ × Fin d → ℤ, (w : ℤ) • m ∈ (addSubgroupInProof_25 y w).comap (ofCoords (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, addIdentity_168]
    refine ⟨0, ofCoords θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, ofCoordsEqSum, ofCoordsEqSum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, hNInProof_3, hdetImpl, hAlgOfSizeIdentity_4⟩ := indep (μ × Fin d) ((addSubgroupInProof_25 y w).comap (ofCoords (d := d) θ)) w B
    (by omega) (by omega) hU hBGtIdentity_4
  rw [← hM] at hAlgOfSizeIdentity_4
  obtain ⟨e, he⟩ := injectiveNeZero hind hd v hdetImpl
  have hMvPolynomial_2 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * u i = ofCoords θ (v (e k)) i := by
    intro k
    have := hNInProof_3 (e k)
    rwa [AddSubgroup.mem_comap, addIdentity_168] at this
  choose P U hP using hMvPolynomial_2
  have hres : ∀ k : μ, ∃ t : 𝓞 F, ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ varLocalHeight t ≤ intLogHeight (w : ℤ) + addSubgroupInProof_2 * D :=
    fun k => hCr F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T hentryInProof hentryInProof_2 using hres
  choose Q hQ using hentryInProof
  have hentry : ∀ k i, T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = ofCoords θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have hdescInProof_2 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (hAlgOfSizeIdentity_4 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have e3Impl : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have hPowBound_96 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have hMulLeMulOfNonnegRightIdentity_5 := mul_le_mul_of_nonneg_right hPowBound_96 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have h6Impl : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right hM0Impl h5
      have h8Impl : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤ Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right e3Impl h8Impl
      have e4 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have e5 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [e5]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [hExpEqExpLog_2]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have hOfCoordsEqBy : ∀ k i, varLocalHeight (ofCoords θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have hE0 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := ofCoordsLeAdd bGt θ (v (e k)) i hE0 (fun a => hdescInProof_2 k (i, a))
    have h2 : (d : ℝ) * varLocalHeight θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ hd0Impl
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have hmat : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => ofCoords θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [hmat]
    exact he
  · intro k i
    have coefficientNormInProof : varLocalHeight (T k) ≤ Real.log w + addSubgroupInProof_2 * D := by
      have := hentryInProof_2 k
      rwa [logIdentity_3 hw1] at this
    have submoduleMatrix_214 : varLocalHeight (T k * y i) ≤ Real.log w + addSubgroupInProof_2 * D + Y := by
      linarith [mulLeAdd_3 bGt (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := hOfCoordsEqBy k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := mulBoundInProof_52 bGt hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = ofCoords θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := addLeMax_5 bGt (ofCoords θ (v (e k)) i) (-(T k * y i))
      rw [houseCanonicalEmbeddingEq bGt] at h1
      have h2 := hOfCoordsEqBy k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (varLocalHeight (ofCoords θ (v (e k)) i)) (varLocalHeight (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + addSubgroupInProof_2 * D + Y) := max_le_max h2 submoduleMatrix_214
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + addSubgroupInProof_2 * D + Y) + 1 ≤ 2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + addSubgroupInProof_2 * D + Y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

end Arithmetic.V.DegreeOneTransfer.NumberFieldHeightOneSpectrum_3

namespace Arithmetic.V.DegreeOneTransfer
open NumberFieldHeightOneSpectrum_3

theorem bGtIndep : SubmoduleMatrixCoreCondition_6 := fun bGt indep =>
  ⟨primitiveElementConstantLogDiscr bGt, addSubgroupResidue bGt indep (primitiveElementConstantLogDiscr bGt)⟩

end Arithmetic.V.DegreeOneTransfer
