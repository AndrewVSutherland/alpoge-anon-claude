module
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.WeightFamilyBounds.OnePointZMod2
public import P.LogMeasureWeights.WeightFamilyBounds.RangeToNNReal
public import P.LogMeasureWeights.WeightFamilyBounds.ComplexCarrier
public import P.LogMeasureWeights.WeightFamilyBounds.ValueNonneg
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {IsSymmSubCondition : PrimePowerFiltrationSystem D} {n : ℕ}
  {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset MixedAlphabetIndex}
  {G : Subgroup mixedRenamingGroup} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → MixedSampleSpace → ℤ} {ε₁ δ' δ M η specCommRingCat_9 ζ ρ : ℝ}

open Classical in
def onePointZMod_24 (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup mixedRenamingGroup) {k : ℕ} (x : Fin k → Θ × G) :
    Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun j => (((c (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))

open Classical in
private theorem toNNRealIdentity_21 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : toNNRealInProof_5 N d m μ = toNNRealInProof_5 N d' m μ := by
  unfold toNNRealInProof_5
  congr 1
  have hl := subLeSum N (fun v => d v m μ / μ.toNNReal) (fun v => d' v m μ / μ.toNNReal)
  have h0 : ∑ v ∈ N, |((d v m μ / μ.toNNReal : ℝ≥0) : ℝ) - ((d' v m μ / μ.toNNReal : ℝ≥0) : ℝ)| = 0 :=
    Finset.sum_eq_zero fun v hvImpl => by simp [h v hvImpl]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

omit [Fact p.Prime] in
private theorem unfoldSumCongrEq_5 {N : Finset (OnePoint (ZMod p))} {d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ}
    {μ : ℝ} (h : ∀ v ∈ N, d v m μ = d' v m μ) : toNNRealMin N d m μ = toNNRealMin N d' m μ := by
  unfold toNNRealMin
  rw [Finset.sum_congr rfl fun v hvImpl => by rw [h v hvImpl]]

open Classical in
private theorem lamEqToNNReal (x : Fin k → OnePoint (ZMod p)) (hx : Function.Injective x) :
    rangeToNNReal_2 (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x) t lam e om n =
      rangeToNNReal p n (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x)
        (ZeroFreeHalfPlane.ComplexCarrier.complexCarrier_2 (fun _ : Fin k => fun m μ => t.toNNReal * lamInProof_8 t lam e om n m μ) x)
        (ZeroFreeHalfPlane.ComplexCarrier.complexCarrier_2 (fun _ : Fin k => fun m μ => t.toNNReal * lamInProof_7 t lam e om n m μ) x) := by
  set g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 :=
    fun _ i ν => t.toNNReal * (lamInProof_8 t lam e om n i ν - lamInProof_7 t lam e om n i ν) with hg
  set a := ZeroFreeHalfPlane.ComplexCarrier.complexCarrier_2 (fun _ : Fin k => fun m μ => t.toNNReal * lamInProof_8 t lam e om n m μ) x with ha
  set c := ZeroFreeHalfPlane.ComplexCarrier.complexCarrier_2 (fun _ : Fin k => fun m μ => t.toNNReal * lamInProof_7 t lam e om n m μ) x with hc
  have hptImpl : ∀ m μ, ∀ v ∈ ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x, g v m μ = (a - c) v m μ := by
    intro m μ v hvImpl
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvImpl
    simp only [hg, ha, hc, Pi.sub_apply, ZeroFreeHalfPlane.ComplexCarrier.complexCarrier_2, hx.eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_tsub]
  have hS : ∀ m μ, toNNRealInProof_5 (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x) g m μ = toNNRealInProof_5 (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x) (a - c) m μ :=
    fun m μ => toNNRealIdentity_21 (hptImpl m μ)
  have hI : ∀ m μ, toNNRealMin (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x) g m μ = toNNRealMin (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x) (a - c) m μ :=
    fun m μ => unfoldSumCongrEq_5 (hptImpl m μ)
  show ∑ m ∈ Finset.range n, ∫ μ in windowRange p, (1 / 2 : ℝ) * ((toNNRealInProof_5 (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x) g m μ : ℝ) ^ 2 -
      (toNNRealMin (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x) g m μ : ℝ) ^ 2) ∂logMeasure p = (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in windowRange p, ((toNNRealInProof_5 (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x) (a - c) m μ : ℝ) ^ 2 -
      (toNNRealMin (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 x) (a - c) m μ : ℝ) ^ 2) ∂logMeasure p
  simp_rw [hS, hI, integral_const_mul, Finset.mul_sum]

open Classical in
private theorem zModBound_23 [Nonempty Θ] (c : Θ → ℤ)
    (hat : ∀ z : ZMod p, ((Finset.univ.filter fun θ => ((c θ : ℤ) : ZMod p) = z).card : ℝ) /
      Fintype.card Θ ≤ ρ) (v : OnePoint (ZMod p)) :
    ∑ θ : Θ × G, (if (((c θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
        (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) ≤ ρ := by
  have kInProof : 0 ≤ ρ := le_trans (by positivity) (hat 0)
  have hB : ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
      Fintype.card Θ ≤ ρ := by
    induction v using OnePoint.rec with
    | infty =>
      have h0 : (Finset.univ.filter fun θ : Θ =>
          (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun b _ => OnePoint.coe_ne_infty _
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
      exact kInProof
    | coe z => simpa only [OnePoint.coe_eq_coe] using hat z
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [Fintype.sum_prod_type]
  calc _ = ∑ b : Θ, (Fintype.card G : ℝ) *
        (if (((c b : ℤ) : ZMod p) : OnePoint (ZMod p)) = v then
          (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) else 0) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ((Finset.univ.filter fun θ : Θ => (((c θ : ℤ) : ZMod p) : OnePoint (ZMod p)) = v).card : ℝ) /
          Fintype.card Θ := by
        rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          Fintype.card_prod]
        push_cast
        field_simp
    _ ≤ _ := hB

open Classical in
theorem lamLeLog (F : SubmoduleZModLamOnePointData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η specCommRingCat_9 ζ ρ) :
    (𝔼 x : Fin k → Θ × G, if InjectiveClsCondition (onePointSubfield_3 p (sl ∘ ν) G) (onePointSubfield_4 p N') x then
        rangeToNNReal_2 (onePointZMod_24 p (sl ∘ ν) G x) t lam e om n else 0) ≤
      1 / 2 * n * Real.log p * (t ^ 2 + (k : ℝ) ^ 2 + ((k : ℝ) ^ 2 + 2) * lam ^ 2 * ρ) := by
  classical
  haveI := F.lifts.zMod_36
  have hμ1 : ∀ μ ∈ windowRange p, 1 ≤ μ ∧ μ < p := fun μ hμ =>
    ⟨(ZeroFreeHalfPlane.Cone.oneStrictBound F.hw hμ).1.le, (ZeroFreeHalfPlane.Cone.oneStrictBound F.hw hμ).2⟩
  have ht0Impl : 0 ≤ t := le_trans zero_le_one F.ht
  have hd1Impl : ∀ m, ∀ μ ∈ windowRange p, ((lamInProof_8 t lam e om n m μ - lamInProof_7 t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    have hμ0 : 0 < μ := lt_of_lt_of_le zero_lt_one (hμ1 μ hμ).1
    by_cases hm : m < n
    · obtain ⟨-, -, h3, -⟩ := lamEqCoeffGt F.hyps hμ0 m
      obtain ⟨hx, hy, -⟩ := h3 hm
      have hd := (ZeroFreeHalfPlane.SpaceIsCompactCondition.kaehlerDifferentialMembership (orderReductionHypothesesCoeffGt F.hyps hμ0) m hm).2
      unfold ZeroFreeHalfPlane.SpaceIsCompactCondition.d at hd
      rw [NNReal.coe_sub_def, hx, hy]
      exact max_le hd zero_le_one
    · have h0 : lamInProof_8 t lam e om n m μ = 0 := by
        rw [(measurableConditionLam F.hyps).2.2.1.2.2.2 m (not_lt.mp hm)]; rfl
      rw [h0, zero_tsub]
      simp
  have hd : ∀ (i : Fin k) m, ∀ μ ∈ windowRange p,
      (((fun (_ : Fin k) m μ => t.toNNReal * lamInProof_8 t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * lamInProof_7 t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ t := by
    intro i m μ hμ
    simp only
    rw [← mul_tsub, NNReal.coe_mul, Real.coe_toNNReal _ ht0Impl]
    simpa using mul_le_mul_of_nonneg_left (hd1Impl m μ hμ) ht0Impl
  have hl : ∀ m, ∀ μ ∈ windowRange p, ∑ i : Fin k,
      (((fun (_ : Fin k) m μ => t.toNNReal * lamInProof_8 t lam e om n m μ) i m μ -
        (fun (_ : Fin k) m μ => t.toNNReal * lamInProof_7 t lam e om n m μ) i m μ : ℝ≥0) : ℝ) ≤ lam := by
    intro m μ hμ
    calc _ ≤ ∑ _i : Fin k, t := Finset.sum_le_sum fun i _ => hd i m μ hμ
      _ = lam := by rw [F.hyps.univIdentity]; simp
  have hlpImpl : lam ≤ 2 * p := by
    rw [F.hyps.univIdentity]
    have := F.zeroLeCardDistinct
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    linarith
  have hA : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * lamInProof_8 t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((measurableConditionLam F.hyps).2.2.1.1 m)
  have hC : ∀ (i : Fin k) m, Measurable ((fun (_ : Fin k) m μ => t.toNNReal * lamInProof_7 t lam e om n m μ) i m) :=
    fun _ m => measurable_const.mul ((measurableConditionLam F.hyps).2.2.2.1 m)
  have hcard : (Fintype.card (Θ × G) : ℝ≥0) ≠ 0 := by
    have : 0 < Fintype.card (Θ × G) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hπ : ∀ i : Fin k, ∑ θ : Θ × G,
      (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ = 1 := by
    intro i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  have kInProof : 0 ≤ ρ := le_trans (by positivity) (F.lifts.atom 0)
  have hρ : ∀ (i : Fin k) (v : OnePoint (ZMod p)), ∑ θ : Θ × G,
      (if (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p))) i θ = v then
        (((fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹) i θ : ℝ≥0) : ℝ) else 0) ≤ ρ :=
    fun _ v => zModBound_23 (G := G) (sl ∘ ν) F.lifts.atom v
  have key := ZeroFreeHalfPlane.ComplexCarrier.injectiveLeLog
    (fun (_ : Fin k) (θ : Θ × G) => ((((sl ∘ ν) θ.1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
    (fun (_ : Fin k) (_ : Θ × G) => (Fintype.card (Θ × G) : ℝ≥0)⁻¹)
    hπ kInProof hρ n _ _ hA hC hμ1 hd hl hlpImpl
  have hptImpl : ∀ x : Fin k → Θ × G,
      (if InjectiveClsCondition (onePointSubfield_3 p (sl ∘ ν) G) (onePointSubfield_4 p N') x then
        rangeToNNReal_2 (onePointZMod_24 p (sl ∘ ν) G x) t lam e om n else 0) ≤
      (if Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) then
        rangeToNNReal p n (ZeroFreeHalfPlane.ComplexCarrier.onePointZMod_22 fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (ZeroFreeHalfPlane.ComplexCarrier.complexCarrier_2 (fun _ : Fin k => fun m μ => t.toNNReal * lamInProof_8 t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p)))
          (ZeroFreeHalfPlane.ComplexCarrier.complexCarrier_2 (fun _ : Fin k => fun m μ => t.toNNReal * lamInProof_7 t lam e om n m μ)
            fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) else 0) := by
    intro x
    by_cases hg : InjectiveClsCondition (onePointSubfield_3 p (sl ∘ ν) G) (onePointSubfield_4 p N') x
    · have hinj : Function.Injective (fun j => ((((sl ∘ ν) (x j).1 : ℤ) : ZMod p) : OnePoint (ZMod p))) :=
        fun a b hab => hg.1 (by simp only [Function.comp_apply, onePointSubfield_3] at hab ⊢; exact congrArg _ hab)
      simp only [hg, hinj, ↓reduceIte]
      exact (lamEqToNNReal _ hinj).le
    · simp only [hg, ↓reduceIte]
      split_ifs
      · exact ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.valueNonneg_77 (n := n) _ _ _
      · exact le_rfl
  have hE : ∀ f : (Fin k → Θ × G) → ℝ, (𝔼 x : Fin k → Θ × G, f x) =
      ∑ x, (∏ _j : Fin k, (((Fintype.card (Θ × G) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) * f x := by
    intro f
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [div_eq_inv_mul]
    simp
    left
    rw [← inv_pow]
    congr 1
    ring
  calc _ = _ := hE _
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hptImpl x) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ ≤ _ := key
    _ = _ := by rw [Fintype.card_fin]; ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
