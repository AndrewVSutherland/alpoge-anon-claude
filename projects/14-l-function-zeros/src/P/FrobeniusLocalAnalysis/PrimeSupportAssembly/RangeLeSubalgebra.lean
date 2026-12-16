module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.NEqNumLeTheory.IccCardCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem rangeBound_40 (u s a l : ℝ) (hs : 0 < s) (K : ℕ) :
    ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card ≤ ⌈l / s⌉₊ := by
  classical
  rcases ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).eq_empty_or_nonempty
    with h | h
  · rw [h]; simp
  · have hi₀ := Finset.min'_mem _ h
    have hsub : (Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l) ⊆
        Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊) := by
      intro i hi
      have h1 := Finset.min'_le _ i hi
      have hi' := (Finset.mem_filter.1 hi).2
      have h0Impl := (Finset.mem_filter.1 hi₀).2
      rw [Finset.mem_Ico]
      refine ⟨h1, ?_⟩
      have he : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s = (u + i * s) - (u + (Finset.min' _ h : ℕ) * s) := by ring
      have h2 : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s < l := by rw [he]; linarith [hi'.2, h0Impl.1]
      have h3 : (i : ℝ) - (Finset.min' _ h : ℕ) < l / s := by rw [lt_div_iff₀ hs]; linarith
      have h4 : (i : ℝ) < (Finset.min' _ h : ℕ) + (⌈l / s⌉₊ : ℕ) := by linarith [Nat.le_ceil (l / s)]
      exact_mod_cast h4
    calc _ ≤ (Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊)).card := Finset.card_le_card hsub
      _ = ⌈l / s⌉₊ := by simp

theorem rangeLeMul_11 (u s a l M : ℝ) (hs : 0 < s) (K : ℕ) (f : ℕ → ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, f i ≤ M) (hz : ∀ i : ℕ, ¬ (a ≤ u + i * s ∧ u + i * s < a + l) → f i = 0) :
    ∑ i ∈ Finset.range K, f i ≤ ⌈l / s⌉₊ * M := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)
    (fun i _ hi => by by_contra h; exact hi (hz i h))]
  calc _ ≤ ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card • M :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)
    _ ≤ ⌈l / s⌉₊ * M := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast rangeBound_40 u s a l hs K) hM

theorem sumLeM_4 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ i ∈ s, f i ≤ M) (honeImpl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j = 0) : ∑ i ∈ s, f i ≤ M := by
  classical
  by_cases hallImpl : ∀ i ∈ s, f i = 0
  · rw [Finset.sum_eq_zero hallImpl]; exact hM
  · push_neg at hallImpl
    obtain ⟨i, hi, hNeInProof⟩ := hallImpl
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => honeImpl i hi j hj (Ne.symm hji) hNeInProof)]
    exact hle i hi

theorem sqrtEqPow_2 (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) (v : ℝ) :
    polyInProof η ψ s v = if ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ then
      ψ ((⌊v / (η / M₀)⌋.toNat - s * M₀) / M₀) else 0 := by
  have hM' : (0 : ℝ) < M₀ := by exact_mod_cast hM
  have hMatrixMembership : v / (η / M₀) = v * M₀ / η := by field_simp
  unfold polyInProof
  have hiff : (s : ℝ) * η ≤ v ↔ ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ := by
    rw [Int.le_floor, hMatrixMembership, le_div_iff₀ hη]; push_cast
    constructor <;> intro h <;> nlinarith
  by_cases h : (s : ℝ) * η ≤ v
  · rw [if_pos h, if_pos (hiff.1 h)]
    congr 1
    have h1 : (v - s * η) / η = (v / (η / M₀) - ((s * M₀ : ℕ) : ℝ)) / (M₀ : ℝ) := by
      push_cast; field_simp
    rw [h1, Nat.floor_div_natCast, ← Int.floor_toNat, Int.floor_sub_natCast]
    congr 1
    generalize s * M₀ = k
    omega
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

theorem polyInProof_16 (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) :
    LiftIndicatorBaseCondition (η / M₀) (polyInProof η ψ s) := by
  intro u
  have he : 0 < η / M₀ := div_pos hη (by exact_mod_cast hM)
  rw [sqrtEqPow_2 η ψ s M₀ hη hM u, sqrtEqPow_2 η ψ s M₀ hη hM, mul_div_cancel_left₀ _ he.ne',
    Int.floor_intCast]

theorem addNeZero_18 (η β₀ : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (hη : 0 < η)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) (u : ℝ) (h : polyInProof η ψ s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  unfold polyInProof at h
  split_ifs at h with hs
  swap
  · exact absurd rfl h
  refine ⟨hs, ?_, ⟨_, h⟩⟩
  have h1 : ¬ β₀ < ((⌊(u - s * η) / η⌋₊ : ℕ) + 1) * η := fun h' => h (hz _ h')
  have h2 := Nat.lt_floor_add_one ((u - s * η) / η)
  rw [div_lt_iff₀ hη] at h2
  push_neg at h1
  linarith

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}

theorem subalgebraNonneg_2 (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ subalgebraInProof.repEqZero b τ u := by
  unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold polyInProof; split_ifs <;> positivity

theorem subalgebraEqZero_8 (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (hη : 0 < subalgebraInProof.η) (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) {u : ℝ}
    (hu : u < 0 ∨ Real.log subalgebraInProof.x ≤ u) : subalgebraInProof.repEqZero b τ u = 0 := by
  unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_contra h
  obtain ⟨h1, h2, -⟩ := addNeZero_18 subalgebraInProof.η β₀ _ _ hη (fun j hj => by simp [subalgebraInProof.ψ_zero ν τ j hj]) u h
  have h3 := subalgebraInProof.powBoundInProof_61 ν
  have h4 : (0 : ℝ) ≤ (subalgebraInProof.start ν : ℝ) * subalgebraInProof.η := by positivity
  rcases hu with hu | hu <;> linarith

theorem subalgebraBound_28 (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (hη : 0 < subalgebraInProof.η) (hx : 0 ≤ subalgebraInProof.x) (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L)
    (u : ℝ) : subalgebraInProof.repEqZero b τ u ≤ subalgebraInProof.x := by
  unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
  refine sumLeM_4 _ _ _ hx (fun ν _ => ?_) (fun ν hν ν' hν' hNeInProof h0 => ?_)
  · unfold polyInProof; split_ifs
    · exact le_trans (Nat.cast_le.2 (subalgebraInProof.hNumBound ν τ _)) (subalgebraInProof.num_le ν)
    · exact hx
  · by_contra h1
    obtain ⟨a1, a2, a3⟩ := addNeZero_18 subalgebraInProof.η β₀ _ _ hη (fun j hj => by simp [subalgebraInProof.ψ_zero ν τ j hj]) u h0
    obtain ⟨b1Impl, b2Impl, b3Impl⟩ := addNeZero_18 subalgebraInProof.η β₀ _ _ hη (fun j hj => by simp [subalgebraInProof.ψ_zero ν' τ j hj]) u h1
    have hb : subalgebraInProof.detEqFromCols ν = subalgebraInProof.detEqFromCols ν' := by rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 hν').2]
    obtain ⟨j, hj⟩ := a3
    obtain ⟨j', hj'⟩ := b3Impl
    rcases subalgebraInProof.matrixInProof_15 ν ν' hNeInProof hb τ ⟨j, fun h => hj (by simp [h])⟩ ⟨j', fun h => hj' (by simp [h])⟩ with h | h <;>
      linarith

theorem subalgebraInProof_181 (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (hη : 0 < subalgebraInProof.η) (M₀ : ℕ) (hM : 0 < M₀) (b : Fin subalgebraInProof.I)
    (τ : L ≃ₐ[ℚ] L) : LiftIndicatorBaseCondition (subalgebraInProof.η / M₀) (subalgebraInProof.repEqZero b τ) := by
  intro u
  unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
  exact Finset.sum_congr rfl fun ν _ => polyInProof_16 subalgebraInProof.η _ _ M₀ hη hM u

theorem univEqSubalgebra {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)
    (hη : 0 < R.valuationBound_2) (hOneBound_22 : R.valuationBound_2 ≤ 1 / 10) (hL : 0 ≤ R.shiftLastCoord) (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (v : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b), R.S k τ v =
      subalgebraInProof.repEqZero b τ v + mvPolynomialIdentity_6 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) τ v := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold QuantitativeNeZeroStartScData.repEqZero univFilter_10
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : subalgebraInProof.detEqFromCols ν = b <;> simp [h, SubalgebraGamPrimitiveElementData.subalgebraInProof_18, SubalgebraGamPrimitiveElementData.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [SubalgebraGamPrimitiveElementData.subalgebraInProof_18, hb'])
      (by simp)]
    simp only [SubalgebraGamPrimitiveElementData.subalgebraInProof_18, SubalgebraGamPrimitiveElementData.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => logInProof_36 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) i τ v) R.evalIdentity_12]
    exact rangeIdentity_88 hη hOneBound_22 hL τ v

end Block

section SubringCondition_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}
  {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B}

theorem cardDivEqOneIffEq {X : Type*} (S T : X → Prop)
    (h : (Nat.card {x // S x ∧ T x} : ℝ) / Nat.card {x // S x} = 1) (x : X) (hx : S x) : T x := by
  have hden : Nat.card {x // S x} ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have heq : Nat.card {x // S x ∧ T x} = Nat.card {x // S x} := by
    have h1 := (div_eq_one_iff_eq (by exact_mod_cast hden)).1 h
    exact_mod_cast h1
  haveI : Finite {x // S x} := Nat.finite_of_card_ne_zero hden
  have hinj : Function.Injective (fun y : {x // S x ∧ T x} => (⟨y.1, y.2.1⟩ : {x // S x})) :=
    fun y z hyz => Subtype.ext (congrArg (fun w : {x // S x} => w.1) hyz)
  obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le heq.ge).2 ⟨x, hx⟩
  have : y.1 = x := congrArg Subtype.val hy
  exact this ▸ y.2.2

theorem frameEqOne (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) :
    (R.L' p).frameInProof = 1 := by
  have : Fact ((p.1.1.P : ℕ)).Prime := ⟨p.1.1.P.2⟩
  have hs := R.hPrimeDiscrEqOne
  rw [← hp] at hs
  unfold frobeniusWeight at hs
  split_ifs at hs with hc
  swap
  · norm_num at hs
  have hkerImpl := ringHomKer_2 (p.1.1.P : ℕ) p.1.1.ι
  have hRingHomIdentity_17 := cardDivEqOneIffEq _ _ hs (RingHom.ker p.1.1.ι) ⟨hkerImpl.1.isPrime, hkerImpl.2⟩
  have h1 := (powIffIsArithFrobAt (p.1.1.P : ℕ) p.1.1.ι 1).2 hRingHomIdentity_17
  obtain ⟨σ, -, huniq⟩ := powIdentity_36 (L := L) (p.1.1.P : ℕ) hc.2 p.1.1.ι
  rw [huniq _ (R.L' p).frob, huniq 1 h1]

theorem rangeLeSubalgebra (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ subalgebraInProof.x)
    (p : R.supp) (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
      R.S k ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2 := by
  set E' := (|a| + 12) * (cH : ℝ) + 10 * (|a| + 8) with hEImpl
  have hScNonneg : 0 ≤ E' := by positivity
  have hx1 : 1 ≤ subalgebraInProof.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have ht : 12 + 4 * E' ≤ Real.log subalgebraInProof.x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hValuePos_9
  have sinInProof_4 : 0 < R.valuationBound_2 := div_pos hη (by linarith)
  have hYInProof : R.valuationBound_2 ≤ 1 / 10 := by
    have : R.valuationBound_2 ≤ subalgebraInProof.η := div_le_self hη.le hM
    linarith [subalgebraInProof.hLe_3]
  have hq₀ : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.two_le
  have hsh : 0 ≤ R.shiftLastCoord := Real.log_nonneg (by linarith)
  have ncardInProof_6 : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (R.pl p.1 p.2).mBound
  have hLBound : 1 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  set s := Real.log ((R.L' p).P : ℝ) with hs
  have hs1 : 1 < s := lt_of_lt_of_le hLBound (Real.log_le_log (by norm_num) ncardInProof_6)
  have hs0 : 0 < s := by linarith
  rw [Finset.sum_congr rfl (fun i _ => univEqSubalgebra R sinInProof_4 hYInProof hsh b _ _), Finset.sum_add_distrib]
  have hA := rangeLeMul_11 u s 0 (Real.log subalgebraInProof.x) subalgebraInProof.x hs0 ((R.L' p).intermediateFieldAlgebraicClosure + 1)
    (fun i => subalgebraInProof.repEqZero b ((R.L' p).frameInProof ^ i * τ) (u + i * s)) hx0.le
    (fun i => subalgebraBound_28 subalgebraInProof hη hx0.le b _ _)
    (fun i hi => subalgebraEqZero_8 subalgebraInProof hη b _ (by
      by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩))
  have hB := rangeLeMul_11 u s R.shiftLastCoord R.shiftLastCoord (subalgebraInProof.sc.n : ℝ) hs0 ((R.L' p).intermediateFieldAlgebraicClosure + 1)
    (fun i => mvPolynomialIdentity_6 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) ((R.L' p).frameInProof ^ i * τ) (u + i * s)) (by positivity)
    (fun i => nBound_6 (fun τ u => subalgebraNonneg_2 subalgebraInProof b τ u) _ _)
    (fun i hi => valueEqZero_296 sinInProof_4 _ (by
      by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩))
  have hceil : ∀ l : ℝ, 0 ≤ l → (⌈l / s⌉₊ : ℝ) ≤ l + 1 := fun l hl => by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hl hs0.le)).le
    have h2 : l / s ≤ l := div_le_self hl hs1.le
    linarith
  have hShiftLastCoordEqBy : R.shiftLastCoord ≤ 1 + E' * Real.log subalgebraInProof.x := by
    unfold SubalgebraGamPrimitiveElementData.shiftLastCoord
    have h1 := R.hSubalgebraBound
    have hE : (a + 12) * cH + 10 * (a + 8) ≤ E' := by
      have : a ≤ |a| := le_abs_self a
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 : subalgebraInProof.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ subalgebraInProof.x ^ E' := Real.rpow_le_rpow_of_exponent_le hx1 hE
    have h3 : Real.log R.q₀ ≤ Real.log (2 * subalgebraInProof.x ^ E') := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at h3
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hn : (subalgebraInProof.sc.n : ℝ) ≤ subalgebraInProof.x + 1 := by rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hn0Impl : (0 : ℝ) ≤ subalgebraInProof.sc.n := Nat.cast_nonneg _
  have hm : subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) := Nat.le_ceil _
  have hCNotMemAdjoin := hceil (Real.log subalgebraInProof.x) (by linarith)
  have hCBound_2 := hceil R.shiftLastCoord hsh
  have ht0Impl : 0 ≤ Real.log subalgebraInProof.x := by linarith
  have key : Real.log subalgebraInProof.x + 1 + 2 * (2 + E' * Real.log subalgebraInProof.x) ≤ Real.log subalgebraInProof.x ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) ht0Impl, mul_nonneg hScNonneg ht0Impl]
  calc _ ≤ (⌈Real.log subalgebraInProof.x / s⌉₊ : ℝ) * subalgebraInProof.x + ⌈R.shiftLastCoord / s⌉₊ * (subalgebraInProof.sc.n : ℝ) := by
        simpa using add_le_add hA hB
    _ ≤ (Real.log subalgebraInProof.x + 1) * subalgebraInProof.x + (2 + E' * Real.log subalgebraInProof.x) * (2 * subalgebraInProof.x) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hCNotMemAdjoin hx0.le) ?_
        exact mul_le_mul (by linarith) (by linarith) hn0Impl (by positivity)
    _ ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left key hx0.le]
    _ ≤ _ := by linarith

theorem rangeLeSubalgebra_2 (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ subalgebraInProof.x)
    (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
      R.S k ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ subalgebraInProof.sc.n := by
  have hx1 : 1 ≤ subalgebraInProof.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hValuePos_9
  have sinInProof_4 : 0 < R.valuationBound_2 := div_pos hη (by linarith)
  have hYInProof : R.valuationBound_2 ≤ 1 / 10 := by
    have : R.valuationBound_2 ≤ subalgebraInProof.η := div_le_self hη.le hM
    linarith [subalgebraInProof.hLe_3]
  have hq₀ : (1 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt
  have hsh : 0 ≤ R.shiftLastCoord := Real.log_nonneg hq₀.le
  have hAbsPosIdentity : 0 < R.shiftLastCoord := Real.log_pos hq₀
  have hxq : subalgebraInProof.x ≤ R.q₀ := by
    have ha := R.hANonneg
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 := Real.rpow_le_rpow_of_exponent_le hx1 hE
    rw [Real.rpow_one] at h2
    exact h2.trans R.hSubalgebraBound_2
  have hLogIdentity_8 : Real.log subalgebraInProof.x ≤ R.shiftLastCoord := Real.log_le_log hx0 hxq
  have hxn : subalgebraInProof.x ≤ subalgebraInProof.sc.n := by rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]; exact Nat.le_ceil _
  have hFn : ∀ τ u, subalgebraInProof.repEqZero b τ u ≤ subalgebraInProof.sc.n := fun τ u => (subalgebraBound_28 subalgebraInProof hη hx0.le b τ u).trans hxn
  have hLinearIndependentGt := frameEqOne R p hp
  have hPL : Real.log ((R.L' p).P : ℝ) = R.shiftLastCoord := by
    rw [show (R.L' p).P = R.q₀ from hp]; rfl
  rw [hLinearIndependentGt, hPL]
  simp only [one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun i _ => univEqSubalgebra R sinInProof_4 hYInProof hsh b _ _), Finset.sum_add_distrib]
  have hg := rangeLeMul_11 (u - R.shiftLastCoord) R.shiftLastCoord 0 R.shiftLastCoord (subalgebraInProof.sc.n : ℝ) hAbsPosIdentity ((R.L' p).intermediateFieldAlgebraicClosure + 2)
    (fun i => subalgebraInProof.repEqZero b τ (u - R.shiftLastCoord + i * R.shiftLastCoord) +
      mvPolynomialIdentity_6 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) τ (u - R.shiftLastCoord + i * R.shiftLastCoord + R.shiftLastCoord)) (by positivity)
    (fun i => addLeN_4 sinInProof_4 hFn (fun τ => subalgebraInProof_181 subalgebraInProof hη R.M₀ R.hValuePos_9 b τ) τ _)
    (fun i hi => by
      have h1 : subalgebraInProof.repEqZero b τ (u - R.shiftLastCoord + i * R.shiftLastCoord) = 0 := subalgebraEqZero_8 subalgebraInProof hη b τ (by
        by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩)
      have h2 : mvPolynomialIdentity_6 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) τ (u - R.shiftLastCoord + i * R.shiftLastCoord + R.shiftLastCoord) = 0 :=
        valueEqZero_296 sinInProof_4 τ (by
          by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩)
      simp only [h1, h2, add_zero])
  rw [div_self hAbsPosIdentity.ne', Nat.ceil_one, Nat.cast_one, one_mul, Finset.sum_add_distrib] at hg
  have hA : ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), subalgebraInProof.repEqZero b τ (u + i * R.shiftLastCoord) ≤
      ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 2), subalgebraInProof.repEqZero b τ (u - R.shiftLastCoord + i * R.shiftLastCoord) := by
    rw [Finset.sum_range_succ' (fun i : ℕ => subalgebraInProof.repEqZero b τ (u - R.shiftLastCoord + i * R.shiftLastCoord))]
    have e : ∀ i : ℕ, u - R.shiftLastCoord + ((i + 1 : ℕ) : ℝ) * R.shiftLastCoord = u + i * R.shiftLastCoord := fun i => by push_cast; ring
    simp only [e]
    linarith [subalgebraNonneg_2 subalgebraInProof b τ (u - R.shiftLastCoord + ((0 : ℕ) : ℝ) * R.shiftLastCoord)]
  have hB : ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), mvPolynomialIdentity_6 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) τ (u + i * R.shiftLastCoord) ≤
      ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 2),
        mvPolynomialIdentity_6 R.valuationBound_2 R.shiftLastCoord subalgebraInProof.sc.n (subalgebraInProof.repEqZero b) τ (u - R.shiftLastCoord + i * R.shiftLastCoord + R.shiftLastCoord) := by
    rw [Finset.sum_range_succ _ ((R.L' p).intermediateFieldAlgebraicClosure + 1)]
    have e : ∀ i : ℕ, u - R.shiftLastCoord + (i : ℝ) * R.shiftLastCoord + R.shiftLastCoord = u + i * R.shiftLastCoord := fun i => by ring
    simp only [e]
    linarith [valueNonneg_142 (η' := R.valuationBound_2) (L := R.shiftLastCoord) hFn τ (u + (((R.L' p).intermediateFieldAlgebraicClosure + 1 : ℕ) : ℝ) * R.shiftLastCoord)]
  linarith

end SubringCondition_2

end ArtinLSeries.NEqNumLeTheory.IccCardCondition
