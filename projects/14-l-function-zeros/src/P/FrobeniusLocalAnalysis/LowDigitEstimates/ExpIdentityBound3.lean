module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.UnivLeAdd

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MeasureRealBiUnionFinsetLeReprSelfTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem sumBound_4 {κ : Type} [Fintype κ] (A : κ → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i, A i o) ≤ ∑ i, eventProbability (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset κ), {o | A i o} := by ext; simp
  unfold eventProbability
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem reprIdentity {D : Type} [Fintype D] [DecidableEq D] {O : Type} [CommRing O]
    (b : Module.Basis D ℤ O) {n : ℕ} (x : expIdentity D n) (j : D) : b.repr (ZeroFreeHalfPlane.Field.lieLeNorm b x) j = ((x j).val : ℤ) := by
  unfold ZeroFreeHalfPlane.Field.lieLeNorm
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem finrankBoundEqZMod (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  classical
  simp only [LocalResolutionData.finrankBound, expIdentity_2]
  rw [reprIdentity]

private theorem logLeMax (E : LocalResolutionData L) (hE : E.SubringLamCondition 1) {m r a b : ℕ} (ha : E.NumberFieldCloseLogHeightSetupData m r a) (hb : E.NumberFieldCloseLogHeightSetupData m r b)
    (ha0 : 0 < a) (hb0Impl : 0 < b) :
    (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b)) ≤ E.sc.τ / 32 := by
  obtain ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, -, -, hPowBound_72, hlo, -⟩, -⟩ := E.logBound
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT := E.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith
  have hAddBound_15 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ coefficientNormInProof (by omega)) hPowBound_72
  have logInProof_149 : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hlo
  have hOneLeLo : 0 < E.sc.lo := by nlinarith
  have filterInProof_54 : 0 < E.g.β := by linarith
  have hτ : E.g.β⁻¹ ≤ E.sc.τ := hArithmeticActionMemSubmodule
  have ncardInProof_6 := E.mBound
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D := Nat.lt_pow_self (by unfold LocalResolutionData.P; omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h2.trans E.pow_le
  have hLeTransIdentity_36 : E.Z ≤ E.sc.T := by simpa using hZT
  have hOneBound_29 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hPowBound_9
    unfold LocalResolutionData.Υ
    push_cast
    exact this
  have hLtOfLtOfLeIdentity_6 : 0 < (E.Υ : ℝ) := lt_of_lt_of_le (by positivity) hOneBound_29
  have hq : ∀ c : ℕ, E.NumberFieldCloseLogHeightSetupData m r c → 0 < c → ((E.P ^ r : ℕ) : ℝ) / c ≤ 1 / E.sc.lo ^ 4 := by
    intro c hc hc0
    have h1 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ c := by exact_mod_cast hc.2.1
    have hCoeffEqPosOfNeZero : (0 : ℝ) < c := by exact_mod_cast hc0
    rw [div_le_div_iff₀ hCoeffEqPosOfNeZero (by positivity)]
    have h4 : E.sc.lo ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) (E.P ^ r)]
  have hsplit : ((E.P ^ r : ℕ) : ℝ) * ((a : ℝ) + b) / ((a : ℝ) * b) =
      ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b := by
    have : (0 : ℝ) < a := by exact_mod_cast ha0
    have : (0 : ℝ) < b := by exact_mod_cast hb0Impl
    field_simp
    ring
  rw [hsplit]
  have h2 : ((E.P ^ r : ℕ) : ℝ) / a + ((E.P ^ r : ℕ) : ℝ) / b ≤ 2 / E.sc.lo ^ 4 := by
    have e2 : 2 / E.sc.lo ^ 4 = 1 / E.sc.lo ^ 4 + 1 / E.sc.lo ^ 4 := by ring
    linarith [hq a ha ha0, hq b hb hb0Impl]
  have hdn : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h3 : (Fintype.card E.w.D : ℝ) * (2 / E.sc.lo ^ 4) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have hltInProof : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by positivity) logInProof_149 4
    have hAlgebraMapIdentity_9 : 1 ≤ E.sc.τ * E.g.β := by
      have := mul_le_mul_of_nonneg_right hτ filterInProof_54.le
      rwa [inv_mul_cancel₀ filterInProof_54.ne'] at this
    have hMDivisibility : (64 : ℝ) ≤ E.sc.T ^ 3 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3)
    have hcoordEach_2 : 64 * E.sc.T ≤ E.sc.T ^ 4 := by
      calc 64 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T := mul_le_mul_of_nonneg_right hMDivisibility (by linarith)
        _ = E.sc.T ^ 4 := by ring
    have hCBound_5 : 1 ≤ E.g.β ^ 3 := one_le_pow₀ (by linarith)
    have inlInProof_57 : 0 < E.sc.τ := by
      have := E.sc.valuePos_2; exact this
    have k1Impl : E.sc.τ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.sc.lo ^ 4 := mul_le_mul_of_nonneg_left hltInProof inlInProof_57.le
    have k2Impl : E.sc.τ * (E.g.β * E.sc.T) ^ 4 = (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by ring
    have k3 : E.sc.T ^ 4 ≤ (E.sc.τ * E.g.β) * (E.g.β ^ 3 * E.sc.T ^ 4) := by
      have h5 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) hCBound_5
      have h6Impl := mul_le_mul hAlgebraMapIdentity_9 h5 (by positivity) (by positivity)
      simpa using h6Impl
    linarith [hd, hLeTransIdentity_36, hcoordEach_2]
  exact (mul_le_mul_of_nonneg_left h2 hdn).trans h3

theorem expIdentityBound_8 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)), (∀ z, E.NumberFieldCloseLogHeightSetupData m r (q z)) →
      (∀ z, E.NumberFieldCloseLogHeightSetupData m r (q' z)) → E.LocalResolutionDataCondition X →
      ∃ X' : ∀ z, MixedSampleSpace → expIdentity E.w.D (q' z), E.LocalResolutionDataCondition X' ∧
        ∀ z, eventProbability (fun o => E.finrankBound r (X z) o ≠ E.finrankBound r (X' z) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q q' _ _ X hq hq' hX => ?_⟩
  classical
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  choose φ hφ using fun z => SumComplApplyInlSumTsubDistribTheory.univLeAdd (q z) (q' z) (E.P ^ r)
  obtain ⟨W, hIsUnitEqBy, coeffReverse⟩ := isRatLeSqrt ((z : ι) → expIdentity E.w.D (q' z)) hX.1
  have pairInProof_27 : IsUniformLocal (pairVariables W fun o z => X z o) := indepIff.2 ⟨hIsUnitEqBy, hX, coeffReverse⟩
  let G : ((z : ι) → expIdentity E.w.D (q' z)) × ((z : ι) → expIdentity E.w.D (q z)) ≃
      ((z : ι) → expIdentity E.w.D (q' z)) × ((z : ι) → expIdentity E.w.D (q z)) :=
    { toFun := fun p => (fun z j => (φ z (p.2 z j, p.1 z j)).1, fun z j => (φ z (p.2 z j, p.1 z j)).2)
      invFun := fun p => (fun z j => ((φ z).symm (p.1 z j, p.2 z j)).2,
        fun z j => ((φ z).symm (p.1 z j, p.2 z j)).1)
      left_inv := fun p => by ext z j <;> simp
      right_inv := fun p => by ext z j <;> simp }
  have hG := ExportDependsOnTheory.submoduleIndep pairInProof_27 G
  let X' : ∀ z, MixedSampleSpace → expIdentity E.w.D (q' z) := fun z o j => (φ z (X z o j, W o z j)).1
  refine ⟨X', ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o => (G (W o, fun z => X z o)).2) hG, fun z => ?_⟩
  let H : ((z : ι) → expIdentity E.w.D (q' z)) × ((z : ι) → expIdentity E.w.D (q z)) ≃
      ((z : ι) → E.w.D → ZMod (q z) × ZMod (q' z)) :=
    { toFun := fun p z j => (p.2 z j, p.1 z j)
      invFun := fun f => (fun z j => (f z j).2, fun z j => (f z j).1)
      left_inv := fun p => rfl
      right_inv := fun f => rfl }
  have h1 := ExportDependsOnTheory.submoduleIndep pairInProof_27 H
  have h2 := ((iffCardSubmoduleIndep (E := fun z o => H (pairVariables W (fun o z => X z o) o) z)).1 h1).1 z
  have hcoord : ∀ j, IsUniformLocal (fun o => (X z o j, W o z j)) := fun j =>
    ((iffCardSubmoduleIndep (E := fun j o => (X z o j, W o z j))).1 h2).1 j
  have hres : ∀ o, E.finrankBound r (X z) o ≠ E.finrankBound r (X' z) o → ∃ j,
      (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro o h
    by_contra hc
    push Not at hc
    apply h
    funext j
    rw [finrankBoundEqZMod, finrankBoundEqZMod, hc j]
  have hj : ∀ j, eventProbability (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) ≤
      ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) := by
    intro j
    have he : eventProbability (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) =
        ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun p : ZMod (q z) × ZMod (q' z) =>
          (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))) :=
      ExportDependsOnTheory.filterIdentityUnivGt (hcoord j) (fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r)))
    rw [he]
    unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    have hc := hφ z
    have hq0Impl : (0 : ℝ) < (q z : ℝ) * q' z := by
      have := NeZero.pos (q z); have := NeZero.pos (q' z); positivity
    rw [Nat.cast_mul, div_le_div_iff_of_pos_right hq0Impl]
    have hc' : (((Finset.univ.filter fun p : ZMod (q z) × ZMod (q' z) =>
        (((φ z p).1.val : ℤ) : ZMod (E.P ^ r)) ≠ ((p.1.val : ℤ) : ZMod (E.P ^ r))).card : ℕ) : ℝ) ≤
        ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) := by exact_mod_cast hc
    convert hc' using 3
    ext p
    simp
  have hfin := logLeMax E hE (hq z) (hq' z) (NeZero.pos _) (NeZero.pos _)
  calc eventProbability (fun o => E.finrankBound r (X z) o ≠ E.finrankBound r (X' z) o)
      ≤ eventProbability (fun o => ∃ j, (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        measureReal_mono fun o ho => hres o ho
    _ ≤ ∑ j, eventProbability (fun o => (((X' z o j).val : ℤ) : ZMod (E.P ^ r)) ≠ (((X z o j).val : ℤ) : ZMod (E.P ^ r))) :=
        sumBound_4 _
    _ ≤ ∑ _j : E.w.D, ((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = (Fintype.card E.w.D : ℝ) * (((E.P ^ r : ℕ) : ℝ) * ((q z : ℝ) + q' z) / ((q z : ℝ) * q' z)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.sc.τ / 32 := hfin

end ArtinLSeries.LocalResolutionData.MeasureRealBiUnionFinsetLeReprSelfTheory

end
