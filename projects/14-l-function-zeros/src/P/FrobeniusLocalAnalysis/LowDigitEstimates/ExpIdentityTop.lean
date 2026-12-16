module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DistLePow
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem indicatorIdentityLtPow {P r K a b : ℕ} (hP : 0 < P) (hr : r ≤ K) (ha : a < P ^ r) (hb : b < P ^ (K - r)) :
    a + P ^ r * b < P ^ K := by
  have hpos : 0 < P ^ r := pow_pos hP r
  calc a + P ^ r * b < P ^ r + P ^ r * b := by omega
    _ = P ^ r * (b + 1) := by ring
    _ ≤ P ^ r * P ^ (K - r) := Nat.mul_le_mul_left _ hb
    _ = P ^ K := by rw [← pow_add, Nat.add_sub_cancel' hr]

theorem rLePow_5 (E : LocalResolutionData L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have dualCondition_5 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hZImpl (by norm_num)
  exact_mod_cast (hr.trans dualCondition_5).trans (Nat.le_ceil _)

theorem finrankBoundIdentity_41 (E : LocalResolutionData L) (r : ℕ) (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (o : MixedSampleSpace) : E.finrankBound r X o = X o :=
  zModIdentity_2 (E.w.linearIndependentMemSubmodule 1) (X o)

theorem zModIdentity_283 (E : LocalResolutionData L) (r : ℕ) {q'' : ℕ} (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
    (H : MixedSampleSpace → expIdentity E.w.D q'') (N : ℕ) :
    E.submoduleExpIdentity_3 r Ê H N = fun ω j => (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N) := by
  funext ω j
  simp only [LocalResolutionData.submoduleExpIdentity_3, finrankBoundIdentity_41]

def expIdentityTop (E : LocalResolutionData L) (r : ℕ) : expIdentity E.w.D (E.P ^ r) × expIdentity E.w.D (E.localResolutionData r) → expIdentity E.w.D E.top :=
  fun x j => (((x.1 j).val + E.P ^ r * (x.2 j).val : ℕ) : ZMod E.top)

theorem powLtTop (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (a : ZMod (E.P ^ r)) (b : ZMod (E.localResolutionData r)) :
    a.val + E.P ^ r * b.val < E.top :=
  indicatorIdentityLtPow E.p.1.P.prop.pos hr a.val_lt b.val_lt

theorem bijectiveInProof_6 (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) :
    Function.Bijective (expIdentityTop E r) := by
  have hpos : 0 < E.P ^ r := pow_pos E.p.1.P.prop.pos r
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    have key : ∀ j, (x j).val = (x' j).val ∧ (y j).val = (y' j).val := by
      intro j
      have h1 := congrArg ZMod.val (congrFun hxy j)
      simp only [expIdentityTop] at h1
      rw [ZMod.val_cast_of_lt (powLtTop E hr _ _), ZMod.val_cast_of_lt (powLtTop E hr _ _)] at h1
      have hm := congrArg (· % E.P ^ r) h1
      have hd := congrArg (· / E.P ^ r) h1
      simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos,
        Nat.mod_eq_of_lt (x j).val_lt, Nat.mod_eq_of_lt (x' j).val_lt,
        Nat.div_eq_of_lt (x j).val_lt, Nat.div_eq_of_lt (x' j).val_lt, zero_add] at hm hd
      exact ⟨hm, hd⟩
    refine Prod.ext (funext fun j => ZMod.val_injective _ (key j).1) (funext fun j => ZMod.val_injective _ (key j).2)
  · rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    simp only [expIdentity, Nat.card_prod, Nat.card_fun, Nat.card_zmod, LocalResolutionData.localResolutionData, LocalResolutionData.top]
    rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hr]

theorem topInProof_57 (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) {Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)}
    {H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)} (h : IsUniformLocal (fun ω => (Ê ω, H ω))) : IsUniformLocal (E.submoduleExpIdentity_3 r Ê H E.top) := by
  have h1 := ExportDependsOnTheory.submoduleIndep h (Equiv.ofBijective _ (bijectiveInProof_6 E hr))
  rw [zModIdentity_283]
  exact h1

theorem submoduleIdentity_242 (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
    (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (o : MixedSampleSpace) :
    E.w.submoduleInProof_5 1 (E.submoduleExpIdentity_3 r Ê H E.top) o = E.w.submoduleInProof_5 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 H o := by
  rw [zModIdentity_283]
  show ZeroFreeHalfPlane.Field.lieLeNorm _ _ = ZeroFreeHalfPlane.Field.lieLeNorm _ _ + _ * ZeroFreeHalfPlane.Field.lieLeNorm _ _
  simp only [ZeroFreeHalfPlane.Field.lieLeNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_cast_of_lt (powLtTop E hr _ _)]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem submoduleLeDist_2 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a : MeasurableBddAboveCarrier L) (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r))
      (A : MixedSampleSpace → expIdentity E.w.D E.top), E.MatrixPosCardBitsData m a E.top → (r : ℝ) ≤ E.Z ^ 3 →
      IsUniformLocal (fun ω => (Ê ω, H ω)) → IsUniformLocal A →
      eventProbability (fun ω => E.w.submoduleInProof_5 1 A ω ≠ E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 H ω) ≤ E.sc.τ / 4 →
      dist (E.rangeInclusion a E.top A) (E.rangeInclusion a E.top (E.submoduleExpIdentity_3 r Ê H E.top)) ≤ (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m r a Ê H A elimSym_2 hr hSubmoduleExpIdentity hA hpr
  have hNormLeK := rLePow_5 E hr
  have hX' := topInProof_57 E hNormLeK hSubmoduleExpIdentity
  have ha : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩
  have hq : IntegralIdentityLogCondition E.w E.sc m E.top := elimSym_2.2.2.2.2
  have hc : 1 ≤ E.matrixInProof_11 := le_trans (by norm_num) hE.1
  have hagreeImpl : eventProbability (fun o => E.w.submoduleInProof_5 1 A o ≠ E.w.submoduleInProof_5 1 (E.submoduleExpIdentity_3 r Ê H E.top) o) ≤ E.sc.τ / 2 := by
    rw [ExportDependsOnTheory.propextSubmoduleEq (B := fun o => E.w.submoduleInProof_5 1 A o ≠ E.w.submoduleInProof_5 1 Ê o + ((E.P ^ r : ℕ) : 𝓞 L) *
      E.w.submoduleInProof_5 1 H o) fun o => by rw [submoduleIdentity_242 E hNormLeK]]
    linarith [E.sc.valuePos_2]
  have hd := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_10 E.ℛ hc ha hq hq hA hX' hagreeImpl
  have hT : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have he : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ :=
    E.logBound.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hE.1))
  calc dist (E.rangeInclusion a E.top A) (E.rangeInclusion a E.top (E.submoduleExpIdentity_3 r Ê H E.top))
      ≤ dist (E.ℛ.fractionRingAlgebraMap a E.top A) (E.ℛ.fractionRingAlgebraMap a E.top (E.submoduleExpIdentity_3 r Ê H E.top)) := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S _ _
    _ ≤ E.sc.e * E.sc.T ^ 2 := hd
    _ ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E.sc.T ^ 2)⁻¹ := by field_simp

theorem submoduleMatrixGt : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a : MeasurableBddAboveCarrier L) (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (H₁ H₂ : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      E.MatrixPosCardBitsData m a E.top → (r : ℝ) ≤ E.Z ^ 3 → IsUniformLocal (fun ω => (Ê ω, H₁ ω, H₂ ω)) →
      IsFixedByStabilizer (fun ω => (Ê ω, H₁ ω, H₂ ω))
        (E.rangeInclusion a E.top (E.submoduleExpIdentity_3 r Ê H₁ E.top) ⊞₂ E.rangeInclusion a E.top (E.submoduleExpIdentity_3 r Ê H₂ E.top)) := by
  refine ⟨1, ?_⟩
  intro E _ m r a Ê H₁ H₂ elimSym_2 hr hU g hg
  have hNormLeK := rLePow_5 E hr
  have ha : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩
  have hq : IntegralIdentityLogCondition E.w E.sc m E.top := elimSym_2.2.2.2.2
  obtain ⟨toNNRealInProof_27, hH, hI⟩ := (indepIff (E := Ê) (E' := pairVariables H₁ H₂)).mp hU
  have hSubmoduleExpIdentity : ∀ {H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)}, IsDeterminedBy H (pairVariables H₁ H₂) → IsUniformLocal H →
      IsUniformLocal (fun ω => (Ê ω, H ω)) := fun hf hu =>
    (indepIff (E := Ê)).mpr ⟨toNNRealInProof_27, hu, hI.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Ê) hf⟩
  have hX₁ := topInProof_57 E hNormLeK (hSubmoduleExpIdentity (ExportDependsOnTheory.submoduleInjective H₁ H₂) (ExportDependsOnTheory.submoduleSubmoduleHA hH))
  have hX₂ := topInProof_57 E hNormLeK (hSubmoduleExpIdentity (ExportDependsOnTheory.submoduleInjective_2 H₁ H₂) (ExportDependsOnTheory.submoduleHASubmodule hH))
  have hcomp : ∀ ω, Ê (g.1.symm ω) = Ê ω ∧ H₁ (g.1.symm ω) = H₁ ω ∧ H₂ (g.1.symm ω) = H₂ ω := by
    intro ω
    have h1 := congrFun hg ω
    simp only [moveVar, Function.comp_apply, Prod.mk.injEq] at h1
    exact h1
  have hvImpl : ∀ {H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)}, (∀ ω, H (g.1.symm ω) = H ω) →
      moveVar g (E.submoduleExpIdentity_3 r Ê H E.top) = E.submoduleExpIdentity_3 r Ê H E.top := by
    intro H hHImpl
    rw [zModIdentity_283]
    funext ω
    simp only [moveVar, Function.comp_apply]
    rw [(hcomp ω).1, hHImpl ω]
  have hf₁ := E.ℛ.fix (E.submoduleExpIdentity_3 r Ê H₁ E.top) ha hq hX₁ g (hvImpl fun ω => (hcomp ω).2.1)
  have hf₂ := E.ℛ.fix (E.submoduleExpIdentity_3 r Ê H₂ E.top) ha hq hX₂ g (hvImpl fun ω => (hcomp ω).2.2)
  show g • (E.S.polynomialIdentity _ ⊞₂ E.S.polynomialIdentity _) = E.S.polynomialIdentity _ ⊞₂ E.S.polynomialIdentity _
  rw [isometrySmulLipschitzWithEq, ← ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentityEqRes E.S g, ← ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentityEqRes E.S g, hf₁, hf₂]

end ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory

end
