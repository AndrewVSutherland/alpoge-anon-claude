module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.NeZeroPowNeZeroGt
public import P.GaloisReductionEstimates.UniformModularVariables.LastHlast
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity3
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.ValNatCastModEqOfLt
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.ExistsLocalResolutionDataTop
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3
namespace SurjectiveEvalRingHomSurjectiveTheory

theorem addLtN_2 {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) (a : ZMod k) (b : ZMod M) :
    a.val + k * b.val < N := by
  have h1 := ZMod.val_lt a
  have h2 := ZMod.val_lt b
  rw [← hN]
  calc a.val + k * b.val < k + k * b.val := by omega
    _ = k * (b.val + 1) := by ring
    _ ≤ k * M := Nat.mul_le_mul_left _ h2

theorem xIdentity_166 {k M N : ℕ} [NeZero k] [NeZero M] (hN : k * M = N) {x x' : ZMod k} {y y' : ZMod M}
    (h : (((x.val + k * y.val : ℕ)) : ZMod N) = (((x'.val + k * y'.val : ℕ)) : ZMod N)) : x = x' ∧ y = y' := by
  have e := congrArg ZMod.val h
  rw [ZMod.val_cast_of_lt (addLtN_2 hN x y), ZMod.val_cast_of_lt (addLtN_2 hN x' y')] at e
  have hx := ZMod.val_lt x
  have hx' := ZMod.val_lt x'
  have hB : 0 < k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hxv : x.val = x'.val := by
    have e2 := congrArg (· % k) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at e2
    exact e2
  have hyv : y.val = y'.val := by
    have e2 := congrArg (· / k) e
    simp only [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', zero_add] at e2
    exact e2
  exact ⟨ZMod.val_injective _ hxv, ZMod.val_injective _ hyv⟩

theorem neZeroPowNeZero_3 (E : LocalResolutionData L) {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {naturalInProof_52 : ι → ℕ} [∀ i, NeZero (naturalInProof_52 i)] (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)) (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r))
    (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hD : ∀ i, E.P ^ r ∣ naturalInProof_52 i) (hG : G.det = 1)
    (h : IsUniformLocal (fun ω => ((fun i => D i ω), (fun i => H i ω)))) : E.LocalResolutionDataCondition (submoduleExpIdentity_7 E G r D H) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  let ρ : (∀ i, expIdentity E.w.D (naturalInProof_52 i)) →+ (ι → expIdentity E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom (hD i) (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom (hD i) (ZMod (E.P ^ r))).map_add _ _ }
  let subalgebraInProof_8 : (ι → expIdentity E.w.D (E.P ^ r)) →+ (ι → expIdentity E.w.D (E.P ^ r)) :=
    { toFun := fun v i j => ∑ l, G i l • v l j
      map_zero' := by funext i j; simp
      map_add' := by intro a b; funext i j; simp [smul_add, Finset.sum_add_distrib] }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom (hD i) (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  have monicInProof_33 : Function.Surjective subalgebraInProof_8 := by
    intro w
    refine ⟨fun l j => ∑ k, G.adjugate l k • w k j, ?_⟩
    funext i j
    have honeImpl : ∀ k, (∑ l, G i l * G.adjugate l k) = (1 : Matrix ι ι ℤ) i k := fun k => by
      rw [← Matrix.mul_apply, Matrix.mul_adjugate, hG, one_smul]
    show ∑ l, G i l • ∑ k, G.adjugate l k • w k j = w i j
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, honeImpl, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  let f := (subalgebraInProof_8.comp ρ).prodMap (AddMonoidHom.id (ι → expIdentity E.w.D (E.localResolutionData r)))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨u, hu⟩ := monicInProof_33 y
    obtain ⟨d, hd⟩ := hρ u
    exact ⟨(d, v), by simp [f, hd, hu]⟩
  have h1 := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp h (ArithmeticProofFramework.ResidueGeometry.cardEqFintypeCardCardSubtype f hf)
  let φ : (ι → expIdentity E.w.D (E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r)) → (ι → expIdentity E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have hInjectiveEqMvPolynomial : Function.Injective φ := by
    intro p p' hp
    have hh := fun i j => xIdentity_166 (RingHomSurjectiveValCastOfLtTheory.powEqTop E hr) (congrFun (congrFun hp i) j)
    exact Prod.ext (funext fun i => funext fun j => (hh i j).1) (funext fun i => funext fun j => (hh i j).2)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hInjectiveEqMvPolynomial, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, ← mul_pow, RingHomSurjectiveValCastOfLtTheory.powEqTop E hr]
  have h2 := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp h1 (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (Equiv.ofBijective φ hφ))
  show IsUniformLocal (fun o i => submoduleExpIdentity_7 E G r D H i o)
  convert h2 using 1
  funext ω i j
  have hres : E.submoduleExpIdentity_6 G r D i ω j = ∑ l, G i l • ZMod.castHom (hD l) (ZMod (E.P ^ r)) (D l ω j) := by
    simp only [LocalResolutionData.submoduleExpIdentity_6, Finset.sum_apply, Pi.smul_apply, RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2, ZMod.castHom_apply,
      ZMod.cast_eq_val, Int.cast_natCast]
  simp only [submoduleExpIdentity_7, hres]
  rfl

theorem finrankBoundIdentity_26 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {naturalInProof_52 : ι → ℕ}
    [∀ i, NeZero (naturalInProof_52 i)] (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)) (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (hD : ∀ i, E.P ^ r ∣ naturalInProof_52 i) (i : ι) : E.finrankBound r (submoduleExpIdentity_7 E G r D H i) = E.submoduleExpIdentity_6 G r D i := by
  have h := finrankBoundIdentity_16 E G r D D H hr hD hD i
  have e : submoduleExpIdentity_13 E G (submoduleExpIdentity_7 E G r D H) (fun l => computableGtSub (D l) (D l)) = submoduleExpIdentity_7 E G r D H := by
    funext i' ω j
    simp [submoduleExpIdentity_13, computableGtSub]
  rwa [e] at h

theorem finrankBoundBound_5 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (κ : ℕ) (G : Matrix ι ι ℤ) (r : ℕ)
    {q q' naturalInProof_52 : ι → ℕ} (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i))
    (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)) (hcard : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hW : ∀ i, eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.submoduleExpIdentity_6 G r X i ω) ≤ E.sc.τ / 16)
    (hD : ∀ i, eventProbability (fun ω => E.finrankBound r (D i) ω ≠ E.finrankBound r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ)) (i : ι) :
    eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.submoduleExpIdentity_6 G r D i ω) ≤ E.sc.τ / 8 := by
  have hZ0 : (0 : ℝ) < E.Z := by linarith [E.hZBound]
  have hτ : 0 ≤ E.sc.τ := by
    have := (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.valueNonneg_6 _).trans (hW i)
    linarith
  have hsub : eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.submoduleExpIdentity_6 G r D i ω) ≤
      eventProbability (fun ω => E.finrankBound r (W i) ω ≠ E.submoduleExpIdentity_6 G r X i ω) +
        eventProbability (fun ω => ∃ j ∈ (Finset.univ : Finset ι), E.finrankBound r (D j) ω ≠ E.finrankBound r (X j) ω) := by
    refine ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5 fun ω hB hC hA => hA ?_
    have hB' : E.finrankBound r (W i) ω = E.submoduleExpIdentity_6 G r X i ω := not_not.mp hB
    rw [hB']
    unfold LocalResolutionData.submoduleExpIdentity_6
    refine Finset.sum_congr rfl fun j _ => ?_
    by_contra hNeInProof
    exact hC ⟨j, Finset.mem_univ j, fun h => hNeInProof (by rw [h])⟩
  have hsum := ZeroFreeHalfPlane.sumBound_3 (Finset.univ : Finset ι)
    (fun j ω => E.finrankBound r (D j) ω ≠ E.finrankBound r (X j) ω)
  have hbound : ∑ j ∈ (Finset.univ : Finset ι), eventProbability (fun ω => E.finrankBound r (D j) ω ≠ E.finrankBound r (X j) ω) ≤
      (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun j _ => hD j
    simpa using this
  have hκ : (0 : ℝ) < E.Z ^ κ := pow_pos hZ0 _
  have hc : (Fintype.card ι : ℝ) * (E.sc.τ / (32 * E.Z ^ κ)) ≤ E.sc.τ / 32 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [hW i]

theorem matrixBound_153 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x x' y y' : X) :
    conePairing x y ≤ conePairing x' y' + dist x x' * radius y + radius x' * dist y y' := by
  have h1 := ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixLeDist_3 x x' y 0
  have h2 := ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixLeDist_3 y y' x' 0
  simp only [ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixEqZero] at h1 h2
  rw [ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixIdentity y x', ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory.matrixIdentity y' x'] at h2
  have e1 : dist y 0 = radius y := rfl
  have e2 : dist x' 0 = radius x' := rfl
  rw [e1] at h1
  rw [e2, mul_comm] at h2
  linarith

theorem expIdentityEvalAddMonoidHom (E : LocalResolutionData L) {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (h : E.LocalResolutionDataCondition X) (i : ν) : IsUniformLocal (X i) :=
  ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp h (f := fun x : (∀ j, expIdentity E.w.D (q j)) => x i)
    (ArithmeticProofFramework.ResidueGeometry.cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun j => expIdentity E.w.D (q j)) i) (Function.surjective_eval i))

theorem powGtMatrix : ∃ c₀ : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c₀ →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (G : Matrix ι ι ℤ) (s : MeasurableBddAboveCarrier L) (c : ι → MeasurableBddAboveCarrier L)
    (naturalInProof_52 : ι → ℕ) [∀ i, NeZero (naturalInProof_52 i)] (D D' : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i))
    (H H' : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (∀ i, E.MatrixPosCardBitsData m s (naturalInProof_52 i)) → (∀ i, E.MatrixPosCardBitsData m (c i) E.top) →
    G.det = 1 → r ≤ ⌈E.Z ^ 5⌉₊ → (∀ i, E.P ^ r ∣ naturalInProof_52 i) →
    IsUniformLocal (fun ω => ((fun i => D i ω), (fun i => H i ω))) →
    IsUniformLocal (fun ω => ((fun i => D' i ω), (fun i => H' i ω))) →
    conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) naturalInProof_52 D)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r D H))) =
      conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => s) naturalInProof_52 D')) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r D' H'))) := by
  refine ⟨0, fun E _ ι _ _ m r G s c naturalInProof_52 _ D D' H H' hFs hFc hdetImpl hr hdivImpl hU hU' => ?_⟩
  obtain ⟨g, hg⟩ := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.conj hU hU'
  have hD' : D' = fun i => moveVar g (D i) := by
    funext i ω
    exact (congrArg (fun p => p.1 i) (congrFun hg ω)).symm
  have hHImpl : H' = fun i => moveVar g (H i) := by
    funext i ω
    exact (congrArg (fun p => p.2 i) (congrFun hg ω)).symm
  subst hD' hHImpl
  have hValuationEqValuationLeOneIff : E.LocalResolutionDataCondition D := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.computableGt hU
  have hMulEqLeMulOfOneLeRight_2 : E.LocalResolutionDataCondition (submoduleExpIdentity_7 E G r D H) := neZeroPowNeZero_3 E G r D H hr hdivImpl hdetImpl hU
  have powDvdIdeal : ∀ {a : MeasurableBddAboveCarrier L} {q : ℕ}, E.MatrixPosCardBitsData m a q → lamInProof E.w E.sc E.matrixInProof_11 E.B m a := fun h =>
    ⟨h.1, h.2.1, E.g, E.logBound, E.hMulLeB, h.2.2.2.1⟩
  have hs : ∀ i, E.ℛ.fractionRingAlgebraMap s (naturalInProof_52 i) (moveVar g (D i)) = g • E.ℛ.fractionRingAlgebraMap s (naturalInProof_52 i) (D i) := fun i =>
    ((E.ℛ.eqv (powDvdIdeal (hFs i)) (hFs i).2.2.2.2) g (D i) (expIdentityEvalAddMonoidHom E D hValuationEqValuationLeOneIff i)).symm
  have hc : ∀ i, E.ℛ.fractionRingAlgebraMap (c i) E.top (moveVar g (submoduleExpIdentity_7 E G r D H i)) = g • E.ℛ.fractionRingAlgebraMap (c i) E.top (submoduleExpIdentity_7 E G r D H i) :=
    fun i => ((E.ℛ.eqv (powDvdIdeal (hFc i)) (hFc i).2.2.2.2) g (submoduleExpIdentity_7 E G r D H i)
      (expIdentityEvalAddMonoidHom E (submoduleExpIdentity_7 E G r D H) hMulEqLeMulOfOneLeRight_2 i)).symm
  have hl : submoduleExpIdentity_7 E G r (fun i => moveVar g (D i)) (fun i => moveVar g (H i)) = fun i => moveVar g (submoduleExpIdentity_7 E G r D H i) := rfl
  have e1 : E.spanUniv (fun _ => s) naturalInProof_52 (fun i => moveVar g (D i)) = g • E.spanUniv (fun _ => s) naturalInProof_52 D := by
    unfold LocalResolutionData.spanUniv
    rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_2]
    exact congrArg _ (funext hs)
  have e2 : E.spanUniv c (fun _ => E.top) (fun i => moveVar g (submoduleExpIdentity_7 E G r D H i)) =
      g • E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r D H) := by
    unfold LocalResolutionData.spanUniv
    rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_2]
    exact congrArg _ (funext hc)
  rw [hl, e1, e2, ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentityEqRes E.S, ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentityEqRes E.S, ArithmeticProofFramework.ResidueGeometry.matrixIdentity_11]

theorem polynomialIdentityLePow_2 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) →
      E.LocalResolutionDataCondition X → radius (E.S.polynomialIdentity (E.spanUniv a q X)) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c, h⟩ := powBoundInProof_42 (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard hF hX => ?_⟩
  rw [(E.S.res.resIdentity_2 _).2]
  exact h E hE m a q X hcard hF (expIdentityEvalAddMonoidHom E X hX)

theorem localResolutionDataNeZero_2 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q naturalInProof_52 : ι → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (naturalInProof_52 i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (D₀ : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)) (H₀ : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.P ^ r * E.Υ ^ 2 ≤ q i) →
      (∀ i, E.P ^ r ∣ naturalInProof_52 i) → E.LocalResolutionDataCondition X → IsUniformLocal (fun ω => ((fun i => D₀ i ω), (fun i => H₀ i ω))) →
      ∃ (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)) (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
        IsUniformLocal (fun ω => ((fun i => D i ω), (fun i => H i ω))) ∧
        ∀ i, eventProbability (fun ω => E.finrankBound r (D i) ω ≠ E.finrankBound r (X i) ω) ≤ E.sc.τ / (32 * E.Z ^ κ) := by
  intro κ
  obtain ⟨c₁, hF⟩ := finsuppIdentity (L := L) κ
  obtain ⟨c₂, hS⟩ := topBound_3 (L := L)
  refine ⟨max c₁ c₂, fun E hE ι _ _ r q naturalInProof_52 _ _ X D₀ H₀ hcard hr hq hdivImpl hX _ => ?_⟩
  obtain ⟨ratFuncSubmodule_2, -, -, hHagreeMono, hagreeImpl, -⟩ := hF E (hE.mono (le_max_left _ _)) r q q X X hcard hr hq hX hX
  have hsdImpl := hS E (hE.mono (le_max_right _ _)) 0 r (by rw [Nat.cast_zero]; linarith [E.hZBound]) hr
  have hd2Impl : E.P ^ r ∣ topInProof_23 E 2 := hsdImpl.2.2.2.1
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hB : 0 < E.P ^ r := Nat.pos_of_ne_zero (NeZero.ne _)
  have hM : ∀ i, NeZero (naturalInProof_52 i / E.P ^ r) := fun i =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hdivImpl i)) hB).ne'⟩
  have hN : ∀ i, E.P ^ r * (naturalInProof_52 i / E.P ^ r) = naturalInProof_52 i := fun i => Nat.mul_div_cancel' (hdivImpl i)
  obtain ⟨W, hW, overIndep_2⟩ := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.indepGt_9 (fun i => ratFuncSubmodule_2 i)
    (fun i => (expIdentityEvalAddMonoidHom E ratFuncSubmodule_2 hHagreeMono i).1)
    ((∀ i, expIdentity E.w.D (naturalInProof_52 i / E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r)))
  have hP : IsUniformLocal (pairVariables (fun o i => ratFuncSubmodule_2 i o) W) := ArithmeticProofFramework.ResidueGeometry.indepIff.mpr ⟨hHagreeMono, hW, overIndep_2⟩
  let ρ : (ι → expIdentity E.w.D (topInProof_23 E 2)) →+ (ι → expIdentity E.w.D (E.P ^ r)) :=
    { toFun := fun d i j => ZMod.castHom hd2Impl (ZMod (E.P ^ r)) (d i j)
      map_zero' := by funext i j; exact (ZMod.castHom hd2Impl (ZMod (E.P ^ r))).map_zero
      map_add' := by intro a b; funext i j; exact (ZMod.castHom hd2Impl (ZMod (E.P ^ r))).map_add _ _ }
  have hρ : Function.Surjective ρ := fun v =>
    ⟨fun i j => (ZMod.ringHom_surjective (ZMod.castHom hd2Impl (ZMod (E.P ^ r))) (v i j)).choose,
      funext fun i => funext fun j =>
        (ZMod.ringHom_surjective (ZMod.castHom hd2Impl (ZMod (E.P ^ r))) (v i j)).choose_spec⟩
  let f := ρ.prodMap (AddMonoidHom.id ((∀ i, expIdentity E.w.D (naturalInProof_52 i / E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r))))
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨d, hd⟩ := hρ y
    exact ⟨(d, v), by simp [f, hd]⟩
  have h1 := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp hP (ArithmeticProofFramework.ResidueGeometry.cardEqFintypeCardCardSubtype f hf)
  let φ : (ι → expIdentity E.w.D (E.P ^ r)) × ((∀ i, expIdentity E.w.D (naturalInProof_52 i / E.P ^ r)) × (ι → expIdentity E.w.D (E.localResolutionData r))) →
      (∀ i, expIdentity E.w.D (naturalInProof_52 i)) × (ι → expIdentity E.w.D (E.localResolutionData r)) :=
    fun p => (fun i j => (((p.1 i j).val + E.P ^ r * (p.2.1 i j).val : ℕ) : ZMod (naturalInProof_52 i)), p.2.2)
  have hInjectiveEqMvPolynomial : Function.Injective φ := by
    rintro ⟨a, v, h⟩ ⟨a', v', h'⟩ hp
    have hh := fun i j => xIdentity_166 (hN i) (congrFun (congrFun (congrArg Prod.fst hp) i) j)
    have h2' : h = h' := congrArg Prod.snd hp
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => funext fun j => (hh i j).1, funext fun i => funext fun j => (hh i j).2, h2'⟩
  have key : (∏ i, naturalInProof_52 i ^ Fintype.card E.w.D) =
      ((E.P ^ r) ^ Fintype.card E.w.D) ^ Fintype.card ι * ∏ i, (naturalInProof_52 i / E.P ^ r) ^ Fintype.card E.w.D := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← mul_pow, hN i]
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hInjectiveEqMvPolynomial, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
    rw [key]
    ring
  have h2 := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.comp h1 (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (Equiv.ofBijective φ hφ))
  refine ⟨fun i ω => (φ (f ((fun i => ratFuncSubmodule_2 i ω), W ω))).1 i, fun i ω => (W ω).2 i, h2, fun i => ?_⟩
  have hres : ∀ ω, E.finrankBound r (fun ω => (φ (f ((fun i => ratFuncSubmodule_2 i ω), W ω))).1 i) ω = E.finrankBound r (ratFuncSubmodule_2 i) ω := by
    intro ω
    funext j
    rw [RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2, RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2]
    have hlt := addLtN_2 (hN i) (ZMod.castHom hd2Impl (ZMod (E.P ^ r)) (ratFuncSubmodule_2 i ω j)) ((W ω).1 i j)
    show ((((((ZMod.castHom hd2Impl (ZMod (E.P ^ r)) (ratFuncSubmodule_2 i ω j)).val + E.P ^ r * ((W ω).1 i j).val : ℕ) :
      ZMod (naturalInProof_52 i)).val : ℕ) : ℤ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  calc eventProbability (fun ω => E.finrankBound r (fun ω => (φ (f ((fun i => ratFuncSubmodule_2 i ω), W ω))).1 i) ω ≠ E.finrankBound r (X i) ω)
      = eventProbability (fun ω => E.finrankBound r (ratFuncSubmodule_2 i) ω ≠ E.finrankBound r (X i) ω) := by
        congr 1
        funext ω
        rw [hres ω]
    _ ≤ _ := hagreeImpl i

theorem topInProof_18 (E : LocalResolutionData L) {m r q : ℕ} (h : E.NumberFieldCloseLogHeightSetupData m r q) : E.NumberFieldCloseLogHeightSetupData m r E.top := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneBound_29 : 1 ≤ E.Υ := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero E.p.1.P.prop.ne_zero)
  have hq : q ≤ E.top := by
    rcases h3 with h3 | h3
    · exact le_trans (Nat.le_mul_of_pos_right q hOneBound_29) h3
    · exact h3.le
  refine ⟨le_trans h1 (by exact_mod_cast hq), le_trans h2 hq, Or.inr rfl⟩

end SurjectiveEvalRingHomSurjectiveTheory
end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
