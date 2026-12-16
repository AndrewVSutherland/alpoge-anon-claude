module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ModulusChanges.RealHcone
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

namespace FoldrConsFoldrTheory

theorem distBound_49 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (u v : ι → X) :
    ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons]
    exact (ArithmeticProofFramework.RadialMetricAction.distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem distBound_28 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact distBound_49 u v _

theorem singleSumEqSingleGt {Γ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : IsUniformLocal fun o (_ : Unit) => E o := by
  have h' := ExportDependsOnTheory.submoduleIndep h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem spanEqX {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x : X) :
    (boxSum Finset.univ fun _ : Unit => (1 : ℝ≥0) • x) = x := by
  rw [spanIdentity_47 Finset.univ _ (Finset.mem_univ ()) fun i _ hi => absurd (Subsingleton.elim i ()) hi]
  exact one_smul _ _

theorem subalgebraLeCard (hc : 1 ≤ c) {m : ℕ} {a : MeasurableBddAboveCarrier L} (ha : lamInProof w sc c B m a) :
    w.subalgebraInProof sc.ω ∧ w.algebraMapInProof ≤ sc.T ∧ 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo ∧ 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, -⟩, ⟨⟨-, -, hPowBound_72, hlo, -, -, -, -⟩, hPowIdentity_14, hAlgebraMapLeT⟩⟩, -, -⟩ := ha
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hc1 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hC1Nonneg : w.algebraMapInProof ≤ w.algebraMapInProof ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have hcTImpl : w.algebraMapInProof ≤ sc.T := hC1Nonneg.trans hAlgebraMapLeT
  have h4 : 4 * w.algebraMapInProof ≤ sc.T := by
    rcases le_or_gt w.algebraMapInProof 25 with h | h
    · linarith
    · have h2 : w.algebraMapInProof ^ 2 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
      nlinarith
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hPowBound_72
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 (by linarith)
  have hMulEqLeSelfPow : g.β * sc.T ≤ sc.lo :=
    (le_of_eq (pow_one _).symm).trans ((pow_le_pow_right₀ hBaseIdentity_4 hc).trans hlo)
  have filterInProof_54 : 0 < g.β := by linarith
  have hMulEqBy_73 : sc.T ≤ sc.τ * sc.lo := by
    calc sc.T = g.β⁻¹ * (g.β * sc.T) := by field_simp
      _ ≤ sc.τ * sc.lo := mul_le_mul hArithmeticActionMemSubmodule hMulEqLeSelfPow (by linarith) sc.valuePos_2.le
  exact ⟨hPowIdentity_14.2.1, hcTImpl, by linarith, by linarith⟩

end FoldrConsFoldrTheory

theorem distLeMul_106 (hc : 1 ≤ c) {m q q' : ℕ} [NeZero q] [NeZero q'] {a : MeasurableBddAboveCarrier L}
    (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m q') {X : MixedSampleSpace → expIdentity w.D q}
    {X' : MixedSampleSpace → expIdentity w.D q'} (hX : IsUniformLocal X) (hX' : IsUniformLocal X')
    (h : eventProbability (fun o => w.submoduleInProof_5 1 X o ≠ w.submoduleInProof_5 1 X' o) ≤ sc.τ / 2) :
    dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a q' X') ≤ 20 * sc.e := by
  classical
  obtain ⟨hIn, hcTImpl, hMulIdentity_86, hOneLeLo⟩ := FoldrConsFoldrTheory.subalgebraLeCard hc ha
  have hn : (UltrafilterTendstoAtTopRepData.depth sc m).n = m := UltrafilterTendstoAtTopRepData.depthEqM ha.1 ha.2.1
  have hTν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]
    linarith [sc.tEqLeSelfPowLe]
  have t1 := R.submoduleZMod_16 m (fun _ : Unit => a) (fun _ => q) (fun _ => X) (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have t2 := R.submoduleZMod_16 m (fun _ : Unit => a) (fun _ => q') (fun _ => X') (fun _ => 1) hTν (fun _ => ha)
    (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  rw [FoldrConsFoldrTheory.spanEqX] at t1 t2
  have hτ := sc.valuePos_2
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have expIdentityBound : ∀ P ∈ (UltrafilterTendstoAtTopRepData.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace →
      ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n),
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n ((UltrafilterTendstoAtTopRepData.depth sc m).τ / 4) E (fun _ => w.submoduleInProof_5 1 X) := by
    intro P hP
    have hPs : P ∈ w.submoduleAddSubmonoid := hIn hP
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have hY0Impl : (0 : ℝ) ≤ sc.Y := (Nat.cast_nonneg _).trans hPY
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hpowImpl : (P : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ sc.Y ^ m := by
      rw [hn]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPY m
    have hSubgroupZModEqSubmodule : (0 : ℝ) ≤ sc.Y ^ m := pow_nonneg hY0Impl m
    have hYDvdQ : sc.Y ^ m * sc.lo ≤ q := hq.1
    have realInProof_31 : (P : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right hSubgroupZModEqSubmodule hOneLeLo
      linarith
    have hPQ : (P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ q := by exact_mod_cast realInProof_31
    obtain ⟨E, squarefreeInProof_10, hEV⟩ := w.zModGt_4 hPs (UltrafilterTendstoAtTopRepData.depth sc m).n q hPQ (fun _ => le_rfl)
      (fun _ : Unit => X) (FoldrConsFoldrTheory.singleSumEqSingleGt hX)
    refine ⟨E, squarefreeInProof_10, fun α τ' => (hEV α τ').trans ?_⟩
    show (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / q ≤ sc.τ / 4
    push_cast
    rw [div_le_iff₀ hq0Impl]
    have e1 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
      mul_le_mul_of_nonneg_left hpowImpl hd0Impl
    have e2 : (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.Y ^ m * (sc.τ * sc.lo) / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left hMulIdentity_86 hSubgroupZModEqSubmodule]
    have e3Impl : sc.Y ^ m * (sc.τ * sc.lo) / 4 ≤ sc.τ / 4 * q := by
      have := mul_le_mul_of_nonneg_left hYDvdQ (by linarith : (0 : ℝ) ≤ sc.τ / 4)
      nlinarith
    linarith
  have hVV : ∀ α : Unit, eventProbability (fun o => w.submoduleInProof_5 1 X o ≠ w.submoduleInProof_5 1 X' o) ≤ (UltrafilterTendstoAtTopRepData.depth sc m).τ / 2 := by
    intro _
    show _ ≤ sc.τ / 2
    linarith
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubmoduleZModCondition.filterLeDist (w := w) (sc := UltrafilterTendstoAtTopRepData.depth sc m) t1 t2 hIn hcTImpl hVV expIdentityBound

theorem pBound_8 (sc : UltrafilterTendstoAtTopRepData) : 20 * sc.e ≤ sc.e * sc.T ^ 2 := by
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have h2 : (20 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem distLePow_10 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m q') {X : MixedSampleSpace → expIdentity w.D q} {X' : MixedSampleSpace → expIdentity w.D q'} (hX : IsUniformLocal X)
    (hX' : IsUniformLocal X') (h : eventProbability (fun o => w.submoduleInProof_5 1 X o ≠ w.submoduleInProof_5 1 X' o) ≤ sc.τ / 2) :
    dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a q' X') ≤ sc.e * sc.T ^ 2 :=
  (R.distLeMul_106 hc ha hq hq' hX hX' h).trans (pBound_8 sc)

theorem distLePow_60 {ν : Type} [Fintype ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ha : ∀ i, lamInProof w sc c B m (a i))
    (hq : ∀ i, IntegralIdentityLogCondition w sc m (q i)) (hq' : ∀ i, IntegralIdentityLogCondition w sc m (q' i)) {X : ∀ i, MixedSampleSpace → expIdentity w.D (q i)}
    {X' : ∀ i, MixedSampleSpace → expIdentity w.D (q' i)} (hX : ∀ i, IsUniformLocal (X i)) (hX' : ∀ i, IsUniformLocal (X' i))
    (h : ∀ i, eventProbability (fun o => w.submoduleInProof_5 1 (X i) o ≠ w.submoduleInProof_5 1 (X' i) o) ≤ sc.τ / 2) :
    dist (boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q i) (X i))
      (boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q' i) (X' i)) ≤ sc.e * sc.T ^ 2 := by
  have he := sc.valuePos
  have hT := sc.tEqLeSelfPowLe
  calc _ ≤ ∑ i, dist (R.fractionRingAlgebraMap (a i) (q i) (X i)) (R.fractionRingAlgebraMap (a i) (q' i) (X' i)) := FoldrConsFoldrTheory.distBound_28 _ _ _
    _ ≤ ∑ _i : ν, 20 * sc.e :=
        Finset.sum_le_sum fun i _ => R.distLeMul_106 hc (ha i) (hq i) (hq' i) (hX i) (hX' i) (h i)
    _ = (Fintype.card ν : ℝ) * (20 * sc.e) := by simp
    _ ≤ sc.T * (20 * sc.e) := mul_le_mul_of_nonneg_right hν (by linarith)
    _ ≤ sc.e * sc.T ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0 : ℝ) ≤ sc.T)) (by linarith : (0 : ℝ) ≤ sc.T - 20)]

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
