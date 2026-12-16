module
public import P.LogMeasureWeights.ConePointAverages.MatrixCondition
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial
public import P.LogMeasureWeights.WeightFamilyBounds.DistEqFinrankZMod
public import P.ResidueConePoints.ProfileLinks.RangeLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

def minInProof_4 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0
  | 0 => a 0
  | m + 1 => fun μ => min (a (m + 1) μ) ((a (m + 1) μ + c m μ) / 2)

def maxInProof_33 (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m μ => max (c m μ) ((a (m + 1) μ + c m μ) / 2)

def rangeMeasurePrime_2 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m))

private theorem measurableConditionMin_2 (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition n c) : MeasurableCondition (n + 1) (minInProof_4 a c) := by
  obtain ⟨measureInProof_2, ⟨A, hA⟩, aaImpl, matrixInProof_62⟩ := ha
  obtain ⟨matrixInProof_8, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact measureInProof_2 0
    | succ m => exact (measureInProof_2 (m + 1)).min (((measureInProof_2 (m + 1)).add (matrixInProof_8 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (aaImpl 0 μ)
    | succ m =>
      exact min_le_min (aaImpl (m + 1) μ) (by gcongr; exacts [aaImpl (m + 1) μ, ac m μ])
  · cases m with
    | zero => omega
    | succ m =>
      funext μ
      simp [minInProof_4, matrixInProof_62 (m + 1) hm]

private theorem measurableConditionMax (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition n c) : MeasurableCondition (n + 1) (maxInProof_33 a c) := by
  obtain ⟨measureInProof_2, ⟨A, hA⟩, aaImpl, matrixInProof_62⟩ := ha
  obtain ⟨matrixInProof_8, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (matrixInProof_8 m).max (((measureInProof_2 (m + 1)).add (matrixInProof_8 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [aaImpl (m + 1) μ, ac m μ])
  · funext μ
    simp [maxInProof_33, zc m (by omega), matrixInProof_62 (m + 1) (by omega)]

private theorem minLeMax (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : minInProof_4 a c (m + 1) μ ≤ maxInProof_33 a c m μ :=
  (min_le_right _ _).trans (le_max_right _ _)

variable {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (n + 1))}

private theorem finrankZModIdentity (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition n c) :
    finrankZMod p (n + 1) a (minInProof_4 a c) + finrankZMod p (n + 1) c (maxInProof_33 a c) = rangeMeasurePrime_2 p n a c / 2 := by
  have key : ∀ m, hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1))) (ZeroFreeHalfPlane.aevalEqRange p (minInProof_4 a c (m + 1))) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) / 4 ∧
      hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (c m)) (ZeroFreeHalfPlane.aevalEqRange p (maxInProof_33 a c m)) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) (ZeroFreeHalfPlane.aevalEqRange p (a (m + 1) - c m)) / 4 := by
    intro m
    constructor
    · simp only [hasSumGtSum, weightInner]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem h, Pi.sub_apply, minInProof_4]
        rw [CoeMaxCoeMinTheory.minEqPow]
        ring
      · simp [ZeroFreeHalfPlane.aevalEqRange, h]
    · simp only [hasSumGtSum, weightInner]
      rw [← integral_div]
      congr 1
      funext μ
      by_cases h : μ ∈ windowRange p
      · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem h, Pi.sub_apply, maxInProof_33]
        rw [CoeMaxCoeMinTheory.maxEqPow]
        ring
      · simp [ZeroFreeHalfPlane.aevalEqRange, h]
  have h0 : hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (a 0)) (ZeroFreeHalfPlane.aevalEqRange p (minInProof_4 a c 0)) = 0 := by
    simp [minInProof_4, hasSumGtSum]
  have hn : hasSumGtSum p (ZeroFreeHalfPlane.aevalEqRange p (c n)) (ZeroFreeHalfPlane.aevalEqRange p (maxInProof_33 a c n)) = 0 := by
    have h1 : c n = 0 := hc.2.2.2 n le_rfl
    have h2 : a (n + 1) = 0 := ha.2.2.2 (n + 1) le_rfl
    have h3 : maxInProof_33 a c n = 0 := by
      funext μ
      simp [maxInProof_33, h1, h2]
    simp [hasSumGtSum, h1, h3, ZeroFreeHalfPlane.aevalEqRange]
  unfold finrankZMod rangeMeasurePrime_2
  rw [Finset.sum_range_succ', Finset.sum_range_succ, h0, hn, add_zero, add_zero, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(key m).1, (key m).2]
  ring

private theorem spanRangeIdentity_29 (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    spanRange S (n + 1) (minInProof_4 a c) (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂
        spanRange S (n + 1) (maxInProof_33 a c) E₂ =
      spanRange S (n + 1) (minInProof_4 a c) E₁ ⊞₂ spanRange S (n + 1) (maxInProof_33 a c) E₂ := by
  have h := spanRangeIdentity_4 S (measurableConditionMin_2 ha hc) (measurableConditionMax ha hc) 1
    (fun m μ _ => by simpa using minLeMax a c m μ) β (κ : ZMod (p ^ (n + 1))) hE
  simpa using h

private theorem distIdentity_150 (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    dist (spanRange S (n + 1) a E₁ ⊞₂ spanRange S (n + 1) c E₂)
        (spanRange S (n + 1) (minInProof_4 a c) E₁ ⊞₂ spanRange S (n + 1) (maxInProof_33 a c) E₂) ^ 2 = rangeMeasurePrime_2 p n a c / 2 ∧
      dist (spanRange S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ spanRange S (n + 1) c E₂)
        (spanRange S (n + 1) (minInProof_4 a c) E₁ ⊞₂ spanRange S (n + 1) (maxInProof_33 a c) E₂) ^ 2 = rangeMeasurePrime_2 p n a c / 2 := by
  have hc1 := CoeMaxCoeMinTheory.measurableCondition_4 hc (Nat.le_succ n)
  have hA := measurableConditionMin_2 ha hc
  have hC := measurableConditionMax ha hc
  constructor
  · rw [CoeMaxCoeMinTheory.distEqFinrankZMod_4 S ha hA hc1 hC hE, finrankZModIdentity ha hc]
  · rw [← spanRangeIdentity_29 S ha hc hE β κ,
      CoeMaxCoeMinTheory.distEqFinrankZMod_4 S ha hA hc1 hC (IsDenseHjTheory.updateGt hE β _), finrankZModIdentity ha hc]

private theorem mulLeDist_2 (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * rangeMeasurePrime_2 p n a c ≤
      dist (spanRange S (n + 1) a E₁ ⊞₂ spanRange S (n + 1) c E₂)
        (spanRange S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ spanRange S (n + 1) c E₂) ^ 2 := by
  unfold rangeMeasurePrime_2
  exact ZeroFreeHalfPlane.TsubEqZeroOfLeHYTheory.rangeLeDist S ha hc hE β κ

theorem midEqSpanRange (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition n c) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    mid (spanRange S (n + 1) a E₁ ⊞₂ spanRange S (n + 1) c E₂)
        (spanRange S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ spanRange S (n + 1) c E₂) =
      spanRange S (n + 1) (minInProof_4 a c) E₁ ⊞₂ spanRange S (n + 1) (maxInProof_33 a c) E₂ := by
  have h := distIdentity_150 S ha hc hE β κ
  exact CoeMaxCoeMinTheory.midEqZ h.1 h.2 (mulLeDist_2 S ha hc hE β κ)

private def zMod_118 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : ZMod (p ^ (n + 1)) :=
  ((f.val + p ^ n * t.val : ℕ) : ZMod (p ^ (n + 1)))

private theorem powStrictBound_16 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : f.val + p ^ n * t.val < p ^ (n + 1) := by
  have hf : f.val < p ^ n := ZMod.val_lt f
  have ht : t.val < p := ZMod.val_lt t
  calc f.val + p ^ n * t.val < p ^ n + p ^ n * t.val := by omega
    _ = p ^ n * (t.val + 1) := by ring
    _ ≤ p ^ n * p := Nat.mul_le_mul_left _ ht
    _ = p ^ (n + 1) := (pow_succ p n).symm

private theorem zModEqPow_6 (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) :
    (zMod_118 n f t).val = f.val + p ^ n * t.val :=
  ZMod.val_cast_of_lt (powStrictBound_16 n f t)

private theorem fIdentity_37 (n : ℕ) {f f' : ZMod (p ^ n)} {t t' : ZMod p} (h : zMod_118 n f t = zMod_118 n f' t') :
    f = f' ∧ t = t' := by
  have hvImpl := congrArg ZMod.val h
  rw [zModEqPow_6, zModEqPow_6] at hvImpl
  have hf : f.val < p ^ n := ZMod.val_lt f
  have hf' : f'.val < p ^ n := ZMod.val_lt f'
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have h1 : f.val = f'.val := by
    have := congrArg (· % p ^ n) hvImpl
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hf'] at this
    exact this
  have h2 : t.val = t'.val := by
    have := congrArg (· / p ^ n) hvImpl
    simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hf', zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem polynomialIdentityEqF (n : ℕ) (f : ZMod (p ^ n)) (t : ZMod p) : lowDigits p n (zMod_118 n f t) = f := by
  unfold lowDigits
  rw [zModEqPow_6, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

private def zMod_169 (n : ℕ) (x : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ZMod p)) :
    ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) :=
  (zMod_118 n x.1.1 x.2.1, zMod_118 n x.1.2 x.2.2)

private theorem bijectiveZMod_2 (n : ℕ) : Function.Bijective (zMod_169 (p := p) n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, ?_⟩
  · obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ := x
    obtain ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ := y
    simp only [zMod_169, Prod.mk.injEq] at h
    obtain ⟨e₁, e₂⟩ := fIdentity_37 n h.1
    obtain ⟨e₃, e₄⟩ := fIdentity_37 n h.2
    subst e₁ e₂ e₃ e₄
    rfl
  · simp only [Fintype.card_prod, ZMod.card]
    ring

private theorem exists_liftImpl {F₁ F₂ : MixedSampleSpace → ZMod (p ^ n)} (hF : IsUniformLocal (pairVariables F₁ F₂)) :
    ∃ E₁ E₂ : MixedSampleSpace → ZMod (p ^ (n + 1)), IsUniformLocal (pairVariables E₁ E₂) ∧ lowDigits p n ∘ E₁ = F₁ ∧ lowDigits p n ∘ E₂ = F₂ := by
  obtain ⟨T, hT, hi⟩ := isRatLeSqrt (ZMod p × ZMod p) hF.1
  have hX : IsUniformLocal (pairVariables (pairVariables F₁ F₂) T) := indepIff.2 ⟨hF, hT, hi.symm⟩
  have hU := ExportDependsOnTheory.submoduleIndep hX (Equiv.ofBijective _ (bijectiveZMod_2 (p := p) n))
  refine ⟨fun ω => zMod_118 n (F₁ ω) (T ω).1, fun ω => zMod_118 n (F₂ ω) (T ω).2, hU, ?_, ?_⟩
  · funext ω
    exact polynomialIdentityEqF n _ _
  · funext ω
    exact polynomialIdentityEqF n _ _

private theorem measurableConditionMin (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) : MeasurableCondition n (minInProof_4 a c) := by
  obtain ⟨measureInProof_2, ⟨A, hA⟩, aaImpl, matrixInProof_62⟩ := ha
  obtain ⟨matrixInProof_8, -, ac, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · cases m with
    | zero => exact measureInProof_2 0
    | succ m => exact (measureInProof_2 (m + 1)).min (((measureInProof_2 (m + 1)).add (matrixInProof_8 m)).div_const 2)
  · cases m with
    | zero => exact hA 0 μ
    | succ m => exact (min_le_left _ _).trans (hA (m + 1) μ)
  · cases m with
    | zero => exact (min_le_left _ _).trans (aaImpl 0 μ)
    | succ m =>
      exact min_le_min (aaImpl (m + 1) μ) (by gcongr; exacts [aaImpl (m + 1) μ, ac m μ])
  · cases m with
    | zero => exact matrixInProof_62 0 hm
    | succ m =>
      funext μ
      simp [minInProof_4, matrixInProof_62 (m + 1) hm]

private theorem measurableConditionMax_2 (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) : MeasurableCondition n (maxInProof_33 a c) := by
  obtain ⟨measureInProof_2, ⟨A, hA⟩, aaImpl, matrixInProof_62⟩ := ha
  obtain ⟨matrixInProof_8, ⟨C, hC⟩, ac, zc⟩ := hc
  refine ⟨fun m => (matrixInProof_8 m).max (((measureInProof_2 (m + 1)).add (matrixInProof_8 m)).div_const 2), ⟨A + C, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine max_le ((hC m μ).trans le_add_self) ?_
    calc (a (m + 1) μ + c m μ) / 2 ≤ a (m + 1) μ + c m μ := half_le_self (by positivity)
      _ ≤ A + C := add_le_add (hA _ μ) (hC m μ)
  · exact max_le_max (ac m μ) (by gcongr; exacts [aaImpl (m + 1) μ, ac m μ])
  · funext μ
    simp [maxInProof_33, zc m hm, matrixInProof_62 (m + 1) (by omega)]

private theorem spanRangeIdentity_32 {x : ℕ → ℝ → ℝ≥0} (hx : MeasurableCondition n x) {L : MixedSampleSpace → ZMod (p ^ (n + 1))} (hL : IsUniformLocal L)
    {F : MixedSampleSpace → ZMod (p ^ n)} (hF : lowDigits p n ∘ L = F) : spanRange S (n + 1) x L = spanRange S n x F := by
  rw [(submoduleMatrixEqSpanRange S hx (Nat.le_succ n) hL).2, hF]

theorem midEqSpanRange_2 {F₁ F₂ : MixedSampleSpace → ZMod (p ^ n)} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) (hF : IsUniformLocal (pairVariables F₁ F₂))
    (β κ : (ZMod (p ^ n))ˣ) :
    mid (spanRange S n a F₁ ⊞₂ spanRange S n c F₂)
        (spanRange S n a (fun ω => β * F₁ ω + (p : ZMod (p ^ n)) * κ * F₂ ω) ⊞₂ spanRange S n c F₂) =
      spanRange S n (minInProof_4 a c) F₁ ⊞₂ spanRange S n (maxInProof_33 a c) F₂ := by
  obtain ⟨E₁, E₂, hE, h₁, h₂⟩ := exists_liftImpl hF
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  obtain ⟨β', hβ⟩ := ZMod.unitsMap_surjective hd β
  obtain ⟨κ', hκ⟩ := ZMod.unitsMap_surjective hd κ
  have hr : ∀ y : ZMod (p ^ (n + 1)), lowDigits p n y = ZMod.castHom hd (ZMod (p ^ n)) y :=
    fun y => polynomialIdentityEqZMod (Nat.le_succ n) y
  have hβ' : lowDigits p n (β' : ZMod (p ^ (n + 1))) = β := by
    rw [hr, ← hβ, ZMod.unitsMap_val]; rfl
  have hκ' : lowDigits p n (κ' : ZMod (p ^ (n + 1))) = κ := by
    rw [hr, ← hκ, ZMod.unitsMap_val]; rfl
  have hp' : lowDigits p n ((p : ℕ) : ZMod (p ^ (n + 1))) = ((p : ℕ) : ZMod (p ^ n)) := by
    rw [hr, map_natCast]
  have hsh : lowDigits p n ∘ (fun ω => (β' : ZMod (p ^ (n + 1))) * E₁ ω + (p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))) * E₂ ω) =
      fun ω => (β : ZMod (p ^ n)) * F₁ ω + (p : ZMod (p ^ n)) * (κ : ZMod (p ^ n)) * F₂ ω := by
    funext ω
    have e₁ : lowDigits p n (E₁ ω) = F₁ ω := congrFun h₁ ω
    have e₂ : lowDigits p n (E₂ ω) = F₂ ω := congrFun h₂ ω
    simp only [Function.comp_apply]
    rw [polynomialIdentityIdentity_2 (Nat.le_succ n), polynomialIdentityIdentity (Nat.le_succ n), polynomialIdentityIdentity (Nat.le_succ n), polynomialIdentityIdentity (Nat.le_succ n),
      hβ', hκ', hp', e₁, e₂]
  have hA := measurableConditionMin ha hc
  have hC := measurableConditionMax_2 ha hc
  have hs := (IsDenseHjTheory.updateGt hE β' ((p : ZMod (p ^ (n + 1))) * (κ' : ZMod (p ^ (n + 1))))).computableGt
  have h := midEqSpanRange S (CoeMaxCoeMinTheory.measurableCondition_4 ha (Nat.le_succ n)) hc hE β' κ'
  rw [spanRangeIdentity_32 S ha hE.computableGt h₁, spanRangeIdentity_32 S hc hE.snd h₂, spanRangeIdentity_32 S hA hE.computableGt h₁,
    spanRangeIdentity_32 S hC hE.snd h₂] at h
  rw [spanRangeIdentity_32 S ha (by simpa only [mul_assoc] using hs) hsh] at h
  exact h

end ZeroFreeHalfPlane.Cone
