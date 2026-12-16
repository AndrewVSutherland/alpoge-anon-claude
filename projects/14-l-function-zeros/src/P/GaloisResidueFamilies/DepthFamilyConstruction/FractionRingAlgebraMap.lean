module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisResidueFamilies.DepthFamilyConstruction.ApproxEqZero
public import P.GaloisResidueFamilies.DepthFamilyConstruction.Small
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.InvLeInvCTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def NeZeroExpCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ cH : ℕ) : Prop :=
  ∀ (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), w.AlgebraMapCondition_4 cH sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n a → g.LamCondition a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.NeZeroSubmoduleZModDigitsData sc.ω β q sc.n a (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

structure IndepCondition (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (c cH c'' c' : ℕ) (B : ℝ) : Prop where
  hc : 1 ≤ c
  tEqLeSelfPowLe : 100 ≤ sc.T
  algebraMapLeS : w.algebraMapInProof ^ 10 ≤ sc.T
  thin : w.SubalgebraIdealCondition sc.ω ⌊sc.lo⌋₊ (sc.T ^ cH)⁻¹
  realInProof_7 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  powBoundInProof_17 : sc.Y ≤ 2 * sc.lo
  hOneLeB : 1 ≤ B
  hPowBound_60 : B ^ c' ≤ sc.lo
  hPowBound_67 : (B * sc.T) ^ c' ≤ sc.ω.Λ
  fderivEqElim : sc.e = (sc.T ^ c)⁻¹
  τ_eq : sc.τ = (sc.T ^ c'')⁻¹
  singleIdentity_14 : sc.G = B * sc.T ^ c''
  hcImpl : 2 * cH + 5 * c + 50 ≤ c''
  hc' : 21 * (c'' + c) ≤ c'

section
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c cH c'' c' : ℕ} {B : ℝ}

theorem IndepCondition.finrankLeNcard (S : IndepCondition w sc c cH c'' c' B) :
    (1 : ℝ) ≤ Fintype.card w.D ∧ (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof ∧ w.algebraMapInProof ≤ sc.T := by
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hc1 : 1 ≤ w.algebraMapInProof := hd1Impl.trans hdc
  refine ⟨hd1Impl, hdc, le_trans ?_ S.algebraMapLeS⟩
  calc w.algebraMapInProof = w.algebraMapInProof ^ 1 := (pow_one _).symm
    _ ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)

theorem cardIdentity_126 (w : PairMemDomUpperData L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.cardEqFinrank, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem depthLeSubring (S : IndepCondition w sc c cH c'' c' B) {m : ℕ} {a : MeasurableBddAboveCarrier L} (ht : lamInProof w sc c B m a) :
    ∃ g : TendstoFinsetSumCondition, w.AlgebraMapCondition_4 cH (UltrafilterTendstoAtTopRepData.depth sc m) g (UltrafilterTendstoAtTopRepData.depth sc m).T ∧ g.β ≤ B ∧ g.β * sc.T ≤ B ∧
      MeasurableBddAboveCarrier.subringInProof_3 g m a := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, hW⟩, -⟩, expInProof_153, hdiscInProof_2⟩ := ht
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [S.tEqLeSelfPowLe]
  have filterInProof_54 := g.hValuePos
  have hCEqHc : cH ≤ c'' := by have := S.hcImpl; omega
  have hHcIdentity_4 : cH ≤ c' := by have := S.hc'; have := S.hcImpl; omega
  have hValuationIdentity_6 : g.β ≤ B := le_trans (le_mul_of_one_le_right filterInProof_54.le coefficientNormInProof) expInProof_153
  have hPowEqPowPos_3 : 0 ≤ g.β * sc.T := by positivity
  have hpowImpl : (g.β * sc.T) ^ cH ≤ B ^ c' :=
    (pow_le_pow_left₀ hPowEqPowPos_3 expInProof_153 cH).trans (pow_le_pow_right₀ S.hOneLeB hHcIdentity_4)
  have hPowBound_72 : sc.T ^ c'' ≤ g.β := by
    rw [S.τ_eq] at hArithmeticActionMemSubmodule
    have := (inv_le_inv₀ filterInProof_54 (by positivity)).1 hArithmeticActionMemSubmodule
    simpa using this
  refine ⟨g, ⟨⟨hW.1, hW.2.1, (pow_le_pow_right₀ coefficientNormInProof hCEqHc).trans hPowBound_72, hpowImpl.trans S.hPowBound_60,
    hpowImpl.trans ((pow_le_pow_left₀ (by linarith [S.hOneLeB]) (le_mul_of_one_le_right (by linarith [S.hOneLeB]) coefficientNormInProof) c').trans
      S.hPowBound_67), S.realInProof_7, S.thin.totalDegreeEqZero, S.powBoundInProof_17⟩, S.thin, S.algebraMapLeS⟩, hValuationIdentity_6, expInProof_153, hdiscInProof_2⟩

end

section
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c cH c'' c' : ℕ} {B : ℝ}

theorem depthInProof_16 {c₁ : ℕ} (hCLeH : NeZeroExpCondition L c₁ cH) (S : IndepCondition w sc c cH c'' c' B) {m q : ℕ} [NeZero q]
    {a : MeasurableBddAboveCarrier L} (ht : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) (β : L ≃ₐ[ℚ] L) :
    Nonempty (w.NeZeroSubmoduleZModDigitsData sc.ω β q (UltrafilterTendstoAtTopRepData.depth sc m).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹) := by
  obtain ⟨g, hW, expInProof_153, hCInProof_18, hdiscInProof_2⟩ := depthLeSubring S ht
  have hn : (UltrafilterTendstoAtTopRepData.depth sc m).n = m := UltrafilterTendstoAtTopRepData.depthEqM ht.1 ht.2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [S.tEqLeSelfPowLe]
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlo : (g.β * sc.T) ^ cH ≤ sc.lo := by
    have hHcIdentity_4 : cH ≤ c' := by have := S.hc'; have := S.hcImpl; omega
    exact (pow_le_pow_left₀ (by positivity [g.hValuePos]) hCInProof_18 cH).trans
      ((pow_le_pow_right₀ S.hOneLeB hHcIdentity_4).trans S.hPowBound_60)
  have hCardBound_12 : sc.Y ^ (UltrafilterTendstoAtTopRepData.depth sc m).n * (g.β * (UltrafilterTendstoAtTopRepData.depth sc m).T) ^ cH ≤ q := by
    rw [hn]
    show sc.Y ^ m * (g.β * sc.T) ^ cH ≤ q
    rcases le_or_gt (sc.Y ^ m) 0 with hY | hY
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (by positivity [g.hValuePos])) hq0Impl.le
    · exact le_trans (mul_le_mul_of_nonneg_left hlo hY.le) hq.1
  have hexpImpl : (q : ℝ) ≤ Real.exp (UltrafilterTendstoAtTopRepData.depth sc m).T := by
    show (q : ℝ) ≤ Real.exp sc.T
    have hLogNonneg : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have hd1Impl := (IndepCondition.finrankLeNcard S).1
    have differentiableOnEqExp : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left hLogNonneg hd1Impl) hq.2
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hq0Impl).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 differentiableOnEqExp
  have hst : MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (a β) := by rw [hn]; exact (hdiscInProof_2 β).1
  obtain ⟨J⟩ := hCLeH w β (UltrafilterTendstoAtTopRepData.depth sc m) g hW (a β) q hst (hdiscInProof_2 β).2.1 (hdiscInProof_2 β).2.2 hCardBound_12 hexpImpl
  obtain ⟨J', -⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w (R' := sc.T ^ cH) (B' := B * sc.T ^ cH)
    (e' := (sc.T ^ c₁)⁻¹) (τ' := (sc.T ^ (4 * c₁ + 4))⁻¹) (ε' := (sc.T ^ c₁)⁻¹) J le_rfl
    (mul_le_mul_of_nonneg_right expInProof_153 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩

def ValuationCondition (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (c : ℕ) (B : ℝ) (a : MeasurableBddAboveCarrier L) (q : ℕ) : Prop :=
  ∃ m, lamInProof w sc c B m a ∧ IntegralIdentityLogCondition w sc m q

open Classical in
def supportMemIdeal {c₁ : ℕ} (hCLeH : NeZeroExpCondition L c₁ cH) (S : IndepCondition w sc c cH c'' c' B) {a : MeasurableBddAboveCarrier L} {q : ℕ} [NeZero q]
    (h : ValuationCondition w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    w.NeZeroSubmoduleZModDigitsData sc.ω β q (UltrafilterTendstoAtTopRepData.depth sc (Nat.find h)).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹ :=
  Classical.choice (depthInProof_16 hCLeH S (Nat.find_spec h).1 (Nat.find_spec h).2 β)

open Classical in
def fractionRingAlgebraMap {c₁ : ℕ} (hCLeH : NeZeroExpCondition L c₁ cH) (S : IndepCondition w sc c cH c'' c' B) (a : MeasurableBddAboveCarrier L) (q : ℕ) [NeZero q]
    (X : MixedSampleSpace → expIdentity w.D q) : w.W.M.F :=
  if h : ValuationCondition w sc c B a q then boxSum Finset.univ fun β => if a β = 0 then 0 else (supportMemIdeal hCLeH S h β).Y X else 0

open Classical in
theorem depthBound_6 {a : MeasurableBddAboveCarrier L} {q m : ℕ} (h : ValuationCondition w sc c B a q) (ht : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) :
    (UltrafilterTendstoAtTopRepData.depth sc (Nat.find h)).n ≤ (UltrafilterTendstoAtTopRepData.depth sc m).n := by
  classical
  have h0 := Nat.find_spec h
  rw [UltrafilterTendstoAtTopRepData.depthEqM h0.1.1 h0.1.2.1, UltrafilterTendstoAtTopRepData.depthEqM ht.1 ht.2.1]
  exact Nat.find_min' h ⟨ht, hq⟩

open Classical in
theorem measurableConditionDepth {a : MeasurableBddAboveCarrier L} {q : ℕ} (h : ValuationCondition w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc (Nat.find h)).n (a β) := by
  classical
  have h0 := Nat.find_spec h
  rw [UltrafilterTendstoAtTopRepData.depthEqM h0.1.1 h0.1.2.1]
  obtain ⟨-, -, g, -, -, hdiscInProof_2⟩ := h0.1
  exact (hdiscInProof_2 β).1

end

section
variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c cH c'' c' : ℕ} {B : ℝ} (hCLeH : NeZeroExpCondition L (c + 10) cH)
  (S : IndepCondition w sc c cH c'' c' B)

theorem valuationConditionAlgebraMap {m q : ℕ} {a : MeasurableBddAboveCarrier L} (ht : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) : ValuationCondition w sc c B a q :=
  ⟨m, ht, hq⟩

open Classical in
theorem spanIdentity_12 {a : MeasurableBddAboveCarrier L} {q : ℕ} [NeZero q] (h : ValuationCondition w sc c B a q) (X : MixedSampleSpace → expIdentity w.D q) :
    fractionRingAlgebraMap hCLeH S a q X = boxSum Finset.univ fun β => if a β = 0 then 0 else (supportMemIdeal hCLeH S h β).Y X := by
  simp only [fractionRingAlgebraMap, dif_pos h]

theorem eqvInProof_33 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (ht : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) :
    Eqv (fractionRingAlgebraMap hCLeH S a q) := by
  classical
  have h := valuationConditionAlgebraMap ht hq
  intro g E hE
  rw [spanIdentity_12 hCLeH S h, spanIdentity_12 hCLeH S h, ArithmeticProofFramework.ResidueGeometry.spanIdentity_2]
  congr 1
  funext β
  split_ifs
  · exact ArithmeticProofFramework.ResidueGeometry.valueEqZero_4 g
  · exact (supportMemIdeal hCLeH S h β).eqv g E hE

theorem matrixCondition_59 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (X : MixedSampleSpace → expIdentity w.D q) (ht : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) (hX : IsUniformLocal X) : IsPolarToInvariants (fractionRingAlgebraMap hCLeH S a q X) := by
  classical
  have h := valuationConditionAlgebraMap ht hq
  rw [spanIdentity_12 hCLeH S h]
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory.matrixConditionSpan w _ fun β _ => ?_
  split_ifs
  · haveI := w.isDense
    exact ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixCondition_3
  · exact (supportMemIdeal hCLeH S h β).topInProof_2 X hX

theorem submoduleMatrix_129 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (X : MixedSampleSpace → expIdentity w.D q) (ht : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) (hX : IsUniformLocal X) : IsFixedByStabilizer X (fractionRingAlgebraMap hCLeH S a q X) := by
  classical
  have h := valuationConditionAlgebraMap ht hq
  rw [spanIdentity_12 hCLeH S h]
  refine ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory.submoduleMatrixGtSpan w _ fun β _ => ?_
  split_ifs
  · exact fun g _ => ArithmeticProofFramework.ResidueGeometry.valueEqZero_4 g
  · exact (supportMemIdeal hCLeH S h β).fix X hX

theorem spanIdentityCoefficientNorm {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (X : MixedSampleSpace → expIdentity w.D q) (ht : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) (hX : IsUniformLocal X) : w.IsHomogeneousSubalgebraCondition (fractionRingAlgebraMap hCLeH S a q X) sc.G sc.G (sc.e / sc.T ^ 2) := by
  classical
  have h := valuationConditionAlgebraMap ht hq
  rw [spanIdentity_12 hCLeH S h]
  obtain ⟨hd1Impl, hdc, hcTImpl⟩ := S.finrankLeNcard
  have hT := S.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun β => if a β = 0 then 0 else (supportMemIdeal hCLeH S h β).Y X
  have hx0 : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x β).firstMoment = 0 := fun β _ => by
    simp only [x]
    split_ifs
    · exact L2Filtration.valueEqZero_6
    · exact ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.eNNRealLeBall w _ hX
  have hx : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      w.IsHomogeneousSubalgebraCondition (x β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ (c + 10))⁻¹ := fun β _ => by
    simp only [x]
    split_ifs
    · exact CastHomApplyNatCastValTheory.approxEqZero w (by positivity) (by have := S.hOneLeB; positivity) (by positivity)
    · exact (supportMemIdeal hCLeH S h β).approx X hX
  obtain ⟨hΛ, hR, hH, he⟩ := DivMulEqDivDivCTheory.algebraMapLeC (totalDegreeIffEval := Fintype.card w.D) hT S.hOneLeB rfl hd1Impl hdc hcTImpl
    S.hcImpl S.hc' S.hPowBound_67
  obtain ⟨h1, -⟩ := w.spanGtDist (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := Fintype.card w.D)
    (by rw [Finset.card_univ, cardIdentity_126]) w.oneLeCard x (fun _ => 1) sc.ω S.thin.subalgebraInProof_10 (e₁ := 1) hx0 hx
    (fun _ _ => le_rfl) (one_le_pow₀ coefficientNormInProof) (by have := S.hOneLeB; positivity) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)) one_pos rfl hΛ
  simp only [one_smul] at h1
  rw [S.singleIdentity_14, S.fderivEqElim]
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w h1 hR hH he

theorem rEqAlgebraMap (q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity w.D q) : fractionRingAlgebraMap hCLeH S (0 : MeasurableBddAboveCarrier L) q X = 0 := by
  classical
  unfold fractionRingAlgebraMap
  split_ifs with h
  · exact ArithmeticProofFramework.ResidueGeometry.LevelLift.spanEqZero_4 fun β _ => if_pos rfl
  · rfl

end

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.InvLeInvCTheory
