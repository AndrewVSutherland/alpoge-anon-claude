module
public import P.ResidueConePoints.DigitShiftInvariance.MeasureEqIco
public import P.PrimeDigitModels.FibRadiusFormulas.ExpandLtMemNhds
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.IsAdmissibleWindow
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AevalIdentityCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.HalfLeSelfIcoTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime]

def indicatorInProof_16 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}.indicator f

def indicatorInProof_8 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ.indicator f

theorem measurableSetLeMul (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    MeasurableSet {μ : ℝ | 2 * μ ≤ k * (f μ : ℝ)} :=
  measurableSet_le (measurable_const.mul measurable_id) (measurable_const.mul hf.coe_nnreal_real)

theorem indicatorInProof_15 (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) : IsBoundedWeight p (indicatorInProof_16 k f) :=
  hf.indicatorInProof (measurableSetLeMul k hf.1)

theorem indicatorInProof_18 (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) : IsBoundedWeight p (indicatorInProof_8 k f) :=
  hf.indicatorInProof (measurableSetLeMul k hf.1).compl

theorem indicatorEqF (k : ℕ) (f : ℝ → ℝ≥0) : indicatorInProof_16 k f + indicatorInProof_8 k f = f := by
  funext μ
  simp only [Pi.add_apply, indicatorInProof_16, indicatorInProof_8]
  exact Set.indicator_self_add_compl_apply _ _ _

theorem indicatorEqZero (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : indicatorInProof_16 k f μ * indicatorInProof_8 k f μ = 0 := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [indicatorInProof_16, indicatorInProof_8, h]

theorem measurableNNRealIdentity (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    measurableNNReal k f μ = measurableNNReal k (indicatorInProof_16 k f) μ + measurableNNReal k (indicatorInProof_8 k f) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [indicatorInProof_16, indicatorInProof_8, h, measurableNNReal]

theorem measurableNNRealEqIndicator (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f - measurableNNReal k f) μ = (indicatorInProof_16 k f - measurableNNReal k (indicatorInProof_16 k f)) μ + (indicatorInProof_8 k f - measurableNNReal k (indicatorInProof_8 k f)) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [indicatorInProof_16, indicatorInProof_8, h, measurableNNReal]


theorem integralLeReal_4 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {g : ℝ → ℝ} {C : ℝ} (h0 : ∀ μ, 0 ≤ g μ)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ C) : ∫ μ, g μ ∂B.m ≤ C * B.m.real Set.univ := by
  have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (integrable_const C)
    ((aevalMemAdjoin_2 (WeightedProjectiveModel.icoEqZero B)).mono fun μ hμ => h μ hμ)
  simpa [integral_const, mul_comm] using hle

theorem distLeMul_60 {X' : Type*} [MetricSpace X'] [Zero X'] {x : X'} {X L : ℝ} (hX : 0 ≤ X)
    (h : dist x 0 ^ 2 ≤ X ^ 2 * L) : dist x 0 ≤ X * √L := by
  calc dist x 0 = √(dist x 0 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(X ^ 2 * L) := Real.sqrt_le_sqrt h
    _ = X * √L := by rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX]

section WeightedProjectiveModel
variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M)

theorem fieldEqInProof : onePointZMod_9 p (e p 0) (e p 1) = pointVector := by
  funext v
  cases v <;> rfl

theorem linearIndependentZMod_8 : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  have h := linearIndependentZMod_5 (p := p) (s := ((0 : ZMod p) : OnePoint (ZMod p))) (t := OnePoint.infty)
    (OnePoint.coe_ne_infty 0)
  simpa [pointVector] using h

theorem indicatorEqCard (N : Finset (OnePoint (ZMod p))) (hk : N.card ≠ 0) (s : ZMod p) {f : ℝ → ℝ≥0}
    (hf : IsBoundedWeight p f) (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) :
    fibZMod p N (natDegreeNeEval B (indicatorInProof_16 N.card f)) s = (N.card : ℝ≥0) • (natDegreeNeEval B (measurableNNReal N.card (indicatorInProof_16 N.card f)) s ⊞₂
      natDegreeNeEval B (indicatorInProof_16 N.card f - measurableNNReal N.card (indicatorInProof_16 N.card f)) OnePoint.infty) := by
  set k := N.card with hLogHeight_12
  have hk0Impl : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hkInProof : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hd := linearIndependentZMod_8 (p := p)
  have h1 := indicatorInProof_15 k hf
  have he1 := measurableInProof_6 k h1
  have hr1 := measurableInProof_7 k h1
  have hcondImpl : ∀ μ ∈ Set.Ico (1 : ℝ) p, indicatorInProof_16 k f μ = 0 ∨
      2 * μ ≤ k * (indicatorInProof_16 k f μ : ℝ) ∧ (indicatorInProof_16 k f μ : ℝ) ≤ μ := by
    intro μ hμ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · right
      have hb : indicatorInProof_16 k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
      rw [hb]
      exact ⟨h, hfμ μ hμ⟩
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  have hc := WeightedProjectiveModel.cardIdentity_11 B hd h1 N hcondImpl (s := (s : OnePoint (ZMod p)))
    (t := OnePoint.infty) (OnePoint.coe_ne_infty s)
  rw [fieldEqInProof] at hc
  refine hc.trans ?_
  rw [boxIdentity, ← WeightedProjectiveModel.smulEq B he1 _ (valueNeZero_5 _), ← WeightedProjectiveModel.smulEq B hr1 _ (valueNeZero_5 _)]
  have hbig : ∀ μ, 0 < μ → 2 * μ ≤ k * (f μ : ℝ) →
      indicatorInProof_16 k f μ = f μ ∧ (measurableNNReal k (indicatorInProof_16 k f) μ : ℝ) = f μ - μ / k ∧ (μ : ℝ) ≤ k * (f μ : ℝ) := by
    intro μ hμ h
    have hb : indicatorInProof_16 k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
    refine ⟨hb, ?_, by linarith⟩
    have h2 : μ / k ≤ (f μ : ℝ) / 2 := by
      rw [div_le_div_iff₀ hkInProof two_pos]
      linarith
    have hle : Real.toNNReal μ / k ≤ f μ := by
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ hμ.le]
      linarith [(f μ).2]
    simp only [measurableNNReal, hb]
    rw [NNReal.coe_max, NNReal.coe_sub hle]
    push_cast [Real.coe_toNNReal _ hμ.le]
    exact max_eq_left (by linarith)
  have finsuppSingle_53 : ∀ μ, ¬ 2 * μ ≤ k * (f μ : ℝ) → indicatorInProof_16 k f μ = 0 :=
    fun μ h => Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  congr 1
  · refine monoIcoEq B (h1.smul _ |>.intermediateFieldGt measurable_real_toNNReal) (he1.smul _) (valueNeZero_5 _) fun μ hμ => ?_
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := hbig μ hμ0 h
      apply NNReal.eq
      have hle : Real.toNNReal μ ≤ (k : ℝ≥0) * indicatorInProof_16 k f μ := by
        rw [← NNReal.coe_le_coe, hb]
        push_cast [Real.coe_toNNReal _ hμ0.le]
        exact hl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [NNReal.coe_sub hle]
      push_cast [Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
    · have hb := finsuppSingle_53 μ h
      simp [hb, measurableNNReal]
  · refine monoIcoEq B ((IsBoundedWeight.idImpl).indicatorInProof ?_) (hr1.smul _) (valueNeZero_5 _) fun μ hμ => ?_
    · exact (h1.1 (measurableSet_singleton 0)).compl
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := hbig μ hμ0 h
      have rEqZero : indicatorInProof_16 k f μ ≠ 0 := by
        rw [hb]
        intro h0
        rw [h0] at h
        simp at h
        linarith
      apply NNReal.eq
      have hle : measurableNNReal k (indicatorInProof_16 k f) μ ≤ indicatorInProof_16 k f μ := maxLeTsubLeSelfLe k _ μ
      rw [Set.indicator_of_mem (show μ ∈ {μ | indicatorInProof_16 k f μ ≠ 0} from rEqZero)]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast [NNReal.coe_sub hle, Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
      ring
    · have hb := finsuppSingle_53 μ h
      simp [hb, measurableNNReal]

theorem distLeCard_34 (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) {hi : ℝ} (hhi : 0 ≤ hi)
    (hIcoMembership_3 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (fibZMod p N (natDegreeNeEval B (indicatorInProof_8 N.card f)) s) ((N.card : ℝ≥0) • (natDegreeNeEval B (measurableNNReal N.card (indicatorInProof_8 N.card f)) s ⊞₂
      natDegreeNeEval B (indicatorInProof_8 N.card f - measurableNNReal N.card (indicatorInProof_8 N.card f)) OnePoint.infty)) ≤
      2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with hLogHeight_12
  have hk0Impl : k ≠ 0 := by omega
  have hkInProof : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk0Impl)
  have h2 : IsBoundedWeight p (indicatorInProof_8 k f) := indicatorInProof_18 k hf
  set f₂ := indicatorInProof_8 k f with algebraMapInProof_193
  have hElimIdentity_2 := completionIdentityGt N (s : OnePoint (ZMod p)) h2
  set σ := differentiableOnGtFderiv N (s : OnePoint (ZMod p)) f₂
  set a := hom (algebraMapIdentity N) f₂ with hAEqAdd_2
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => hom (completionIdentity N (s : OnePoint (ZMod p)) t) f₂ with hBEqMatrix
  set h₂ : ℝ → ℝ≥0 := (1 / 2 : ℝ≥0) • f₂ with fieldInProof_15
  have hh₂ : IsBoundedWeight p h₂ := h2.smul _
  set g₂ : ℝ → ℝ≥0 := (k : ℝ≥0) • h₂ with hmonoInProof_2
  have hg₂ : IsBoundedWeight p g₂ := hh₂.smul _
  set D : ℝ → ℝ≥0 := fun μ => onePointZMod_10 N (f₂ μ / Real.toNNReal μ) with denInProof_12
  set X : ℝ := hi * k / p with hAlgebraMapEqEval
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hX : 0 ≤ X := by positivity
  have hNeInProof : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have hsmImpl : ∀ μ, f₂ μ = 0 ∨ (f₂ μ = f μ ∧ (k : ℝ) * f μ < 2 * μ) := by
    intro μ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) (by simpa using h) f
    · right
      exact ⟨Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) h f, by linarith [not_le.1 h]⟩
  have hDle : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ * (D μ : ℝ) ≤ X := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases hz : f₂ μ = 0
    · simp [denInProof_12, hz, valueEqZero_167, hX]
    obtain ⟨hfe, hlt⟩ := (hsmImpl μ).resolve_left hz
    have hLam_2 : μ ≤ hi := by
      by_contra hc
      exact hz (hfe.trans (hIcoMembership_3 μ hμ (lt_of_not_ge hc)))
    have hCardEqBy_68 : (N.card : ℝ) * ((f₂ μ / Real.toNNReal μ : ℝ≥0) : ℝ) ≤ 2 := by
      rw [toNNRealIdentity_6 hμ0.le, hfe, ← mul_div_assoc, div_le_iff₀ hμ0]
      linarith
    have hD := ZeroFreeHalfPlane.ComplexCarrier.cardBound_130 N hk hCardEqBy_68
    calc μ * (D μ : ℝ) ≤ hi * ((N.card : ℝ) / p) :=
          mul_le_mul hLam_2 hD (D μ).2 hhi
      _ = X := by rw [hAlgebraMapEqEval]; ring
  have hLogIdentity_31 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 0 ≤ μ * (D μ : ℝ) := fun μ hμ =>
    mul_nonneg (zero_le_one.trans hμ.1) (D μ).2
  have hale : ∀ μ, a μ ≤ g₂ μ := by
    intro μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [hAEqAdd_2, hom, Real.toNNReal_of_nonpos hμ]
    rw [← NNReal.coe_le_coe, hAEqAdd_2, toNNRealIdentity_3 hμ.le, cardIdentity_12, toNNRealIdentity_6 hμ.le]
    simp only [hmonoInProof_2, fieldInProof_15, Pi.smul_apply, smul_eq_mul]
    push_cast
    have hD0 : (0 : ℝ) ≤ onePointZMod_10 N (f₂ μ / Real.toNNReal μ) := (onePointZMod_10 N _).2
    have : μ * (((k : ℝ) * (f₂ μ / μ) - onePointZMod_10 N (f₂ μ / Real.toNNReal μ)) / 2) =
        (k * f₂ μ - μ * onePointZMod_10 N (f₂ μ / Real.toNNReal μ)) / 2 := by field_simp
    rw [this]
    nlinarith [hμ]
  set c : ℝ → ℝ≥0 := g₂ - a with hCEqAdd
  have hc : IsBoundedWeight p c := hg₂.intermediateFieldGt hElimIdentity_2.base.1
  have hac : a + c = g₂ := funext fun μ => add_tsub_cancel_of_le (hale μ)
  have hAlgebraMapIdentity_92 : ∀ μ ∈ Set.Ico (1 : ℝ) p, (c μ : ℝ) = μ * D μ / 2 := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    simp only [hCEqAdd, Pi.sub_apply]
    rw [NNReal.coe_sub (hale μ), hAEqAdd_2, toNNRealIdentity_3 hμ0.le, cardIdentity_12, toNNRealIdentity_6 hμ0.le]
    simp only [hmonoInProof_2, fieldInProof_15, denInProof_12, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hOnePointZMod_2 : SignIdentityWittVectorCondition σ a (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨hElimIdentity_2.base, fun _ => IsBoundedWeight.const 0, fun t μ h => (h rfl).elim⟩
  have hConstIdentity_3 : SignIdentityWittVectorCondition σ (0 : ℝ → ℝ≥0) b := ⟨IsBoundedWeight.const 0, hElimIdentity_2.completionIdentity, hElimIdentity_2.supp⟩
  have hAlgebraMapNeSubNeZero : SignIdentityWittVectorCondition σ c (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨hc, fun _ => IsBoundedWeight.const 0, fun t μ h => (h rfl).elim⟩
  have hFieldIdentity_6 : field B a b = field B a 0 ⊞₂ field B 0 b := by
    have h := SignIdentityWittVectorCondition.fieldIdentity_5 B hOnePointZMod_2 hConstIdentity_3
    simpa using h
  have hFieldIdentity_9 : field B g₂ 0 = field B a 0 ⊞₂ field B c 0 := by
    have h := SignIdentityWittVectorCondition.fieldIdentity_5 B hOnePointZMod_2 hAlgebraMapNeSubNeZero
    rwa [hac, add_zero] at h
  have hV : field B g₂ 0 = V B g₂ := by
    unfold field
    have hz : (boxSum Finset.univ fun t => natDegreeNeEval B ((0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t) t) = 0 :=
      LevelLift.spanEqZero_4 fun t _ => valueEqZero_121 B (IsBoundedWeight.const 0) (valueNeZero_5 t) (fun _ _ => rfl)
    rw [hz, boxEqTop]
  have hT : (k : ℝ≥0) • (natDegreeNeEval B (measurableNNReal k f₂) s ⊞₂ natDegreeNeEval B (f₂ - measurableNNReal k f₂) OnePoint.infty) = V B g₂ := by
    have hvalImpl : ∀ μ, measurableNNReal k f₂ μ = h₂ μ ∧ (f₂ - measurableNNReal k f₂) μ = h₂ μ := by
      intro μ
      rcases hsmImpl μ with h0 | ⟨hfe, hlt⟩
      · simp [measurableNNReal, h0, fieldInProof_15]
      have hμ0 : 0 ≤ μ := by
        by_contra hn
        push_neg at hn
        nlinarith [mul_nonneg hkInProof.le (f μ).2]
      have hle : f₂ μ - Real.toNNReal μ / k ≤ f₂ μ / 2 := by
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
        push_cast [Real.coe_toNNReal _ hμ0]
        rw [hfe]
        have : (f μ : ℝ) / 2 ≤ μ / k := by
          rw [div_le_div_iff₀ two_pos hkInProof]
          linarith
        linarith
      have he : measurableNNReal k f₂ μ = f₂ μ / 2 := by
        simp only [measurableNNReal]
        exact max_eq_right hle
      refine ⟨by rw [he]; simp [fieldInProof_15, div_eq_inv_mul], ?_⟩
      rw [Pi.sub_apply, he]
      apply NNReal.eq
      rw [NNReal.coe_sub (half_le_self (f₂ μ).2)]
      simp [fieldInProof_15]
      ring
    have e1 : natDegreeNeEval B (measurableNNReal k f₂) s = natDegreeNeEval B h₂ s :=
      monoIcoEq B (measurableInProof_6 k h2) hh₂ (valueNeZero_5 _) fun μ _ => (hvalImpl μ).1
    have e2 : natDegreeNeEval B (f₂ - measurableNNReal k f₂) OnePoint.infty = natDegreeNeEval B h₂ OnePoint.infty :=
      monoIcoEq B (measurableInProof_7 k h2) hh₂ (valueNeZero_5 _) fun μ _ => (hvalImpl μ).2
    rw [e1, e2, boxIdentity, ← WeightedProjectiveModel.smulEq B hh₂ _ (valueNeZero_5 _),
      ← WeightedProjectiveModel.smulEq B hh₂ _ (valueNeZero_5 _)]
    exact ((setoidMembershipSetoidEq B hg₂ hNeInProof).1).symm
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hn1 : dist (field B 0 b) 0 ≤ X * √(Real.log p) := by
    apply distLeMul_60 hX
    have hsq := SignIdentityWittVectorCondition.fieldEqIntegral B hConstIdentity_3
    unfold radius at hsq
    rw [hsq, ← hm]
    refine integralLeReal_4 B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [onePointZMod_23]
      positivity
    · classical
      have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
      have hsum : onePointZMod_23 ((0 : ℝ → ℝ≥0) μ) (fun t => b t μ) = (μ * D μ) ^ 2 := by
        have ht : ∀ t, ((b t μ : ℝ≥0) : ℝ) * b t μ =
            if existsMatrixTrace N (f₂ μ / Real.toNNReal μ) (s : OnePoint (ZMod p)) = t then (μ * D μ) ^ 2 else 0 := by
          intro t
          simp only [hBEqMatrix, hom, completionIdentity, denInProof_12]
          split_ifs <;> push_cast [Real.coe_toNNReal _ hμ0.le] <;> ring
        simp only [onePointZMod_23, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_add]
        simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hsum]
      exact pow_le_pow_left₀ (hLogIdentity_31 μ hμ) (hDle μ hμ) 2
  have hn2 : dist (field B c 0) 0 ≤ X * √(Real.log p) := by
    apply distLeMul_60 hX
    have hsq := SignIdentityWittVectorCondition.fieldEqIntegral B hAlgebraMapNeSubNeZero
    unfold radius at hsq
    rw [hsq, ← hm]
    refine integralLeReal_4 B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [onePointZMod_23]
      positivity
    · have hden : onePointZMod_23 (c μ) (fun t => (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t μ) = 2 * (c μ : ℝ) ^ 2 := by
        simp [onePointZMod_23, sq]
      rw [hden, hAlgebraMapIdentity_92 μ hμ]
      have h1 := hLogIdentity_31 μ hμ
      have h2' := hDle μ hμ
      nlinarith
  rw [aevalIdentityIdentity_14 B N _ h2, hT]
  show dist (field B a b) (V B g₂) ≤ _
  rw [hFieldIdentity_6, ← hV, hFieldIdentity_9]
  calc dist (field B a 0 ⊞₂ field B 0 b) (field B a 0 ⊞₂ field B c 0)
      ≤ dist (field B a 0) (field B a 0) + dist (field B 0 b) (field B c 0) := distBound _ _ _ _
    _ = dist (field B 0 b) (field B c 0) := by rw [dist_self, zero_add]
    _ ≤ dist (field B 0 b) 0 + dist (field B c 0) 0 := dist_triangle_right _ _ 0
    _ ≤ X * √(Real.log p) + X * √(Real.log p) := add_le_add hn1 hn2
    _ = 2 * N.card * hi * √(Real.log p) / p := by rw [hAlgebraMapEqEval]; ring

theorem distLeCard_15 (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (hIcoMembership_3 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (fibZMod p N (natDegreeNeEval B f) s) ((N.card : ℝ≥0) • (natDegreeNeEval B (measurableNNReal N.card f) s ⊞₂
      natDegreeNeEval B (f - measurableNNReal N.card f) OnePoint.infty)) ≤ 2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with hLogHeight_12
  have hd := linearIndependentZMod_8 (p := p)
  have h1 := indicatorInProof_15 k hf
  have h2 := indicatorInProof_18 k hf
  have hsplit : fibZMod p N (natDegreeNeEval B f) s = fibZMod p N (natDegreeNeEval B (indicatorInProof_16 k f)) s ⊞₂ fibZMod p N (natDegreeNeEval B (indicatorInProof_8 k f)) s := by
    have h := WeightedProjectiveModel.addIdentity_82 B hd h1 h2 (indicatorEqZero k f) N s
    rw [indicatorEqF, fieldEqInProof] at h
    exact h
  have he1 := measurableInProof_6 k h1
  have he2Impl := measurableInProof_6 k h2
  have hr1 := measurableInProof_7 k h1
  have hr2Impl := measurableInProof_7 k h2
  have hNeInProof : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have htarget : natDegreeNeEval B (measurableNNReal k f) s ⊞₂ natDegreeNeEval B (f - measurableNNReal k f) OnePoint.infty =
      (natDegreeNeEval B (measurableNNReal k (indicatorInProof_16 k f)) s ⊞₂ natDegreeNeEval B (indicatorInProof_16 k f - measurableNNReal k (indicatorInProof_16 k f)) OnePoint.infty) ⊞₂
        (natDegreeNeEval B (measurableNNReal k (indicatorInProof_8 k f)) s ⊞₂ natDegreeNeEval B (indicatorInProof_8 k f - measurableNNReal k (indicatorInProof_8 k f)) OnePoint.infty) := by
    rw [addIdentity_254 B he1 hr1 he2Impl hr2Impl hNeInProof]
    congr 1
    · exact monoIcoEq B (measurableInProof_6 k hf) (he1.add he2Impl) (valueNeZero_5 _)
        fun μ _ => measurableNNRealIdentity k f μ
    · exact monoIcoEq B (measurableInProof_7 k hf) (hr1.add hr2Impl) (valueNeZero_5 _)
        fun μ _ => measurableNNRealEqIndicator k f μ
  rw [hsplit, htarget, boxIdentity, indicatorEqCard B N (by omega) s hf hfμ]
  calc _ ≤ dist ((k : ℝ≥0) • (natDegreeNeEval B (measurableNNReal k (indicatorInProof_16 k f)) s ⊞₂
          natDegreeNeEval B (indicatorInProof_16 k f - measurableNNReal k (indicatorInProof_16 k f)) OnePoint.infty))
        ((k : ℝ≥0) • (natDegreeNeEval B (measurableNNReal k (indicatorInProof_16 k f)) s ⊞₂
          natDegreeNeEval B (indicatorInProof_16 k f - measurableNNReal k (indicatorInProof_16 k f)) OnePoint.infty)) +
        dist (fibZMod p N (natDegreeNeEval B (indicatorInProof_8 k f)) s) ((k : ℝ≥0) • (natDegreeNeEval B (measurableNNReal k (indicatorInProof_8 k f)) s ⊞₂
          natDegreeNeEval B (indicatorInProof_8 k f - measurableNNReal k (indicatorInProof_8 k f)) OnePoint.infty)) := distBound _ _ _ _
    _ ≤ _ := by
      rw [dist_self, zero_add]
      exact distLeCard_34 B N hk s hm hf hhi hIcoMembership_3

end WeightedProjectiveModel

end ZeroFreeHalfPlane.HalfLeSelfIcoTheory
