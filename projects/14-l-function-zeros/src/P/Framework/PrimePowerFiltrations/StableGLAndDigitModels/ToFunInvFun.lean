module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MeasureFin
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.StarEqLogb
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory

open RadialMetricAction PointHyperplaneModel

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {L : Type}

theorem spanIdentity_16 {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h)
    (s : Finset L) (u : L → M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ h (boxSum s u) = boxSum s fun l => FiniteMassSubmoduleSystem.mapFiltration φ h (u l) := by
  unfold boxSum; induction s.toList <;> simp_all [FiniteMassSubmoduleSystem.coneEqZero, FiniteMassSubmoduleSystem.coneIdentity]

theorem diteEqLeftEq_7 (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (d : FpSpace p) :
    B.F γ d = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, hγ⟩).F d) := by
  simp [WeightedProjectiveModel.F, hγ]

theorem diteEqLeftEq_5 (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (φ : FpDual p) :
    B.H γ φ = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, hγ⟩).H φ) := by
  simp [WeightedProjectiveModel.H, hγ]

theorem subgroupEquivEqApp (B : WeightedProjectiveModel p M) (ι : ℕ ↪ ℕ) : ∃ B' : WeightedProjectiveModel p M, ∀ γ, IsBoundedWeight p γ →
    (∀ d, B'.F γ d = B.F γ (zMod_14 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (finsuppLcomapDomain ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, B.X.finrankBound ι, B.B.finrankBound B.mass ι, B.φ, B.rank_app⟩,
    fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩ <;>
  simp only [diteEqLeftEq_7 _ hγ, diteEqLeftEq_5 _ hγ, SpectralRepresentation.finrankBoundIdentity_3 B.B B.mass ι ⟨γ, hγ⟩] <;> rfl

def toFunInvFun {c : ℝ≥0} (hc : 0 < c) (γ : BoundedWeight (p := p)) : BoundedWeight (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ aevalIdentity_12 p c), (aevalIdentity_72 (p := p) γ.2 hc).smul _⟩

theorem indicatorToNNReal_4 {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : BoundedWeight (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (toFunInvFun hc γ).1 μ = 0 ∨ ∃ n : ℤ, (toFunInvFun hc γ).1 μ = μ * (p : ℝ) ^ n := by
  simp only [toFunInvFun, Pi.smul_apply, Function.comp_apply, smul_eq_mul, h]
  by_cases hI : aevalIdentity_12 p c μ ∈ I
  · refine Or.inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have matrixZMod_46 : 0 ≤ aevalIdentity_12 p c μ := by unfold aevalIdentity_12; have := hμ.1; positivity
    simp only [Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ matrixZMod_46]
    unfold aevalIdentity_12; rw [zpow_neg]; field_simp
  · simp [Set.indicator_of_notMem hI]

theorem measureAevalIdentity {c : ℝ≥0} (hc : 0 < c) (γ γ' : BoundedWeight (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (aevalIdentity_12 p c) =
      n * ∫ μ, ((toFunInvFun hc γ).1 μ * (toFunInvFun hc γ').1 μ : ℝ) ∂m := by
  have hmeas : Measurable fun μ : ℝ => ((γ.1 μ : ℝ) * (γ'.1 μ : ℝ)) :=
    (measurable_coe_nnreal_real.comp γ.2.1).mul (measurable_coe_nnreal_real.comp γ'.2.1)
  rw [integral_smul_nnreal_measure, integral_map (measurableAevalIdentity (p := p) c).aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [toFunInvFun, Pi.smul_apply, Function.comp_apply, smul_eq_mul, NNReal.smul_def, NNReal.coe_mul,
    ← integral_const_mul]
  congr 1; ext μ; push_cast; ring

theorem spanIdentity_40 (B : WeightedProjectiveModel p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : OrderDualCondition t)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ B' : WeightedProjectiveModel p M, ∀ γ, IsBoundedWeight p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • boxSum Finset.univ fun l => B.F (γ ∘ aevalIdentity_12 p c) (zMod_14 (t l) d)) ∧
      ∀ φ, IsNonzeroFinitelySupported p φ →
        B'.H γ φ = c⁻¹ • boxSum Finset.univ fun l => B.H (γ ∘ aevalIdentity_12 p c) (finsuppLcomapDomain (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := tendstoBound_2 (p := p) ht Finset.univ
  have := B.B.fin
  let Y : BoundedWeight (p := p) → L → PointHyperplaneModel (B.a.comp δ) := fun γ l =>
    elimEqMatrix ht hδ (B.B.ofWeight (toFunInvFun hc γ)) l
  have hLocGt : ∀ γ γ' l l', (Y γ l).Compatible (Y γ' l') := fun γ γ' l l' =>
    genEqGen ht hδ (B.B.topBoxCondition _ _) l l'
  choose Z hZF hZH hZV hZU using fun γ => existsSpanUniv B.mass (Y γ (Classical.arbitrary L))
    (Y γ) (fun i j => hLocGt γ γ i j)
  have algebraMapInProof_154 : ∀ γ γ' l, (Y γ l).Compatible (Z γ') := fun γ γ' l =>
    ((hZV γ' (Y γ l) fun j => hLocGt γ' γ j l).1).symm
  have hZc : ∀ γ γ', (Z γ).Compatible (Z γ') := fun γ γ' => (hZV γ (Z γ') (algebraMapInProof_154 γ γ')).1
  let m' : Measure ℝ := ((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • Measure.map (aevalIdentity_12 p c) B.B.m
  have hc' : (0 : ℝ) < c := hc
  have hsupp : m' (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [m', aevalIdentityEqZero_5 B.B.supp hc']
  have hip : ∀ γ γ', (Z γ).pairing (Z γ') = ∫ μ, (γ.1 μ : ℝ) * (γ'.1 μ : ℝ) ∂m' := by
    intro γ γ'
    have hl : ∀ l, (Y γ l).pairing (Z γ') = (B.B.ofWeight (toFunInvFun hc γ)).pairing (B.B.ofWeight (toFunInvFun hc γ')) :=
      fun l => by
      rw [PointHyperplaneModel.pairing, RadialMetricAction.matrixIdentity, ← PointHyperplaneModel.pairing, (hZV γ' (Y γ l) fun j => hLocGt γ' γ j l).2]
      simp [Y, disjointLeftBlockEq ht hδ (B.B.topBoxCondition _ _), PointHyperplaneModel.pairing, RadialMetricAction.matrixIdentity]
    rw [(hZV γ (Z γ') (algebraMapInProof_154 γ γ')).2, measureAevalIdentity hc γ γ' B.B.m]
    simp [hl, B.B.pairing_ofWeight_eq_integral]
  refine ⟨⟨B.M₀, B.mass, B.a.comp δ, Z (BoundedWeight.const 1), measureFin Z m' hsupp hZc hip
      (fun I γ hγ => hZU γ (fun i j hij => by simp [Y, disjointLeftBlockEq ht hδ (B.B.topBoxCondition _ _), hij])
        fun i => (B.B.limIcc B.mass _ fun μ hμ => indicatorToNNReal_4 hc hγ hμ).finrankBound B.mass (t i)),
      B.φ, B.rank_app⟩,
    fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩ <;>
  have matrixZMod_46 := aevalIdentity_72 hγ hc' <;>
  have dirInProof_13 := B.B.smul c⁻¹ ⟨γ ∘ aevalIdentity_12 p c, matrixZMod_46⟩ (toFunInvFun hc ⟨γ, hγ⟩) fun μ => rfl
  · rw [diteEqLeftEq_7 _ hγ]; refine (congrArg _ (hZF ⟨γ, hγ⟩ d)).trans ?_
    simp only [spanIdentity_16, spanIdentity_3, diteEqLeftEq_7 B matrixZMod_46]
    exact congrArg _ (funext fun l => (congrArg _ (dirInProof_13.F (zModNeZero_5 hd))).trans
      (FiniteMassSubmoduleSystem.coneIdentity_2 _ _ _ _))
  · rw [diteEqLeftEq_5 _ hγ]; refine (congrArg _ (hZH ⟨γ, hγ⟩ φ)).trans ?_
    simp only [spanIdentity_16, spanIdentity_3, diteEqLeftEq_5 B matrixZMod_46]
    exact congrArg _ (funext fun l => (congrArg _ (dirInProof_13.H (hφ.finsuppLcomapDomain _))).trans
      (FiniteMassSubmoduleSystem.coneIdentity_2 _ _ _ _))

end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
