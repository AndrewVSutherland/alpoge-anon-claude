module

public import P.Framework.PointHyperplaneModels.ModelConstruction.MeasurableSetEqIoc
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
import P.Framework.PointHyperplaneModels.ModelConstruction.ArithmeticAction
import P.Framework.PointHyperplaneModels.SpectralRepresentations.MIdentity
import P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsTopComapBound

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable (p : ℕ) [Fact p.Prime]

abbrev PrimeFieldClosure : Type := AlgebraicClosure (ZMod p)

def IsBoundedWeight (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)

def logMeasure : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ =>
    ENNReal.ofReal μ⁻¹

def fibZMod {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  frobeniusLimit p (N.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s)

def IsSupportedBelow (i : ℕ) (d : FpSpace p) : Prop := d.support ⊆ Finset.range i

def FinsuppSingleCondition_2 (i : ℕ) (φ : FpDual p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0

def onePointZMod_9 (d d' : FpSpace p) : OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure WeightedProjectiveModel (M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) where
  M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)
  mass : M₀.mass = 1
  a : Action (eventuallyFixingGL p) M₀
  X : PointHyperplaneModel a
  B : SpectralRepresentation X
  φ : M₀.toSubmoduleSystem.Hom M.toSubmoduleSystem
  rank_app : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) (φ.app ι S) = FiniteMassSubmoduleSystem.rank S

variable {p} {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)}

structure ConeClosedIsClosedConeData (𝒦 : Set M.F) : Prop where
  cone : SmulBoxSpanDisjointUnionRightData 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → fibZMod p N z s ∈ 𝒦

structure SmulBoxClosedConeData (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (fibZMod p N z s, fibZMod p N z' s) ∈ 𝒦

set_option linter.unusedVariables false in
theorem matrixBound_58 (hM : M.mass = 1) (u : M.F) : ConeClosedIsClosedConeData {x | 0 ≤ conePairing u x} := by
  refine ⟨(matrixBound_29 u).1, (matrixBound_29 u).2, fun N z s hz => ?_⟩
  show 0 ≤ conePairing u (frobeniusLimit p _ _ _)
  rw [matrixIdentity]
  refine le_trans (Finset.sum_nonneg fun v hvImpl => ?_) (matrixBound_6 p _ _ _ u)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [Function.leftInverse_invFun (onePointEmbedding p).injective w, matrixIdentity]
  exact hz w hw

set_option linter.unusedVariables false in
theorem coneSmul (hM : M.mass = 1) {n n' : M.F} (h : L2Filtration.IsOpposite n n') :
    ConeClosedIsClosedConeData {x | L2Filtration.PairingsCancelOnSteps n n' x} := by
  refine ⟨⟨h.iffStepAddComm.2 (evalIff_2 n n'),
    fun c _ hx => h.iffStepAddComm.2 ((h.iffStepAddComm.1 hx).smul c),
    fun _ hx _ hy => h.iffStepAddComm.2 (IdealIndRenameBindData.box h (h.iffStepAddComm.1 hx) (h.iffStepAddComm.1 hy))⟩,
    h.smulStepCondition_2.closed, fun N z s hz => onePointLab p _ _ _ h fun v hvImpl => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
  simpa only [Function.leftInverse_invFun (onePointEmbedding p).injective w, Set.mem_setOf_eq] using hz w hw

private theorem setIntegralCongrSet {γ δ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hδ : Measurable δ)
    (hle : ∀ x, δ x ≤ γ x) :
    IsBoundedWeight p δ := by
  obtain ⟨b, hb⟩ := hγ.2
  exact ⟨hδ, b, by rintro _ ⟨x, hx, rfl⟩; exact (hle x).trans (hb ⟨x, hx, rfl⟩)⟩

private theorem ptsLeEval {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    ∃ b, ∀ x ∈ Set.Ico (1 : ℝ) p, γ x ≤ b :=
  hγ.2.imp fun _ hb x hx => hb ⟨x, hx, rfl⟩

section flatInProof_16

set_option linter.unusedSectionVars false

theorem IsBoundedWeight.const (c : ℝ≥0) : IsBoundedWeight p fun _ => c :=
  ⟨measurable_const, c, by rintro _ ⟨x, -, rfl⟩; exact le_rfl⟩

theorem IsBoundedWeight.add {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') : IsBoundedWeight p (γ + γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (ptsLeEval h) (ptsLeEval h')
  exact ⟨h.1.add h'.1, b + b', by rintro _ ⟨x, hx, rfl⟩; exact add_le_add (hb x hx) (hb' x hx)⟩

theorem IsBoundedWeight.mul {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : IsBoundedWeight p γ') : IsBoundedWeight p (γ * γ') := by
  obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ := And.intro (ptsLeEval h) (ptsLeEval h')
  exact ⟨h.1.mul h'.1, b * b', by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul' (hb x hx) (hb' x hx)⟩

theorem IsBoundedWeight.smul {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (c : ℝ≥0) : IsBoundedWeight p (c • γ) := by
  obtain ⟨b, hb⟩ := ptsLeEval h
  exact ⟨h.1.const_smul c, c * b, by
    rintro _ ⟨x, hx, rfl⟩; simpa using mul_le_mul_of_nonneg_left (hb x hx) (zero_le (a := c))⟩

theorem IsBoundedWeight.intermediateFieldGt {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : Measurable γ') : IsBoundedWeight p (γ - γ') :=
  setIntegralCongrSet h (h.1.sub h') fun _ => tsub_le_self

theorem IsBoundedWeight.min {γ γ' : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (h' : Measurable γ') : IsBoundedWeight p (γ ⊓ γ') :=
  setIntegralCongrSet h (h.1.inf h') fun _ => inf_le_left

theorem IsBoundedWeight.indicatorInProof {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    IsBoundedWeight p (I.indicator γ) :=
  setIntegralCongrSet h (h.1.indicator hI) fun x => Set.indicator_le_self _ _ x

theorem IsBoundedWeight.idImpl : IsBoundedWeight p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Real.toNNReal_le_toNNReal hx.2.le

private def IsBoundedWeight.coneInProof_30 {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) : BoundedWeight (p := p) := ⟨γ, h⟩

end flatInProof_16

namespace WeightedProjectiveModel

variable (B : WeightedProjectiveModel p M)

open Classical in
def F (γ : ℝ → ℝ≥0) (d : FpSpace p) : M.F :=
  if h : IsBoundedWeight p γ then FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, h⟩).F d) else 0

open Classical in
def H (γ : ℝ → ℝ≥0) (φ : FpDual p) : M.F :=
  if h : IsBoundedWeight p γ then FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight ⟨γ, h⟩).H φ) else 0

def m : Measure ℝ := B.B.m

instance : IsFiniteMeasure B.m := B.B.fin

private theorem coneIdentity_58 (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (d : FpSpace p) :
    B.F γ d = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight hγ.coneInProof_30).F d) :=
  dif_pos hγ

private theorem oneNeZeroMulOne (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (φ : FpDual p) :
    B.H γ φ = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((B.B.ofWeight hγ.coneInProof_30).H φ) :=
  dif_pos hγ

private theorem constIndicatorBase : IsBoundedWeight p (1 : ℝ → ℝ≥0) := (BoundedWeight.const (p := p) 1).2

private theorem boxCondition_14 (B : WeightedProjectiveModel p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') :
    PointHyperplaneModel.IsBoxSum (B.B.ofWeight hγ.coneInProof_30) (B.B.ofWeight hγ'.coneInProof_30) (B.B.ofWeight (hγ.add hγ').coneInProof_30) :=
  B.B.add _ _ _ fun _ => rfl

private theorem eqvSmul (B : WeightedProjectiveModel p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (c : ℝ≥0) :
    PointHyperplaneModel.Eqv (B.B.ofWeight (hγ.smul c).coneInProof_30) (c • B.B.ofWeight ⟨γ, hγ⟩) :=
  B.B.smul c _ _ fun _ => rfl

private theorem submoduleIdentity_250 (d d' : FpSpace p) :
    Submodule.span (ZMod p) {d + d', d'} = Submodule.span (ZMod p) {d, d'} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro x (rfl | rfl | _)
  · exact add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · simpa using sub_mem (Submodule.subset_span (by simp) : x + d' ∈ Submodule.span
      (ZMod p) {x + d', d'})
      (Submodule.subset_span (by simp) : d' ∈ Submodule.span (ZMod p) {x + d', d'})
  · exact Submodule.subset_span (by simp)

private theorem linearIndependentZMod_13 {d d' : FpSpace p}
    (h : LinearIndependent (ZMod p) ![d, d']) : LinearIndependent (ZMod p) ![d + d', d'] :=
  LinearIndependent.pair_iff.2 fun s t hst => by
    have := LinearIndependent.pair_iff.1 h s (s + t) (by rw [← hst]; module)
    exact ⟨this.1, by simpa [this.1] using this.2⟩

private theorem closedSmul {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {𝒦 : Set (M.F × M'.F)}
    (h : SmulBoxClosedConeData 𝒦) : ClosedIsClosedSmulMemSpanPairData p 𝒦 where
  closed := h.closed
  smul c x hx := h.smul c x.1 x.2 hx
  box x hx y hy := h.box x.1 x.2 y.1 y.2 hx hy
  fib z z' s hz := h.fib Finset.univ z z' s fun v _ => hz v

private theorem closedPreimageMem {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {𝒦 : Set M.F} (h : ConeClosedIsClosedConeData 𝒦) :
    ClosedIsClosedSmulMemSpanPairData p {x : M.F × M.F | x.1 ∈ 𝒦} where
  closed := h.closed.preimage continuous_fst
  smul c x hx := h.cone.smul c x.1 hx
  box x hx y hy := h.cone.box x.1 hx y.1 hy
  fib z _ s hz := h.fib Finset.univ z s fun v _ => hz v

private abbrev constInProof_18 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a}
    (B : SpectralRepresentation X) : SpectralRepresentation (B.ofWeight (BoundedWeight.const 1)) :=
  { B with one := ⟨rfl, rfl⟩ }

private theorem diteTrueCone_2 (B : WeightedProjectiveModel p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
    {d v : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) (hvImpl : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) :
    L2Filtration.PairingsCancelOnSteps (B.F γ d) (B.H γ φ) (B.F γ' v) := by
  simp only [WeightedProjectiveModel.F, WeightedProjectiveModel.H, hγ, hγ', dite_true]
  exact (coneInProof_4 B.φ (B.rank_app Unit)).2 ((B.B.topBoxCondition hγ'.coneInProof_30 hγ.coneInProof_30).impTopSmulEq hφ hd hvImpl hf)

private theorem diteTrueCone (B : WeightedProjectiveModel p M) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
    {d : FpSpace p} {φ ψ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0) (hψ : IsNonzeroFinitelySupported p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) :
    L2Filtration.PairingsCancelOnSteps (B.F γ d) (B.H γ φ) (B.H γ' ψ) := by
  simp only [WeightedProjectiveModel.F, WeightedProjectiveModel.H, hγ, hγ', dite_true]
  exact (coneInProof_4 B.φ (B.rank_app Unit)).2 ((B.B.topBoxCondition hγ'.coneInProof_30 hγ.coneInProof_30).impTopLeftNeZeroOfSmul hφ hd hψ hf)

theorem icoEqZero : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp

include B in
theorem matrixEqRange : M.mass = 1 := by
  have h := B.rank_app Unit ⊤
  rw [SubmoduleSystem.Hom.appEqTop] at h
  exact h.trans B.mass

theorem allIdentity {d} (hd : d ≠ 0) : B.F 1 d = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) (B.X.F d) := by
  rw [WeightedProjectiveModel.F, dite_eq_left_of_eq_true (eq_true constIndicatorBase)]
  exact congrArg _ (B.B.one.F hd)

theorem rangeIdentity_17 {φ} (hφ : IsNonzeroFinitelySupported p φ) : B.H 1 φ = FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) (B.X.H φ) := by
  rw [WeightedProjectiveModel.H, dite_eq_left_of_eq_true (eq_true constIndicatorBase)]
  exact congrArg _ (B.B.one.H hφ)

variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')

include hγ

theorem smulEqSmulEq {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [coneIdentity_58 B hγ, coneIdentity_58 B hγ, (B.B.ofWeight _).F_smul c d hc]

theorem smulEq (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [coneIdentity_58 B (hγ.smul c), coneIdentity_58 B hγ, (eqvSmul B hγ c).F hd, ← coneIdentity_2]
  rfl

theorem smulTopEq (c : ℝ≥0) {φ} (hφ : IsNonzeroFinitelySupported p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [oneNeZeroMulOne B (hγ.smul c), oneNeZeroMulOne B hγ, (eqvSmul B hγ c).H hφ, ← coneIdentity_2]
  rfl

theorem topInProof {d φ} (hφ : IsNonzeroFinitelySupported p φ) (h : φ d ≠ 0) : L2Filtration.IsOpposite (B.F γ d) (B.H γ φ) := by
  rw [coneIdentity_58 B hγ, oneNeZeroMulOne B hγ, coneInProof_5]
  exact (B.B.ofWeight _).valueEqZero_32 hφ h

theorem addIdentity_9 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  rw [coneIdentity_58 B hγ, coneIdentity_58 B hγ, coneIdentity_58 B hγ, ← coneIdentity, ← coneIdentity,
    (B.B.ofWeight _).smulEqCongEq (linearIndependentZMod_13 h) (submoduleIdentity_250 d d')]

include hγ'

theorem addIdentity_13 {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [coneIdentity_58 B (hγ.add hγ'), coneIdentity_58 B hγ, coneIdentity_58 B hγ', (boxCondition_14 B hγ hγ').F hd, coneIdentity]

theorem addIdentity_121 {φ} (hφ : IsNonzeroFinitelySupported p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [oneNeZeroMulOne B (hγ.add hγ'), oneNeZeroMulOne B hγ, oneNeZeroMulOne B hγ', (boxCondition_14 B hγ hγ').H hφ, coneIdentity]

theorem matrixEqIntegral {d} (hd : d ≠ 0) : conePairing (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [coneIdentity_58 B hγ, coneIdentity_58 B hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqIntegral hd, B.B.pairing_ofWeight_eq_integral]; rfl

theorem matrixEqZero_7 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : conePairing (B.F γ d) (B.F γ' d') = 0 := by
  rw [coneIdentity_58 B hγ, coneIdentity_58 B hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqZero_26 h]

theorem matrixEqIntegral_2 {d φ} (hφ : IsNonzeroFinitelySupported p φ) (h : φ d ≠ 0) :
    conePairing (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := by rintro rfl; exact h (map_zero φ)
  rw [coneIdentity_58 B hγ, oneNeZeroMulOne B hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqIntegral_2 hφ hd, ite_eq_right h, B.B.pairing_ofWeight_eq_integral]; rfl

theorem matrixEqZero_13 {d φ} (hφ : IsNonzeroFinitelySupported p φ) (hd : d ≠ 0) (h : φ d = 0) :
    conePairing (B.F γ d) (B.H γ' φ) = 0 := by
  rw [coneIdentity_58 B hγ, oneNeZeroMulOne B hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqIntegral_2 hφ hd, ite_eq_left h]

theorem matrixEqIntegral_3 {φ} (hφ : IsNonzeroFinitelySupported p φ) : conePairing (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [oneNeZeroMulOne B hγ, oneNeZeroMulOne B hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqIntegral_3 hφ, B.B.pairing_ofWeight_eq_integral]; rfl

theorem matrixEqZero_48 {φ φ'} (hφ : IsNonzeroFinitelySupported p φ) (hφ' : IsNonzeroFinitelySupported p φ')
    (h : LinearIndependent (ZMod p) ![φ, φ']) :
    conePairing (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [oneNeZeroMulOne B hγ, oneNeZeroMulOne B hγ', matrixIdentity_20, (B.B.topBoxCondition _ _).matrixEqZero_29 hφ hφ' h]

theorem monoIcoEq (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [coneIdentity_58 B hγ, coneIdentity_58 B hγ', (B.B.eqvInProof_24 (γ := IsBoundedWeight.coneInProof_30 hγ)
      (γ' := IsBoundedWeight.coneInProof_30 hγ') h).F hd]

omit hγ hγ'

theorem flatIdentity {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → FpSpace p) (φ : σ → FpDual p)
    (hφ : ∀ α, IsNonzeroFinitelySupported p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) :
    ∃ 𝒦 : Set M.F, SmulBoxMatrixInfixlData 𝒦 ∧
      (∀ γ α, IsBoundedWeight p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, IsBoundedWeight p γ → ∀ x ∈ 𝒦, L2Filtration.PairingsCancelOnSteps (B.F γ (d α)) (B.H γ (φ α)) x := by
  have one : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : L2Filtration.TopComapBoundConstData (J := {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} × σ) (fun j => B.F j.1.1 (d j.2))
      (fun j => B.H j.1.1 (φ j.2)) := by
    refine ⟨fun j => B.topInProof j.1.2 (hφ j.2) (one j.2), fun i j => ?_⟩
    have hvImpl : d j.2 ≠ 0 := fun h0 => one j.2 (by simp [h0])
    rcases eq_or_ne i.2 j.2 with hij | hij
    · rw [hij]
      exact ⟨diteTrueCone_2 B i.1.2 j.1.2 (hφ _) (one _) hvImpl (.inr ⟨1, (one_smul _ _).symm⟩),
        diteTrueCone B i.1.2 j.1.2 (hφ _) (one _) (hφ _) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
    exact ⟨diteTrueCone_2 B i.1.2 j.1.2 (hφ i.2) (one i.2) hvImpl (.inl (by simp [h, hij])),
      diteTrueCone B i.1.2 j.1.2 (hφ i.2) (one i.2) (hφ j.2) (.inl (by simp [h, Ne.symm hij]))⟩
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.existsTopComapBound
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩

theorem coneImpl {𝒦 : Set M.F} (spanInProof_19 : ConeClosedIsClosedConeData 𝒦) (i : ℕ) (hF : ∀ d, ¬ IsSupportedBelow p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsBoundedWeight p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → B.H γ φ ∈ 𝒦 := by
  have hS := ClosedIsClosedSmulMemSpanPairData.comapSubmodule (closedPreimageMem spanInProof_19) B.φ (B.rank_app Unit) B.φ
    (B.rank_app Unit)
  have key := ClosedIsClosedSmulMemSpanPairData.all hS B.mass B.mass (constInProof_18 B.B) (constInProof_18 B.B) (i := i)
    (fun φ hφ hInjectiveEqMvPolynomial => by have := hH φ hφ hInjectiveEqMvPolynomial; rwa [oneNeZeroMulOne B constIndicatorBase] at this)
    (fun d hd => by have := hF d hd; rwa [coneIdentity_58 B constIndicatorBase] at this) hγ.coneInProof_30
  exact ⟨fun d hd => coneIdentity_58 B hγ d ▸ key.1 d hd, fun φ hφ hInjectiveEqMvPolynomial => oneNeZeroMulOne B hγ φ ▸ key.2 φ hφ hInjectiveEqMvPolynomial⟩

theorem pullIffPullMem {𝒦 : Set M.F} (spanInProof_19 : ConeClosedIsClosedConeData 𝒦) (i : ℕ) (d₀ : FpSpace p) (h₀ : d₀ ≠ 0)
    (hi : IsSupportedBelow p i d₀)
    (hF : ∀ (c : ZMod p) (d : FpSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsBoundedWeight p γ) : B.F γ d₀ ∈ 𝒦 := by
  have hS := ClosedIsClosedSmulMemSpanPairData.comapSubmodule (closedPreimageMem spanInProof_19) B.φ (B.rank_app Unit) B.φ
    (B.rank_app Unit)
  rw [coneIdentity_58 B hγ]
  exact ClosedIsClosedSmulMemSpanPairData.aevalNeIdeal hS B.mass B.mass (constInProof_18 B.B) (constInProof_18 B.B) (i := i)
    (fun φ hφ hInjectiveEqMvPolynomial => by have := hH φ hφ hInjectiveEqMvPolynomial; rwa [oneNeZeroMulOne B constIndicatorBase] at this) h₀ hi
    (fun c d hd hdi => by have := hF c d hd hdi; rwa [coneIdentity_58 B constIndicatorBase] at this) hγ.coneInProof_30

theorem toLinearMapMembership (B' : WeightedProjectiveModel p M') {𝒦 : Set (M.F × M'.F)} (spanInProof_19 : SmulBoxClosedConeData 𝒦) (g : eventuallyFixingGL p) (i : ℕ)
    (hF : ∀ d, ¬ IsSupportedBelow p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ}
        (hγ : IsBoundedWeight p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsNonzeroFinitelySupported p φ → FinsuppSingleCondition_2 p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 := by
  have hS := ClosedIsClosedSmulMemSpanPairData.arithmeticActionImpl (a := B.a) (b := B'.a)
    (ClosedIsClosedSmulMemSpanPairData.comapSubmodule (closedSmul spanInProof_19) B.φ (B.rank_app Unit) B'.φ
      (B'.rank_app Unit)) 1 g
  have key := ClosedIsClosedSmulMemSpanPairData.all hS B.mass B'.mass (constInProof_18 B.B) (constInProof_18 B'.B)
    (i := i) (fun φ hφ hInjectiveEqMvPolynomial => by
      have := hH φ hφ hInjectiveEqMvPolynomial
      rw [oneNeZeroMulOne B constIndicatorBase, oneNeZeroMulOne B' constIndicatorBase] at this
      show (_, _) ∈ 𝒦
      rwa [Action.xIdentity_9, PointHyperplaneModel.smul_H _ g φ hφ])
    (fun d hd => by
      have hd0Impl : d ≠ 0 := by rintro rfl; exact hd (by simp)
      have := hF d hd
      rw [coneIdentity_58 B constIndicatorBase, coneIdentity_58 B' constIndicatorBase] at this
      show (_, _) ∈ 𝒦
      rwa [Action.xIdentity_9, PointHyperplaneModel.smul_F _ g d hd0Impl]) hγ.coneInProof_30
  exact ⟨fun d hd => by
      rw [coneIdentity_58 B hγ, coneIdentity_58 B' hγ]; simpa only [Set.mem_setOf_eq, Action.xIdentity_9, PointHyperplaneModel.smul_F _ g d hd] using key.1 d hd,
    fun φ hφ hInjectiveEqMvPolynomial => by
      rw [oneNeZeroMulOne B hγ, oneNeZeroMulOne B' hγ]; simpa only [Set.mem_setOf_eq, Action.xIdentity_9, PointHyperplaneModel.smul_H _ g φ hφ] using key.2 φ hφ hInjectiveEqMvPolynomial⟩

def SuccCondition (y : M.F) : Prop := ∀ d φ, IsNonzeroFinitelySupported p φ → φ d ≠ 0 → L2Filtration.PairingsCancelOnSteps (B.F 1 d) (B.H 1 φ) y

private theorem finsuppLapply_6 {n : ℕ} (hn : n ≠ 0) : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p 0)
    simp [finsuppLapplyIdentity_2, hn] at this
  · simp [finsuppLapplyIdentity_2, show (0 : ℕ) ≠ m by omega, show n ≠ m by omega]

private theorem tNonpos_3 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {x z : ℕ → X}
    {y : X} {t c : ℝ} (ht : ∀ i, conePairing y (x i) = t) (hc : ∀ k, radius (x k) ^ 2 ≤ c)
    (hopImpl : ∀ k w, conePairing w (x k) + conePairing w (z k) ≤ 0) (ho : ∀ i k, i < k → conePairing (x i) (z k) = 0) :
    t ≤ 0 := by
  have hx : ∀ k, conePairing (RadialMetricAction.succBoxMem x k) (x k) ≤ 0 := fun k => by
    have := RadialMetricAction.rangeLeMatrix (z k) x k
    rw [Finset.sum_eq_zero fun i hi => by rw [matrixIdentity, ho i k (Finset.mem_range.1 hi)], matrixIdentity] at this
    linarith [hopImpl k (RadialMetricAction.succBoxMem x k)]
  replace hc : ∀ n : ℕ, radius (RadialMetricAction.succBoxMem x n) ^ 2 ≤ n * c := fun n => by
    induction n with
    | zero => simp [RadialMetricAction.succBoxMem]
    | succ n ih => rw [RadialMetricAction.succBoxMem, powEqMatrix]; push_cast; linarith [hc n, hx n]
  exact tNonpos (C := c) (ξ := y) (fun n => by rw [succAddIdentityEq, mul_comm]; exact hc n)
    fun i => (ht i).ge.trans_eq (matrixIdentity _ _)

private theorem matrixIdentity_1178 (B : WeightedProjectiveModel p M) {y : M.F} (hy : B.SuccCondition y) :
    (∀ d : FpSpace p, d ≠ 0 → conePairing y (B.F 1 d) = 0) ∧
      (∀ φ : FpDual p, IsNonzeroFinitelySupported p φ → conePairing y (B.H 1 φ) = 0) := by
  have hsum : ∀ (d : FpSpace p) (φ : FpDual p), IsNonzeroFinitelySupported p φ → φ d ≠ 0 →
      conePairing y (B.F 1 d) + conePairing y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((WeightedProjectiveModel.topInProof B constIndicatorBase hφ hd).sEqStep y).1 (hy d φ hφ hd)
  set t := conePairing y (B.F 1 (e p 0))
  have hF : ∀ n, conePairing y (B.F 1 (e p n)) = t := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    linarith [hsum (e p 0) _ (finsuppLapply_6 hn.ne') (by simp [finsuppLapplyIdentity_2, hn.ne']),
      hsum (e p n) _ (finsuppLapply_6 hn.ne') (by simp [finsuppLapplyIdentity_2, hn.ne])]
  have hH : ∀ n, conePairing y (B.H 1 (coordFunctional p n)) = -t := fun n => by
    linarith [hsum (e p n) _ (eventuallyGtAtTopMono n) (by simp [finsuppLapplyIdentity_2]), hF n]
  have hFH : ∀ i k, i ≠ k → conePairing (B.F 1 (e p i)) (B.H 1 (coordFunctional p k)) = 0 := fun i k hik =>
    WeightedProjectiveModel.matrixEqZero_13 B constIndicatorBase constIndicatorBase (eventuallyGtAtTopMono k) (valueNeZero_3 i)
      (by simp [finsuppLapplyIdentity_2, hik.symm])
  have hAddBound_16 : ∀ k, radius (B.F 1 (e p k)) ^ 2 = radius (B.F 1 (e p 0)) ^ 2 := fun k => by
    simp only [← matrixEqPow, B.matrixEqIntegral constIndicatorBase constIndicatorBase (valueNeZero_3 _)]
  have hHBound : ∀ k, radius (B.H 1 (coordFunctional p k)) ^ 2 = radius (B.H 1 (coordFunctional p 0)) ^ 2 := fun k => by
    simp only [← matrixEqPow, B.matrixEqIntegral_3 constIndicatorBase constIndicatorBase (eventuallyGtAtTopMono _)]
  have ihInProof_2 : ∀ k, L2Filtration.IsOpposite (B.F 1 (e p k)) (B.H 1 (coordFunctional p k)) := fun k =>
    WeightedProjectiveModel.topInProof B constIndicatorBase (eventuallyGtAtTopMono k) (by simp [finsuppLapplyIdentity_2])
  have htF := tNonpos_3 hF (fun k => (hAddBound_16 k).le) (fun k => (ihInProof_2 k).matrixNonpos)
    fun i k h => hFH i k h.ne
  have hBB := tNonpos_3 (z := fun k => B.F 1 (e p k)) hH (fun k => (hHBound k).le)
    (fun k w => by linarith [(ihInProof_2 k).matrixNonpos w])
    fun i k h => by rw [matrixIdentity]; exact hFH k i h.ne'
  have ht : t = 0 := le_antisymm htF (by linarith)
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    have := hsum d _ (eventuallyGtAtTopMono l) (by simpa [coordFunctional] using hl)
    linarith [hH l]
  · obtain ⟨l, hl⟩ := IsNonzeroFinitelySupported.univLeAdd hφ
    linarith [hsum (e p l) φ hφ hl, hF l]

private theorem matrixIdentity_1260 {n n' y : M.F} (h : L2Filtration.IsOpposite n n') (hn : 0 ≤ conePairing y n)
    (hn' : 0 ≤ conePairing y n') : conePairing y n = 0 ∧ conePairing y n' = 0 ∧ L2Filtration.PairingsCancelOnSteps n n' y := by
  have := h.matrixNonpos y
  exact ⟨by linarith, by linarith, (h.sEqStep y).2 (by linarith)⟩

theorem SuccCondition.coneAckMembershipNe {B : WeightedProjectiveModel p M} {y : M.F} (h : B.SuccCondition y) {γ} (hγ : IsBoundedWeight p γ) :
    (∀ d, d ≠ 0 → conePairing y (B.F γ d) = 0) ∧ (∀ φ, IsNonzeroFinitelySupported p φ → conePairing y (B.H γ φ) = 0) ∧
      ∀ d φ, IsNonzeroFinitelySupported p φ → φ d ≠ 0 → L2Filtration.PairingsCancelOnSteps (B.F γ d) (B.H γ φ) y := by
  obtain ⟨hHouseEqHouseIntCast, hMemFilterIdentity⟩ := matrixIdentity_1178 B h
  obtain ⟨hF, hH⟩ := WeightedProjectiveModel.coneImpl B (matrixBound_58 (WeightedProjectiveModel.matrixEqRange B) y) 0
    (fun d hd => (hHouseEqHouseIntCast d fun h0 => hd (by simp [h0, IsSupportedBelow])).ge) (fun φ hφ _ => (hMemFilterIdentity φ hφ).ge) hγ
  have pairInProof_27 : ∀ (d : FpSpace p) (φ : FpDual p), IsNonzeroFinitelySupported p φ → φ d ≠ 0 →
      conePairing y (B.F γ d) = 0 ∧ conePairing y (B.H γ φ) = 0 ∧ L2Filtration.PairingsCancelOnSteps (B.F γ d) (B.H γ φ) y :=
    fun d φ hφ hd => matrixIdentity_1260 (WeightedProjectiveModel.topInProof B hγ hφ hd)
      (hF d fun h0 => hd (by simp [h0])) (hH φ hφ fun l hl => absurd hl (Nat.not_lt_zero l))
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => (pairInProof_27 d φ hφ hd).2.2⟩
  · obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
    exact (pairInProof_27 d _ (eventuallyGtAtTopMono l) (by simpa [coordFunctional] using hl)).1
  · obtain ⟨l, hl⟩ := IsNonzeroFinitelySupported.univLeAdd hφ
    exact (pairInProof_27 _ φ hφ hl).2.1

theorem succCondition_4 {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ conePairing y (B.F 1 d))
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → 0 ≤ conePairing y (B.H 1 φ)) :
    B.SuccCondition y :=
  fun d φ hφ hd => (matrixIdentity_1260 (WeightedProjectiveModel.topInProof B constIndicatorBase hφ hd)
    (hF d fun h => hd (by simp [h])) (hH φ hφ)).2.2

theorem succCondition : ConeClosedIsClosedConeData {y | B.SuccCondition y} := by
  have hK : ∀ (d : FpSpace p) (φ : FpDual p) (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d ≠ 0),
      ConeClosedIsClosedConeData {x | L2Filtration.PairingsCancelOnSteps (B.F 1 d) (B.H 1 φ) x} := fun d φ hφ hd =>
    coneSmul (WeightedProjectiveModel.matrixEqRange B) (WeightedProjectiveModel.topInProof B constIndicatorBase hφ hd)
  refine ⟨⟨fun d φ hφ hd => (hK d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (hK d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx x' hx' d φ hφ hd => (hK d φ hφ hd).cone.box x (hx d φ hφ hd) x' (hx' d φ hφ hd)⟩,
    ?_, fun N z s hz d φ hφ hd => (hK d φ hφ hd).fib N z s fun v hvImpl => hz v hvImpl d φ hφ hd⟩
  simp only [WeightedProjectiveModel.SuccCondition, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ =>
    isClosed_iInter fun hd => (hK d φ hφ hd).closed

def univFinsupp (l : ℝ≥0) : ℝ :=
  radius (fibZMod p Finset.univ (fun v => l • B.F 1 (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
          OnePoint.infty) ^ 2

private theorem finsuppIdentity_141 (v : OnePoint (ZMod p)) :
    onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = pointVector v := by
  cases v <;> rfl

private theorem univFinsuppEqAevalIdentity (B : WeightedProjectiveModel p M) (l : ℝ≥0) : B.univFinsupp l = (l • B.X).aevalIdentity_4 := by
  have h1 : ∀ v, l • B.F 1 (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) =
      FiniteMassSubmoduleSystem.mapFiltration B.φ (B.rank_app Unit) ((l • B.X).F (pointVector v)) := by
    intro v
    rw [finsuppIdentity_141, B.allIdentity (valueNeZero_5 v)]
    exact (L2Filtration.evalIffIdentity_8 _ _ _ l _).symm
  rw [WeightedProjectiveModel.univFinsupp, funext h1, PointHyperplaneModel.aevalIdentity_4, PointHyperplaneModel.onePointInfty_3, frobeniusLimitFp, fibZMod, appRangeCondition, FiniteMassSubmoduleSystem.mapFiltration,
    (L2Filtration.matrixIdentity_18 _ _ _ _ 0).2]
  rfl

private theorem powEqReal (B : WeightedProjectiveModel p M) : RadialMetricAction.radius (B.X.f 0) ^ 2 = B.m.real Set.univ := by
  have h := B.B.pairing_ofWeight_eq_integral (BoundedWeight.const 1) (BoundedWeight.const 1)
  rw [PointHyperplaneModel.pairing, B.B.one.1, RadialMetricAction.matrixEqPow] at h
  rw [h]
  simp [BoundedWeight.const, WeightedProjectiveModel.m]

theorem univFinsuppEqReal {l : ℝ≥0} (hl : 0 < l) : B.univFinsupp l =
    (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [univFinsuppEqAevalIdentity, PointHyperplaneModel.redIdentity_5 B.mass, ← PointHyperplaneModel.starIdentity_11 B.mass B.X l OnePoint.infty,
    B.B.starEqLogb B.mass l hl]
  have hf : (l • B.X).f 0 = l • B.X.f 0 := rfl
  rw [hf, RadialMetricAction.valuationIdentity_3, mul_pow, powEqReal]
  simp only [WeightedProjectiveModel.m]; ring

theorem measureRealEq (B' : WeightedProjectiveModel p M') (hm : B.m Set.univ = B'.m Set.univ)
    (h : ∀ l, B.univFinsupp l ≤ B'.univFinsupp l) :
    B.m = B'.m := by
  refine mIdentity_3 B.B.supp B'.B.supp hm fun l hl => ?_
  have hRealEqTrue : B.m.real Set.univ = B'.m.real Set.univ := by
    simp only [measureReal_def, hm]
  have := h l
  rw [univFinsuppEqReal B hl, univFinsuppEqReal B' hl, hRealEqTrue] at this
  exact (add_le_add_iff_left _).1 this

end WeightedProjectiveModel

end ArithmeticProofFramework.ResidueGeometry
