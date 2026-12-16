module

public import P.PrimeDigitModels.DigitModelConstruction.SimpleFuncGeTendsto
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Isomorphic
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsFiniteMeasureIntegrableMapMeasure
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Eqv
export _root_.ArithmeticProofFramework.ResidueGeometry.Eqv (aevalEqU)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Eqv
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (bothInProof zIdentity_4)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (impMono existsMvPolynomialAeval)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.IsPolarToInvariants (eNNRealLeBall smul)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.MatrixCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
export _root_.ArithmeticProofFramework.ResidueGeometry.Indep (rangeIdentity mono)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (StepIntegrableCondition matrixEqZero_3 cardEqFintypeCardCardSubtype spanIdentity_2 adjoinEqTop matrixNonneg)
export _root_.ArithmeticProofFramework.ResidueGeometry (setoidEqElimInr rankMeasure_entropyFiltration_eq_gaussian iffCardSubmoduleIndep)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory (integrableGtGaussianReal)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
export _root_.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal (H locInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsUniformLocal
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

section IsUniformLocal

variable {Γ σ τ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → Γ}

theorem IsUniformLocal.ackMembership (hE : IsUniformLocal fun ω α => E α ω) (α : σ) : IsUniformLocal (E α) := (iffCardSubmoduleIndep.mp hE).1 α

theorem IsUniformLocal.reindexImpl [AddCommGroup Γ] [Fintype τ] [DecidableEq τ] (hE : IsUniformLocal fun ω α => E α ω)
    {i : τ → σ} (hi : Function.Injective i) : IsUniformLocal fun ω t => E (i t) ω := by
  let f : (σ → Γ) →+ (τ → Γ) :=
    { toFun := fun x t => x (i t), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact IsUniformLocal.comp hE (cardEqFintypeCardCardSubtype f fun y =>
    ⟨Function.extend i y 0, funext fun t => hi.extend_apply y 0 t⟩)

theorem IsUniformLocal.indepGt_4 (hE : IsUniformLocal fun ω α => E α ω) {a : σ} {i : τ → σ} (hi : ∀ t, i t ≠ a) :
    Indep (E a) fun ω t => E (i t) ω :=
  Indep.mono (indepIff.mp (ExportDependsOnTheory.submoduleIndep hE (Equiv.funSplitAt a Γ) :
      IsUniformLocal (pairVariables (E a) fun ω (b : {b // b ≠ a}) => E b ω))).2.2 (fun _ _ hω => hω)
    fun _ _ hω => funext fun t => congrFun hω ⟨i t, hi t⟩

theorem zModGt_7 (p : ℕ) [Fact p.Prime] (σ : Type) [Fintype σ] [DecidableEq σ] :
    ∃ E : σ → MixedSampleSpace → ZMod p, IsUniformLocal fun ω α => E α ω :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ⟨_, coordGt (Fact.out : p.Prime).two_le
    ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)⟩

theorem IsUniformLocal.algebraicNumbersEqConj {E' : σ → MixedSampleSpace → Γ} (hE : IsUniformLocal fun ω α => E α ω)
    (hEImpl : IsUniformLocal fun ω α => E' α ω) : ∃ g : mixedRenamingGroup, ∀ α, ResidueGeometry.moveVar g (E α) = E' α :=
  (conj' hE.1 hEImpl.1 (ExportDependsOnTheory.bothInProof hE hEImpl)).imp fun _ hg α =>
    funext fun ω => congrFun (congrFun hg ω) α

end IsUniformLocal

theorem repGtSpan {L : Type} [CompleteRankLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {Φ : L2Filtration.Flat L ν} {σ : Type} (s : Finset σ) {X : σ → Ω → ℝ} {x : σ → L2Filtration L}
    (h : ∀ α, Φ.Rep (X α) (x α)) : Φ.Rep (fun ω => ∑ α ∈ s, X α ω) (boxSum s x) := by
  have key : ∀ l : List σ, Φ.Rep (fun ω => (l.map fun α => X α ω).sum)
      (List.foldr (fun u v => RadialMetricAction.box u v) 0 (l.map x)) := fun l => by
    induction l with
    | nil => simpa using L2Filtration.Flat.aevalIff Φ
    | cons a l ih => simpa using Φ.add (h a) ih
  simpa [boxSum, Finset.sum_toList] using key s.toList

section repInProof_9

variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ S : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)

theorem spanIdentity_16 {σ : Type} (s : Finset σ) (x : σ → M.F) :
    FiniteMassSubmoduleSystem.mapFiltration φ hφ (boxSum s x) = boxSum s fun α => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x α) := by
  unfold boxSum
  induction s.toList with
  | nil => exact FiniteMassSubmoduleSystem.coneEqZero φ hφ
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, FiniteMassSubmoduleSystem.coneIdentity, ih]

theorem coneIdentity_3 (x : M.F) : (FiniteMassSubmoduleSystem.mapFiltration φ hφ x).rankMeasure = x.rankMeasure := FiniteMassSubmoduleSystem.coneIdentity_3 φ hφ x

theorem measureUnivEq (x y : M.F) (a : ℝ) :
    L2Filtration.univIci (FiniteMassSubmoduleSystem.mapFiltration φ hφ x) (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) a = L2Filtration.univIci x y a := by
  unfold L2Filtration.univIci FiniteMassSubmoduleSystem.mapFiltration
  rw [L2Filtration.matrixMatrixIdentityEq_2 _ _ _ φ.appIdentity]

theorem topComapBoundGt {J : Type} {x x' : J → M.F} (h : L2Filtration.TopComapBoundConstData x x') :
    L2Filtration.TopComapBoundConstData (fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x j)) fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x' j) :=
  ⟨fun j => FiniteMassSubmoduleSystem.coneInProof_5 φ hφ (h.topInProof j), fun i j =>
    ⟨FiniteMassSubmoduleSystem.coneInProof_4 φ hφ (h.topInProof i) (h.comapBound i j).1,
      FiniteMassSubmoduleSystem.coneInProof_4 φ hφ (h.topInProof i) (h.comapBound i j).2⟩⟩

end repInProof_9

section Model

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ : Type}

theorem actEq (g : mixedRenamingGroup) (x y : W.M.F) (a : ℝ) :
    L2Filtration.univIci (g • x) (g • y) a = L2Filtration.univIci x y a :=
  measureUnivEq (W.act.hom g) (W.rank_act g Unit) x y a

theorem IsFixedByStabilizer.submoduleMatrixStep {Z : MixedSampleSpace → Γ} {y z : W.M.F} (hy : IsFixedByStabilizer Z y) (hz : IsFixedByStabilizer Z z) (a b : ℝ) :
    IsFixedByStabilizer Z (L2Filtration.ofLatticeElement (y.step a ⊓ z.step b) : W.M.F) ∧
      IsFixedByStabilizer Z (L2Filtration.ofLatticeElement (y.step a ⊔ z.step b) : W.M.F) := by
  have hstepImpl : ∀ {x : W.M.F}, IsFixedByStabilizer Z x → ∀ g : ↥mixedRenamingGroup, moveVar g Z = Z →
      ∀ c, (W.act.hom g).app Unit (x.step c) = x.step c := by
    intro x hx g hg c
    rw [← GaussianGeometry.stepEqAct, ← GaussianGeometry.arithmeticActionLeftMulMatrix, hx g hg]
  constructor <;> intro g hg <;>
  · rw [GaussianGeometry.arithmeticActionLeftMulMatrix]
    unfold GaussianGeometry.actFiltration FiniteMassSubmoduleSystem.mapFiltration
    rw [L2Filtration.stepIdentityApplyIteEq]
    simp only [OrderHom.coe_mk, SubmoduleSystem.Hom.appIdentity, SubmoduleSystem.Hom.appIdentity_3, hstepImpl hy g hg, hstepImpl hz g hg]

theorem stepIdentity_24 [W.IsDense] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : Indep E Z) {y : W.M.F}
    (hy : IsFixedByStabilizer Z y) (a b : ℝ) :
    val ((entropyFiltration W E).step a ⊓ y.step b) = val ((entropyFiltration W E).step a) * val (y.step b) := by
  obtain ⟨B, hon, hoff⟩ := Indep.rangeIdentity h
  have hSubmoduleMatrixIdentity_25 : StepIntegrableCondition W B.I (B.g⁻¹ • y) := IsFixedByStabilizer.existsMvPolynomialAeval hy hoff
  have hY : SamplePartition.IsSupportedOn (Setoid.ker (moveVar B.g⁻¹ E)) B.I := by
    unfold SamplePartition.IsSupportedOn
    rw [← SamplePartition.moveIff (B.g : Equiv.Perm MixedSampleSpace), ← setoidEqElimInr, ExportDependsOnTheory.zIdentity_4]
    exact hon
  have hF : B.g⁻¹ • entropyFiltration W E = entropyFiltration W (moveVar B.g⁻¹ E) := locIdentity B.g⁻¹ h.1
  have hstepImpl : ∀ (x : W.M.F) (c : ℝ),
      (W.act.hom B.g⁻¹).app Unit (x.step c) = (B.g⁻¹ • x).step c := fun _ _ => rfl
  have hU : (entropyFiltration W (moveVar B.g⁻¹ E)).step a ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F B.I :=
    ⟨PartitionPath.F (Setoid.ker (moveVar B.g⁻¹ E)), a, ⟨B.I, PartitionPath.zeroLeOneMove hY⟩, PartitionPath.zeroLeOneMove hY, rfl⟩
  have key := adjoinEqTop hU (ι := Unit) (hSubmoduleMatrixIdentity_25 b)
  rw [SubmoduleSystem.Sub.nIdentity] at key
  calc val ((entropyFiltration W E).step a ⊓ y.step b)
      = FiniteMassSubmoduleSystem.rank ((B.g⁻¹ • y).step b ⊓ (entropyFiltration W (moveVar B.g⁻¹ E)).step a) := by
        rw [← hF, inf_comm, ← hstepImpl, ← hstepImpl, ← SubmoduleSystem.Hom.appIdentity, W.rank_act]
        rfl
    _ = val ((entropyFiltration W E).step a) * val (y.step b) := by
        rw [key, ← hF, ← hstepImpl, ← hstepImpl, W.rank_act, W.rank_act]
        exact mul_comm _ _

end Model

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)

namespace PrimeDigitModel

variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod p} {e : MixedSampleSpace → ZMod p}
  {γ γ' : ℝ → ℝ≥0}

theorem isFiniteMeasureInProof : IsFiniteMeasure D.m := (PrimeDigitModel.isFiniteMeasureEqReal D).1

theorem icoEqZero : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := (PrimeDigitModel.isFiniteMeasureEqReal D).2.1

theorem indicatorIdentityIdentity_8 (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (he : IsUniformLocal e)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = γ' μ) : D.weightedFiltration γ e = D.weightedFiltration γ' e := by
  refine PrimeDigitModel.congr D hγ hγ' he ?_
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun μ hμ hmem => hμ (h μ hmem)) (PrimeDigitModel.isFiniteMeasureEqReal D).2.1

theorem indicatorIdentityIdentity_3 (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) {q n : ℕ} (hq : q = p ^ (2 * n)) :
    D.weightedFiltration (γ ∘ aevalIdentity_12 p √q) e = D.weightedFiltration γ e := by
  have oneLeExpExp : √(q : ℝ) = (p : ℝ) ^ n := by
    rw [hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  rw [oneLeExpExp]
  have hpos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  exact D.indicatorIdentityIdentity_8 (IsBoundedWeight.aevalIdentity_12 hγ hpos) hγ he fun μ hμ => by
    simp only [Function.comp_apply, aevalIdentityIdentity_21 n hμ]

theorem distEqSubmodule (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') (he : IsUniformLocal e) :
    dist (D.weightedFiltration γ e) (D.weightedFiltration γ' e) ^ 2 = ∫ μ, (γ μ - γ' μ : ℝ) ^ 2 ∂D.m := by
  have hm := PrimeDigitModel.isFiniteMeasureEqReal D
  have : IsFiniteMeasure D.m := hm.1
  have i1Impl := DisjointLeftFactTheory.integrableGtGaussianReal hm.2.1 hγ hγ
  have i2Impl := DisjointLeftFactTheory.integrableGtGaussianReal hm.2.1 hγ' hγ'
  have i3Impl := DisjointLeftFactTheory.integrableGtGaussianReal hm.2.1 hγ hγ'
  rw [RadialMetricAction.integrableOnEqIoi, ← RadialMetricAction.matrixEqPow, ← RadialMetricAction.matrixEqPow, PrimeDigitModel.lowIdentity D hγ hγ he,
    PrimeDigitModel.lowIdentity D hγ' hγ' he, PrimeDigitModel.lowIdentity D hγ hγ' he, ← integral_add i1Impl i2Impl,
    ← integral_const_mul, ← integral_sub]
  · congr 1; funext μ; ring
  · exact i1Impl.add i2Impl
  · exact i3Impl.const_mul 2

def boundedDegreeMembership (γ : σ → ℝ → ℝ≥0) (E : σ → MixedSampleSpace → ZMod p) : W.M.F :=
  boxSum Finset.univ fun α => D.weightedFiltration (γ α) (E α)

omit [W.IsDense] in
theorem submoduleMatrixGtIndicatorIdentity (hγ : IsBoundedWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) (α : σ) :
    IsFixedByStabilizer (fun ω α => E α ω) (D.weightedFiltration γ (E α)) :=
  IsFixedByStabilizer.mono (Eqv.aevalEqU (D.eqv γ hγ) (IsUniformLocal.ackMembership hE α)) fun _ _ hω => congrFun hω α

omit [W.IsDense] in
theorem submoduleMatrixGt_3 {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedWeight p (γ α)) (hE : IsUniformLocal fun ω α => E α ω) :
    IsFixedByStabilizer (fun ω α => E α ω) (D.boundedDegreeMembership γ E) := fun g hg => by
  unfold PrimeDigitModel.boundedDegreeMembership; rw [spanIdentity_2]
  exact congrArg _ (funext fun α => D.submoduleMatrixGtIndicatorIdentity (hγ α) hE α g hg)

omit [W.IsDense] in
theorem locIdentity_13 (g : mixedRenamingGroup) {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, IsBoundedWeight p (γ α))
    (hE : IsUniformLocal fun ω α => E α ω) : g • D.boundedDegreeMembership γ E = D.boundedDegreeMembership γ fun α => moveVar g (E α) := by
  unfold PrimeDigitModel.boundedDegreeMembership; rw [spanIdentity_2]
  exact congrArg _ (funext fun α => D.eqv (γ α) (hγ α) g (E α) (IsUniformLocal.ackMembership hE α))

theorem matrixEqZero_20 (hγ : IsBoundedWeight p γ) (hE : IsUniformLocal fun ω α => E α ω) {a : σ} {τ : Type} {i : τ → σ}
    (hi : ∀ t, i t ≠ a) {y : W.M.F} (hy : IsFixedByStabilizer (fun ω t => E (i t) ω) y) :
    conePairing (D.weightedFiltration γ (E a)) y = 0 :=
  matrixEqZero_3 (IsUniformLocal.indepGt_4 hE hi) ((PrimeDigitModel.eqvRefl D hγ).isCentered _ (IsUniformLocal.ackMembership hE a))
    (Eqv.aevalEqU (D.eqv γ hγ) (IsUniformLocal.ackMembership hE a)) hy

theorem isFiniteMeasureGtIndicatorIdentity (hE : IsUniformLocal fun ω α => E α ω) {J : Type} [Fintype J] (a : J → σ)
    (γ : J → ℝ → ℝ≥0) (hγ : ∀ j, IsBoundedWeight p (γ j)) :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (Φ : L2Filtration.Flat (W.M.Sub Unit) ν),
      ∀ j, Φ.Rep (fun ω => ω j) (D.weightedFiltration (γ j) (E (a j))) := by
  obtain ⟨E', hEImpl⟩ := zModGt_7 p ((α : σ) × Fin ((fun _ : σ => 1) α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', hc, hx⟩ :=
    PrimeDigitModel.existsSubalgebraAlgebraicIndependent D (fun _ => 1) (fun _ => Nat.one_pos) hE hEImpl
  have hc' : L2Filtration.TopComapBoundConstData (fun j => x (a j, ⟨γ j, hγ j⟩)) fun j => x' (a j, ⟨γ j, hγ j⟩) :=
    ⟨fun _ => hc.topInProof _, fun _ _ => hc.comapBound _ _⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := L2Filtration.TopComapBoundConstData.isFiniteMeasureGtIndicatorIdentity (topComapBoundGt φ hφ hc')
  exact ⟨ν, hν, Φ, fun j => (hx (a j) ⟨γ j, hγ j⟩).1 ▸ hΦ j⟩

private theorem matrixNonneg_33 {γ : ℝ → ℝ≥0} {e : MixedSampleSpace → ZMod p} (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e)
    {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) {u : W.M.F} (hu : IsFixedByStabilizer Z u) : 0 ≤ conePairing (D.weightedFiltration γ e) u :=
  matrixNonneg (PrimeDigitModel.eqvRefl D hγ) (PrimeDigitModel.le D hγ hγ fun _ _ => le_rfl) he
    (IsFixedByStabilizer.impMono hu hZImpl)

omit [W.IsDense] in
private theorem submoduleMatrixStep_2 {Δ : Type} {Z : MixedSampleSpace → Δ} {y : W.M.F} (hy : IsFixedByStabilizer Z y) (a : ℝ) :
    IsFixedByStabilizer Z (L2Filtration.ofLatticeElement (y.step a) : W.M.F) := by
  simpa using (IsFixedByStabilizer.submoduleMatrixStep hy hy a a).1

private theorem matrixEqZero_102 {γ : ℝ → ℝ≥0} {e : MixedSampleSpace → ZMod p} (hγ : IsBoundedWeight p γ)
    (he : IsUniformLocal e) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) {y : W.M.F} (hy : IsFixedByStabilizer Z y)
    (h0 : conePairing (D.weightedFiltration γ e) y = 0) (a : ℝ) : conePairing (L2Filtration.ofLatticeElement (y.step a) : W.M.F) (D.weightedFiltration γ e) = 0 :=
  L2Filtration.matrixEqZero_44 (IsPolarToInvariants.eNNRealLeBall ((PrimeDigitModel.eqvRefl D hγ).isCentered e he))
    (fun b => by rw [RadialMetricAction.matrixIdentity]; exact matrixNonneg_33 D hγ he hZImpl (submoduleMatrixStep_2 hy b))
    (by rw [RadialMetricAction.matrixIdentity]; exact h0) a

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : L2Filtration.Flat (W.M.Sub Unit) ν}

theorem integralEqZero (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    {y z : W.M.F} (xEqZero : IsFixedByStabilizer Z y) (subringInProof_8 : IsFixedByStabilizer Z z) (matrixIndicatorIdentity : conePairing (D.weightedFiltration γ e) y = 0)
    (aevalMembership : conePairing (D.weightedFiltration γ e) z = 0) {f g h : Ω → ℝ} (submatrixInProof : Φ.Rep f (D.weightedFiltration γ e)) (ry : Φ.Rep g y)
    (algebraMapEqSingle : Φ.Rep h z) {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (int : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have hfix := IsFixedByStabilizer.submoduleMatrixStep xEqZero subringInProof_8
  exact L2Filtration.Flat.integralEqZero submatrixInProof ry algebraMapEqSingle
    (fun a b => by rw [RadialMetricAction.matrixIdentity]; exact matrixNonneg_33 D hγ he hZImpl (hfix a b).1)
    (fun a b => by rw [RadialMetricAction.matrixIdentity]; exact matrixNonneg_33 D hγ he hZImpl (hfix a b).2)
    (matrixEqZero_102 D hγ he hZImpl xEqZero matrixIndicatorIdentity) (matrixEqZero_102 D hγ he hZImpl subringInProof_8 aevalMembership) hF int

theorem indicatorIdentityIdentity_4 (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    {y z : W.M.F} (xEqZero : IsFixedByStabilizer Z y) (subringInProof_8 : IsFixedByStabilizer Z z) (matrixIndicatorIdentity : conePairing (D.weightedFiltration γ e) y = 0)
    (aevalMembership : conePairing (D.weightedFiltration γ e) z = 0) {f g h : Ω → ℝ} (submatrixInProof : Φ.Rep f (D.weightedFiltration γ e)) (ry : Φ.Rep g y)
    (algebraMapEqSingle : Φ.Rep h z) (a : ℝ) :
    L2Filtration.univIci (D.weightedFiltration γ e ⊞₂ y) z a = L2Filtration.univIci (D.weightedFiltration γ e) z a + L2Filtration.univIci y z a := by
  refine L2Filtration.Flat.indicatorIdentityIdentity_4 submatrixInProof ry algebraMapEqSingle a ?_
  have hA : MeasurableSet (h ⁻¹' Set.Ici a) := Φ.measurableGtENNReal algebraMapEqSingle measurableSet_Ici
  have hfunImpl : (h ⁻¹' Set.Ici a).indicator (fun ω => f ω * g ω) =
      fun ω => f ω * (if a ≤ h ω then g ω else 0) := by
    funext ω; by_cases hω : a ≤ h ω <;> simp [hω]
  rw [← integral_indicator hA, hfunImpl]
  exact D.integralEqZero hγ he hZImpl xEqZero subringInProof_8 matrixIndicatorIdentity aevalMembership submatrixInProof ry algebraMapEqSingle
    (F := fun q => if a ≤ q.2 then q.1 else 0)
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_fst
      measurable_const) (hfunImpl ▸ ((Φ.memLp submatrixInProof).integrable_mul (Φ.memLp ry)).indicator hA)

theorem integrableGtIndicatorIdentity (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) (n : ℕ) :
    Integrable (fun t => |t| ^ n) (D.weightedFiltration γ e).rankMeasure := by
  obtain ⟨ρ, hle⟩ := hγ.computableGtFactorial
  have hγ' : IsBoundedWeight p (fun μ => ρ - γ μ) := (IsBoundedWeight.const ρ).intermediateFieldGt hγ.1
  have honeImpl : IsBoundedWeight p (1 : ℝ → NNReal) := IsBoundedWeight.const 1
  have prodMulDistribHprod : RadialMetricAction.box (D.weightedFiltration γ e) (D.weightedFiltration (fun μ => ρ - γ μ) e) = ρ • entropyFiltration W e := by
    rw [← PrimeDigitModel.add D hγ hγ' he,
      D.indicatorIdentityIdentity_8 (hγ.add hγ') (honeImpl.smul ρ) he
        (fun μ hμ => by simp [add_tsub_cancel_of_le (hle μ hμ)]),
      PrimeDigitModel.smul D honeImpl he, D.one e he]
  have hfix : IsFixedByStabilizer e (D.weightedFiltration γ e) := fun g hg => by rw [D.eqv γ hγ g e he, hg]
  have hcoImpl := L2Filtration.maxBound_4 (x := D.weightedFiltration γ e) (y := D.weightedFiltration (fun μ => ρ - γ μ) e)
    (fun a => by rw [RadialMetricAction.matrixIdentity]; exact matrixNonneg_33 D hγ' he he.1 (submoduleMatrixStep_2 hfix a))
  rw [prodMulDistribHprod] at hcoImpl
  have hPowEqMatrix := rankMeasure_entropyFiltration_eq_gaussian (W := W) he.1
  have hENNRealGt : ArithmeticProofFramework.totalRank (W.M.Sub Unit) = 1 := by rw [← L2Filtration.rankMeasure_univ (entropyFiltration W e), hPowEqMatrix]; simp
  have hIsProbabilityMeasureEqUnfold : ∀ x : W.M.F, IsProbabilityMeasure x.rankMeasure := fun x =>
    isProbabilityMeasure_iff_real.2 (by rw [L2Filtration.rankMeasure_univ, hENNRealGt])
  have spanUniv_33 : ∀ x : W.M.F, IsPolarToInvariants x → ∫ t, t ∂x.rankMeasure = 0 := fun x hx => IsPolarToInvariants.eNNRealLeBall hx
  refine integrableGtPow_2 (μ := (D.weightedFiltration γ e).rankMeasure) (μ' := (ρ • entropyFiltration W e).rankMeasure) ?_ ?_ ?_
    hcoImpl n
  · exact (integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable).2
      (L2Filtration.integrableGt_2 _ _)
  · intro s
    rw [L2Filtration.mulIdentity_105, hPowEqMatrix, integrable_map_measure (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def, mul_assoc] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := (H e).toNNReal) (s * ρ)
  · rw [spanUniv_33 _ ((PrimeDigitModel.eqvRefl D hγ).isCentered e he), spanUniv_33 _ (IsPolarToInvariants.smul (matrixCondition he.1) ρ)]

omit [IsFiniteMeasure ν] in
theorem submatrixFlat (hγ : IsBoundedWeight p γ) (he : IsUniformLocal e) {f : Ω → ℝ} (submatrixInProof : Φ.Rep f (D.weightedFiltration γ e)) :
    MeasureMeasurableIntIsFiniteData ν f :=
  ⟨Φ.measurableGtENNReal submatrixInProof, fun n => (L2Filtration.Flat.integrableIff submatrixInProof (F := fun t => |t| ^ n)
    (by fun_prop)).1 (D.integrableGtIndicatorIdentity hγ he n)⟩

end PrimeDigitModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
