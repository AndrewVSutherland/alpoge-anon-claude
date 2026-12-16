module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
import P.Framework.PointHyperplaneModels.SpectralRepresentations.Shift
import P.Framework.PointHyperplaneModels.SpectralRepresentations.Isomorphic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

def BoundedWeight {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace BoundedWeight
variable {p : ℕ}
private theorem isBoundedAtImInftyGtModularForm {f : ℝ → ℝ≥0} (C : ℝ≥0) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ C) :
    BddAbove (f '' Set.Ico 1 p) := ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ⟩
private theorem bound (γ : BoundedWeight (p := p)) : ∃ C, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ C :=
  γ.2.2.imp fun _ hC μ hμ => hC ⟨μ, hμ, rfl⟩
theorem measurableGtBddAbove (c : ℝ≥0) :
    Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, isBoundedAtImInftyGtModularForm c fun _ _ => le_rfl⟩
def const (c : ℝ≥0) : BoundedWeight (p := p) := ⟨fun _ => c, measurableGtBddAbove c⟩
theorem measurableBddAbove_2 (γ γ' : BoundedWeight (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  obtain ⟨C', hC'⟩ := bound γ'
  exact ⟨γ.2.1.add γ'.2.1, isBoundedAtImInftyGtModularForm (C + C') fun μ hμ => add_le_add (hC μ hμ) (hC' μ hμ)⟩
def add (γ γ' : BoundedWeight (p := p)) : BoundedWeight (p := p) := ⟨_, measurableBddAbove_2 γ γ'⟩
theorem measurableBddAbove (c : ℝ≥0) (γ : BoundedWeight (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.const_mul c, isBoundedAtImInftyGtModularForm (c * C) fun μ hμ =>
    mul_le_mul_of_nonneg_left (hC μ hμ) (by positivity)⟩
def smul (c : ℝ≥0) (γ : BoundedWeight (p := p)) : BoundedWeight (p := p) := ⟨_, measurableBddAbove c γ⟩
theorem measurableBddAbove_3 (γ γ' : BoundedWeight (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.sub γ'.2.1, isBoundedAtImInftyGtModularForm C fun μ hμ => tsub_le_self.trans (hC μ hμ)⟩
def logbPrime (γ γ' : BoundedWeight (p := p)) : BoundedWeight (p := p) := ⟨_, measurableBddAbove_3 γ γ'⟩
def logbPrime_2 (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem measurableLogbPrime [Fact p.Prime] (γ : BoundedWeight (p := p)) :
    Measurable (fun μ => (logbPrime_2 p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (logbPrime_2 p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  have hγ := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, isBoundedAtImInftyGtModularForm (p * C) fun μ hμ => Real.toNNReal_le_iff_le_coe.2 ?_⟩
  · unfold logbPrime_2 Real.logb
    exact Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (by fun_prop)
  unfold logbPrime_2
  split_ifs with h0
  · positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := (RpowLtRpowOfExponentLtRpowLogbTheory.zModIff (μ := μ) hp ((NNReal.coe_nonneg _).lt_of_ne' h0) (by linarith [hμ.1])).2
  push_cast
  exact h.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC μ hμ) (by positivity))
def primeLogbPrime [Fact p.Prime] (γ : BoundedWeight (p := p)) : BoundedWeight (p := p) := ⟨_, measurableLogbPrime γ⟩
def logbPrimeSmul [Fact p.Prime] (γ : BoundedWeight (p := p)) : BoundedWeight (p := p) := γ.primeLogbPrime.logbPrime (γ.smul ((p + 1) / 2))
def smulLogbPrime [Fact p.Prime] (γ : BoundedWeight (p := p)) : BoundedWeight (p := p) := (γ.smul ((p + 1) / 2)).logbPrime γ.primeLogbPrime
def measureLogbPrime (γ : BoundedWeight (p := p)) (m : Measure ℝ) : ℝ :=
  ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - logbPrime_2 p (γ.1 μ) μ) ^ 2 ∂m
end BoundedWeight
def LogbPrimePrimeCondition (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | BoundedWeight.logbPrime_2 p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
structure SpectralRepresentation (X : PointHyperplaneModel a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  ofWeight : BoundedWeight (p := p) → PointHyperplaneModel a
  add : ∀ γ γ' bsInProof_2 : BoundedWeight, (∀ μ, bsInProof_2.1 μ = γ.1 μ + γ'.1 μ) → (ofWeight γ).IsBoxSum (ofWeight γ') (ofWeight bsInProof_2)
  smul : ∀ (c : ℝ≥0) (γ γ' : BoundedWeight), (∀ μ, γ'.1 μ = c * γ.1 μ) → (ofWeight γ').Eqv (c • ofWeight γ)
  pairing_ofWeight_eq_integral : ∀ γ γ', (ofWeight γ).pairing (ofWeight γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (ofWeight (.const 1)).Eqv X
  isStarExtremal_indicator : ∀ (I : Set ℝ) (γ : BoundedWeight), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) →
    (ofWeight γ).IsStarExtremal
namespace SpectralRepresentation
open PointHyperplaneModel CompatPerfectRingTheory
variable {X : PointHyperplaneModel a} (B : SpectralRepresentation X)
theorem topBoxCondition (γ γ') : Compatible (B.ofWeight γ) (B.ofWeight γ') := (B.add γ γ' (.add γ γ') fun _ => rfl).1
theorem constEqv (l : ℝ≥0) : (B.ofWeight (.const l)).Eqv (l • X) :=
  eqvE (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (eqvSmul B.one l)
theorem aevalMemAdjoin_2 : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := ae_iff.2 B.supp
theorem integralIdentity_9 {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.aevalMemAdjoin_2.mono h)
theorem memLpInProof_2 (γ : BoundedWeight (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.aevalMemAdjoin_2.mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
theorem integrableGtGaussianReal (γ γ' : BoundedWeight (p := p)) :
    Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.memLpInProof_2 γ).integrable_mul (B.memLpInProof_2 γ')
theorem constMul (s t : ℝ) (γ γ' : BoundedWeight (p := p)) :
    ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * pairing (B.ofWeight γ) (B.ofWeight γ) + t ^ 2 * pairing (B.ofWeight γ') (B.ofWeight γ') -
      2 * s * t * pairing (B.ofWeight γ) (B.ofWeight γ') := by
  have i := fun γ γ' => (B.integrableGtGaussianReal γ γ').const_mul
  simp only [B.pairing_ofWeight_eq_integral, ← integral_const_mul]
  rw [← integral_add (i _ _ _) (i _ _ _), ← integral_sub _ (i _ _ _)]
  · congr 1 with μ
    ring
  exact (i _ _ _).add (i _ _ _)
theorem sSupIdentity (γ γ' : BoundedWeight (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    pairing (B.ofWeight γ) (B.ofWeight γ) + pairing (B.ofWeight γ') (B.ofWeight γ') - 2 * pairing (B.ofWeight γ) (B.ofWeight γ') := by
  simpa using B.constMul 1 1 γ γ'
theorem distEqSubmodule (γ γ') :
    dist ((B.ofWeight γ).f 0) ((B.ofWeight γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.ofWeight γ).h 0) ((B.ofWeight γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [distIdentity_48 (B.topBoxCondition γ γ'), and_self, distEqAdd, B.sSupIdentity]
theorem eqvInProof_24 {γ γ' : BoundedWeight} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.ofWeight γ) (B.ofWeight γ') := by
  refine eqvInProof_16 (B.topBoxCondition γ γ') (le_of_eq ?_)
  rw [← B.sSupIdentity]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem boxCondition_5 {γ γ' bsInProof_2 : BoundedWeight} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, bsInProof_2.1 μ = γ.1 μ + γ'.1 μ) :
    IsBoxSum (B.ofWeight γ) (B.ofWeight γ') (B.ofWeight bsInProof_2) :=
  boxCondition_2 (B.add γ γ' (.add γ γ') fun _ => rfl) (eqvInProof_2 _) (eqvInProof_2 _)
    (B.eqvInProof_24 (B.aevalMemAdjoin_2.mono fun μ hμ => (h μ hμ).symm))
theorem eqvInProof_26 {c : ℝ≥0} {γ γ' : BoundedWeight} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.ofWeight γ') (c • B.ofWeight γ) :=
  eqvE (B.eqvInProof_24 (γ' := γ.smul c) (B.aevalMemAdjoin_2.mono h)) (B.smul c γ _ fun _ => rfl)
theorem logbPrimeBoxCondition {γ γ' : BoundedWeight} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) :
    Le (B.ofWeight γ) (B.ofWeight γ') :=
  ⟨B.ofWeight (γ'.logbPrime γ), B.boxCondition_5 fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def subMembership (γ γ' : BoundedWeight (p := p)) (i : ℕ) : M.F := (B.ofWeight γ).f i ⊞₂ (B.ofWeight γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem matrixEqZero_53 {A C : PointHyperplaneModel a} (h : Compatible A C) (i : ℕ) :
    conePairing (A.f i) (C.h i) = -pairing A C := by rw [h.matrixEqIntegral_2 (eventuallyGtAtTopMono i) (valueNeZero_3 i)]; simp
theorem subMembership_7 (γ γ' i) : L2Filtration.IsOpposite (B.subMembership γ γ' i) (B.subMembership γ' γ i) := by
  have c := B.topBoxCondition γ γ'
  have o := fun γ => (B.ofWeight γ).valueEqZero_32 (eventuallyGtAtTopMono i) (d := e p i) (by simp)
  rw [subMembership, subMembership, boxMidIdentityEq ((B.ofWeight γ').f i)]
  have k := c.impTopSmulEq (d := e p i) (eventuallyGtAtTopMono i) (by simp) (valueNeZero_3 i) (.inr ⟨1, by simp⟩)
  have k' := c.impTopLeftNeZeroOfSmul (d := e p i) (eventuallyGtAtTopMono i) (by simp) (eventuallyGtAtTopMono i) (.inr ⟨1, by simp⟩)
  exact (matrixIdentityHnEq (o γ').symm (o γ) ((o γ').symm.iffStepAddComm.1 k.symm)
    ((o γ').symm.iffStepAddComm.1 k'.symm)).1
theorem subMembershipEqIntegral (γ γ' i) : radius (B.subMembership γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  have hf : radius ((B.ofWeight γ).f i) = _ := (B.ofWeight γ).powIdentity_12 (valueNeZero_3 i)
  have hh : radius ((B.ofWeight γ').h i) = _ := (B.ofWeight γ').matrixEqMatrixEq (eventuallyGtAtTopMono i)
  rw [subMembership, powEqMatrix, hf, hh, matrixEqZero_53 (B.topBoxCondition γ γ'), ← tendstoGtAtTop_9, ← tendstoGtAtTop_9, B.sSupIdentity]
  ring
variable [IsAlgClosed K] (hM : M.mass = 1)
private def filterInProof_3 {b : Action (eventuallyFixingGL p) N} (Φ : PointHyperplaneModel a → PointHyperplaneModel b)
    (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, IsBoxSum A C D → IsBoxSum (Φ A) (Φ C) (Φ D))
    (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (genSumEq : ∀ {A C}, Compatible A C → pairing (Φ A) (Φ C) = pairing A C)
    (placeInProof : ∀ {A}, A.IsStarExtremal → (Φ A).IsStarExtremal) : SpectralRepresentation (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  ofWeight γ := Φ (B.ofWeight γ)
  add γ γ' bsInProof_2 h := sum (B.add γ γ' bsInProof_2 h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  pairing_ofWeight_eq_integral γ γ' := (genSumEq (B.topBoxCondition γ γ')).trans (B.pairing_ofWeight_eq_integral γ γ')
  one := eqv B.one
  isStarExtremal_indicator I γ h := placeInProof (B.isStarExtremal_indicator I γ h)
include hM in
theorem injectiveEqIsPushout (i : SubAppZModLeComapData a b) :
    ∃ B' : SpectralRepresentation (X.topNullCondition i), B'.m = B.m ∧ ∀ γ, B'.ofWeight γ = (B.ofWeight γ).topNullCondition i :=
  ⟨B.filterInProof_3 (·.topNullCondition i) (fun h => ⟨congrArg i.linearMapIff h.1, congrArg i.linearMapIff h.2⟩)
    (fun h => ⟨(iffSetoidMatrix i).2 h.1, (congrArg i.linearMapIff h.2.1).trans (coneIdentity _ _ _ _),
      (congrArg i.linearMapIff h.2.2).trans (coneIdentity _ _ _ _)⟩)
    (evalIdentityFinrankBoundEq_2 i) (fun _ => matrixIdentity_20 i.hom (i.logLeNatAbs Unit) _ _) (iffSetoidIffSetoidIdentity hM i).2,
    rfl, fun _ => rfl⟩
include hM in
theorem isIntegralDistinct_2 :
    ∃ B' : SpectralRepresentation X.evalIdentity_3, B'.m = B.m ∧ ∀ γ, B'.ofWeight γ = (B.ofWeight γ).evalIdentity_3 :=
  ⟨B.filterInProof_3 (·.evalIdentity_3) (fun h => ⟨by rw [evalIdentityIdentity, evalIdentityIdentity, h.2], by rw [evalIdentityIdentity_3, evalIdentityIdentity_3, h.1]⟩)
    (fun h => ⟨h.1.evalIdentity_3, by rw [evalIdentityIdentity, evalIdentityIdentity, evalIdentityIdentity, h.2.2],
      by rw [evalIdentityIdentity_3, evalIdentityIdentity_3, evalIdentityIdentity_3, h.2.1]⟩)
    evalIdentityIdentity_6 (fun {A C} h => by
      show conePairing (A.evalIdentity_3.f 0) (C.evalIdentity_3.f 0) = _
      rw [evalIdentityIdentity, evalIdentityIdentity]
      exact h.matrixEqIntegral_3 (eventuallyGtAtTopMono 0))
    (IsStarExtremal.evalIdentity_3 hM), rfl, fun _ => rfl⟩
include hM in
theorem subgroupEquivEqApp (ι) :
    ∃ B' : SpectralRepresentation (X.finrankBound ι), B'.m = B.m ∧ ∀ γ, B'.ofWeight γ = (B.ofWeight γ).finrankBound ι :=
  ⟨B.filterInProof_3 (·.finrankBound ι)
    (fun h => ⟨by rw [coeffIdentity_10, coeffIdentity_10]; exact h.F (valueNeZero_3 (ι 0)),
      by rw [finrankBoundIdentity_2, finrankBoundIdentity_2]; exact h.H (eventuallyGtAtTopMono (ι 0))⟩)
    (fun h => ⟨h.1.finrankBound ι, by rw [coeffIdentity_10, coeffIdentity_10, coeffIdentity_10]; exact h.F (valueNeZero_3 (ι 0)),
      by rw [finrankBoundIdentity_2, finrankBoundIdentity_2, finrankBoundIdentity_2]; exact h.H (eventuallyGtAtTopMono (ι 0))⟩)
    (fun c A => finrankBoundIdentity_4 c A ι)
    (fun {A C} h => by
      show conePairing ((A.finrankBound ι).f 0) ((C.finrankBound ι).f 0) = _
      rw [coeffIdentity_10, coeffIdentity_10]
      exact h.matrixEqIntegral (valueNeZero_3 (ι 0)))
    (IsStarExtremal.finrankBound hM · ι), rfl, fun _ => rfl⟩
def map (i : SubAppZModLeComapData a b) : SpectralRepresentation (X.topNullCondition i) := (B.injectiveEqIsPushout hM i).choose
def evalIdentity_3 : SpectralRepresentation X.evalIdentity_3 := (B.isIntegralDistinct_2 hM).choose
def finrankBound (ι : ℕ ↪ ℕ) : SpectralRepresentation (X.finrankBound ι) := (B.subgroupEquivEqApp hM ι).choose
@[simp] theorem evalIdentityEq (i : SubAppZModLeComapData a b) : (B.map hM i).m = B.m := (B.injectiveEqIsPushout hM i).choose_spec.1
@[simp] theorem evalIdentityFinrankBoundEq (i : SubAppZModLeComapData a b) (γ) : (B.map hM i).ofWeight γ = (B.ofWeight γ).topNullCondition i :=
  (B.injectiveEqIsPushout hM i).choose_spec.2 γ
@[simp] theorem evalIdentityIdentity_19 : (B.evalIdentity_3 hM).m = B.m := (B.isIntegralDistinct_2 hM).choose_spec.1
@[simp] theorem evalIdentityIdentity_9 (γ) : (B.evalIdentity_3 hM).ofWeight γ = (B.ofWeight γ).evalIdentity_3 :=
  (B.isIntegralDistinct_2 hM).choose_spec.2 γ
@[simp] theorem finrankBoundIdentity_5 (ι) : (B.finrankBound hM ι).m = B.m := (B.subgroupEquivEqApp hM ι).choose_spec.1
@[simp] theorem finrankBoundIdentity_3 (ι γ) : (B.finrankBound hM ι).ofWeight γ = (B.ofWeight γ).finrankBound ι :=
  (B.subgroupEquivEqApp hM ι).choose_spec.2 γ
end SpectralRepresentation
end ArithmeticProofFramework.ResidueGeometry
