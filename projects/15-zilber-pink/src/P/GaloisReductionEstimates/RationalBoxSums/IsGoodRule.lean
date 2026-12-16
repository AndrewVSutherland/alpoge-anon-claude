module

public import P.GaloisReductionEstimates.RationalBoxSums.SpanGtIndicatorIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (topInProof_3)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory (coneGen)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
export _root_.ArithmeticProofFramework.ResidueGeometry.Indep (mvPolynomialDvdAeval)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Indep
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight
export _root_.ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight (add)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Le
export _root_.ArithmeticProofFramework.ResidueGeometry.Le (trans)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Le
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (StepIntegrableCondition polynomialIffMatrixCondition distIdentity_3 distIdentity_2 matrixEqZero_3 IsAsymptotic)
export _root_.ArithmeticProofFramework.ResidueGeometry (IntegrableDoubleFactorialCondition addMonoidHomZMod polynomialIdentityZMod bijectiveGtZMod_2 aevalIdentity_5 submoduleMatrixIsClosed)
export _root_.ArithmeticProofFramework.ResidueGeometry (digitAt zModIdentity_27 zModIdentity_7 zModIdentity_5 zModIdentity_6 eqvSubmodule)
export _root_.ArithmeticProofFramework.ResidueGeometry (spanIdentity_2 down zModIdentity_20 addEqZMod zModEqPolynomialIdentity matrixNonneg)
export _root_.ArithmeticProofFramework.ResidueGeometry (isUnitIffZMod isUnitPolynomialIdentity leAntisymmLeOfLeOfEq matrixInProof_107 leAntisymmTransEq_2 powLeMatrix)
export _root_.ArithmeticProofFramework.ResidueGeometry (lowDigits polynomialIdentityIdentity_2 polynomialIdentityIdentity polynomialIdentityIdentity_5 polynomialIdentityEqX polynomialIdentityEqMul)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition (existsMvPolynomialAeval)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.RenamingDisjointCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsAsymptotic
export _root_.ArithmeticProofFramework.ResidueGeometry.IsAsymptotic (topInProof_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsAsymptotic
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p}

abbrev PrimePowerFiltrationRule (W : ResidueGaussianGeometry p) (j : ℕ) : Type := (MixedSampleSpace → ZMod (p ^ j)) → W.M.F
def truncEntropySum (W : ResidueGaussianGeometry p) (j : ℕ) : PrimePowerFiltrationRule W j := fun E => boxSum (Finset.range j) fun i => entropyFiltration W (lowDigits p i ∘
    E)
def spanRange_15 (W : ResidueGaussianGeometry p) (j : ℕ) (B : FamElimInrDepNilData) : PrimePowerFiltrationRule W j := fun E =>
  boxSum (Finset.range j) fun i => entropyFiltration W (fun ω => (E ω).val / p ^ i) ⊞₂ B.existsCharZeroIsAlgClosed W
def digitFiltration (D : PrimeDigitModel W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : PrimePowerFiltrationRule W j := fun E =>
  boxSum (Finset.range j) fun i => D.weightedFiltration (γ i) (digitAt p i ∘ E)
abbrev PrimePowerFiltrationRule.up {j : ℕ} (n : ℕ) (x : PrimePowerFiltrationRule W j) : PrimePowerFiltrationRule W n := fun E => x (lowDigits p j ∘ E)
def lowDigitExtension {j : ℕ} (G : PrimePowerFiltrationRule W j) : PrimePowerFiltrationRule W (j + 1) := fun L => entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ G (down p j ∘ L)
variable (D : PrimeDigitModel W) (η l : ℝ)
def windowDigitFiltration (j : ℕ) : PrimePowerFiltrationRule W j := digitFiltration D j fun _ => windowIndicator η l
def offWindowDigitFiltration (j : ℕ) : PrimePowerFiltrationRule W j := digitFiltration D j fun _ => 1 - windowIndicator η l
def offWindowHighDigits (j : ℕ) : PrimePowerFiltrationRule W (j + 1) := fun L => offWindowDigitFiltration D η l j (down p j ∘ L)
def liftDigitWeight (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • windowIndicator η l else 0) + (if i = 0 then γ * (1 - windowIndicator η l) else 0) + if i = j then γ
      * windowIndicator η l else 0
def liftDigitFiltration (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : PrimePowerFiltrationRule W (j + 1) := digitFiltration D (j + 1) (liftDigitWeight η l j ϱ γ)

structure IsGoodRule (j : ℕ) (G : PrimePowerFiltrationRule W j) : Prop where
  isCenteredEquivariant : IsCenteredEquivariant G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, IsUniformLocal E → G (fun ω => β * E ω) = G E
  flat : Le G G
  isAsymptotic_digitFiltration : ∀ E, IsUniformLocal E → IsAsymptotic (truncEntropySum W j E) (G E) (windowDigitFiltration D η l j E)
  mass : ∀ E, IsUniformLocal E → conePairing (entropyFiltration W E) (G E) = j * windowMass η
  le_lowDigitExtension : Le (G.up (j + 1)) (lowDigitExtension G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open IndepIsDenseTheory
private theorem rangeIdentity_30 {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_mono (Finset.mem_range.1 h).le
private theorem submoduleMatrixGtIndicatorIdentity {j i : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight p γ) : IsFixedByStabilizer (digitAt p i ∘ E) (D.weightedFiltration γ (digitAt p i ∘ E)) :=
  (D.eqv γ hγ).aevalEqU (zMod_17 hE hi)
private theorem submoduleMatrixMatrix {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : IsFixedByStabilizer E (truncEntropySum W j E) :=
  (submoduleMatrixIsClosed E).1.spanInProof fun i _ ↦ (submoduleMatrix_3 (hE.1.comp _)).mono fun _ _ e ↦ congrArg (lowDigits p i) e
theorem matrixSpanRange {j : ℕ} {B : FamElimInrDepNilData} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hB : B.Is E) :
    L2Filtration.IsOpposite (truncEntropySum W j E) (spanRange_15 W j B E) ∧ (IsPolarToInvariants (truncEntropySum W j E) ∧ IsFixedByStabilizer E (truncEntropySum W j E)) ∧
      (IsPolarToInvariants (spanRange_15 W j B E) ∧ B.subringInProof_3 (spanRange_15 W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, IsBoundedWeight p (γ i)) → L2Filtration.PairingsCancelOnSteps (truncEntropySum W j E) (spanRange_15 W j B E) (digitFiltration D j
          γ E)) ∧
      ∀ y, B.subalgebraMvPolynomial W y → L2Filtration.PairingsCancelOnSteps (truncEntropySum W j E) (spanRange_15 W j B E) y := by
  have grImpl := fun i (hi : i ∈ Finset.range j) ↦ matrixConditionSubmoduleMatrix_4 (W := W) hE hB (rangeIdentity_30 hi)
    (polynomialIdentityEqZMod_2 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.existsCharZeroIsAlgClosed W) (powEqZMod (Finset.mem_range.1
        hi).le))
  have pc := fun i hi ↦ evalIffSmul_6 (grImpl i hi).1
  have pm := fun i hi s (hs : s ⊆ Finset.range j) ↦ zModMembership_3 hE (pc i hi)
    (fun k hk ↦ (grImpl i hi).2.2.2.1 k hk _ (submoduleMatrix_3 (hE.1.comp (digitAt p k)))) hs
  obtain ⟨o, toExtInProof, hDerivInProof, bp⟩ := spanMatrixCondition (Finset.range j) (fun i hi ↦ (grImpl i hi).1)
    (fun i hi l hl ↦ ⟨by rw [polynomialIdentityEqZMod_2 (Finset.mem_range.1 hl).le]; exact pm i hi _ (rangeIdentity_30 hl),
      (pc i hi).box _
        (by rw [powEqZMod (Finset.mem_range.1 hl).le]; exact pm i hi _ Finset.sdiff_subset) _
        (grImpl i hi).2.2.2.2.1⟩)
    (fun i hi ↦ (grImpl i hi).2.1) fun i hi ↦ (grImpl i hi).2.2.1
  refine ⟨o, ⟨toExtInProof, submoduleMatrixMatrix hE⟩, ⟨hDerivInProof, (subringIsClosed B).1.spanInProof fun i _ ↦ (subringIsClosed B).1.box _
    (((submoduleMatrix_3 (hE.1.comp fun x : ZMod (p ^ j) ↦ x.val / p ^ i)).mono fun _ _ e ↦
        by simp [e]).on
      hB.ge) _ B.subringTop.2⟩, fun γ hγ ↦ (L2Filtration.IsOpposite.sEqStep o _).2 (bp _ fun i hi ↦ (pc i hi).spanInProof
          fun k hk ↦
    (grImpl i hi).2.2.2.1 k (Finset.mem_range.1 hk) _ (submoduleMatrixGtIndicatorIdentity hE (Finset.mem_range.1 hk) (hγ k))),
    fun y hy ↦ (L2Filtration.IsOpposite.sEqStep o _).2 (bp _ fun i hi ↦ (grImpl i hi).2.2.2.2.2 y hy)⟩
theorem eqvMatrix (j : ℕ) : Eqv (truncEntropySum W j) := by
  intro g E hE
  simp only [truncEntropySum, spanIdentity_2]
  exact spanIdentity fun i _ ↦ locIdentity g (hE.1.comp _)
private theorem indepInProof_10 {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    IsUniformLocal (digitAt p 0 ∘ L) ∧ IsUniformLocal (down p j ∘ L) ∧ Indep (digitAt p 0 ∘ L) (down p j ∘ L) :=
  indepIff.1 (equivOfBijective hL (bijectiveGtZMod_2 j))
omit [W.IsDense] in
private theorem polynomialIdentityEqZMod_5 {i j : ℕ} (hi : i ≤ j) (L : MixedSampleSpace → ZMod (p ^ (j + 1))) :
    entropyFiltration W (lowDigits p i ∘ down p j ∘ L) = entropyFiltration W (zMod_30 p (Finset.Ico 1 (i + 1)) L) := by
  refine leAntisymmSetoidBoundEq (zMod_46 fun ω ω' h ↦ (polynomialIdentityIffZMod hi).2 fun l hl ↦ by
    simpa [zModIdentity_27] using h (l + 1) (by simp; omega)) (zModIdentity_40.2 fun ω ω' h k hk ↦ ?_)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by simp at hk; omega⟩
  simpa [zModIdentity_27] using (polynomialIdentityIffZMod hi).1 h l (by simp at hk; omega)
omit [W.IsDense] in
private theorem polynomialIdentityEqZMod_4 {i j : ℕ} (hi : i ≤ j) {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    entropyFiltration W (lowDigits p (i + 1) ∘ L) = entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ entropyFiltration W (lowDigits p i ∘ down p j ∘ L) := by
  rw [polynomialIdentityEqZMod_5 hi, polynomialIdentityEqZMod_2 (by omega : i + 1 ≤ j + 1), ← zModIdentity_75 (s := Finset.Ico
      1 (i + 1)) hL
    (by simp) fun x ↦ by simp; omega, show Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1))
        by ext; simp; omega]
omit [W.IsDense] in
private theorem zModIdentity_30 {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    entropyFiltration W L = entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ entropyFiltration W (down p j ∘ L) := by
  simpa [polynomialIdentityEqX, Function.comp_def] using polynomialIdentityEqZMod_4 le_rfl hL
theorem matrixEqZMod_2 {j : ℕ} {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    truncEntropySum W (j + 1) L = (j : ℝ≥0) • entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ truncEntropySum W j (down p j ∘ L) ∧
    truncEntropySum W (j + 1) L = truncEntropySum W j (lowDigits p j ∘ L) ⊞₂ entropyFiltration W (lowDigits p j ∘ L) := by
  obtain ⟨𝒦, spanInProof_19, hd⟩ := zModStrictBound (W := W) hL
  have m := fun s (hs : s ⊆ Finset.range (j + 1)) ↦ zModMembership_3 hL (coneGen spanInProof_19) hd hs
  have hr : ∀ i ≤ j + 1, entropyFiltration W (lowDigits p i ∘ L) ∈ 𝒦 := fun i hi ↦ by
    rw [polynomialIdentityEqZMod_2 hi]; exact m _ fun x ↦ by simp; omega
  unfold truncEntropySum
  refine ⟨?_, ?_⟩
  · rw [spanIdentity_25 spanInProof_19 fun i hi ↦ hr i hi.le, polynomialIdentityEqZMod_2 (Nat.zero_le _), Finset.range_zero,
      zModEqZero_4, xIdentity, spanIdentity fun i hi ↦ polynomialIdentityEqZMod_4 (Finset.mem_range.1 hi).le hL,
      spanIdentity_5 spanInProof_19 (fun _ _ ↦ hd 0 (by omega)) fun i hi ↦ by
        rw [polynomialIdentityEqZMod_5 (Finset.mem_range.1 hi).le]; exact m _ fun x ↦ by simp at hi ⊢; omega,
      spanEqCard spanInProof_19 (hd 0 (by omega)), Finset.card_range]
  · rw [spanIdentity_22 spanInProof_19 fun i hi ↦ hr i hi.le]
    exact congrArg (· ⊞₂ _) (spanIdentity fun i hi ↦ congrArg (entropyFiltration W)
      (funext fun ω ↦ (polynomialIdentityIdentity_5 (Finset.mem_range.1 hi).le (Nat.le_succ j) (L ω)).symm))
private theorem indicatorIdentityMemMatrix (D : PrimeDigitModel W) {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ γ, IsBoundedWeight p γ → ∀ i < j, D.weightedFiltration γ (digitAt p i ∘ E) ∈ 𝒦) ∧ ∀ x
        ∈ 𝒦, IsPolarToInvariants x := by
  obtain ⟨𝒦, spanInProof_19, hb, hN, -⟩ := D.flat (σ := Fin j) (E := fun i ↦ digitAt p i ∘ E) (zModGt hE)
  exact ⟨𝒦, spanInProof_19, fun γ hγ i hi ↦ hb γ ⟨i, hi⟩ hγ, fun x hx ↦ (hN x hx).1⟩
theorem spanRange_5 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsBoundedWeight p (γ i)) : IsCenteredEquivariant (digitFiltration D j γ) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · simp only [digitFiltration, spanIdentity_2]
    exact spanIdentity fun i hi ↦ D.eqv _ (h i) g _ (zMod_17 hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, spanInProof_19, hb, hN⟩ := indicatorIdentityMemMatrix D hE
    exact hN _ ((IndepIsDenseTheory.coneGen spanInProof_19).spanInProof fun i hi ↦ hb _ (h i) i (Finset.mem_range.1 hi))
theorem spanRangeIdentity {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsBoundedWeight p (γ i)) (h' : ∀ i, IsBoundedWeight p (γ'
    i)) (c : ℝ≥0)
    {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : digitFiltration D j (γ + γ') E = digitFiltration D j γ E ⊞₂ digitFiltration D j γ'
        E ∧
      digitFiltration D j (c • γ) E = c • digitFiltration D j γ E ∧
      conePairing (digitFiltration D j γ E) (digitFiltration D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ)
               ∂D.m := by
  obtain ⟨𝒦, spanInProof_19, hb, -⟩ := indicatorIdentityMemMatrix D hE
  have m := fun {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) i (hi : i ∈ Finset.range j) ↦
    hb _ (hγ i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) ↦ zMod_17 hE (Finset.mem_range.1 hi)
  unfold digitFiltration
  refine ⟨(spanIdentity fun i hi ↦ D.add (h i) (h' i) (u i hi)).trans (spanIdentity_5 spanInProof_19 (m h) (m h')),
    (spanIdentity fun i hi ↦ D.smul (h i) (u i hi) c).trans (spanIdentity_3 _ _ _).symm, ?_⟩
  rw [matrixIdentity_40 spanInProof_19 ((coneGen spanInProof_19).spanInProof (m h)) (m h')]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [matrixIdentity, matrixIdentity_40 spanInProof_19 (m h' k hk) (m h), Finset.sum_eq_single k (fun i hi hik ↦
    matrixEqZero_3 (indepZMod_2 hE (Finset.mem_range.1 hk) (Finset.mem_range.1 hi) (Ne.symm hik))
      ((D.eqvRefl (h' k)).isCentered _ (u k hk)) (submoduleMatrixGtIndicatorIdentity hE (Finset.mem_range.1 hk) (h' k))
      (submoduleMatrixGtIndicatorIdentity hE (Finset.mem_range.1 hi) (h i))) (absurd hk), matrixIdentity]
  exact D.lowIdentity (h k) (h' k) (u k hk)
theorem spanRangeIdentity_2 {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) : digitFiltration D j (fun _ => 1) E = entropyFiltration W
    E := by
  obtain ⟨𝒦, spanInProof_19, hb, -⟩ := indicatorIdentityMemMatrix D hE
  have hd : ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦 := fun i hi ↦ D.one _ (zMod_17 hE hi) ▸ hb 1
      (IsBoundedWeight.const 1) i hi
  rw [zModIdentity_38, zModEqSpan_2 hE spanInProof_19 hd subset_rfl]
  exact spanIdentity fun i hi ↦ D.one _ (zMod_17 hE (Finset.mem_range.1 hi))
theorem spanRangeIdentity_5 {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) {E : MixedSampleSpace → ZMod
    (p ^ n)}
    (hE : IsUniformLocal E) : (digitFiltration D j γ).up n E = digitFiltration D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, spanInProof_19, hb, -⟩ := indicatorIdentityMemMatrix D hE
  unfold PrimePowerFiltrationRule.up digitFiltration
  rw [spanIdentity_44 spanInProof_19 h
    (fun i hi ↦ hb _ (by simp [hi, hγ i]) i (hi.trans_le h)) fun i hi hinImpl ↦ by
      simp [not_lt.2 hi, D.aevalIff (zMod_17 hE hinImpl)]]
  exact spanIdentity fun i hi ↦ by
    simp [Finset.mem_range.1 hi, Function.comp_def, zModIdentity_7 (Finset.mem_range.1 hi) h]
private theorem spanRangeEqIndicatorIdentity_2 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedWeight p (γ i)) {L : MixedSampleSpace → ZMod (p
    ^ (j + 1))}
    (hL : IsUniformLocal L) : digitFiltration D (j + 1) γ L =
      D.weightedFiltration (γ 0) (digitAt p 0 ∘ L) ⊞₂ digitFiltration D j (fun i => γ (i + 1)) (down p j ∘ L) := by
  obtain ⟨𝒦, spanInProof_19, hb, -⟩ := indicatorIdentityMemMatrix D hL
  refine (spanIdentity_25 spanInProof_19 fun i hi ↦ hb _ (hγ i) i hi).trans ?_
  congr 1
  refine spanIdentity fun i _ ↦ ?_
  congr 1
  exact funext fun ω ↦ (zModIdentity_27 i j (L ω)).symm
theorem matrixLow {j n : ℕ} (h : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) {x x' : W.M.F}
    (hx : IsFixedByStabilizer (lowDigits p j ∘ E) x) (hx' : IsFixedByStabilizer (lowDigits p j ∘ E) x') (hn : IsAsymptotic (truncEntropySum W j (lowDigits p j ∘ E)) x x')
        :
    IsAsymptotic (truncEntropySum W n E) x x' := by
  have key : ∀ m, j ≤ m → m ≤ n → IsAsymptotic (truncEntropySum W m (lowDigits p m ∘ E)) x x' := fun m hjm ↦ by
    induction m, hjm using Nat.le_induction with
    | base => exact fun _ => hn
    | succ m hjm ih =>
      intro hmn
      have hm := Nat.le_of_succ_le hmn
      obtain ⟨B', hB'⟩ := existsIndRangeIdentity (hE.comp (polynomialIdentityZMod hm))
      have isHomogeneousIdentity : IsDeterminedBy (lowDigits p j ∘ E) (lowDigits p m ∘ E) := fun ω ω' e ↦ by
        simpa [polynomialIdentityIdentity_5 hjm hm] using congrArg (lowDigits p j) e
      have k3 := FamElimInrDepNilData.topInProof_3 ((submoduleMatrixMatrix (W := W) (hE.comp (polynomialIdentityZMod hm))).on hB'.ge)
      rw [(matrixEqZMod_2 (hE.comp (polynomialIdentityZMod hmn))).2, show lowDigits p m ∘ lowDigits p (m + 1) ∘ E = lowDigits
          p m ∘ E from
        funext fun ω ↦ polynomialIdentityIdentity_5 (Nat.le_succ m) hmn (E ω), ← hB'.top]
      exact leAntisymmLeOfLeOfEq (ih hm) B'.topInProof B'.topInProof (FamElimInrDepNilData.topInProof_3 ((hx.mono isHomogeneousIdentity).on hB'.ge)) k3
        (FamElimInrDepNilData.topInProof_3 ((hx'.mono isHomogeneousIdentity).on hB'.ge)) k3
  simpa [Function.comp_def, polynomialIdentityEqX] using key n h le_rfl
theorem IsAsymptotic.zMod_3 {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)} (hE : IsUniformLocal E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, IsBoundedWeight p (γ i)) {x : W.M.F} (h : IsAsymptotic (truncEntropySum W j E) x (digitFiltration D j γ E)) :
    (∀ t : ℝ≥0, IsPolarToInvariants (x ⊞₂ t • truncEntropySum W j E)) ∧ IntegrableDoubleFactorialCondition x := by
  obtain ⟨B, hB⟩ := existsIndRangeIdentity hE
  obtain ⟨ho, ⟨toExtInProof, xMembership_2⟩, -, hk, hoff⟩ := matrixSpanRange (D := D) hE hB
  obtain ⟨𝒦, spanInProof_19, hb, -⟩ := indicatorIdentityMemMatrix D hE
  refine ⟨IsAsymptotic.topInProof_2 ho (hk γ hγ) h ((spanRange_5 hγ).isCentered E hE)
    fun q hq ↦ ⟨hoff q ?_, toExtInProof.matrixEqZero_10 (xMembership_2.monoSubsetUnionLeft hE.1) hq⟩, ?_⟩
  · show StepIntegrableCondition W B.I (B.g⁻¹ • q)
    rw [hq]; exact RenamingDisjointCondition.existsMvPolynomialAeval (fun g _ _ _ ↦ hq g) (Finset.disjoint_empty_right _)
  have hy : IntegrableDoubleFactorialCondition (digitFiltration D j γ E) :=
    (show digitFiltration D j γ E = _ from spanIdentity_31 spanInProof_19 fun i hi ↦ hb _ (hγ i) i hi) ▸
    D.spanGtIndicatorIdentity hp (zModGt hE) (γ ·) fun i ↦ hγ i
  unfold IntegrableDoubleFactorialCondition at hy ⊢
  rwa [h.castGtNeSec.1, h.castGtNeSec.2.1]
private theorem indicatorBaseIdentity_2 (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  unfold windowIndicator
  by_cases h : μ ∈ window η l <;> simp [h]
private theorem indicatorBase_5 (η l : ℝ) : IsBoundedWeight p (1 - windowIndicator η l) :=
  (IsBoundedWeight.const 1).intermediateFieldGt (indicatorBase_2 (p := p) η l).1
theorem exactsConst {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : IsBoundedWeight p γ) (i : ℕ) : IsBoundedWeight p (liftDigitWeight η l j ϱ
    γ i) := by
  unfold liftDigitWeight
  refine IsBoundedWeight.add (IsBoundedWeight.add ?_ ?_) ?_ <;> split_ifs
  exacts [(indicatorBase_2 η l).smul ϱ, IsBoundedWeight.const 0, hγ.mul (indicatorBase_5 η l), IsBoundedWeight.const 0,
    hγ.mul (indicatorBase_2 η l), IsBoundedWeight.const 0]
private theorem integrableGt_3 (D : PrimeDigitModel W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨hfin, hsupp, -⟩ := D.isFiniteMeasureEqReal
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  have hae : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by rw [ae_iff]; exact hsupp
  filter_upwards [hae] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem integrableGtGaussianReal (D : PrimeDigitModel W) {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p
    γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := by
  simpa [Pi.mul_apply, NNReal.coe_mul] using integrableGt_3 D (hγ.mul hγ')
private theorem rangeEqIndicatorBase (j : ℕ) (ϱ realInProof_38 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (liftDigitWeight η l j ϱ γ i μ * liftDigitWeight η l j realInProof_38 γ' i μ : ℝ) =
      ϱ * realInProof_38 * (j * windowIndicator η l μ) + γ μ * γ' μ := by
  have key : ∀ i ∈ Finset.range (j + 1), (liftDigitWeight η l j ϱ γ i μ * liftDigitWeight η l j realInProof_38 γ' i μ : ℝ) =
      (if i < j then (ϱ : ℝ) * realInProof_38 * windowIndicator η l μ else 0) +
        ((if i = 0 then (γ μ : ℝ) * γ' μ * (1 - windowIndicator η l μ) else 0) +
          if i = j then (γ μ : ℝ) * γ' μ * windowIndicator η l μ else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [liftDigitWeight, Pi.add_apply]
    rcases indicatorBaseIdentity_2 η l μ with h | h <;> split_ifs <;> simp_all <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_range_succ, if_neg (lt_irrefl j), add_zero,
    Finset.sum_congr rfl fun i hi ↦ if_pos (Finset.mem_range.1 hi)]
  simp
  ring
private theorem IsAdmissibleWindow.aevalIdentity_8 (h : IsAdmissibleWindow p η l) : 3 ≤ p := by
  have := h.seven_le
  omega
theorem matrixEqMeasure (h : IsAdmissibleWindow p η l) {j : ℕ} {ϱ realInProof_38 : ℝ≥0} {γ γ'} (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ')
    {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) : conePairing (liftDigitFiltration D η l j ϱ γ L) (liftDigitFiltration D η l j realInProof_38 γ' L) =
      ϱ * realInProof_38 * (j * windowMass η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂logMeasure p := by
  have hA := integrableGt_3 D (indicatorBase_2 η l)
  unfold liftDigitFiltration
  rw [(spanRangeIdentity (exactsConst hγ) (exactsConst (j := j) hγ') 0
      hL).2.2,
    ← integral_finset_sum _ fun i _ ↦ integrableGtGaussianReal D (exactsConst hγ i) (exactsConst hγ' i)]
  simp_rw [rangeEqIndicatorBase]
  rw [integral_add ((hA.const_mul (j : ℝ)).const_mul ((ϱ : ℝ) * realInProof_38)) (integrableGtGaussianReal D hγ hγ'),
    integral_const_mul, integral_const_mul, D.measureIdentity_2 (IsAdmissibleWindow.aevalIdentity_8 h), (IsAdmissibleWindow.indicatorBaseIdentity h).1]
section digitInProof_2
variable {j : ℕ} {E : MixedSampleSpace → ZMod (p ^ j)}
private theorem spanRangeIndicatorBase_3 (D : PrimeDigitModel W) (η l : ℝ) : IsCenteredEquivariant (windowDigitFiltration D η l j) :=
  spanRange_5 fun _ ↦ indicatorBase_2 η l
private theorem subalgebraInProof_112 (D : PrimeDigitModel W) (η l : ℝ) : IsCenteredEquivariant (offWindowDigitFiltration D η l j) :=
  spanRange_5 fun _ ↦ indicatorBase_5 η l
private theorem subalgebraIdentity_12 (hE : IsUniformLocal E) : windowDigitFiltration D η l j E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E := by
  unfold windowDigitFiltration offWindowDigitFiltration
  rw [← (spanRangeIdentity (fun _ ↦ indicatorBase_2 η l) (fun _ ↦ indicatorBase_5 η l) 0 hE).1,
    show ((fun _ : ℕ ↦ windowIndicator η l) + fun _ ↦ 1 - windowIndicator η l) = fun _ ↦ 1 from funext fun _ ↦ funext
        fun μ ↦ by
      rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h], spanRangeIdentity_2 hE]
private theorem matrixEqZero_68 (hE : IsUniformLocal E) : conePairing (windowDigitFiltration D η l j E) (offWindowDigitFiltration D η l j E) = 0 := by
  unfold windowDigitFiltration offWindowDigitFiltration
  rw [(spanRangeIdentity (fun _ ↦ indicatorBase_2 η l) (fun _ ↦ indicatorBase_5 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ ↦
      ?_)
  rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]
private theorem powEqMul_24 (h : IsAdmissibleWindow p η l) (hE : IsUniformLocal E) : radius (windowDigitFiltration D η l j E) ^ 2 = j * windowMass η := by
  rw [← matrixEqPow]
  unfold windowDigitFiltration
  rw [(spanRangeIdentity (fun _ ↦ indicatorBase_2 η l) (fun _ ↦ indicatorBase_2 η l) 0 hE).2.2, D.measureIdentity_2 (IsAdmissibleWindow.aevalIdentity_8
      h)]
  have e : ∀ μ, (windowIndicator η l μ : ℝ) * windowIndicator η l μ = windowIndicator η l μ := fun μ ↦ by
    rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]
  simp only [e, (IsAdmissibleWindow.indicatorBaseIdentity h).1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private theorem matrixEqSubalgebra (D : PrimeDigitModel W) (η l : ℝ) (hE : IsUniformLocal E) : conePairing (entropyFiltration W E) (offWindowDigitFiltration D η l j E) = radius
    (offWindowDigitFiltration D η l j E) ^ 2 := by
  rw [← matrixEqPow, ← spanRangeIdentity_2 (D := D) hE]
  unfold offWindowDigitFiltration
  rw [(spanRangeIdentity (γ := fun _ ↦ 1) (fun _ ↦ IsBoundedWeight.const 1) (fun _ ↦ indicatorBase_5 η l) 0 hE).2.2,
    (spanRangeIdentity (fun _ ↦ indicatorBase_5 η l) (fun _ ↦ indicatorBase_5 η l) 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]
end digitInProof_2

section F
variable {j : ℕ} {A A' : PrimePowerFiltrationRule W j}
private theorem indIndep (hA : IsCenteredEquivariant A) : IsCenteredEquivariant (lowDigitExtension A) := by
  refine ⟨fun g L hL ↦ ?_, fun L hL ↦ ?_⟩ <;> obtain ⟨h0, h1, hi⟩ := indepInProof_10 hL
  · simp only [lowDigitExtension, isometrySmulLipschitzWithEq, locIdentity g h0.1, hA.eqv g _ h1] <;> rfl
  · exact (polynomialIffMatrixCondition hi (matrixCondition h0.1) (submoduleMatrix_3 h0.1) (hA.eqv.aevalEqU h1)).2 (hA.isCentered _ h1)
private theorem addIdentity_281 {n : ℕ} (h : j ≤ n) (A : PrimePowerFiltrationRule W j) : (lowDigitExtension A).up (n + 1) = lowDigitExtension (A.up n) := by
  funext L
  show entropyFiltration W (digitAt p 0 ∘ lowDigits p (j + 1) ∘ L) ⊞₂ A (down p j ∘ lowDigits p (j + 1) ∘ L) =
    entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ A (lowDigits p j ∘ down p n ∘ L)
  simp only [Function.comp_def, zModIdentity_7 (Nat.succ_pos j) (by omega : j + 1 ≤ n + 1), polynomialIdentityIdentity_8 h]
private theorem zModIdentity_115 {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal (pairVariables L L')) {x y : W.M.F}
    (hx : IsFixedByStabilizer (down p j ∘ L) x) (hy : IsFixedByStabilizer (down p j ∘ L') y) :
    (entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ x) ⊞₂ (entropyFiltration W (digitAt p 0 ∘ L') ⊞₂ y) =
      entropyFiltration W (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    IsUniformLocal (pairVariables (down p j ∘ L) (down p j ∘ L')) ∧
    Indep (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) (pairVariables (down p j ∘ L) (down p j ∘ L')) := by
  let e := Equiv.ofBijective _ (bijectiveGtZMod_2 (p := p) j)
  obtain ⟨hd, hh, hi⟩ := (indepIff (E := pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L'))
    (E' := pairVariables (down p j ∘ L) (down p j ∘ L'))).1
    (equivOfBijective hL ((e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)).bijective)
  have hdd := (indepIff.1 hd).2.2
  have fx := hx.mono (submoduleInjective _ (down p j ∘ L'))
  have xEqZero := hy.mono (submoduleInjective_2 (down p j ∘ L) _)
  refine ⟨?_, hh, hi⟩
  rw [(entropyFiltration_pair_and_orthogonal_of_indep hdd).1]
  exact (distIdentity_2 hi (matrixCondition hdd.1) (matrixCondition hdd.2.1) ((entropyFiltration_pair_and_orthogonal_of_indep (W := W) hdd).1 ▸ matrixCondition hd.1)
    ((submoduleMatrix_3 hdd.1).mono (submoduleInjective _ _)) ((submoduleMatrix_3 hdd.2.1).mono (submoduleInjective_2 _ _)) fx xEqZero).2.2
private theorem addGtSubmodule (hA : Eqv A) (hF : Le A (entropyFiltration W)) (hA' : Eqv A') (h : Le A A') : Le (lowDigitExtension A)
    (lowDigitExtension A') := by
  intro L L' hlength
  obtain ⟨κ, hκ⟩ := zModIdentity_20 (p := p) j
  have u := indepInProof_10 (indepIff.1 hlength).1
  have xEqZero := hA'.aevalEqU (indepInProof_10 (indepIff.1 hlength).2.1).2.1
  have linearMapFstAdd := zModIdentity_115 hlength (hA.aevalEqU u.2.1) xEqZero
  have hUV := indepIff.1 linearMapFstAdd.2.1
  have hU := (linearMapFstAdd.2.2.elimInProof hUV.2.2).2
  obtain ⟨h1, h2⟩ := Indep.mvPolynomialDvdAeval hUV.1 hU fun w ↦ Equiv.addRight (κ w.1.1 w.1.2)
  replace h1 : IsUniformLocal fun ω ↦ down p j (L ω) + κ (digitAt p 0 (L ω)) (digitAt p 0 (L' ω)) := h1
  have hZImpl := linearMapFstAdd.2.2.mono (fun _ _ ↦ id) (submoduleInjective_2 _ (down p j ∘ L'))
  unfold lowDigitExtension
  rw [(zModIdentity_115 (addGt_2 hlength) (hA.aevalEqU (indepInProof_10 (indepIff.1 (addGt_2 hlength)).1).2.1)
      xEqZero).1, linearMapFstAdd.1,
    leAntisymmSetoidBoundEq (Z := pairVariables (digitAt p 0 ∘ fun ω ↦ L ω + L' ω) (digitAt p 0 ∘ L')) (Z' := pairVariables (digitAt p 0 ∘ L)
        (digitAt p 0 ∘ L'))
      (fun _ _ e ↦ by simp_all [pairVariables, zModIdentity_5]) fun _ _ e ↦ by
        simp only [pairVariables, Prod.mk.injEq, Function.comp_apply, zModIdentity_5] at e ⊢
        exact ⟨by simpa [e.2] using e.1, e.2⟩,
    show down p j ∘ (fun ω ↦ L ω + L' ω) = fun ω ↦ (down p j (L ω) + κ (digitAt p 0 (L ω)) (digitAt p 0 (L'
        ω))) +
      (down p j ∘ L') ω from funext fun ω ↦ (hκ _ _).trans (add_right_comm _ _ _),
    h _ _ (indepIff.2 ⟨h1, hUV.2.1, h2.mono (fun _ _ ↦ id) (submoduleInjective_2 _ _)⟩),
    (distIdentity_3 (h2.elimInProof hZImpl).2 (matrixCondition hZImpl.1) (submoduleMatrix_3 hZImpl.1) ((hA.aevalEqU h1).mono (submoduleInjective _ _))
      (xEqZero.mono (submoduleInjective_2 _ _))).2,
    (distIdentity_3 linearMapFstAdd.2.2 (matrixCondition hZImpl.1) (submoduleMatrix_3 hZImpl.1) ((hA.aevalEqU u.2.1).mono (submoduleInjective _ _)) (xEqZero.mono
        (submoduleInjective_2 _ _))).2]
  exact congrArg (· ⊞₂ _) (addIdentity_163 hA hF u.2.1 (hU.mono (fun _ _ ↦ id) (submoduleInjective _ _)) fun z ↦ κ
      z.1 z.2)
end F

set_option linter.unusedVariables false in
theorem algebIdentity_2 (h : IsAdmissibleWindow p η l) : IsGoodRule D η l 0 fun _ => 0 := by
  refine ⟨⟨fun g E _ ↦ valueEqZero_4 g, fun _ _ ↦ matrixCondition_3⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun E _ ↦ ?_, fun E _ ↦ ?_, fun _ _ _ ↦ rfl⟩
  · have e : windowDigitFiltration D η l 0 E = 0 := by unfold windowDigitFiltration digitFiltration; rw [Finset.range_zero, spanEqZero]
    rw [e]; exact leAntisymmTransEq_2 (t := 0)        rfl
  · simp
namespace IsGoodRule
variable (h : IsAdmissibleWindow p η l) {j : ℕ} {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
include h hG
theorem powEqFinrank {E} (hE : IsUniformLocal E) : radius (G E) ^ 2 = j * windowMass η := by
  rw [(hG.isAsymptotic_digitFiltration E hE).castGtNeSec.2.1]; exact powEqMul_24 h hE
theorem injectiveNotMemRange {E} (hE : IsUniformLocal E) : G E ⊞₂ offWindowDigitFiltration D η l j E = entropyFiltration W E ∧ conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := existsIndRangeIdentity hE
  have X := matrixSpanRange (D := D) hE hB
  have h0 : conePairing (G E) (offWindowDigitFiltration D η l j E) = 0 := le_antisymm ((matrixInProof_107 X.1 (X.2.2.2.1 _ fun _ ↦
      indicatorBase_2 η l)
    (X.2.2.2.1 _ fun _ ↦ indicatorBase_5 η l) (hG.isAsymptotic_digitFiltration E hE) (leAntisymmTransEq_2 (t := 0) rfl)).1.trans_eq
        (matrixEqZero_68 hE))
    (matrixNonneg hG.isCenteredEquivariant hG.flat hE (((subalgebraInProof_112 D η l).eqv.aevalEqU hE).impMono hE.1))
  have e1 := powEqMatrix (G E) (offWindowDigitFiltration D η l j E)
  have e2 := powEqMatrix (windowDigitFiltration D η l j E) (offWindowDigitFiltration D η l j E)
  rw [subalgebraIdentity_12 hE, matrixEqZero_68 hE, powEqMul_24 h hE] at e2
  rw [hG.powEqFinrank h hE, h0] at e1
  refine ⟨(wIdentity ?_ ?_).symm, h0⟩
  · nlinarith [valueNonneg (entropyFiltration W E), valueNonneg (G E ⊞₂ offWindowDigitFiltration D η l j E)]
  · linarith [hG.mass E hE, matrixEqSubalgebra D η l hE]
theorem succHG : Le G (entropyFiltration W) :=
  actInProof_8 (aLeExp hG.isCenteredEquivariant hG.isCenteredEquivariant.eqv (subalgebraInProof_112 D η l).eqv hG.flat)
    (fun _ _ ↦ rfl) fun E hE ↦ (hG.injectiveNotMemRange h hE).1
omit h hG in
private theorem zModGtPolynomialIdentity {n : ℕ} (hn : j ≤ n) :
    Le (fun E : MixedSampleSpace → ZMod (p ^ n) => entropyFiltration W (lowDigits p j ∘ E)) (entropyFiltration W) := by
  intro E E' h
  show entropyFiltration W (lowDigits p j ∘ fun ω ↦ E ω + E' ω) ⊞₂ entropyFiltration W E' = entropyFiltration W (lowDigits p j ∘ E) ⊞₂ entropyFiltration W E'
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep ((indepIff.1 (addGt_2 h)).2.2.mono (Y := lowDigits p j ∘ fun ω ↦ E ω + E' ω)
      (fun _ _ e ↦ congrArg (lowDigits p j) e) fun _ _ e ↦ e)).1, ← (entropyFiltration_pair_and_orthogonal_of_indep ((indepIff.1 h).2.2.mono
      (Y := lowDigits p j ∘ E) (fun _ _ e ↦ congrArg (lowDigits p j) e) fun _ _ e ↦ e)).1]
  exact leAntisymmSetoidBoundEq (fun _ _ e ↦ by simp_all [pairVariables, polynomialIdentityIdentity_2 hn]) fun _ _ e ↦ by
    simp only [pairVariables, Prod.mk.injEq, Function.comp_apply, polynomialIdentityIdentity_2 hn] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
omit h hG in
private theorem zModIdentity_193 {n : ℕ} (hn : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    entropyFiltration W E = entropyFiltration W (zMod_30 p (Finset.range n \ Finset.range j) E) ⊞₂ entropyFiltration W (lowDigits p j ∘ E) ∧
      Indep (zMod_30 p (Finset.range n \ Finset.range j) E) (lowDigits p j ∘ E) := by
  have hi := (indepZMod (t := Finset.range j) hE Finset.sdiff_subset
    (fun x hx ↦ by simp at hx ⊢; omega) Finset.sdiff_disjoint).mono (fun _ _ e ↦ e)
    (zMod_46 fun ω ω' h ↦ (polynomialIdentityIffZMod hn).2 fun l hl ↦ h l (by simpa using hl))
  refine ⟨(leAntisymmSetoidBoundEq (Z' := pairVariables (zMod_30 p (Finset.range n \ Finset.range j) E) (lowDigits p j ∘ E))
    (fun ω ω' e ↦ xEqY_10 fun i hi' ↦ ?_) fun _ _ e ↦ by unfold zMod_30; simp [e]).trans (entropyFiltration_pair_and_orthogonal_of_indep
        hi).1, hi⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  by_cases hij : i < j
  · exact (polynomialIdentityIffZMod hn).1 h2 i hij
  · exact congrFun h1 ⟨i, by simp; omega⟩
theorem matrixGtIndicatorBase {n : ℕ} (hn : j ≤ n) : IsCenteredEquivariant (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (entropyFiltration W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, IsUniformLocal E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, IsUniformLocal E → conePairing (entropyFiltration W E) (G.up n E) = j * windowMass η) ∧
    ∀ E, IsUniformLocal E → IsAsymptotic (truncEntropySum W n E) (G.up n E) (digitFiltration D n (fun i => if i < j then windowIndicator η l else 0)
        E) := by
  have b := polynomialIdentityZMod (p := p) hn
  have hr : ∀ {E : MixedSampleSpace → ZMod (p ^ n)}, IsUniformLocal E → IsUniformLocal (lowDigits p j ∘ E) := (·.comp b)
  refine ⟨eqvTopGt hG.isCenteredEquivariant b, actGt_4 hG.flat b (polynomialIdentityIdentity_2 hn), (actGt_4 (hG.succHG h) b (polynomialIdentityIdentity_2
      hn)).trans
    (hG.isCenteredEquivariant.eqv.comp b) (eqvTopGt submoduleInProof_64 b) eqvSubmodule (zModGtPolynomialIdentity hn), fun β E hE ↦ ?_, fun E hE ↦ ?_,
    fun E hE ↦ ?_⟩
  · unfold PrimePowerFiltrationRule.up
    rw [← hG.unit (isUnitPolynomialIdentity hn β.isUnit).unit _ (hr hE)]
    congr 1; funext ω; simp [polynomialIdentityIdentity hn]
  · obtain ⟨e, hi⟩ := zModIdentity_193 (W := W) hn hE
    rw [e, matrixIdentity_51 hi (matrixCondition hi.1) (submoduleMatrix_3 hi.1) (submoduleMatrix_3 hi.2.1) (hG.isCenteredEquivariant.eqv.aevalEqU (hr hE))]
    exact hG.mass _ (hr hE)
  · have := matrixLow hn hE (hG.isCenteredEquivariant.eqv.aevalEqU (hr hE)) ((spanRangeIndicatorBase_3 D η l).eqv.aevalEqU (hr hE)) (hG.isAsymptotic_digitFiltration _ (hr
      hE))
    rwa [show windowDigitFiltration D η l j (lowDigits p j ∘ E) = _ from spanRangeIdentity_5 hn (fun _ ↦ indicatorBase_2 η l) hE] at this
theorem eqvReflInd : IsCenteredEquivariant (lowDigitExtension G) :=
  indIndep hG.isCenteredEquivariant
theorem indIndepEq {L} (hL : IsUniformLocal L) : lowDigitExtension G L ⊞₂ offWindowHighDigits D η l j L = entropyFiltration W L := by
  obtain ⟨h0, h1, hi⟩ := indepInProof_10 hL
  unfold lowDigitExtension offWindowHighDigits
  rw [← (distIdentity_3 hi (matrixCondition h0.1) (submoduleMatrix_3 h0.1) (hG.isCenteredEquivariant.eqv.aevalEqU h1)
      ((subalgebraInProof_112 D η l).eqv.aevalEqU h1)).2, (hG.injectiveNotMemRange h h1).1, zModIdentity_30 hL]
theorem matrixEqLog {L} (hL : IsUniformLocal L) : conePairing (entropyFiltration W L) (lowDigitExtension G L) = Real.log p + j * windowMass η ∧
    radius (lowDigitExtension G L) ^ 2 = Real.log p + j * windowMass η := by
  obtain ⟨h0, h1, hi⟩ := indepInProof_10 hL
  have hH : radius (entropyFiltration W (digitAt p 0 ∘ L)) ^ 2 = Real.log p := by rw [radius_sq_entropyFiltration_eq_entropy h0.1, h0.H, ZMod.card]
  have hN := matrixEqZero_3 hi (matrixCondition h0.1) (submoduleMatrix_3 h0.1) (hG.isCenteredEquivariant.eqv.aevalEqU h1)
  have h2 : IsPolarToInvariants (entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ entropyFiltration W (digitAt p 0 ∘ L)) := by
    rw [← one_smul ℝ≥0 (entropyFiltration W (digitAt p 0 ∘ L)), addIdentity_5]; exact (matrixCondition h0.1).smul _
  unfold lowDigitExtension
  constructor
  · rw [zModIdentity_30 hL, (distIdentity_2 hi (matrixCondition h0.1) (matrixCondition h0.1) h2 (submoduleMatrix_3 h0.1) (submoduleMatrix_3 h0.1)
      (submoduleMatrix_3 h1.1) (hG.isCenteredEquivariant.eqv.aevalEqU h1)).2.1, matrixEqPow, hH, hG.mass _ h1]
  · rw [powEqMatrix, hH, hG.powEqFinrank h h1, hN]; ring
theorem valuationEqOne_28 (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : IsUniformLocal L) : lowDigitExtension G (fun ω => β * L ω) = lowDigitExtension G
    L := by
  obtain ⟨h0, h1, hi⟩ := indepInProof_10 hL
  obtain ⟨κ, hκ⟩ := zModEqPolynomialIdentity j β.1
  let u := (isUnitPolynomialIdentity (Nat.le_succ j) β.isUnit).unit
  unfold lowDigitExtension
  rw [show digitAt p 0 ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ digitAt p 0 (β : ZMod (p ^ (j +
      1))) * (digitAt p 0 ∘ L) ω from
      funext fun _ ↦ zModIdentity_6 _ _, DupNamespaceIsDenseTheory.mulIdentity_214 ((isUnitIffZMod _).1 β.isUnit),
    show down p j ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ u.1 * down p j (L ω) + κ ((digitAt
        p 0 ∘ L) ω) from
      funext fun ω ↦ hκ (L ω), addIdentity_163 hG.isCenteredEquivariant.eqv (hG.succHG h) (E := fun ω ↦ u.1 * down p j (L ω))
          (equivOfBijective h1 (Units.mulLeft u).bijective)
      (hi.symm.mono (fun _ _ e ↦ congrArg (u.1 * ·) e) fun _ _ e ↦ e) κ]
  exact congrArg (_ ⊞₂ ·) (hG.unit u _ h1)
theorem eqvReflEqv_2 : Le (lowDigitExtension G) (lowDigitExtension G) :=
  addGtSubmodule hG.isCenteredEquivariant.eqv (hG.succHG h) hG.isCenteredEquivariant.eqv hG.flat
omit h hG in
private theorem subalgebraMatrix_6 (D : PrimeDigitModel W) (η l : ℝ) (j : ℕ) : IsCenteredEquivariant (offWindowHighDigits D η l j) :=
  eqvTopGt (subalgebraInProof_112 D η l) (addMonoidHomZMod j)
theorem eqvReflEqv : Le (lowDigitExtension G) (entropyFiltration W) :=
  actInProof_8 (aLeExp (hG.eqvReflInd h) (hG.eqvReflInd h).eqv
    (subalgebraMatrix_6 D η l j).eqv
    (hG.eqvReflEqv_2 h)) (fun _ _ ↦ rfl) fun L hL ↦ hG.indIndepEq h hL
theorem addIdentity_44 {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal (pairVariables L L')) :
    lowDigitExtension G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' =
      lowDigitExtension G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨-, hFrameFrameIndepIff, frameFrame⟩ := (indepIff (E := digitAt p 0 ∘ L) (E' := pairVariables (down p j ∘ L) (lowDigits p j ∘
      L'))).1
    (equivOfBijective (indHf hL (uniqueApplySymmApply (.ofBijective _ (bijectiveGtZMod_2 j)))
      (polynomialIdentityZMod (Nat.le_succ j))) (Equiv.prodAssoc _ _ _).bijective)
  have u := indepIff.1 hFrameFrameIndepIff
  have submoduleZMod_10 := (hG.isCenteredEquivariant.eqv.aevalEqU u.2.1).mono (submoduleInjective_2 (down p j ∘ L) _)
  unfold lowDigitExtension PrimePowerFiltrationRule.up
  rw [show digitAt p 0 ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) = digitAt p 0 ∘ L from
      funext fun ω ↦ by rw [Function.comp_apply, ← polynomialIdentityEqMul, (addEqZMod j _ _).2]; rfl,
    show down p j ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) =
      fun ω ↦ (down p j ∘ L) ω + (lowDigits p j ∘ L') ω from
      funext fun ω ↦ by rw [Function.comp_apply, ← polynomialIdentityEqMul, (addEqZMod j _ _).1]; rfl,
    ← (distIdentity_3 frameFrame (matrixCondition frameFrame.1) (submoduleMatrix_3 frameFrame.1) ((hG.isCenteredEquivariant.eqv.aevalEqU (indepIff.1 (addGt_2
        hFrameFrameIndepIff)).1).mono
      fun _ _ e ↦ congrArg (fun q ↦ q.1 + q.2) e) submoduleZMod_10).2, hG.flat _ _ hFrameFrameIndepIff,
    (distIdentity_3 frameFrame (matrixCondition frameFrame.1) (submoduleMatrix_3 frameFrame.1) ((hG.isCenteredEquivariant.eqv.aevalEqU u.1).mono (submoduleInjective _ _)) submoduleZMod_10).2]
theorem matrixIdentity_57 {L} (hL : IsUniformLocal L) : conePairing (lowDigitExtension G L) (G.up (j + 1) L) = j * windowMass η ∧
    conePairing (offWindowHighDigits D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, IsPolarToInvariants (a • lowDigitExtension G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨finrankIdentity_2, ratFuncEqTop, matrixZModEqEval_2, -, zMod_10, -⟩ := hG.matrixGtIndicatorBase h (Nat.le_succ j)
  have fN := hG.eqvReflInd h
  have cN := subalgebraMatrix_6 D η l j
  have h1 := powLeMatrix (δ := 0) (f := id) finrankIdentity_2
    (actInProof_8 matrixZModEqEval_2 (fun _ _ ↦ rfl) fun E _ ↦ (one_smul ℝ≥0 (entropyFiltration W E)).symm)
    hL.1 hL (fN.eqv.aevalEqU hL) (eqvHy hG.le_lowDigitExtension hL)
  have h2 := matrixNonneg finrankIdentity_2 ratFuncEqTop hL ((cN.eqv.aevalEqU hL).impMono hL.1)
  have h3 := matrixBound (G.up (j + 1) L) (lowDigitExtension G L) (offWindowHighDigits D η l j L)
  rw [hG.indIndepEq h hL, matrixIdentity _ (entropyFiltration W L), zMod_10 L hL] at h3
  rw [zero_mul, sub_zero, Function.id_comp, show radius (G.up (j + 1) L) ^ 2 = j * windowMass η from
    hG.powEqFinrank h (hL.comp (polynomialIdentityZMod (Nat.le_succ j)))] at h1
  obtain ⟨B, hB⟩ := existsIndRangeIdentity hL
  have mvPolynomialInProof_117 := (fN.eqv.aevalEqU hL).on hB.ge
  obtain ⟨ho, cardInProof_126, hOneBound_27, hk⟩ := aevalIdentity_5 ⟨fN.isCentered L hL, mvPolynomialInProof_117⟩ ⟨cN.isCentered L hL, (cN.eqv.aevalEqU hL).on hB.ge⟩
    ((hG.indIndepEq h hL).trans hB.top.symm)
  refine ⟨by rw [matrixIdentity]; linarith, by rw [matrixIdentity]; linarith, fun a b ↦ ?_⟩
  rw [boxMidIdentityEq]
  refine (matrixCondition_5 ho ⟨fN.isCentered L hL, mvPolynomialInProof_117.monoSubsetUnionLeft⟩ ⟨cardInProof_126, hOneBound_27.monoSubsetUnionLeft⟩ ((finrankIdentity_2.isCentered L hL).smul b)
    ((hk _ ((subringIsClosed B).1.smul b _ ((finrankIdentity_2.eqv.aevalEqU hL).on hB.ge))).2 ?_) a).1
  rw [hB.top, matrixIdentity_4, matrixIdentity_4, matrixIdentity_4, matrixIdentity _ (entropyFiltration W L), zMod_10 L hL]
  nlinarith [mul_nonneg b.2 (sub_nonneg.2 h1), mul_nonneg b.2 h2]
theorem subalgebraMatrixMatrix : IsCenteredEquivariant (offWindowHighDigits D η l j) :=
  subalgebraMatrix_6 D η l j
theorem matrixInProof_207 {L} (hL : IsUniformLocal L) : IsAsymptotic (truncEntropySum W (j + 1) L) (lowDigitExtension G L) (liftDigitFiltration D η l j 1 1 L) ∧
    IsAsymptotic (truncEntropySum W (j + 1) L) (G.up (j + 1) L) (liftDigitFiltration D η l j 1 0 L) := by
  obtain ⟨h0, h1, hi⟩ := indepInProof_10 hL
  refine ⟨?_, ?_⟩
  · rw [(matrixEqZMod_2 hL).1, show liftDigitFiltration D η l j 1 1 L = entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ windowDigitFiltration D η l j (down p j ∘ L) by
      rw [liftDigitFiltration, spanRangeEqIndicatorIdentity_2 (exactsConst (γ := 1) (.const 1)) hL, show liftDigitWeight η l j 1 1
          0 = 1 by
        funext μ; simp only [liftDigitWeight, Pi.add_apply]; rcases indicatorBaseIdentity_2 η l μ with h | h <;>
            split_ifs <;> simp_all,
        D.one _ h0]
      congr 1
      exact spanIdentity fun i hi ↦ congrArg (D.weightedFiltration · _) (funext fun μ ↦ by
        simp only [liftDigitWeight, Pi.add_apply]; split_ifs <;> simp_all <;> omega)]
    exact matrixInProof_149 hi (matrixCondition h0.1) (submoduleMatrix_3 h0.1) (submoduleMatrixMatrix h1) (hG.isCenteredEquivariant.eqv.aevalEqU h1) ((spanRangeIndicatorBase_3 D η
        l).eqv.aevalEqU h1) _
      (hG.isAsymptotic_digitFiltration _ h1)
  · convert (hG.matrixGtIndicatorBase h (Nat.le_add_right j 1)).2.2.2.2.2 L hL using 2
    unfold liftDigitFiltration; congr 1; funext i μ; simp only [liftDigitWeight, Pi.add_apply]; split_ifs <;> simp_all <;>
        omega
set_option linter.unusedVariables false in
theorem eqvReflLeSucc {G' : PrimePowerFiltrationRule W (j + 1)} (hG' : IsCenteredEquivariant G') (hF : Le G' (entropyFiltration W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (lowDigitExtension G)) : Le (G'.up (j + 2)) (lowDigitExtension G') := by
  obtain ⟨finrankIdentity_2, -, matrixZModEqEval_2, -⟩ := hG.matrixGtIndicatorBase h (Nat.le_succ j)
  have h' : Le ((lowDigitExtension G).up (j + 1 + 1)) (lowDigitExtension G') := by
    rw [addIdentity_281 (Nat.le_succ j) G]; exact addGtSubmodule finrankIdentity_2.eqv matrixZModEqEval_2 hG'.eqv h₁
  exact Le.trans (hG'.eqv.comp (polynomialIdentityZMod (Nat.le_succ (j + 1))))
    (eqvTopGt (hG.eqvReflInd h) (polynomialIdentityZMod (Nat.le_succ (j + 1)))) (indIndep hG').eqv
    (actGt_4 h₂ (polynomialIdentityZMod (Nat.le_succ (j + 1))) (polynomialIdentityIdentity_2 (Nat.le_succ (j + 1)))) h'
end IsGoodRule

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
