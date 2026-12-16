module
public import P.PrimeDigitModels.StableGLModPrimePower.Cone
public import P.PrimeDigitModels.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.PrimeDigitModels.GoodRuleTowers.GramEqDet
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.PrimeDigitModels.GoodRuleTowers.EqvZMod
import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

def sumMemSubmodule_2 (D : PrimeDigitModel W) (n : ℕ) : PrimePowerFiltrationRule W n := digitFiltration D n fun _ => 1 - indicatorPrime p

open _root_.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory in
open ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory in
private theorem matrixIdentity_88 [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E)
    {x : W.M.F} (hx : IsFixedByStabilizer (lowDigits p j ∘ E) x) : conePairing (entropyFiltration W E) x = conePairing (entropyFiltration W (lowDigits p j ∘ E)) x := by
  have hs : Finset.range j ⊆ Finset.range n := Finset.range_mono hj
  have hu := zModRange hE hs
  have hi : Indep (zMod_30 p (Finset.range n \ Finset.range j) E) (zMod_30 p (Finset.range j) E) :=
    indepZMod hE Finset.sdiff_subset hs Finset.sdiff_disjoint
  have e : entropyFiltration W E =
      entropyFiltration W (zMod_30 p (Finset.range n \ Finset.range j) E) ⊞₂ entropyFiltration W (zMod_30 p (Finset.range j) E) := by
    rw [boxMidIdentityEq, ← (entropyFiltration_pair_and_orthogonal_of_indep hi.symm).1, zModIdentity_38 (j := n)]
    refine leAntisymmSetoidBoundEq ((zModIdentity_40).2 fun ω ω' e i hi' => ?_) (zMod_46 fun ω ω' e =>
      Prod.ext (funext fun i => e i (hs i.2)) (funext fun i => e i (Finset.sdiff_subset i.2)))
    by_cases h : i < j
    · exact congrFun (congrArg Prod.fst e) ⟨i, Finset.mem_range.2 h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, Finset.mem_sdiff.2 ⟨hi', by simpa using h⟩⟩
  have hx' : IsFixedByStabilizer (zMod_30 p (Finset.range j) E) x :=
    hx.mono (zMod_46 fun ω ω' e => (polynomialIdentityIffZMod hj).2 fun l hl => e l (Finset.mem_range.2 hl))
  rw [e, polynomialIdentityEqZMod_2 hj]
  exact matrixIdentity_51 hi (matrixCondition hu.snd.1) (submoduleMatrix_3 hu.snd.1) (submoduleMatrix_3 hu.computableGt.1) hx'

namespace PrimePowerFiltrationSystem
variable (S : PrimePowerFiltrationSystem D)

def rangeEqTop (n : ℕ) (E : MixedSampleSpace → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, IsWindowRangeWeight p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = sumMemSubmodule_2 D n E ∨ x = entropyFiltration W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : PrimePowerFiltrationRule W n := fun E =>
  S.Z (lam • indicatorPrime p - γ) n E ⊞₂ lam • sumMemSubmodule_2 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : MixedSampleSpace → ZMod (p ^ n)} {lam : ℝ≥0}

theorem addIdentityFilterEq_2 (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => polynomialIdentityEqX _)

theorem addIdentityFilterEq (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j :=
  PrimeCharPCondition_3.addIdentity_22 h h' _

theorem valueEqZero_21 (hγ : IsWindowRangeWeight p γ) (hE : IsUniformLocal E) : S.G γ n 0 E = 0 :=
  S.zero γ _ hγ (PrimeCharPCondition_3.polynomialIdentity_4 (Nat.zero_le n) hE)

theorem eqvReflSubmoduleMatrix (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) : IsCenteredEquivariant (S.G γ n j) :=
  PrimeCharPCondition_3.eqvTop hj (S.isCenteredEquivariant γ j hγ)

theorem submoduleMatrixPolynomialIdentity (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) : IsFixedByStabilizer (lowDigits p j ∘ E) (S.G γ n j E) :=
  (S.isCenteredEquivariant γ j hγ).eqv.aevalEqU (PrimeCharPCondition_3.polynomialIdentity_4 hj hE)

theorem mulIdentity_30 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : IsUniformLocal E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E :=
  PrimeCharPCondition_3.mulIdentity_112 hj (fun β E hE => S.unit γ j β E hγ hE) β hE

theorem matrixGt_6 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) :
    IsAsymptotic (truncEntropySum W n E) (S.G γ n j E) (digitFiltration D n (fun i => if i < j then γ else 0) E) := by
  have hr := PrimeCharPCondition_3.polynomialIdentity_4 hj hE
  have h := matrixLow hj hE (S.submoduleMatrixPolynomialIdentity hγ hj hE) ((spanRange_5 (D := D) fun _ => hγ.1).eqv.aevalEqU hr)
    (S.isAsymptotic_digitFiltration γ j _ hγ hr)
  convert h using 1
  exact (spanRangeIdentity_5 hj (fun _ => hγ.1) hE).symm

theorem matrixEqMul_2 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (entropyFiltration W E) (S.G γ n j E) = j * weightMass p γ := by
  rw [matrixIdentity_88 hj hE (S.submoduleMatrixPolynomialIdentity hγ hj hE)]
  exact S.mass γ j _ hγ (PrimeCharPCondition_3.polynomialIdentity_4 hj hE)

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem lowInProof_2 (hγ : IsWindowRangeWeight p γ) (j i : ℕ) : IsBoundedWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, IsDenseHjTheory.constMeasure]

omit [W.IsDense] in
private theorem isDenseFilter : IsBoundedWeight p (1 - indicatorPrime p) := IsDenseHjTheory.constIndicatorBase.intermediateFieldGt filterIndicatorPrime.1.1

omit [W.IsDense] in
private theorem valueEqZero_388 (hγ : IsWindowRangeWeight p γ) (μ : ℝ) : (γ μ * (1 - indicatorPrime p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases h : μ ∈ windowRange p
  · simp [indicatorPrime, h]
  · simp [hγ.2 μ h]

omit [W.IsDense] [Fact p.Prime] in
private theorem addEqOne_2 : indicatorPrime p + (1 - indicatorPrime p) = 1 := by
  ext μ
  by_cases h : μ ∈ windowRange p <;> simp [indicatorPrime, h]

omit [W.IsDense] in
private theorem coeffLeTop (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • indicatorPrime p := fun μ => by
  by_cases h : μ ∈ windowRange p
  · simpa [indicatorPrime, h] using le μ
  · simp [hγ.2 μ h]

omit [W.IsDense] in
private theorem filterLam (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) : IsWindowRangeWeight p (lam • indicatorPrime p - γ) :=
  (filterIndicatorPrime.smul lam).intermediateFieldGt hγ.1.1

theorem spanRange_18 (n : ℕ) : IsCenteredEquivariant (sumMemSubmodule_2 D n) := spanRange_5 fun _ => isDenseFilter

include S in
private theorem matrixEqMin_2 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) {δ : ℕ → ℝ → ℝ≥0}
    (hδ : ∀ i, IsBoundedWeight p (δ i)) :
    conePairing (digitFiltration D n (low γ j) E) (digitFiltration D n δ E) = ∑ i ∈ Finset.range j, weightInner p γ (δ i) := by
  rw [(spanRangeIdentity (lowInProof_2 hγ j) hδ 1 hE).2.2, D.measureIdentity_2 (by have := S.seven_le; omega)]
  have e : ∀ i, ∫ μ, (low γ j i μ * δ i μ : ℝ) ∂logMeasure p = if i < j then weightInner p γ (δ i) else 0 :=
    fun i => by by_cases h : i < j <;> simp [low, h, weightInner]
  simp only [e]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

include S in
private theorem matrixEqMin_3 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (digitFiltration D n (low γ j) E) (digitFiltration D n (low γ' j') E) = (min j j' : ℕ) * weightInner p γ γ' := by
  rw [S.matrixEqMin_2 hγ hj hE (lowInProof_2 hγ' j')]
  have e : ∀ i, weightInner p γ (low γ' j' i) = if i < j' then weightInner p γ γ' else 0 := fun i => by
    by_cases h : i < j' <;> simp [low, h, weightInner]
  have r : (Finset.range j).filter (· < j') = Finset.range (min j j') := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [e, ← Finset.sum_filter, r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

include S in
private theorem matrixEqZero_25 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (digitFiltration D n (low γ j) E) (sumMemSubmodule_2 D n E) = 0 := by
  rw [sumMemSubmodule_2, S.matrixEqMin_2 hγ hj hE fun _ => isDenseFilter]
  simp only [weightInner, valueEqZero_388 hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]

include S in
private theorem matrixEqMul_9 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (digitFiltration D n (low γ j) E) (entropyFiltration W E) = j * weightMass p γ := by
  rw [← spanRangeIdentity_2 hE, S.matrixEqMin_2 hγ hj hE fun _ => IsDenseHjTheory.constIndicatorBase]
  simp [weightInner, weightMass]

private inductive GeneralPositionImpl (S : PrimePowerFiltrationSystem D) (n : ℕ) (E : MixedSampleSpace → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | supportMemIdeal {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) :
      GeneralPositionImpl S n E (S.G γ n j E) (digitFiltration D n (low γ j) E)
  | sumMemSubmodule_2 : GeneralPositionImpl S n E (sumMemSubmodule_2 D n E) (sumMemSubmodule_2 D n E)
  | top : GeneralPositionImpl S n E (entropyFiltration W E) (entropyFiltration W E)

omit [W.IsDense] in
private theorem coneIffSpan {x : W.M.F} : Cone (S.rangeEqTop n E) x ↔ ∃ y, Span (GeneralPositionImpl S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen hx =>
      rcases hx with ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl
      exacts [⟨_, .gen (.supportMemIdeal hγ hj)⟩, ⟨_, .gen .sumMemSubmodule_2⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨0, .zero⟩
    | box _ _ ih ih' => exact ih.elim fun _ hy => ih'.elim fun _ hy' => ⟨_, .box hy hy'⟩
    | smul c _ ih => exact ih.elim fun _ hy => ⟨_, .smul c hy⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen hg =>
      cases hg with
      | supportMemIdeal hγ hj => exact .gen (Or.inl ⟨_, _, hγ, hj, rfl⟩)
      | sumMemSubmodule_2 => exact .gen (Or.inr (Or.inl rfl))
      | top => exact .gen (Or.inr (Or.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact .smul c ih
    | box _ _ ih ih' => exact .box ih ih'

omit [W.IsDense] in
private theorem hjInProof (hγ : IsWindowRangeWeight p γ) (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ n j') :=
  IsDenseHjTheory.submoduleIff_11.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' (by simpa using hj))

private theorem GeneralPositionImpl.aevalEqU {S : PrimePowerFiltrationSystem D} (hE : IsUniformLocal E) {x y : W.M.F} (h : GeneralPositionImpl S n E x y) : IsFixedByStabilizer E x := by
  cases h with
  | supportMemIdeal hγ hj => exact (S.submoduleMatrixPolynomialIdentity hγ hj hE).mono (IndepIsDenseTheory.dependsOnGt _ _)
  | sumMemSubmodule_2 => exact (spanRange_18 n).eqv.aevalEqU hE
  | top => exact submoduleMatrix_3 hE.1

private theorem matrixBound_37 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) (hE : IsUniformLocal E) {x y : W.M.F}
    (hx : GeneralPositionImpl S n E x y) : conePairing (digitFiltration D n (low γ j) E) y ≤ conePairing (S.G γ n j E) x := by
  cases hx with
  | supportMemIdeal hγ' hj' =>
    rw [S.matrixEqMin_3 hγ hγ' hj hE, S.gram γ _ n j _ E hγ hγ' hj hj' hE]
  | sumMemSubmodule_2 =>
    rw [S.matrixEqZero_25 hγ hj hE]
    exact matrixNonneg (S.eqvReflSubmoduleMatrix hγ hj) (S.hjInProof hγ le_rfl hj) hE
      (((spanRange_18 n).eqv.aevalEqU hE).impMono hE.1)
  | top => rw [S.matrixEqMul_9 hγ hj hE, matrixIdentity, S.matrixEqMul_2 hγ hj hE]

private theorem matrixBound_42 (hE : IsUniformLocal E) {x y x' y' : W.M.F} (hx : GeneralPositionImpl S n E x y)
    (hx' : GeneralPositionImpl S n E x' y') : conePairing y y' ≤ conePairing x x' := by
  cases hx with
  | supportMemIdeal hγ hj => exact S.matrixBound_37 hγ hj hE hx'
  | _ =>
    cases hx' with
    | supportMemIdeal hγ hj =>
      rw [matrixIdentity, matrixIdentity _ (S.G _ _ _ _)]
      exact S.matrixBound_37 hγ hj hE (by constructor)
    | _ => exact le_rfl

private theorem exists_span_eq_maximalIdeal_card_eq_ringKrullDim (hE : IsUniformLocal E) :
    ∃ hyInProof_2, FlatComapBoundMemSpanData (truncEntropySum W n E) hyInProof_2 (IsDenseHjTheory.spanRange_7 D E) (GeneralPositionImpl S n E) := by
  obtain ⟨B, hB⟩ := hE.existsIndRangeIdentity
  obtain ⟨topInProof, -, -, comapBound, -⟩ := matrixSpanRange (D := D) hE hB
  refine ⟨_, topInProof, IsDenseHjTheory.spanRange_9 hE, ?_, ?_, ?_, fun x y x' y' => S.matrixBound_42 hE⟩
  · rintro y ⟨δ, hδ, rfl⟩
    exact comapBound δ hδ
  · intro x y h
    cases h with
    | supportMemIdeal hγ hj => exact ⟨_, lowInProof_2 hγ _, rfl⟩
    | sumMemSubmodule_2 => exact ⟨_, fun _ => isDenseFilter, rfl⟩
    | top => exact ⟨_, fun _ => IsDenseHjTheory.constIndicatorBase, (spanRangeIdentity_2 hE).symm⟩
  · intro x y h
    cases h with
    | supportMemIdeal hγ hj => exact S.matrixGt_6 hγ hj hE
    | _ => exact leAntisymmTransEq_2 (t := 0) rfl

theorem coneMatrixCondition (hE : IsUniformLocal E) : SmulBoxMatrixInfixlData {x | Cone (S.rangeEqTop n E) x} ∧
    ∀ x, Cone (S.rangeEqTop n E) x → IsPolarToInvariants x ∧ IsFixedByStabilizer E x := by
  obtain ⟨hyInProof_2, G⟩ := S.exists_span_eq_maximalIdeal_card_eq_ringKrullDim hE
  refine ⟨?_, fun x hx => ?_⟩
  · convert G.spanInProof_5 using 1
    exact Set.ext fun _ => S.coneIffSpan
  obtain ⟨y, h⟩ := S.coneIffSpan.1 hx
  obtain ⟨δ, hδ, rfl⟩ := G.submoduleSystemMembership h
  refine ⟨by simpa using (IsAsymptotic.zMod_3 hE (by have := S.seven_le; omega) hδ (G.genRefl h)).1 0, ?_⟩
  exact h.isIntegralGtPow_2 (submoduleMatrixIsClosed E).1 fun _ _ => GeneralPositionImpl.aevalEqU hE

theorem addIdentity_39 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (hj : j ≤ n) (hE : IsUniformLocal E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨hyInProof_2, G⟩ := S.exists_span_eq_maximalIdeal_card_eq_ringKrullDim hE
  refine G.xIdentity_23 (.gen (.supportMemIdeal (hγ.add hγ') hj)) ?_
  have e : low (γ + γ') j = low γ j + low γ' j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (spanRangeIdentity (lowInProof_2 hγ j) (lowInProof_2 hγ' j) 1 hE).1]
  exact .box (.gen (.supportMemIdeal hγ hj)) (.gen (.supportMemIdeal hγ' hj))

theorem powIdentity_10 (hγ : IsWindowRangeWeight p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : IsUniformLocal E) :
    S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨hyInProof_2, G⟩ := S.exists_span_eq_maximalIdeal_card_eq_ringKrullDim hE
  refine G.xIdentity_23 (.gen (.supportMemIdeal (hγ.smul c) hj)) ?_
  have e : low (c • γ) j = c • low γ j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (spanRangeIdentity (lowInProof_2 hγ j) (lowInProof_2 hγ j) c hE).2.1]
  exact .smul c (.gen (.supportMemIdeal hγ hj))

omit [W.IsDense] in
private theorem coneInProof_11 (hγ : IsWindowRangeWeight p γ) (hj : j ≤ n) : Cone (S.rangeEqTop n E) (S.G γ n j E) :=
  .gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem sumEqSpan {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, IsWindowRangeWeight p (f i))
    (hj : j ≤ n) (hE : IsUniformLocal E) : S.G (∑ i ∈ s, f i) n j E = boxSum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [boxSum] using S.powIdentity_10 IsWindowRangeWeight.aevalIff 0 hj hE
  | insert a s ha ih =>
    have h := fun i (hi : i ∈ s) => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, S.addIdentity_39 (hf a (Finset.mem_insert_self a s)) (IsWindowRangeWeight.mprInProof h) hj hE, ih h,
      spanIdentity_4 (S.coneMatrixCondition hE).1 ha fun i hi => S.coneInProof_11 (hf i hi) hj]

theorem existsSpanEqMaximalIdealCardEqRingEq (hE : IsUniformLocal E) : S.G (indicatorPrime p) n n E ⊞₂ sumMemSubmodule_2 D n E = entropyFiltration W E := by
  obtain ⟨hyInProof_2, G⟩ := S.exists_span_eq_maximalIdeal_card_eq_ringKrullDim hE
  refine G.xIdentity_23 (.box (.gen (.supportMemIdeal filterIndicatorPrime le_rfl)) (.gen .sumMemSubmodule_2)) ?_
  rw [sumMemSubmodule_2, ← (spanRangeIdentity (lowInProof_2 filterIndicatorPrime n) (fun _ => isDenseFilter) 1 hE).1,
    IsDenseHjTheory.spanIdentityMemRangeEq (γ' := fun _ => 1) (fun i hi => by simp [low, hi, addEqOne_2]) E,
    spanRangeIdentity_2 hE]
  exact .gen .top

theorem diffHj (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have hd : IsWindowRangeWeight p (γ' - γ) := hγ'.intermediateFieldGt hγ.1.1
  refine IndepIsDenseTheory.actInProof_8 (IndepIsDenseTheory.aLeExp (S.eqvReflSubmoduleMatrix hγ (hj.trans hj'))
    (S.eqvReflSubmoduleMatrix hγ hj').eqv (S.eqvReflSubmoduleMatrix hd hj').eqv (S.hjInProof hγ hj hj')) (fun _ _ => rfl)
    fun E hE => ?_
  rw [← S.addIdentity_39 hγ hd hj' hE, add_tsub_cancel_of_le le]

private theorem lamIdentity_34 (lam : ℝ≥0) (hE : IsUniformLocal E) :
    S.G (lam • indicatorPrime p) n n E ⊞₂ lam • sumMemSubmodule_2 D n E = lam • entropyFiltration W E := by
  rw [S.powIdentity_10 filterIndicatorPrime lam le_rfl hE, ← RadialMetricAction.boxIdentity, S.existsSpanEqMaximalIdealCardEqRingEq hE]

theorem lamGt_2 (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) :
    Le (S.G γ n j) fun E => lam • entropyFiltration W E :=
  IndepIsDenseTheory.actInProof_8 (IndepIsDenseTheory.aLeExp (S.eqvReflSubmoduleMatrix hγ hj)
    (S.eqvReflSubmoduleMatrix (filterIndicatorPrime.smul lam) le_rfl).eqv ((spanRange_18 n).eqv.smul lam)
    (S.diffHj hγ (filterIndicatorPrime.smul lam) (PrimePowerFiltrationSystem.coeffLeTop hγ le) hj le_rfl)) (fun _ _ => rfl)
    fun _ hE => S.lamIdentity_34 lam hE

private theorem coneLam (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) : Cone (S.rangeEqTop n E) (S.co γ lam n E) := by
  refine .box ?_ (.smul lam (.gen (Or.inr (Or.inl rfl))))
  rw [← S.addIdentityFilterEq_2]
  exact S.coneInProof_11 (filterLam hγ lam) le_rfl

theorem lamInProof_15 (hγ : IsWindowRangeWeight p γ) (lam : ℝ≥0) (n : ℕ) : IsCenteredEquivariant (S.co γ lam n) :=
  ⟨(S.isCenteredEquivariant _ n (filterLam hγ lam)).eqv.box ((spanRange_18 n).eqv.smul lam), fun _ hE =>
    ((S.coneMatrixCondition hE).2 _ (S.coneLam hγ lam)).1⟩

theorem lamIdentity_10 (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hE : IsUniformLocal E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • entropyFiltration W E := by
  have hK := (S.coneMatrixCondition hE).1
  have hd := filterLam hγ lam
  simp only [co]
  rw [← S.addIdentityFilterEq_2, ← hK.elimInProof (S.coneInProof_11 hγ le_rfl) (S.coneInProof_11 hd le_rfl)
    (hK.smul lam _ (.gen (Or.inr (Or.inl rfl)))), ← S.addIdentity_39 hγ hd le_rfl hE,
    add_tsub_cancel_of_le (PrimePowerFiltrationSystem.coeffLeTop hγ le), S.lamIdentity_34 lam hE]

theorem matrixEqLam (hγ : IsWindowRangeWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : IsUniformLocal E) :
    conePairing (S.G γ n j E) (S.co γ lam n E) = j * (lam * weightMass p γ - weightInner p γ γ) := by
  have h := (S.coneMatrixCondition hE).1.add _ (S.coneInProof_11 hγ le_rfl) _ (S.coneLam hγ lam) _ (S.coneInProof_11 hγ hj)
  rw [S.lamIdentity_10 hγ le hE, matrixIdentity_2, matrixIdentity, S.matrixEqMul_2 hγ hj hE,
    S.gram γ γ n j n E hγ hγ hj le_rfl hE, min_eq_left hj] at h
  linear_combination -h

theorem matrixEqZero_5 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MixedSampleSpace → ZMod (p ^ n)}
    (hE : IsUniformLocal fun ω α => E α ω) :
    ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧ (∀ α x, Cone (S.rangeEqTop n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, IsPolarToInvariants x ∧ IsFixedByStabilizer (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.rangeEqTop n (E α)) x → Cone (S.rangeEqTop n (E α')) x' →
        conePairing x x' = 0 := by
  obtain ⟨hu, hi⟩ := iffCardSubmoduleIndep.1 hE
  obtain ⟨ℒ, coneInProof_45, sub, hN, -⟩ :=
    matrixIdentity_183 hi (fun α => (S.coneMatrixCondition (hu α)).1) fun α x hx => (S.coneMatrixCondition (hu α)).2 x hx
  refine ⟨ℒ, coneInProof_45, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' => ?_⟩
  have h2 : IsUniformLocal (pairVariables (E α) (E α')) := hE.comp (cardEqFintypeCardCardSubtype
    ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ α'))
    fun y => ⟨Pi.single α y.1 + Pi.single α' y.2, by simp [e, e.symm]⟩)
  have h1 := (S.coneMatrixCondition (hu α)).2 x hx
  have h := IndepIsDenseTheory.matrixIdentity_51 h2.pEqZero h1.1 h1.2 (submoduleMatrixIsClosed _).1.zero
    ((S.coneMatrixCondition (hu α')).2 x' hx').2
  rwa [boxEqTop, matrixEqZero_2] at h

end PrimePowerFiltrationSystem
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules
