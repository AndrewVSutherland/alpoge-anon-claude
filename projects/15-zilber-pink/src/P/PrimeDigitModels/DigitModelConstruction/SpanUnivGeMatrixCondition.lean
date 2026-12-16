module

public import P.PrimeDigitModels.DigitModelConstruction.SubmoduleZMod
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.DistEqZeroBot
import P.PrimeDigitModels.DigitModelConstruction.FlatForallIff
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.PrimeDigitModels.DigitModelConstruction.Reindex
import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData (Is subringInProof_3 top)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is (top)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.Is
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.subringInProof_3
export _root_.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.subringInProof_3 (monoSubsetUnionLeft)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.FamElimInrDepNilData.subringInProof_3
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory (dependsOnGt submoduleInjective_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (on)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory (existsIndRangeIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight
export _root_.ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight (smul intermediateFieldGt)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsBoundedWeight
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
export _root_.ArithmeticProofFramework.ResidueGeometry.Loc (comp)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Loc
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixIdentity_97 zModZMod cardInProof_25 memMapInvFunEq cardIdentity_13 cardIdentityCard)
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixIdentity_174)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory (spanIdentity_9)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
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

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {η l : ℝ}

theorem indicatorBaseIdentity_2 (η l μ : ℝ) : windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := by
  unfold windowIndicator
  by_cases h : μ ∈ window η l <;> simp [h]

theorem indicatorBase_6 (η l : ℝ) : IsBoundedWeight p (1 - windowIndicator η l) :=
  IsBoundedWeight.intermediateFieldGt (p := p) (IsBoundedWeight.const (p := p) 1) (indicatorBase_2 (p := p) η l).1

omit [Fact p.Prime] in
theorem IsBoundedWeight.computableGt_2 {γ : ℝ → ℝ≥0} [Fact p.Prime] (h : IsBoundedWeight p γ) (c : Prop) [Decidable c] :
    IsBoundedWeight p (if c then γ else 0) := by
  split_ifs
  · exact h
  · exact IsBoundedWeight.const 0

variable [W.IsDense]

theorem indicatorIdentityIdentity_2 {n k : ℕ} (hk : k < n) {L : MixedSampleSpace → ZMod (p ^ n)} (hL : IsUniformLocal L) (γ : ℝ → ℝ≥0) :
    digitFiltration D n (fun i => if i = k then γ else 0) L = D.weightedFiltration γ (digitAt p k ∘ L) := by
  unfold digitFiltration
  have hz : ∀ i ∈ Finset.range n, D.weightedFiltration (if i = k then γ else 0) (digitAt p i ∘ L) =
      if i = k then D.weightedFiltration γ (digitAt p k ∘ L) else 0 := by
    intro i hi
    split_ifs with h
    · rw [h]
    · exact D.aevalIff (hL.comp (zModZMod (Finset.mem_range.1 hi)))
  rw [spanIdentity hz]
  exact SupportSingleSubsetIsDenseTheory.spanIdentity_9 (Finset.mem_range.2 hk) _

namespace HBBLeOfPowLePowLeftTheory
open ArithmeticProofFramework.RadialMetricAction
private noncomputable def spanRangeSubmoduleZMod (D : PrimeDigitModel W) (η l : ℝ) (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  digitFiltration D (j + 1) (liftDigitWeight η l j ϱ γ) (submoduleZMod_52 E₁ E₂ v) ⊞₂ digitFiltration D (j + 1) (liftDigitWeight η l j ϱ 0)
      (onePointZMod_2 E₁ E₂ v)

private noncomputable def indicatorIdentityIndicatorBase (D : PrimeDigitModel W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0)
    (E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1)))
    (v : OnePoint (ZMod p)) : W.M.F :=
  D.weightedFiltration (γ * (1 - windowIndicator η l)) (onePointZMod (digitAt p 0 ∘ E₁) (digitAt p 0 ∘ E₂) v) ⊞₂
    D.weightedFiltration (γ * windowIndicator η l) (onePointZMod (digitAt p j ∘ E₁) (digitAt p j ∘ E₂) v)

variable {j : ℕ} {ϱ : ℝ≥0} {γ : ℝ → ℝ≥0} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))}

private theorem indicatorBase_8 (hγ : IsBoundedWeight p γ) : IsBoundedWeight p (γ * (1 - windowIndicator η l)) :=
  hγ.mul (indicatorBase_6 η l)

private theorem indicatorBase_7 (hγ : IsBoundedWeight p γ) : IsBoundedWeight p (γ * windowIndicator η l) :=
  hγ.mul (indicatorBase_2 η l)

private theorem spanRangeIdentity_37 (hU : IsUniformLocal (pairVariables E₁ E₂)) (hγ : IsBoundedWeight p γ)
    (v : OnePoint (ZMod p)) :
    indicatorIdentityIndicatorBase D η l j γ E₁ E₂ v = digitFiltration D (j + 1)
      ((fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0) + fun i => if i = j then γ *
          windowIndicator η l else 0)
      (submoduleZMod_52 E₁ E₂ v) := by
  have hVolumeIdentity : IsUniformLocal (submoduleZMod_52 E₁ E₂ v) := (indepIff.1 (submoduleZMod_50 v hU)).1
  rw [(spanRangeIdentity (fun i => (indicatorBase_8 hγ).computableGt_2 (i = 0))
      (fun i => (indicatorBase_7 hγ).computableGt_2 (i = j)) 1 hVolumeIdentity).1, indicatorIdentityIdentity_2 (Nat.succ_pos j) hVolumeIdentity,
      indicatorIdentityIdentity_2 (Nat.lt_succ_self j) hVolumeIdentity,
    zModIdentity_35 E₁ E₂ v (Nat.succ_pos j), zModIdentity_35 E₁ E₂ v (Nat.lt_succ_self j)]
  rfl

private theorem submoduleZModIndepIffEq (hU : IsUniformLocal (pairVariables E₁ E₂)) (hγ : IsBoundedWeight p γ) (v : OnePoint (ZMod p)) :
    spanRangeSubmoduleZMod D η l j ϱ γ E₁ E₂ v = ϱ • onePointZMod_13 D η l j E₁ E₂ ⊞₂ indicatorIdentityIndicatorBase D η l j γ E₁ E₂ v := by
  classical
  have independentInProof_3 := submoduleZMod_50 v hU
  obtain ⟨hIndepIff_17, hIndepIff_16, -⟩ := indepIff.1 independentInProof_3
  obtain ⟨hIndepIff_18, hIndepIff_34, -⟩ := indepIff.1 hU
  obtain ⟨𝒦, spanInProof_19⟩ := existsFlatIndicatorIdentity (E := ![submoduleZMod_52 E₁ E₂ v, onePointZMod_2 E₁ E₂ v]) D (coordGt_2.2 independentInProof_3)
  have hA1 : IsBoundedWeight p (windowIndicator η l) := indicatorBase_2 η l
  set A : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0 with hAEqAdd
  set B : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0 with hBdefImpl
  set B' : ℕ → ℝ → ℝ≥0 := fun i => if i = j then γ * windowIndicator η l else 0 with hLogHeight_13
  have hLamMembership : ∀ i, IsBoundedWeight p (A i) := fun i => hA1.computableGt_2 _
  have hBLtP : ∀ i, IsBoundedWeight p (B i) := fun i => (indicatorBase_8 hγ).computableGt_2 _
  have hIndicatorBaseIdentity_2 : ∀ i, IsBoundedWeight p (B' i) := fun i => (indicatorBase_7 hγ).computableGt_2 _
  have hBB' : ∀ i, IsBoundedWeight p ((B + B') i) := fun i => IsBoundedWeight.add (hBLtP i) (hIndicatorBaseIdentity_2 i)
  have hP : liftDigitWeight η l j ϱ γ = ϱ • A + (B + B') := by
    funext i μ
    simp only [liftDigitWeight, hAEqAdd, hBdefImpl, hLogHeight_13, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp [add_assoc]
  have hP0 : liftDigitWeight η l j ϱ 0 = ϱ • A := by
    funext i μ
    simp only [liftDigitWeight, hAEqAdd, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hSmulIdentity_5 : ∀ i, IsBoundedWeight p ((ϱ • A) i) := fun i => IsBoundedWeight.smul (hLamMembership i) ϱ
  have hsum := spanRangeIdentity (D := D) hSmulIdentity_5 hBB' 0 hIndepIff_17
  have hsmulImpl : ∀ {E : MixedSampleSpace → ZMod (p ^ (j + 1))}, IsUniformLocal E → digitFiltration D (j + 1) (ϱ • A) E = ϱ • digitFiltration D
      (j + 1) A E :=
    fun hE => (spanRangeIdentity (D := D) hLamMembership hLamMembership ϱ hE).2.1
  have hupImpl : ∀ {E : MixedSampleSpace → ZMod (p ^ (j + 1))}, IsUniformLocal E → digitFiltration D (j + 1) A E =
      (windowDigitFiltration D η l j).up (j + 1) E :=
    fun hE => (spanRangeIdentity_5 (D := D) (Nat.le_succ j) (γ := fun _ => windowIndicator η l) (fun _ => hA1) hE).symm
  have hMulBound_31 : digitFiltration D (j + 1) (B + B') (submoduleZMod_52 E₁ E₂ v) = indicatorIdentityIndicatorBase D η l j γ E₁ E₂ v :=
    (spanRangeIdentity_37 hU hγ v).symm
  have mBImpl : digitFiltration D (j + 1) (B + B') (submoduleZMod_52 E₁ E₂ v) ∈ 𝒦 :=
      by simpa using SubmoduleZModFlatFlatData.spanRange_2 spanInProof_19 hBB' 0
  have hFlatIdentity_2 := spanInProof_19.flat
  have hSmulIdentity_7 := hFlatIdentity_2.smul ϱ (digitFiltration D (j + 1) A (submoduleZMod_52 E₁ E₂ v))
      (by simpa using SubmoduleZModFlatFlatData.spanRange_2 spanInProof_19 hLamMembership 0)
  have hSmulIdentity_8 := hFlatIdentity_2.smul ϱ (digitFiltration D (j + 1) A (onePointZMod_2 E₁ E₂ v))
      (by simpa using SubmoduleZModFlatFlatData.spanRange_2 spanInProof_19 hLamMembership 1)
  unfold spanRangeSubmoduleZMod onePointZMod_13
  rw [hP, hP0, hsum.1, hsmulImpl hIndepIff_17, hsmulImpl hIndepIff_16, hFlatIdentity_2.elimInProof hSmulIdentity_7 mBImpl hSmulIdentity_8, boxMidIdentityEq _ (ϱ • _),
    ← hFlatIdentity_2.elimInProof hSmulIdentity_7 hSmulIdentity_8 mBImpl, ← boxIdentity, submoduleZModIdentity_3 v hU hLamMembership (D := D), hupImpl hIndepIff_18, hupImpl hIndepIff_34,
    hMulBound_31]


private theorem matrixIdentity_749 (hU : IsUniformLocal (pairVariables E₁ E₂)) (hγ : IsBoundedWeight p γ) :
    ∃ n', L2Filtration.IsOpposite (onePointZMod_13 D η l j E₁ E₂) n' ∧ IsPolarToInvariants (onePointZMod_13 D η l j E₁ E₂) ∧
      (∀ x, IsRenamingInvariant x → L2Filtration.PairingsCancelOnSteps (onePointZMod_13 D η l j E₁ E₂) n' x ∧ conePairing (onePointZMod_13 D η l j E₁ E₂) x = 0) ∧
      ∀ v, L2Filtration.PairingsCancelOnSteps (onePointZMod_13 D η l j E₁ E₂) n' (indicatorIdentityIndicatorBase D η l j γ E₁ E₂ v) ∧
        conePairing (indicatorIdentityIndicatorBase D η l j γ E₁ E₂ v) (onePointZMod_13 D η l j E₁ E₂) = 0 := by
  classical
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hU
  have hA : IsBoundedWeight p (windowIndicator η l) := indicatorBase_2 η l
  have hcaseImpl : ∀ μ, windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := indicatorBaseIdentity_2 η l
  set a : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0 with mvPowerSeriesSlice
  set c : ℕ → ℝ → ℝ≥0 := fun i => if i < j then 1 - windowIndicator η l else 1 with submoduleInProof_696
  have ha : ∀ i, IsBoundedWeight p (a i) := fun i => hA.computableGt_2 _
  have hc : ∀ i, IsBoundedWeight p (c i) := fun i => by
    simp only [c]; split_ifs; exacts [indicatorBase_6 η l, IsBoundedWeight.const 1]
  have hac : a + c = fun _ => 1 := by
    funext i μ
    by_cases h : i < j
    · rcases hcaseImpl μ with e | e <;> simp [a, c, h, e]
    · simp [a, c, h]
  have hV : onePointZMod_13 D η l j E₁ E₂ = digitFiltration D (j + 1) a E₁ ⊞₂ digitFiltration D (j + 1) a E₂ :=
    congrArg₂ (· ⊞₂ ·) (spanRangeIdentity_5 (Nat.le_succ j) (fun _ => hA) h₁)
        (spanRangeIdentity_5 (Nat.le_succ j) (fun _ => hA) h₂)
  set pointSubmodule := digitFiltration D (j + 1) c E₁ ⊞₂ digitFiltration D (j + 1) c E₂ with pointSubmoduleSpanRange
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hU
  obtain ⟨𝒦, spanInProof_19⟩ := existsFlatIndicatorIdentity (n := j + 1) D (coordGt_2.2 hU)
  have hmem : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (δ i)) →
      digitFiltration D (j + 1) δ E₁ ⊞₂ digitFiltration D (j + 1) δ E₂ ∈ 𝒦 := fun hδ =>
    spanInProof_19.flat.box _ (spanInProof_19.spanRange_2 hδ 0) _ (spanInProof_19.spanRange_2 hδ 1)
  have hvar : B.SetoidKerCondition (fun ω α => ![E₁, E₂] α ω) := fun {ω ω'} h => by
    rw [← hB] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (E₁ ω, E₂ ω) = (E₁ ω', E₂ ω') from h)
    funext α; fin_cases α <;> simp [h1, h2]
  have hon : ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ B.subringInProof_3 x := fun x hx =>
    ⟨spanInProof_19.topInProof_2 x hx, IsFixedByStabilizer.on (spanInProof_19.fix x hx) hvar⟩
  have m₁ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (δ i)) → digitFiltration D (j + 1) δ E₁ ∈ 𝒦 :=
    fun hδ => spanInProof_19.spanRange_2 hδ 0
  have m₂ : ∀ {δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedWeight p (δ i)) → digitFiltration D (j + 1) δ E₂ ∈ 𝒦 :=
    fun hδ => spanInProof_19.spanRange_2 hδ 1
  have hsum : onePointZMod_13 D η l j E₁ E₂ ⊞₂ pointSubmodule = FamElimInrDepNilData.top W B := by
    rw [hV, pointSubmoduleSpanRange, spanInProof_19.flat.elimBoxEq_2 (m₁ ha) (m₂ ha) (m₁ hc) (m₂ hc),
      ← (spanRangeIdentity ha hc 1 h₁).1, ← (spanRangeIdentity ha hc 1 h₂).1, hac,
      spanRangeIdentity_2 h₁, spanRangeIdentity_2 h₂, ← (entropyFiltration_pair_and_orthogonal_of_indep h₁₂).1,
      FamElimInrDepNilData.Is.top hB]
  have hVmemImpl : onePointZMod_13 D η l j E₁ E₂ ∈ 𝒦 := hV ▸ hmem ha
  obtain ⟨ihInProof_2, hMatrixConditionEqTop_3, hHcritAevalIdentity, hcrit⟩ := aevalIdentity_5 (hon _ hVmemImpl) (hon _ (hmem hc)) hsum
  refine ⟨_, ihInProof_2, (hon _ hVmemImpl).1, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨k, e, -⟩ := matrixIdentity_97 ihInProof_2 ⟨(hon _ hVmemImpl).1, FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft (hon _ hVmemImpl).2⟩
      ⟨hMatrixConditionEqTop_3, FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft hHcritAevalIdentity⟩ hx
    exact ⟨k, e⟩
  have hFG := submoduleZMod_50 v hU
  obtain ⟨hF, hG, hIndepIff_24⟩ := indepIff.1 hFG
  obtain ⟨hCoordGt, hCoordGt_2⟩ := existsFlatIndicatorIdentity (n := j + 1) D (coordGt_2.2 hFG)
  have hVv : onePointZMod_13 D η l j E₁ E₂ = digitFiltration D (j + 1) a (submoduleZMod_52 E₁ E₂ v) ⊞₂ digitFiltration D (j + 1) a
      (onePointZMod_2 E₁ E₂ v) :=
    hV.trans (submoduleZModIdentity_3 v hU ha).symm
  have hMonotoneEqMono : onePointZMod_13 D η l j E₁ E₂ ∈ hCoordGt := hVv ▸ hCoordGt_2.flat.box _ (hCoordGt_2.spanRange_2 ha 0) _ (hCoordGt_2.spanRange_2 ha 1)
  have hPointSubmoduleEqBy_2 : pointSubmodule ∈ hCoordGt := by
    rw [pointSubmoduleSpanRange, ← submoduleZModIdentity_3 v hU hc]; exact hCoordGt_2.flat.box _ (hCoordGt_2.spanRange_2 hc 0) _ (hCoordGt_2.spanRange_2 hc 1)
  set b : ℕ → ℝ → ℝ≥0 :=
    (fun i => if i = 0 then γ * (1 - windowIndicator η l) else 0) + fun i => if i = j then γ * windowIndicator η l
        else 0 with hcposInProof_3
  have hb : ∀ i, IsBoundedWeight p (b i) := fun i => ((indicatorBase_8 hγ).computableGt_2 _).add
      ((indicatorBase_7 hγ).computableGt_2 _)
  have hu : indicatorIdentityIndicatorBase D η l j γ E₁ E₂ v = digitFiltration D (j + 1) b (submoduleZMod_52 E₁ E₂ v) :=
    spanRangeIdentity_37 hU hγ v
  have hum : indicatorIdentityIndicatorBase D η l j γ E₁ E₂ v ∈ hCoordGt := hu ▸ hCoordGt_2.spanRange_2 hb 0
  have hSubmoduleZModIdentity_15 : B.SetoidKerCondition (fun ω α => ![submoduleZMod_52 E₁ E₂ v, onePointZMod_2 E₁ E₂ v] α ω) := fun {ω ω'} h =>
    (PolynomialIdentityCondition_2.cardEqLinearMap (submoduleZMod_51 E₁ E₂ v) ω ω').1 (hvar h)
  refine ⟨(hcrit _ (IsFixedByStabilizer.on (hCoordGt_2.fix _ hum) hSubmoduleZModIdentity_15)).2 (le_of_eq ?_), ?_⟩
  · rw [← hsum]
    exact hCoordGt_2.flat.add _ hMonotoneEqMono _ hPointSubmoduleEqBy_2 _ hum
  have hSpanRangeIdentity_3 : digitFiltration D (j + 1) a (submoduleZMod_52 E₁ E₂ v) ∈ hCoordGt := hCoordGt_2.spanRange_2 ha 0
  have hSpanRangeIdentity_8 : digitFiltration D (j + 1) a (onePointZMod_2 E₁ E₂ v) ∈ hCoordGt := hCoordGt_2.spanRange_2 ha 1
  rw [hVv, hCoordGt_2.flat.add _ hSpanRangeIdentity_3 _ hSpanRangeIdentity_8 _ hum, hu]
  have hnb := spanRange_5 (D := D) (j := j + 1) hb
  rw [matrixEqZero_3 hIndepIff_24 (hnb.isCentered _ hF) (Eqv.aevalEqU hnb.eqv hF)
      (Eqv.aevalEqU (spanRange_5 (D := D) (j := j + 1) ha).eqv hG),
    (spanRangeIdentity hb ha 1 hF).2.2, add_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz : ∀ μ, b i μ * a i μ = 0 := fun μ => by
    by_cases h : i < j
    · have hij : i ≠ j := Nat.ne_of_lt h
      by_cases h0 : i = 0
      · subst h0
        rcases hcaseImpl μ with e | e <;> simp [a, b, h, hij, e]
      · simp [a, b, h, hij, h0]
    · simp [a, h]
  simp [← NNReal.coe_mul, hz]

private theorem powEqMul_38 (hparImpl : IsAdmissibleWindow p η l) (hU : IsUniformLocal (pairVariables E₁ E₂)) :
    radius (onePointZMod_13 D η l j E₁ E₂) ^ 2 = 2 * (j * windowMass η) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := indepIff.1 hU
  have hp3 : 3 ≤ p := le_trans (by norm_num) hparImpl.seven_le
  have hA : IsBoundedWeight p (windowIndicator η l) := indicatorBase_2 η l
  have hr₁ : IsUniformLocal (lowDigits p j ∘ E₁) := IsUniformLocal.comp h₁ (polynomialIdentityZMod (Nat.le_succ j))
  have hr₂ : IsUniformLocal (lowDigits p j ∘ E₂) := IsUniformLocal.comp h₂ (polynomialIdentityZMod (Nat.le_succ j))
  have hMulBound_31 : ∀ i : ℕ, IsBoundedWeight p ((fun _ : ℕ => windowIndicator η l) i) := fun _ => hA
  have hConeIdentity_3 := spanRange_5 (D := D) (j := j) hMulBound_31
  have hsq : ∀ {E : MixedSampleSpace → ZMod (p ^ j)}, IsUniformLocal E → radius (digitFiltration D j (fun _ => windowIndicator η l) E) ^ 2 =
      j * windowMass η := by
    intro E hE
    rw [← matrixEqPow, (spanRangeIdentity hMulBound_31 hMulBound_31 1 hE).2.2, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, PrimeDigitModel.measureIdentity_2 D hp3, ← (IsAdmissibleWindow.indicatorBaseIdentity hparImpl).1]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]
  have hip : conePairing (digitFiltration D j (fun _ => windowIndicator η l) (lowDigits p j ∘ E₁))
      (digitFiltration D j (fun _ => windowIndicator η l) (lowDigits p j ∘ E₂)) = 0 :=
    matrixEqZero_3 (Indep.mono h₁₂ (ExportDependsOnTheory.dependsOnGt E₁ (lowDigits p j))
        (ExportDependsOnTheory.dependsOnGt E₂ (lowDigits p j)))
      (hConeIdentity_3.isCentered _ hr₁) (Eqv.aevalEqU hConeIdentity_3.eqv hr₁) (Eqv.aevalEqU hConeIdentity_3.eqv hr₂)
  show radius (digitFiltration D j (fun _ => windowIndicator η l) (lowDigits p j ∘ E₁) ⊞₂ digitFiltration D j (fun _ => windowIndicator η l)
      (lowDigits p j ∘ E₂)) ^ 2 = _
  rw [powEqMatrix, hsq hr₁, hsq hr₂, hip]
  ring

private theorem zMod_195 (hU : IsUniformLocal (pairVariables E₁ E₂)) {i : ℕ} (hi : i < j + 1)
    (v : OnePoint (ZMod p)) :
    IsUniformLocal (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v) :=
  (indepIff.1 (zModInfty (zMod_31 hU hi) v).1).1

private theorem injEqInfty {e e' : MixedSampleSpace → ZMod p} (v : OnePoint (ZMod p)) :
    IsDeterminedBy (onePointZMod e e' v) (pairVariables e e') := by
  cases v with
  | infty => exact ExportDependsOnTheory.submoduleInjective_2 e e'
  | coe s => exact ExportDependsOnTheory.dependsOnGt (pairVariables e e') fun x => x.1 + (s.val : ZMod p) * x.2

private theorem indepZMod_4 (hU : IsUniformLocal (pairVariables E₁ E₂)) (hj : 0 < j) :
    Indep (pairVariables (digitAt p 0 ∘ E₁) (digitAt p 0 ∘ E₂)) (pairVariables (digitAt p j ∘ E₁) (digitAt p j ∘ E₂)) := by
  have h := zModGt (coordGt_2.2 hU)
  exact indepGt_3 h (fun a => (a.2 : ℕ) = 0)
      (fun _ _ hω => Prod.ext (hω (0, 0) rfl) (hω (1, 0) rfl))
    fun _ _ hω => Prod.ext (hω (0, ⟨j, by omega⟩) (by simp; omega))
      (hω (1, ⟨j, by omega⟩) (by simp; omega))

private theorem indicatorBaseEqZero_4 (μ : ℝ) : (γ * (1 - windowIndicator η l)) μ * (γ * windowIndicator η l) μ = 0 := by
  rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]

private theorem indicatorBaseIdentity_5 : γ * (1 - windowIndicator η l) + γ * windowIndicator η l = γ := by
  funext μ
  rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h]

omit [GaussianGeometry.IsDense W] in
private theorem spanInProof_4 {n n' : W.M.F} (h : L2Filtration.IsOpposite n n') {σ : Type} (t : Finset σ)
    (u : σ → W.M.F)
    (hu : ∀ i ∈ t, L2Filtration.PairingsCancelOnSteps n n' (u i)) : L2Filtration.PairingsCancelOnSteps n n' (boxSum t u) := by
  simp only [← Finset.mem_toList] at hu; unfold boxSum; generalize t.toList = L at hu
  induction L with
  | nil => exact (h.sEqStep 0).2 (by simp)
  | cons a L ih => exact h.stepInProof (hu a (by simp)) (ih fun i hi => hu i (by simp [hi]))

private theorem indepGt {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) : Indep Z fun _ : MixedSampleSpace => () :=
  ⟨hZImpl, Loc.comp hZImpl fun _ => (), fun c z => by
    rw [ExportDependsOnTheory.oneIdentity_10 (fun _ => Subsingleton.elim _ _ : ∀ _ : MixedSampleSpace, () = z), mul_one]
    simp⟩

private theorem spanUnivIdentity_9 (hU : IsUniformLocal (pairVariables E₁ E₂)) (hγ : IsBoundedWeight p γ) :
    ∃ hyInProof_2, L2Filtration.IsOpposite (spanUniv_4 W (j + 1) ![E₁, E₂]) hyInProof_2 ∧
      (∀ x, IsRenamingInvariant x → L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) ![E₁, E₂]) hyInProof_2 x ∧ conePairing
          (spanUniv_4 W (j + 1) ![E₁, E₂]) x = 0) ∧
      ∀ v, L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) ![E₁, E₂]) hyInProof_2 (spanRangeSubmoduleZMod D η l j ϱ γ E₁ E₂ v) := by
  have hU2Impl : IsUniformLocal fun ω α => ![E₁, E₂] α ω := coordGt_2.2 hU
  obtain ⟨B, hB, -⟩ := IsUniformLocal.rangeIdentity hU2Impl (indepGt hU2Impl.1)
  obtain ⟨hyInProof_2, ihInProof_2, ⟨hXN, hXB⟩, ⟨hHBB_2, hHBB_3⟩, -, hcongInProof_3⟩ := existsSpanUnivMatrixCondition (W := W) hU2Impl hB
  refine ⟨hyInProof_2, ihInProof_2, fun x hx => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2, -⟩ := matrixIdentity_97 ihInProof_2 ⟨hXN, FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft hXB⟩ ⟨hHBB_2, FamElimInrDepNilData.subringInProof_3.monoSubsetUnionLeft hHBB_3⟩ hx
    exact ⟨h1, h2⟩
  have valuationLtOne_7 : ∀ i, IsDeterminedBy (pairVariables (digitAt p i ∘ E₁) (digitAt p i ∘ E₂))
      (fun ω α => digitAt p i (![E₁, E₂] α ω)) :=
    fun i _ _ e => Prod.ext (congrFun e 0) (congrFun e 1)
  have hSubmoduleMatrixZMod : ∀ i < j + 1, ∀ x : W.M.F, IsFixedByStabilizer (pairVariables (digitAt p i ∘ E₁) (digitAt p i ∘ E₂)) x →
      L2Filtration.PairingsCancelOnSteps (spanUniv_4 W (j + 1) ![E₁, E₂]) hyInProof_2 x := fun i hi x hx =>
    hcongInProof_3 i hi x (IsFixedByStabilizer.mono hx (valuationLtOne_7 i))
  unfold spanRangeSubmoduleZMod digitFiltration
  refine ihInProof_2.stepInProof (spanInProof_4 ihInProof_2 _ _ fun i hi => ?_) (spanInProof_4 ihInProof_2 _ _ fun i hi => ?_)
  · have hi' := Finset.mem_range.1 hi
    rw [zModIdentity_35 E₁ E₂ v hi']
    exact hSubmoduleMatrixZMod i hi' _ (submoduleMatrixIndicatorIdentity D (zMod_31 hU hi') (exactsConst hγ i) v)
  · have hi' := Finset.mem_range.1 hi
    obtain ⟨h1, h2, -⟩ := indepIff.1 (zMod_31 hU hi')
    have hP := exactsConst (p := p) (η := η) (l := l) (j := j) (ϱ := ϱ) (IsBoundedWeight.const 0) i
    rw [zModIdentity_49 E₁ E₂ v i]
    rcases v with _ | v
    exacts [hSubmoduleMatrixZMod i hi' _ (IsFixedByStabilizer.mono (Eqv.aevalEqU (D.eqv _ hP) h1) fun _ _ e => congrArg Prod.fst e),
      hSubmoduleMatrixZMod i hi' _ (IsFixedByStabilizer.mono (Eqv.aevalEqU (D.eqv _ hP) h2) fun _ _ e => congrArg Prod.snd e)]

end HBBLeOfPowLePowLeftTheory

variable {j : ℕ} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂))

include hE

open HBBLeOfPowLePowLeftTheory in
theorem spanUnivGeMatrixCondition_3 (h : IsAdmissibleWindow p η l) {ϱ : ℝ≥0} {γ} (hγ : IsBoundedWeight p γ) {q y : PrimePowerFiltrationRule W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (instValuationSubringMax : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (q L) (liftDigitFiltration D η l j ϱ γ L))
    (ny : ∀ L, IsUniformLocal L → IsAsymptotic (truncEntropySum W (j + 1) L) (y L) (liftDigitFiltration D η l j ϱ 0 L))
        (C : Finset (OnePoint (ZMod p))) (s) :
    radius (fibZMod p C (lab q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p ≤
        radius (fibZMod p C (lab q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      IsAsymptotic (spanUniv_4 W (j + 1) ![E₁, E₂]) (fibZMod p C (lab q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • onePointZMod_13 D η l j E₁ E₂ ⊞₂ indicatorIdentityZMod D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, IsPolarToInvariants (fibZMod p C (lab q y E₁ E₂) s ⊞₂ t • spanUniv_4 W (j + 1) ![E₁, E₂])) := by
  have h1 := indicatorBase_8 (η := η) (l := l) hγ
  have h2 := indicatorBase_7 (η := η) (l := l) hγ
  obtain ⟨hyInProof_2, ihInProof_2, hinv, edgeInProof_6⟩ := spanUnivIdentity_9 (D := D) (η := η) (l := l) (ϱ := ϱ) hE hγ
  have hc := cardInProof_25 ihInProof_2 C (fun v _ => edgeInProof_6 v) (fun v _ =>
    let ⟨hL1Impl, hL2, _⟩ := indepIff.1 (zModInfty hE v).1
    transcendentalEqAdjoin v hE (le_trans (by norm_num) h.seven_le) (exactsConst hγ)
        (exactsConst (IsBoundedWeight.const 0))
      (Eqv.aevalEqU hq hL1Impl) (Eqv.aevalEqU hy hL2) (instValuationSubringMax _ hL1Impl) (ny _ hL2)) s
  obtain ⟨n', hMatrixIdentity_246, -, hHfhol_2, hV⟩ := matrixIdentity_749 (D := D) (η := η) (l := l) (γ := γ) hE hγ
  have hMulBound_31 : fibZMod p C (indicatorIdentityIndicatorBase D η l j γ E₁ E₂) s = indicatorIdentityZMod D η l j γ C E₁ E₂ s := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have e : indicatorIdentityIndicatorBase D η l 0 γ E₁ E₂ = fun v =>
          D.weightedFiltration (γ * (1 - windowIndicator η l) + γ * windowIndicator η l) (onePointZMod (digitAt p 0 ∘ E₁) (digitAt p 0 ∘ E₂) v) := by
        funext v
        rw [PrimeDigitModel.add D h1 h2 (zMod_195 hE (by omega) v)]
        rfl
      rw [e, indicatorIdentityZMod]
      exact indicatorIdentityIdentity_5 D (zMod_31 hE (by omega)) h1 C s h2 (indicatorBaseEqZero_4)
    · exact PrimeDigitModel.indicatorIdentityIdentity D (zMod_31 hE (by omega))
        (indepZMod_4 hE hj) h1 C _ (fun v _ => IsFixedByStabilizer.mono
          (Eqv.aevalEqU (D.eqv _ h2) (zMod_195 hE (by omega) v)) (injEqInfty v)) s
  have hBaseChangeIdentity_3 : fibZMod p C (spanRangeSubmoduleZMod D η l j ϱ γ E₁ E₂) s =
      indicatorIdentityZMod D η l j γ C E₁ E₂ s ⊞₂ ((C.card : ℝ≥0) * ϱ) • onePointZMod_13 D η l j E₁ E₂ := by
    rw [memMapInvFunEq (fun v _ => (submoduleZModIndepIffEq hE hγ v).trans (boxMidIdentityEq _ _)),
      cardIdentity_13 hMatrixIdentity_246 (fun v _ => (hV v).1) ϱ s, hMulBound_31]
  have hHBB : L2Filtration.PairingsCancelOnSteps (onePointZMod_13 D η l j E₁ E₂) n' (indicatorIdentityZMod D η l j γ C E₁ E₂ s) :=
    hMulBound_31 ▸ cardIdentityCard hMatrixIdentity_246 (fun v _ => (hV v).1) s
  have hMatrixIdentity_75 : conePairing (onePointZMod_13 D η l j E₁ E₂) (indicatorIdentityZMod D η l j γ C E₁ E₂ s) = 0 := by
    rw [← hMulBound_31, matrixIdentity_174 hMatrixIdentity_246 (fun v _ => (hV v).1) s]
    exact Finset.sum_eq_zero fun v _ => by rw [matrixIdentity]; exact (hV v).2
  have hCLeHi : radius (indicatorIdentityZMod D η l j γ C E₁ E₂ s) ^ 2 =
      ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p := by
    have hm := PrimeDigitModel.measureIdentity_2 D (by have := h.seven_le; omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [indicatorIdentityZMod, ← indicatorIdentityIdentity_5 D (zMod_31 hE (by omega)) h1 C s h2 (indicatorBaseEqZero_4),
        indicatorBaseIdentity_5, indicatorIdentityEqIntegral D (zMod_31 hE (by omega)) hγ C s, hm]
    · rw [indicatorIdentityZMod, powEqMatrix, matrixEqZero_3 (indepZMod_4 hE hj)
        (matrixConditionGtIndicatorIdentity D (zMod_31 hE (by omega)) h1 C s)
            (submoduleMatrixGtIndicatorIdentity_2 D (zMod_31 hE (by omega)) h1 C s)
        (submoduleMatrixGtIndicatorIdentity_2 D (zMod_31 hE (by omega)) h2 C s), indicatorIdentityEqIntegral D
            (zMod_31 hE (by omega)) h1 C s,
        indicatorIdentityEqIntegral D (zMod_31 hE (by omega)) h2 C s, hm]
      obtain ⟨hAevalGtElim, hQi, -⟩ := (powEqIntegral_2 C).choose_spec
      have hfin : MeasureTheory.IsFiniteMeasure (logMeasure p) := hm ▸ PrimeDigitModel.isFiniteMeasureInProof D
      have hsupp : logMeasure p (Set.Ico 1 (p : ℝ))ᶜ = 0 := hm ▸ PrimeDigitModel.icoEqZero D
      rw [mul_zero, add_zero, ← MeasureTheory.integral_add (hQi _ h1 _ hfin hsupp)
          (hQi _ h2 _ hfin hsupp)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
      rcases indicatorBaseIdentity_2 η l μ with h | h <;> simp [h, hAevalGtElim]
  have hnorm : radius (fibZMod p C (spanRangeSubmoduleZMod D η l j ϱ γ E₁ E₂) s) ^ 2 =
      2 * ((C.card : ℝ) * ϱ) ^ 2 * (j * windowMass η) +
        ∫ μ, (powEqIntegral_2 C).choose μ (γ μ) ∂logMeasure p := by
    rw [hBaseChangeIdentity_3, powEqMatrix, valuationIdentity_3, hCLeHi,
      matrixIdentity_2, matrixIdentity, hMatrixIdentity_75, mul_pow, powEqMul_38 h hE]
    push_cast; ring
  have hMatrixConditionEqBy : IsPolarToInvariants (indicatorIdentityZMod D η l j γ C E₁ E₂ s) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [indicatorIdentityZMod, ← indicatorIdentityIdentity_5 D (zMod_31 hE (by omega)) h1 C s h2 (indicatorBaseEqZero_4),
        indicatorBaseIdentity_5]
      exact matrixConditionGtIndicatorIdentity D (zMod_31 hE (by omega)) hγ C s
    · exact (polynomialIffMatrixCondition (indepZMod_4 hE hj) (matrixConditionGtIndicatorIdentity D (zMod_31 hE (by omega)) h1 C s)
        (submoduleMatrixGtIndicatorIdentity_2 D (zMod_31 hE (by omega)) h1 C s)
            (submoduleMatrixGtIndicatorIdentity_2 D (zMod_31 hE (by omega)) h2 C s)).2
        (matrixConditionGtIndicatorIdentity D (zMod_31 hE (by omega)) h2 C s)
  have hMatrixConditionEqBy_2 : IsPolarToInvariants (fibZMod p C (spanRangeSubmoduleZMod D η l j ϱ γ E₁ E₂) s) := by
    intro x hx
    rw [hBaseChangeIdentity_3, matrixIdentity, ArithmeticProofFramework.L2Filtration.IsOpposite.matrixIdentity_151 hMatrixIdentity_246 hHBB (hHfhol_2 x hx).1, matrixIdentity x
        (onePointZMod_13 D η l j E₁ E₂),
      (hHfhol_2 x hx).2, mul_zero, add_zero, matrixIdentity]
    exact hMatrixConditionEqBy x hx
  refine ⟨?_, fun heq h3 hs => ?_⟩
  · exact hnorm ▸ pow_le_pow_left₀ (valueNonneg _) hc.1 2
  · rw [← hnorm] at heq
    have hn := hc.2 (le_of_pow_le_pow_left₀ two_ne_zero (valueNonneg _) heq) h3 hs
    exact ⟨by rw [hBaseChangeIdentity_3, boxMidIdentityEq] at hn; exact hn, IsAsymptotic.topInProof_2 ihInProof_2
        (cardIdentityCard ihInProof_2 (fun v _ => edgeInProof_6 v) s) hn hMatrixConditionEqBy_2 hinv⟩

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
