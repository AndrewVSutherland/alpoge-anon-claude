module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.InlInr
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard
public import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem monoLeRflGt (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, MeasurableCondition sc.n (a k)) {V : σ → MixedSampleSpace → 𝓞 L} {x : w.W.M.F} (h : w.SubmoduleZModCondition sc a V x) :
    w.SubmoduleZModCondition sc (fun t : τ × (L ≃ₐ[ℚ] L) => a (e t.1, t.2)) (fun t => V (e t)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨squarefreeInProof_10, hMaxEqBy⟩ := hE
  let e' : τ × (L ≃ₐ[ℚ] L) ≃ σ × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e (Equiv.refl _)
  have hEImpl : IsUniformLocal fun o k => E (e'.symm k) o := IsUniformLocal.reindexImpl (by convert squarefreeInProof_10) e'.symm.injective
  have hp' : ∀ α τ', eventProbability (fun o => E (e'.symm (α, τ')) o ≠ w.fractionRingAlgebraMap P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := hMaxEqBy (e.symm α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert hEImpl, hp'⟩
  have hb := ZeroFreeHalfPlane.HpIndepTheory.spanIdentity_51 w.derivationInProof P sc.n e' ha hEImpl
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (boxSum Finset.univ fun t : τ × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P sc.n (a (e t.1, t.2)) (E t)) =
      boxSum Finset.univ fun k => w.derivationInProof.coneImpl P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.polynomialIdentity P x)) hb').le.trans hd

theorem zModBound_4 (w : PairMemDomUpperData L) (lab : L ≃ₐ[ℚ] L) {hLogBound_2 qYImpl : ℕ} [NeZero hLogBound_2] [NeZero qYImpl]
    {X : MixedSampleSpace → expIdentity w.D hLogBound_2} {Y : MixedSampleSpace → expIdentity w.D qYImpl} (h : IsUniformLocal (pairVariables X Y)) (π : 𝓞 L) {τ : ℝ}
    (h4 : 4 * (Fintype.card w.D : ℝ) * w.algebraMapInProof ^ 3 * NumberField.house (π : L) * qYImpl ≤ τ * hLogBound_2) :
    eventProbability (fun ω => w.submoduleInProof_5 1 (w.submoduleSubfieldZMod lab X fun o => -(π * w.submoduleInProof_5 lab Y o)) ω ≠
      w.submoduleInProof_5 1 X ω + (lab⁻¹ • (-π)) * w.submoduleInProof_5 1 Y ω) ≤ τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := indepIff.1 h
  have hb := w.algebraMapInProof_5.algebraMapInProof_12 lab
  set t : MixedSampleSpace → 𝓞 L := fun o => -(π * w.submoduleInProof_5 lab Y o) with adicAbvAddLeMax_2
  have hi : Indep X t :=
    hXY.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule X)
      (ExportDependsOnTheory.dependsOnGt Y (fun y => -(π * lieLeNorm (w.linearIndependentMemSubmodule lab) y)))
  have hc0 : 0 ≤ w.algebraMapInProof ^ 3 * NumberField.house (π : L) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hb.one_le) 3) (NumberField.house_nonneg _)
  have hB : ∀ o, univSup_2 (w.linearIndependentMemSubmodule lab) (t o) ≤ ⌊w.algebraMapInProof ^ 3 * NumberField.house (π : L) * qYImpl⌋₊ := by
    intro o
    apply Nat.le_floor
    have hneg : univSup_2 (w.linearIndependentMemSubmodule lab) (t o) = univSup_2 (w.linearIndependentMemSubmodule lab) (π * w.submoduleInProof_5 lab Y o) := by
      simp [adicAbvAddLeMax_2, univSup_2, map_neg, Int.natAbs_neg]
    rw [hneg]
    refine (hb.univSupLeNumberField π _).trans ?_
    have hY : (univSup_2 (w.linearIndependentMemSubmodule lab) (lieLeNorm (w.linearIndependentMemSubmodule lab) (Y o)) : ℝ) ≤ qYImpl := by
      exact_mod_cast (univSupLtQ (w.linearIndependentMemSubmodule lab) (Y o)).le
    exact mul_le_mul_of_nonneg_left hY hc0
  have hw := addLeCard_2 (w.linearIndependentMemSubmodule lab) hX hi hB
  have hsub : ∀ ω, (w.submoduleInProof_5 1 (w.submoduleSubfieldZMod lab X t) ω ≠ w.submoduleInProof_5 1 X ω + (lab⁻¹ • (-π)) * w.submoduleInProof_5 1 Y ω) →
      lieLeNorm (w.linearIndependentMemSubmodule lab) (expIdentity_3 (w.linearIndependentMemSubmodule lab) (X ω) (t ω)) ≠ lieLeNorm (w.linearIndependentMemSubmodule lab) (X ω) + t ω := by
    intro ω hNeInProof heq
    apply hNeInProof
    have h1 : w.submoduleInProof_5 lab (w.submoduleSubfieldZMod lab X t) ω = w.submoduleInProof_5 lab X ω + t ω := heq
    rw [w.toExtOneSmulEq lab, w.toExtOneSmulEq lab X] at h1
    have h2 := congrArg (fun z => lab⁻¹ • z) h1
    simp only [inv_smul_smul, smul_add] at h2
    rw [h2, adicAbvAddLeMax_2]
    simp only [w.toExtOneSmulEq lab Y, smul_neg, smul_mul', inv_smul_smul, neg_mul]
  refine (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hsub).trans (hw.trans ?_)
  have hq : (0 : ℝ) < hLogBound_2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne hLogBound_2)
  have hfl : (⌊w.algebraMapInProof ^ 3 * NumberField.house (π : L) * qYImpl⌋₊ : ℝ) ≤ w.algebraMapInProof ^ 3 * NumberField.house (π : L) * qYImpl :=
    Nat.floor_le (mul_nonneg hc0 (Nat.cast_nonneg _))
  rw [div_le_iff₀ hq]
  have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hfl hD]

def submoduleZMod_59 (w : PairMemDomUpperData L) (lab : L ≃ₐ[ℚ] L) (π : 𝓞 L) {σ : Type} [DecidableEq σ] {hLogBound_2 qYImpl : σ → ℕ}
    (A : Finset σ) (U : ∀ α, MixedSampleSpace → expIdentity w.D (hLogBound_2 α)) (Yv : ∀ α, MixedSampleSpace → expIdentity w.D (qYImpl α)) :
    ∀ k : σ ⊕ σ, MixedSampleSpace → expIdentity w.D (ZeroFreeHalfPlane.HpIndepTheory.elimInProof_30 hLogBound_2 qYImpl k)
  | .inl β => if β ∈ A then w.submoduleSubfieldZMod lab (U β) (fun o => -(π * w.submoduleInProof_5 lab (Yv β) o)) else U β
  | .inr β => Yv β

end ZeroFreeHalfPlane.Field.QuantitativeImpl.HpIndepTheory
