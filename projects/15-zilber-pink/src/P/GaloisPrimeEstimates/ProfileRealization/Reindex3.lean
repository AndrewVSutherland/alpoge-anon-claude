module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
import P.PrimeDigitModels.DigitModelConstruction.Reindex

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.PrimesIsRatCondition.mono {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → MixedSampleSpace → 𝓞 L} {R R' B B' e e' : ℝ} (h : w.PrimesIsRatCondition ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.PrimesIsRatCondition ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem PairMemDomUpperData.FamilyCondition.mono {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → MixedSampleSpace → 𝓞 L} {B B' e e' : ℝ} (h : w.FamilyCondition ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.FamilyCondition ω S n a V B' e' := by
  exact ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.PrimesIsRatCondition.mono (w := w) h le_rfl hB he

theorem PairMemDomUpperData.isRatExt (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → MixedSampleSpace → 𝓞 L) :
    w.FamilyCondition ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (show w.IsRat (0 : w.W.M.F) 0 0 from Ext.IsRat.aevalIff ..).mono (pow_nonneg hS 3) le_rfl,
    fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  have hz : w.derivationInProof.lNeCard P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.derivationInProof.valueEqZero_58 P h7 hE.1
  rw [hz]
  show radius (w.polynomialIdentity P 0) ≤ 0
  unfold PairMemDomUpperData.polynomialIdentity
  split_ifs with hSp
  · rw [(w.resIdentity_2 _ 0).2, valueEqZero_8]
  · rw [valueEqZero_8]

private theorem submoduleConditionGtLoc (w : PairMemDomUpperData L) {P : Nat.Primes} {n : ℕ} {τ : ℝ}
    {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : σ → MixedSampleSpace → 𝓞 L} (hV : ∀ α, Loc (V α)) (g : mixedRenamingGroup)
    (h : w.SubmoduleCondition_2 P n τ E fun α => moveVar g (V α)) : w.SubmoduleCondition_2 P n τ (fun α => moveVar g⁻¹ (E α)) V := by
  refine ⟨h.1.locInProof g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ w.fractionRingAlgebraMap P n (moveVar g (V α) o) := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, hJImpl⟩ := (hV α).locInProof g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : moveVar g (V α) o = moveVar g (V α) o' :=
      hJImpl fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => moveVar g⁻¹ (E α) o ≠ w.fractionRingAlgebraMap P n (V α o)) =
      moveVar g⁻¹ (fun o => E α o ≠ w.fractionRingAlgebraMap P n (moveVar g (V α) o)) := by
    conv_lhs => rw [← ExportDependsOnTheory.zIdentity_4 g⁻¹ (V α), inv_inv]
    rfl
  rw [e, locIdentity_2 g⁻¹ hA]
  exact h.2 α

theorem PairMemDomUpperData.FamilyCondition.move {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) (hω : w.subalgebraInProof ω) {V : σ → MixedSampleSpace → 𝓞 L} (hV : ∀ α, Loc (V α)) {B e : ℝ}
    (h : w.FamilyCondition ω S n a V B e) (g : mixedRenamingGroup) : w.FamilyCondition ω S n a (fun α => moveVar g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨w.W.actFiltration g y, f, hy.valuationStrictBound g, hf, hs, fun P hP E hE => ?_⟩
  have hSp : P ∈ w.submoduleAddSubmonoid := hω hP
  have hEImpl := submoduleConditionGtLoc w hV g hE
  have hm : g • w.derivationInProof.lNeCard P n (a P) (fun α => moveVar g⁻¹ (E α)) = w.derivationInProof.lNeCard P n (a P) E := by
    rw [w.derivationInProof.locIdentity_9 P (ω.naturalInProof P hP) (hst.1 P hP).1 g hEImpl.1]
    simp only [ExportDependsOnTheory.zIdentity_4]
  have hr : w.polynomialIdentity P (w.W.actFiltration g y) = g • w.polynomialIdentity P y := by
    unfold PairMemDomUpperData.polynomialIdentity
    rw [dif_pos hSp, dif_pos hSp, SubmoduleMaskElimMaskData.resIdentity_5]
    rfl
  rw [hr, ← hm]
  exact (_root_.dist_smul g _ _).trans_le (hd P hP _ hEImpl)

theorem PairMemDomUpperData.hXConj {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) (hω : w.subalgebraInProof ω) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → MixedSampleSpace → expIdentity w.D (q α)} (hX : IsUniformLocal fun o α => X α o) {B e : ℝ}
    (h : w.FamilyCondition ω S n a (fun α => w.submoduleInProof_5 β (X α)) B e) : w.SrcCompatAevalIffTgtData ω S n a β q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := IsUniformLocal.conj hX hX'
  have hV : ∀ α, Loc (w.submoduleInProof_5 β (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      show lieLeNorm (w.linearIndependentMemSubmodule β) (X α o) = lieLeNorm (w.linearIndependentMemSubmodule β) (X α o')
      rw [h']⟩
  have key := PairMemDomUpperData.FamilyCondition.move hst hω hV h g
  have e : (fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X' α o)) = fun α => moveVar g (w.submoduleInProof_5 β (X α)) := by
    funext α
    have hx : X' α = fun o => (moveVar g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem PairMemDomUpperData.FamilyCondition.reindexImpl {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) {V : σ → MixedSampleSpace → 𝓞 L} {B e : ℝ} (h : w.FamilyCondition ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.FamilyCondition ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  have distInProof_12 : w.SubmoduleCondition_2 P n (rankLeMinpoly S) (fun α => E (eq α)) V :=
    ⟨IsUniformLocal.reindexImpl hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.derivationInProof.lNeCard P n (a P ∘ eq.symm) E = w.derivationInProof.lNeCard P n (a P) fun α => E (eq α) := by
    rw [w.derivationInProof.coreIdentity P h7, w.derivationInProof.coreIdentity P h7]
    congr 1
    obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := (w.derivationInProof.sys P h7).matrixEqZero_5 (E := fun α o => E α o) hE.1
    have hu : ∀ α', spanRange (w.derivationInProof.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.coneSpanRange _ ((hst.1 P hP).1 _))
    unfold Cone.lNeCard
    rw [← Finset.map_univ_equiv eq, coneInProof_45.spanIdentity_7 eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ distInProof_12

theorem PairMemDomUpperData.FamilyCondition.evalIff {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (hSBound_14 : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → 𝓞 L} {B e : ℝ} (h : w.FamilyCondition ω S₁ n a V B e) :
    w.FamilyCondition ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : rankLeMinpoly S ≤ rankLeMinpoly S₁ := by
    unfold rankLeMinpoly
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) hSBound_14
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 hSBound_14 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl
