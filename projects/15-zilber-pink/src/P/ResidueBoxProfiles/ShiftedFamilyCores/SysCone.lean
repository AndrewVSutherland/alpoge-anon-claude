module
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
namespace LocHeadConsTheory

def sysInProof (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem measurableCondition_10 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB m μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd m μ
  · simp [hz m hm']

theorem measurableCondition_17 {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) :
    MeasurableCondition n (sysInProof a c) := by
  obtain ⟨ham, ⟨A, hA⟩, sumBound, hHouseEqBy⟩ := ha
  obtain ⟨hcmImpl, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (hcmImpl m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold sysInProof
    gcongr
    · exact hA m μ
    · exact hC m μ
  · unfold sysInProof
    gcongr
    · exact sumBound m μ
    · exact hcd m μ
  · funext μ
    simp [sysInProof, hHouseEqBy m hm, hcz m hm]

section PairMemDomUpperData
variable (w : PairMemDomUpperData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem coreIdentity {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.lNeCard P n a E = (w.core P).evalEqZero_2 (Cone.lNeCard (w.sys P hP) n a fun o α => E α o) := by
  unfold PairMemDomUpperData.lNeCard Cone.lNeCard PairMemDomUpperData.coneImpl
  simp only [dif_pos hP]
  rw [spanIdentity_10]

theorem zModIdentity_47 {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.lNeCard P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.lNeCard P n ![a, c] ![E₀, E₁] := by
  rw [coreIdentity w hP, coreIdentity w hP]
  congr 1
  have hA : ∀ α, MeasurableCondition n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have key := Cone.updateIdentity (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simpa using hca m μ) β χ hE
  convert key using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem unfoldSpanIdentityEq_2 (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : MixedSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.lNeCard P n ![a, c] ![F₀, F₁] = w.lNeCard P n ![c, a] ![F₁, F₀] := by
  unfold PairMemDomUpperData.lNeCard
  rw [spanIdentity_23, spanIdentity_23]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact boxMidIdentityEq _ _

theorem measurableConditionFinCasesGe {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c) {F : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hF : IsUniformLocal fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.lNeCard P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.lNeCard P n ![c, a] F =
      w.lNeCard P n ![sysInProof a c, sysInProof a c] F := by
  have hA : ∀ α, MeasurableCondition n (![a, c] α) := by
    intro α; fin_cases α
    · exact ha
    · exact hc
  have hB : ∀ α, MeasurableCondition n (![c, a] α) := by
    intro α; fin_cases α
    · exact hc
    · exact ha
  rw [coreIdentity w hP, coreIdentity w hP, coreIdentity w hP, ← Core.isometryDistEqEq, ← Core.isometryDistEqEq, ← Core.coneIdentityMatrixEq,
    ← Cone.coreIdentityConeEq (w.sys P hP) hA _ hF, ← Cone.coreIdentityConeEq (w.sys P hP) hB _ hF]
  have e1 := Cone.addIdentity_18 (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => measurableCondition_10 (hA α) _) (fun α => measurableCondition_10 (hB α) _) hF
  rw [← e1]
  congr 2
  funext α i μ
  fin_cases α <;> simp [sysInProof] <;> ring

end PairMemDomUpperData

theorem submoduleConditionGtLoc_2 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → MixedSampleSpace → ZMod m}
    {V : σ → MixedSampleSpace → ℤ} (h : SubmoduleCondition_2 τ E V) (hV : ∀ α, Loc (V α)) (g : mixedRenamingGroup) :
    SubmoduleCondition_2 τ (fun α => moveVar g (E α)) (fun α => moveVar g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.locInProof g
  · have hloc : Loc fun o => E α o ≠ submoduleInProof_2 m (V α) o :=
      ((h.1.1.comp fun x => x α).evalEqZero ((hV α).comp fun v => (v : ZMod m))).comp fun p => p.1 ≠ p.2
    have := locIdentity_2 g hloc
    calc eventProbability (fun o => moveVar g (E α) o ≠ submoduleInProof_2 m (moveVar g (V α)) o) = eventProbability (moveVar g fun o => E α o ≠ submoduleInProof_2 m (V α) o) := rfl
      _ = eventProbability (fun o => E α o ≠ submoduleInProof_2 m (V α) o) := this
      _ ≤ τ := h.2 α

end LocHeadConsTheory
end ZeroFreeHalfPlane
