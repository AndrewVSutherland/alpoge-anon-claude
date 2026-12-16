module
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
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.PrimesIsRatCondition.mono {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → MixedSampleSpace → ℤ} {R R' B B' e e' : ℝ} (h : w.PrimesIsRatCondition ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e') :
    w.PrimesIsRatCondition ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem PairMemDomUpperData.FamilyCondition.mono {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → MixedSampleSpace → ℤ} {B B' e e' : ℝ} (h : w.FamilyCondition ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.FamilyCondition ω S n a V B' e' := by
  exact PairMemDomUpperData.PrimesIsRatCondition.mono h le_rfl hB he

theorem PairMemDomUpperData.isRatExt (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → MixedSampleSpace → ℤ) :
    w.FamilyCondition ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (IsRat.aevalIff w.bGt).mono (pow_nonneg hS 3) le_rfl, fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  have hz : w.lNeCard P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.valueEqZero_58 P h7 hE.1
  rw [hz, ← radius, (resIdentity_2 P 0).2, valueEqZero_8]

private theorem submoduleConditionGtLoc {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → MixedSampleSpace → ZMod m} {V : σ → MixedSampleSpace → ℤ}
    (hV : ∀ α, Loc (V α)) (g : mixedRenamingGroup) (h : SubmoduleCondition_2 τ E fun α => moveVar g (V α)) :
    SubmoduleCondition_2 τ (fun α => moveVar g⁻¹ (E α)) V := by
  refine ⟨h.1.locInProof g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ submoduleInProof_2 m (moveVar g (V α)) o := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, hJImpl⟩ := (hV α).locInProof g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : moveVar g (V α) o = moveVar g (V α) o' :=
      hJImpl fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [submoduleInProof_2, h1, h2]
  have e : (fun o => moveVar g⁻¹ (E α) o ≠ submoduleInProof_2 m (V α) o) =
      moveVar g⁻¹ (fun o => E α o ≠ submoduleInProof_2 m (moveVar g (V α)) o) := by
    conv_lhs => rw [← ExportDependsOnTheory.zIdentity_4 g⁻¹ (V α), inv_inv]
    rfl
  rw [e, locIdentity_2 g⁻¹ hA]
  exact h.2 α

theorem PairMemDomUpperData.FamilyCondition.move {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) {V : σ → MixedSampleSpace → ℤ} (hV : ∀ α, Loc (V α)) {B e : ℝ} (h : w.FamilyCondition ω S n a V B e) (g : mixedRenamingGroup) :
    w.FamilyCondition ω S n a (fun α => moveVar g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨g • y, f, IsRat.g w.bGt hy g, hf, hs, fun P hP E hE => ?_⟩
  have hEImpl := submoduleConditionGtLoc hV g hE
  have hm : g • w.lNeCard P n (a P) (fun α => moveVar g⁻¹ (E α)) = w.lNeCard P n (a P) E := by
    rw [w.locIdentity_9 P (ω.naturalInProof P hP) (hst.1 P hP).1 g hEImpl.1]
    simp only [ExportDependsOnTheory.zIdentity_4]
  rw [resIdentity_7, ← hm, _root_.dist_smul]
  exact hd P hP _ hEImpl

theorem PairMemDomUpperData.hXConj {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → MixedSampleSpace → ZMod (q α)}
    (hX : IsUniformLocal fun o α => X α o) {B e : ℝ} (h : w.FamilyCondition ω S n a (fun α => lieLeNorm (X α)) B e) :
    w.SrcCompatAevalIffTgtData ω S n a q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := IsUniformLocal.conj hX hX'
  have hV : ∀ α, Loc (lieLeNorm (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      unfold lieLeNorm
      rw [h']⟩
  have key := PairMemDomUpperData.FamilyCondition.move hst hV h g
  have e : (fun α => lieLeNorm (X' α)) = fun α => moveVar g (lieLeNorm (X α)) := by
    funext α
    have hx : X' α = fun o => (moveVar g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem PairMemDomUpperData.FamilyCondition.reindexImpl {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) {V : σ → MixedSampleSpace → ℤ} {B e : ℝ} (h : w.FamilyCondition ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.FamilyCondition ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  have distInProof_12 : SubmoduleCondition_2 (rankLeMinpoly S) (fun α => E (eq α)) V :=
    ⟨IsUniformLocal.reindexImpl hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.lNeCard P n (a P ∘ eq.symm) E = w.lNeCard P n (a P) fun α => E (eq α) := by
    rw [w.coreIdentity P h7, w.coreIdentity P h7]
    congr 1
    obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := (w.sys P h7).matrixEqZero_5 (E := fun α o => E α o) hE.1
    have hu : ∀ α', spanRange (w.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.coneSpanRange _ ((hst.1 P hP).1 _))
    unfold Cone.lNeCard
    rw [← Finset.map_univ_equiv eq, coneInProof_45.spanIdentity_7 eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ distInProof_12

theorem PairMemDomUpperData.FamilyCondition.evalIff {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (hSBound_14 : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → ℤ} {B e : ℝ} (h : w.FamilyCondition ω S₁ n a V B e) :
    w.FamilyCondition ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : rankLeMinpoly S ≤ rankLeMinpoly S₁ := by
    unfold rankLeMinpoly
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) hSBound_14
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 hSBound_14 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end ZeroFreeHalfPlane
