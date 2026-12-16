module

public import P.FlatIntegralEstimates.SignTypeTables.TendstoFilterGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits

theorem ackMembership_2 : ackMembership.Nonempty := ⟨0, by simp [ackMembership]⟩

theorem forAllData_11 {A : Type} [IntCast A] {q : IhCases (Pt A) → Prop}
    (hq : ∀ x : IhCases (Pt ℤ), x.SubringLamCondition → q (x.map fun z l => (z l : A)))
    {x : submoduleInProof_6 (IhCases (Pt ℤ))} (hx : x.ForAllDataInProof IhCases.SubringLamCondition) : (up A x).ForAllDataInProof q := by
  induction x with
  | atom y => exact hq y hx
  | sup _ _ ihx ihy | inf _ _ ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩

namespace FrameElimCondition
variable {k : FrameElimCondition}

theorem SignTypeAtomData.valuePos_2 (hk : k.SignTypeAtomData) (l : Fin 7) : 0 < k.τ l := by
  fin_cases l <;> simp [FrameElimCondition.τ, hk.hZeroGe.1, one_half_pos.trans hk.signType_3.1]

theorem SignTypeAtomData.valuePos_254 (hk : k.SignTypeAtomData) : 0 < k.g₂ := hk.γ₂.1.trans_lt hk.γ₂.2

theorem expIdentity_121 {V : Type} {θ : ℝ} (hθ : 0 ≤ θ) : (IhCases.c expIdentity_19 θ : IhCases V).SubringLamCondition := by
  refine ⟨fun l => ?_, ⟨6, by norm_num [expIdentity_19]⟩, hθ⟩
  fin_cases l <;> simp [expIdentity_19]

theorem SignTypeAtomData.submoduleForAllData_2 (hk : k.SignTypeAtomData) {V : Type} : (k.h : submoduleInProof_6 (IhCases V)).ForAllDataInProof IhCases.SubringLamCondition :=
  expIdentity_121 hk.θ.le

theorem forAllData_22 {γ : ℝ} (hγ : 0 ≤ γ) : (o γ).ForAllDataInProof IhCases.SubringLamCondition :=
  ⟨Finset.singleton_nonempty 6, hγ⟩

theorem SignTypeAtomData.forAllData_2 (hk : k.SignTypeAtomData) (v : Fin 3) (e : ℕ) : (k.a v e).ForAllDataInProof IhCases.SubringLamCondition := by
  have h5 : 0 ≤ 5 * k.θ := by linarith [hk.θ]
  simp only [FrameElimCondition.a, submoduleInProof_6.forAllData, List.mem_map]
  exact ⟨⟨ackMembership_2, h5⟩, by rintro _ ⟨z, -, rfl⟩; exact ⟨ackMembership_2, h5⟩⟩

theorem SignTypeAtomData.forAllData_9 (hk : k.SignTypeAtomData) (v : Fin 3) : (k.d v).ForAllDataInProof IhCases.SubringLamCondition := by
  have h3 : 0 ≤ 3 * k.θ := by linarith [hk.θ]
  simp only [FrameElimCondition.d, submoduleInProof_6.forAllData, List.mem_map]
  exact ⟨⟨Finset.univ_nonempty, h3⟩,
    by rintro _ ⟨z, -, rfl⟩; exact ⟨Finset.univ_nonempty, h3⟩⟩

theorem valuePos_223 {q : Fin 3 × ℕ} (hq : q ∈ k.types) : 0 < k.g q.2 :=
  (Finset.mem_filter.1 hq).2

theorem typesMembership {v : Fin 3} {e : ℕ} (he : 1 ≤ e ∧ e ≤ k.r₀ ^ 2) (hg : 0 < k.g e) :
    (v, e) ∈ k.types :=
  Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 he⟩, hg⟩

theorem SignTypeAtomData.forAllData_21 (hk : k.SignTypeAtomData) : k.k₁.ForAllDataInProof IhCases.SubringLamCondition := by
  rw [FrameElimCondition.k₁, submoduleInProof_6.forAllData]
  refine ⟨⟨hk.submoduleForAllData_2, fun l => ?_, ⟨1, ?_⟩, hk.γ₁⟩, ?_⟩
  · fin_cases l <;> simp [w₁, hk.hZeroGe.2, hk.signType_3.2]
  · simpa [w₁] using hk.signType_3.1.le
  · simp only [List.mem_map, Finset.mem_toList]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hk.forAllData_2 _ _, forAllData_22 (by linarith [valuePos_223 hq, hk.θ])⟩

theorem SignTypeAtomData.forAllData_7 (hk : k.SignTypeAtomData) : k.k₂.ForAllDataInProof IhCases.SubringLamCondition := by
  rw [FrameElimCondition.k₂, submoduleInProof_6.forAllData]
  refine ⟨⟨hk.submoduleForAllData_2, fun l => ?_, ⟨1, ?_⟩, hk.γ₂.1⟩, ?_⟩
  · fin_cases l <;> simp [w₂, hk.hZeroGe.2, hk.signType_3.2]
  · simpa [w₂] using hk.signType_3.1.le
  · simp only [List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    exact ⟨⟨hk.forAllData_21, hk.forAllData_9 v⟩, forAllData_22 (by linarith [hk.valuePos_254, hk.θ])⟩

theorem SignTypeAtomData.forAllDataGt (hk : k.SignTypeAtomData) (R : UltrafilterFilterAtTopUniformOnData) {x : submoduleInProof_6 (IhCases (Pt ℤ))}
    (hx : x.ForAllDataInProof IhCases.SubringLamCondition) : (up uniformOnInProof x).ForAllDataInProof fun y => y.SubringLamCondition ∧ y.IntegralIdentityLogCondition R k.τ := by
  refine forAllData_11 (fun y hy => ?_) hx
  cases y <;> exact ⟨hy, by first | exact tendstoFilterGt R hk.valuePos_2 _ | trivial⟩

end FrameElimCondition

section Points
variable (a b u u' : ℕ → ℕ) {l : Fin 7}

theorem finCasesSimpAllEq (h4 : (l : ℕ) < 4) : z₁ a b l = valuationSubringValuation a b u u' l := by
  fin_cases l <;> simp_all [z₁, valuationSubringValuation]

theorem toSubmoduleIdentity_4 (h4 : (l : ℕ) < 4) : z₂ a b l = toSubmoduleInProof a b u l := by
  fin_cases l <;> simp_all [z₂, toSubmoduleInProof]

theorem toSubmoduleIdentity_5 (hl : l ∈ ackMembership) (h4 : (l : ℕ) < 4) : toSubmoduleInProof a b u l = z₁ a b l := by
  fin_cases l <;> simp_all [ackMembership, toSubmoduleInProof, z₁]

end Points

theorem finrankBoundEqZMod_5 (i m : ℕ) (x : submoduleInProof_6 (IhCases (Pt ℤ))) :
    (up uniformOnInProof x).map (IhCases.map (finrankBound i m)) = up (ZMod m) x := by
  induction x with
  | atom y => cases y <;> rfl
  | sup x y hx hy => exact congrArg₂ submoduleInProof_6.sup hx hy
  | inf x y hx hy => exact congrArg₂ submoduleInProof_6.inf hx hy

section ZModCarrier
variable (i m : ℕ) (a b : ℕ → ℕ)

theorem finrankBoundEqZMod_6 : finrankBound i m (z₂ a b) = ![(a i : ZMod m), b i, a i, b i, 0, 0, 0] := by
  funext l; fin_cases l <;> simp [finrankBound, z₂]

theorem finrankBoundEqZMod_11 (u u' : ℕ → ℕ) :
    finrankBound i m (valuationSubringValuation a b u u') = ![(a i : ZMod m), b i, 0, 0, u i, u' i, u i] := by
  funext l; fin_cases l <;> simp [finrankBound, valuationSubringValuation]

theorem finrankBoundEqZMod_7 (u : ℕ → ℕ) :
    finrankBound i m (toSubmoduleInProof a b u) = ![(a i : ZMod m), b i, a i, b i, 0, 0, u i] := by
  funext l; fin_cases l <;> simp [finrankBound, toSubmoduleInProof]

variable {a b} {c : ℕ → ℕ}

theorem finrankBoundEqSig (hc : a i + b i = c i) {v : Fin 3} {e : ℕ} {u u' : ℕ → ℕ}
    (hvImpl : ![a, b, c] v i = u i ^ e * u' i) :
    finrankBound i m (valuationSubringValuation a b u u') = sig v e ![![(b i : ZMod m), a i, b i] v, u i, u' i] := by
  have hc' : (a i : ZMod m) + b i = c i := by rw [← Nat.cast_add, hc]
  have hv' : ((![a, b, c] v i : ℕ) : ZMod m) = (u i : ZMod m) ^ e * u' i := by
    rw [hvImpl]; push_cast; ring
  rw [finrankBoundEqZMod_11]
  funext l
  fin_cases v <;> fin_cases l <;> simp [sig] at hv' ⊢ <;>
    first | linear_combination hv' | linear_combination hc' + hv'

theorem finrankBoundEqZMod_4 (hc : a i + b i = c i) (v : Fin 3) :
    finrankBound i m (toSubmoduleInProof a b (![a, b, c] v)) = univToList_2 v ![(a i : ZMod m), b i] := by
  rw [finrankBoundEqZMod_7]
  funext l
  fin_cases v <;> fin_cases l <;> simp [univToList_2, ← hc]

end ZModCarrier

end ArithmeticProofFramework.PrimePowerModules
