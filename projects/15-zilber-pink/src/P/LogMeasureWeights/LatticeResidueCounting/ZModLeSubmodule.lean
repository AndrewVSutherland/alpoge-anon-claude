module
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule
import P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd
import P.Framework.PrimePowerFiltrations.EquivariantRules.Box

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

private theorem coordNonneg {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : MixedSampleSpace) : 0 ≤ lieLeNorm (coordVar q l) o ∧ lieLeNorm (coordVar q l) o < q := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨by simp only [lieLeNorm]; positivity, ?_⟩
  simp only [lieLeNorm]
  exact_mod_cast ZMod.val_lt _

private theorem mulNonneg_4 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (o : MixedSampleSpace) :
    0 ≤ submoduleInProof_92 H N' o ∧ submoduleInProof_92 H N' o < H * N' := by
  obtain ⟨h1, h2⟩ := coordNonneg hH 0 o
  obtain ⟨h3, h4⟩ := coordNonneg hN 1 o
  simp only [submoduleInProof_92]
  constructor <;> nlinarith

theorem zModIdentity_56 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') [NeZero (H * N')] :
    ∃ X : MixedSampleSpace → ZMod (H * N'), IsUniformLocal X ∧ lieLeNorm X = submoduleInProof_92 H N' := by
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have hU : IsUniformLocal (pairVariables (coordVar H 0) (coordVar N' 1)) :=
    indepIff.2 ⟨AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 hH 0, AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 hN 1, AbsSubLeExpectEqSumDivCardTheory.indepCoord (by intro h; have h2 := congrArg Prod.snd h; simp [coordIndex] at h2)⟩
  have hf : IsDeterminedBy (submoduleInProof_92 H N') (pairVariables (coordVar H 0) (coordVar N' 1)) := by
    intro o o' h
    simp only [Prod.mk.injEq] at h
    simp only [submoduleInProof_92, lieLeNorm, h.1, h.2]
  have hvalImpl : ∀ o, ((submoduleInProof_92 H N' o : ZMod (H * N')).val : ℤ) = submoduleInProof_92 H N' o := by
    intro o
    obtain ⟨h1, h2⟩ := mulNonneg_4 hH hN o
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h1 (by exact_mod_cast h2)
  refine ⟨fun o => (submoduleInProof_92 H N' o : ZMod (H * N')), ⟨(hU.1.rootSharpMordellConjecture hf).comp _, fun c => ?_⟩, ?_⟩
  · have e1 : eventProbability (fun o => (submoduleInProof_92 H N' o : ZMod (H * N')) = c) =
        eventProbability (fun o => ((coordVar H 0 o).val : ℤ) + (H : ℤ) * ((coordVar N' 1 o).val : ℤ) + 0 = (c.val : ℤ)) := by
      refine ExportDependsOnTheory.propextSubmoduleEq fun o => ?_
      constructor
      · intro h
        have := hvalImpl o
        rw [h] at this
        simp only [submoduleInProof_92, lieLeNorm] at this
        omega
      · intro h
        have h' : submoduleInProof_92 H N' o = (c.val : ℤ) := by simp only [submoduleInProof_92, lieLeNorm]; omega
        rw [h']
        simp
    rw [e1, AbsSubLeExpectEqSumDivCardTheory.addEqIco (Z := fun _ => ()) hU (AbsSubLeExpectEqSumDivCardTheory.indepGt hU.1) 0 (fun _ a => a = (c.val : ℤ))]
    have e2 : ∀ a : ℤ, eventProbability (fun _ : MixedSampleSpace => a = (c.val : ℤ)) = if a = (c.val : ℤ) then 1 else 0 := by
      intro a
      split_ifs with h
      · exact ExportDependsOnTheory.oneIdentity_10 fun _ => h
      · exact ExportDependsOnTheory.valueEqZero_26 fun _ => h
    simp only [e2]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq']
    have hc : (c.val : ℤ) ∈ Finset.Ico (0 : ℤ) (0 + (H : ℤ) * (N' : ℤ)) := by
      simp only [Finset.mem_Ico, zero_add]
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt c⟩
    rw [ite_cond_eq_true _ _ (eq_true hc), ZMod.card, Int.card_Ico]
    have ht : ((0 + (H : ℤ) * N') - 0).toNat = H * N' := by
      rw [zero_add, sub_zero, ← Nat.cast_mul, Int.toNat_natCast]
    rw [ht]
  · funext o
    exact hvalImpl o

theorem locIdentity_14 {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    ∃ g : mixedRenamingGroup, moveVar g (submoduleInProof_92 H N') = (fun o => submoduleInProof_92 H N' o + (H : ℤ) * submoduleInProof_95 N' o) ∧
      moveVar g (submoduleInProof_95 N') = fun o => -submoduleInProof_95 N' o := by
  classical
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = N' - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, equivPerm_4 τ (equivPerm_4 τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = N' - 2
    · (simp only [equivPerm_4, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [equivPerm_4, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({coordIndex N' 1, coordIndex N' 2} : Finset MixedAlphabetIndex), equivPerm_4 τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = N' - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [equivPerm_4, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [equivPerm_4, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : mixedRenamingGroup := ⟨equivPerm_7 τ, ⟨_, ExportDependsOnTheory.renamingInProof_3 inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : MixedSampleSpace), moveVar g (coordVar q l) o = ((o (equivPerm_4 τ (coordIndex q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [moveVar, Function.comp, coordVar, g]
    rw [ExportDependsOnTheory.equivPermIdentity]
  have e1 : equivPerm_4 τ (coordIndex N' 1) = coordIndex N' 2 := by
    (simp only [equivPerm_4, coordIndex, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : equivPerm_4 τ (coordIndex N' 2) = coordIndex N' 1 := by
    (simp only [equivPerm_4, coordIndex, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : equivPerm_4 τ (coordIndex H 0) = coordIndex H 0 := by
    by_cases h : H - 2 = N' - 2
    · (simp only [equivPerm_4, coordIndex, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [equivPerm_4, coordIndex, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, lieLeNorm (coordVar N' 1) (g.1.symm o) = lieLeNorm (coordVar N' 2) o := by
    intro o
    show ((coordVar N' 1 (g.1.symm o)).val : ℤ) = ((coordVar N' 2 o).val : ℤ)
    have := hc N' 1 o
    rw [e1] at this
    rw [show coordVar N' 1 (g.1.symm o) = moveVar g (coordVar N' 1) o from rfl, this]
    rfl
  have h2 : ∀ o, lieLeNorm (coordVar N' 2) (g.1.symm o) = lieLeNorm (coordVar N' 1) o := by
    intro o
    show ((coordVar N' 2 (g.1.symm o)).val : ℤ) = ((coordVar N' 1 o).val : ℤ)
    have := hc N' 2 o
    rw [e2] at this
    rw [show coordVar N' 2 (g.1.symm o) = moveVar g (coordVar N' 2) o from rfl, this]
    rfl
  have h0 : ∀ o, lieLeNorm (coordVar H 0) (g.1.symm o) = lieLeNorm (coordVar H 0) o := by
    intro o
    show ((coordVar H 0 (g.1.symm o)).val : ℤ) = ((coordVar H 0 o).val : ℤ)
    have := hc H 0 o
    rw [e0] at this
    rw [show coordVar H 0 (g.1.symm o) = moveVar g (coordVar H 0) o from rfl, this]
    rfl
  refine ⟨g, ?_, ?_⟩
  · funext o
    simp only [moveVar, Function.comp, submoduleInProof_92, submoduleInProof_95]
    rw [h0, h1]
    ring
  · funext o
    simp only [moveVar, Function.comp, submoduleInProof_95]
    rw [h1, h2]
    ring

theorem zModLeSubmodule_4 {H N' m : ℕ} [NeZero m] (hH : 2 ≤ H) (hN : 2 ≤ N') (hm : 1 ≤ m) (hmN : m ≤ N') :
    ∃ E₁ E₂ : MixedSampleSpace → ZMod m, IsUniformLocal (pairVariables E₁ E₂) ∧ Indep E₂ (pairVariables (submoduleInProof_92 H N') E₁) ∧
      eventProbability (fun o => E₁ o ≠ submoduleInProof_2 m (submoduleInProof_92 H N') o) ≤ 2 * m / N' ∧
      eventProbability (fun o => E₂ o ≠ submoduleInProof_2 m (submoduleInProof_95 N') o) ≤ 2 * m / N' := by
  classical
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have : NeZero (H * N') := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have inlInr : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hHN : (m : ℝ) / ((H * N' : ℕ) : ℝ) ≤ 2 * m / N' := by
    rw [Nat.cast_mul]
    have expInProof_149 : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    rw [div_le_div_iff₀ (by positivity) inlInr]
    have h1 := mul_le_mul_of_nonneg_left expInProof_149 (mul_nonneg hm0 inlInr.le)
    nlinarith
  have hNN : (m : ℝ) / N' ≤ 2 * m / N' := by
    rw [div_le_div_iff_of_pos_right inlInr]
    linarith
  set W : MixedSampleSpace → ZMod H × ZMod N' := pairVariables (coordVar H 0) (coordVar N' 1) with hWdef
  let zMod_283 : ZMod H × ZMod N' → ℤ := fun w => (w.1.val : ℤ) + (H : ℤ) * (w.2.val : ℤ)
  have hUW : submoduleInProof_92 H N' = fun o => zMod_283 (W o) := rfl
  have hW : DependsOn W ((({coordIndex H 0} ∪ {coordIndex N' 1} : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof (AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord H 0) (AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord N' 1)
  have hDependsOnEqBy_4 : DependsOn (submoduleInProof_92 H N') ((({coordIndex H 0} ∪ {coordIndex N' 1} : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) := by
    rw [hUW]
    exact ExportDependsOnTheory.dependsOnInProof_3 hW (ExportDependsOnTheory.dependsOnGt W zMod_283)
  set V : MixedSampleSpace → ZMod m := submoduleInProof_2 m (submoduleInProof_92 H N') with hVdef
  have hDependsOnIdentity_13 : DependsOn V ((({coordIndex H 0} ∪ {coordIndex N' 1} : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof_3 hDependsOnEqBy_4 (ExportDependsOnTheory.dependsOnGt (submoduleInProof_92 H N') (fun z : ℤ => (z : ZMod m)))
  have locInProof_65 : Loc V := ⟨_, hDependsOnIdentity_13⟩
  obtain ⟨X, hX, evalInProof_31⟩ := zModIdentity_56 hH hN (H := H) (N' := N')
  have hXc : Indep X (fun _ => ()) := AbsSubLeExpectEqSumDivCardTheory.indepGt hX.1
  obtain ⟨E₀, distInProof_12, hWrap_2, hSubmoduleEqBy_2⟩ := AbsSubLeExpectEqSumDivCardTheory.subgroupEquivEqApp (m := m) (le_trans hmN (Nat.le_mul_of_pos_left N' (by omega))) hX hXc
  have hMulEqBy_61 : eventProbability (fun o => E₀ o ≠ V o) ≤ 2 * m / N' := by
    refine le_trans (le_of_eq (AbsSubLeExpectEqSumDivCardTheory.propextSubmoduleEq fun o => ?_)) (le_trans hSubmoduleEqBy_2 hHN)
    have : V o = (((X o).val : ℕ) : ZMod m) := by
      rw [hVdef]
      simp only [submoduleInProof_2]
      rw [← evalInProof_31]
      simp only [lieLeNorm, Int.cast_natCast]
    rw [this]
  obtain ⟨E₁, U₁, hU₁, hCoeffMemExpBound, -, hWrap_3, hTry_2⟩ :=
    AbsSubLeExpectEqSumDivCardTheory.disjointBound (Z := fun _ : MixedSampleSpace => ()) locInProof_65 distInProof_12 hWrap_2 ({coordIndex N' 2} : Finset MixedAlphabetIndex)
  have hconst : DependsOn (fun _ : MixedSampleSpace => ()) (((∅ : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) := fun _ _ _ => rfl
  have hDependsOnIdentity_12 : DependsOn E₁ (((∅ ∪ ({coordIndex H 0} ∪ {coordIndex N' 1}) ∪ U₁ : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof_3
      (ExportDependsOnTheory.dependsOnInProof (ExportDependsOnTheory.dependsOnInProof hconst hDependsOnIdentity_13) (ExportDependsOnTheory.dependsOnSubmoduleSize U₁))
      hTry_2
  have hDependsOnCoord : DependsOn (pairVariables (pairVariables (submoduleInProof_92 H N') E₁) (coordVar N' 1))
      ((((({coordIndex H 0} ∪ {coordIndex N' 1}) ∪ (∅ ∪ ({coordIndex H 0} ∪ {coordIndex N' 1}) ∪ U₁)) ∪ {coordIndex N' 1} : Finset MixedAlphabetIndex)) : Set MixedAlphabetIndex) :=
    ExportDependsOnTheory.dependsOnInProof (ExportDependsOnTheory.dependsOnInProof hDependsOnEqBy_4 hDependsOnIdentity_12) (AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord N' 1)
  have memComplSingletonIff : coordIndex N' 2 ≠ coordIndex H 0 := by
    intro h; have := congrArg Prod.snd h; simp [coordIndex] at this
  have h21 : coordIndex N' 2 ≠ coordIndex N' 1 := by
    intro h; have := congrArg Prod.snd h; simp [coordIndex] at this
  have h2U : coordIndex N' 2 ∉ U₁ := Finset.disjoint_left.1 hU₁ (Finset.mem_singleton_self _)
  have hdis : Disjoint ({coordIndex N' 2} : Finset MixedAlphabetIndex)
      ((({coordIndex H 0} ∪ {coordIndex N' 1}) ∪ (∅ ∪ ({coordIndex H 0} ∪ {coordIndex N' 1}) ∪ U₁)) ∪ {coordIndex N' 1}) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, not_or]
    exact ⟨⟨⟨memComplSingletonIff, h21⟩, ⟨memComplSingletonIff, h21⟩, h2U⟩, h21⟩
  have hind : Indep (coordVar N' 2) (pairVariables (pairVariables (submoduleInProof_92 H N') E₁) (coordVar N' 1)) :=
    indepInProof (AbsSubLeExpectEqSumDivCardTheory.dependsOnCoord N' 2) hDependsOnCoord hdis
  obtain ⟨E', hEImpl, hHA, hSubmoduleBound_2⟩ := AbsSubLeExpectEqSumDivCardTheory.subgroupEquivEqApp (m := m) hmN (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 hN 2) hind
  obtain ⟨hTgt, hIndepHE⟩ := Indep.mvPolynomialDvdAeval hEImpl hHA (fun z => Equiv.subRight (((z.2.val : ℕ)) : ZMod m))
  refine ⟨E₁, _, indepIff.2 ⟨hCoeffMemExpBound, hTgt, (AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 hIndepHE (ExportDependsOnTheory.submoduleInjective _ _)).symm.mono
    (ExportDependsOnTheory.submoduleInjective_2 _ _) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)⟩,
    AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 hIndepHE (ExportDependsOnTheory.submoduleInjective _ _), le_trans hWrap_3 hMulEqBy_61, ?_⟩
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h => ?_) (le_trans hSubmoduleBound_2 hNN)
  intro h'
  apply h
  simp only [Equiv.subRight_apply, submoduleInProof_2, submoduleInProof_95, lieLeNorm, h']
  push_cast
  rfl

end ZeroFreeHalfPlane
