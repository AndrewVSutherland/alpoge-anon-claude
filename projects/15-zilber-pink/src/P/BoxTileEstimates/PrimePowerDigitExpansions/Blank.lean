module
public import P.BoxTileEstimates.PrimePowerDigitExpansions.Small

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

theorem factorialBoundIdentity_4 : L.factorialBound L.n = lieLeNorm L.Z := by
  simp [factorialBound, submoduleInProof_125]

theorem factorialBoundIdentity_3 {k : ℕ} (hk : k < L.n) (ω : MixedSampleSpace) :
    L.factorialBound k ω = (((lieLeNorm (L.X k) ω + (L.s : ℤ) * L.factorialBound (k + 1) ω : ℤ) : ZMod (L.M k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [factorialBound, h, submoduleInProof_125]
  rw [h']

theorem reprNonneg_2 {k : ℕ} (hk : k ≤ L.n) (ω : MixedSampleSpace) : 0 ≤ L.factorialBound k ω ∧ L.factorialBound k ω < L.M k := by
  rcases Nat.lt_or_ge k L.n with h | h
  · rw [L.factorialBoundIdentity_3 h]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = L.n := le_antisymm hk h
    subst hk'
    rw [L.factorialBoundIdentity_4]
    simp only [lieLeNorm, M, Nat.sub_self, mul_zero, zero_add]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem succLeRflEq {j : ℕ} (hj : j ≤ L.n) {ω ω' : MixedSampleSpace}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (hZImpl : L.Z ω = L.Z ω') :
    L.submoduleInProof_125 j ω = L.submoduleInProof_125 j ω' := by
  induction j with
  | zero => simp [submoduleInProof_125, lieLeNorm, hZImpl]
  | succ j ih =>
    simp only [submoduleInProof_125, lieLeNorm]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem smallEqTop (top : MixedSampleSpace → ℤ) : L.small top L.n = top := by
  simp [small, submoduleInProof_124]

theorem smallIdentity (top : MixedSampleSpace → ℤ) {k : ℕ} (hk : k < L.n) (ω : MixedSampleSpace) :
    L.small top k ω =
      (((lieLeNorm (L.X k) ω + (L.q₀ : ℤ) * L.small top (k + 1) ω : ℤ) : ZMod (L.submoduleInProof_18 k)).val : ℤ) := by
  have h : L.n - k = (L.n - (k + 1)) + 1 := by omega
  have h' : L.n - (L.n - (k + 1) + 1) = k := by omega
  simp only [small, h, submoduleInProof_124]
  rw [h']

theorem reprNonneg_3 (top : MixedSampleSpace → ℤ) {k : ℕ} (hk : k < L.n) (ω : MixedSampleSpace) :
    0 ≤ L.small top k ω ∧ L.small top k ω < L.submoduleInProof_18 k := by
  rw [L.smallIdentity top hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem submoduleNonneg_4 {c : ℤ} (hc : c = 0 ∨ c = 1) (ω : MixedSampleSpace) :
    0 ≤ L.submoduleInProof_73 c ω ∧ L.submoduleInProof_73 c ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
  have h0 : (0 : ℤ) ≤ lieLeNorm L.R ω := Int.natCast_nonneg _
  have h1 : lieLeNorm L.R ω < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := by
    simp only [lieLeNorm]; exact_mod_cast ZMod.val_lt _
  have hp : (0 : ℤ) < ((L.q₀ : ℕ) : ℤ) ^ L.b₁ := pow_pos (by exact_mod_cast L.q₀.2.pos) _
  rcases hc with rfl | rfl <;> simp [submoduleInProof_73] <;> omega

theorem topIdentity_64 (top : MixedSampleSpace → ℤ) {j : ℕ} (hj : j ≤ L.n) {ω ω' : MixedSampleSpace}
    (hX : ∀ i, L.n - j ≤ i → i < L.n → L.X i ω = L.X i ω') (ht : top ω = top ω') :
    L.submoduleInProof_124 top j ω = L.submoduleInProof_124 top j ω' := by
  induction j with
  | zero => simp [submoduleInProof_124, ht]
  | succ j ih =>
    simp only [submoduleInProof_124, lieLeNorm]
    rw [hX (L.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem factorialBoundGt_3 {k : ℕ} (hk : k ≤ L.n) :
    IsDeterminedBy (L.factorialBound k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  exact L.succLeRflEq (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem smallGt_2 (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    IsDeterminedBy (L.small (L.submoduleInProof_73 c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin L.n // k ≤ (j : ℕ)}, L.X j ω = L.X j ω' := fun j => congrFun (congrArg Prod.fst h) j
  have hR : L.R ω = L.R ω' := congrArg Prod.snd h
  refine L.topIdentity_64 _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [submoduleInProof_73, lieLeNorm, hR]

def blankInProof {k : ℕ} (hk : k < L.n) :=
  fun ω : MixedSampleSpace => ((fun j : {j : Fin L.n // j ≠ ⟨k, hk⟩} => L.X j ω), L.Z ω, L.R ω,
    fun j : Fin L.N => (L.unpairPair j ω, L.ZcImpl j ω))

theorem blankInProof_2 {k : ℕ} (hk : k < L.n) : IsUniformLocal (pairVariables (L.X k) (L.blankInProof hk)) := by
  have h := ExportDependsOnTheory.submoduleIndep L.valuationIdentity_2
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin L.n) fun j : Fin L.n =>
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (j : ℕ) - 1) + L.b₀))).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem indepIffBlank {k : ℕ} (hk : k < L.n) : IsUniformLocal (L.X k) := (indepIff.1 (L.blankInProof_2 hk)).1

theorem indepBlank {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.blankInProof hk) :=
  (indepIff.1 (L.blankInProof_2 hk)).2.2

theorem indepIffValuationIdentity_2 : IsUniformLocal L.Z :=
  ExportDependsOnTheory.submoduleSubmoduleHA (indepIff.1 L.valuationIdentity_2).2.1

theorem zInProof_2 {Γ Δ Θ : Type} {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {C : MixedSampleSpace → Θ} (h : IsDeterminedBy A B) (h' : IsDeterminedBy B C) :
    IsDeterminedBy A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem blankGt_2 {k : ℕ} (hk : k < L.n) :
    IsDeterminedBy (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.Z ω)) (L.blankInProof hk) := by
  intro ω ω' h
  simp only [blankInProof, Prod.mk.injEq] at h
  obtain ⟨hX, hZImpl, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hZImpl
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem blankGt {k : ℕ} (hk : k < L.n) :
    IsDeterminedBy (fun ω => ((fun j : {j : Fin L.n // k + 1 ≤ (j : ℕ)} => L.X j ω), L.R ω)) (L.blankInProof hk) := by
  intro ω ω' h
  simp only [blankInProof, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem indepGtFactorialBound {k : ℕ} (hk : k < L.n) : Indep (L.X k) (submoduleInProof_2 (L.M (k + 1)) (L.factorialBound (k + 1))) :=
  (L.indepBlank hk).mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    (zInProof_2 (ExportDependsOnTheory.dependsOnGt (L.factorialBound (k + 1)) fun z : ℤ => (z : ZMod (L.M (k + 1))))
      (zInProof_2 (L.factorialBoundGt_3 (by omega)) (L.blankGt_2 hk)))

theorem indepSmall (c : ℤ) {k : ℕ} (hk : k < L.n) : Indep (L.X k) (L.small (L.submoduleInProof_73 c) (k + 1)) :=
  (L.indepBlank hk).mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    (zInProof_2 (L.smallGt_2 c (by omega)) (L.blankGt hk))

theorem addEqSum_4 {k : ℕ} (hk : k < L.n) : L.M k = L.s * L.M (k + 1) := by
  simp only [M, s]
  rw [← pow_add]
  congr 1
  have : L.n - k = L.n - (k + 1) + 1 := by omega
  rw [this]; ring

theorem submoduleEqAdd_2 (k : ℕ) : L.submoduleInProof_18 k = L.u * L.M (k + 1) := by
  simp only [submoduleInProof_18, M, u]
  rw [← pow_add, Nat.sub_sub]
  congr 1; ring

theorem submoduleDivisibility (k : ℕ) : L.s ∣ L.submoduleInProof_18 k := by
  simp only [s, submoduleInProof_18]
  apply Nat.pow_dvd_pow
  have h1 : L.b ≤ L.b₀ := le_trans (Nat.le_add_left _ _) L.hAddBound_2
  calc 2 * L.b = L.b + L.b := two_mul _
    _ ≤ L.b + L.b₀ := by omega
    _ ≤ L.b + 2 * L.b * (L.n - k - 1) + L.b₀ := Nat.add_le_add_right (Nat.le_add_right _ _) _

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
