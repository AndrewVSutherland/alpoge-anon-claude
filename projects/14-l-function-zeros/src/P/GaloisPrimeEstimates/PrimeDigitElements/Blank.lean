module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace BasisPrimesNeZeroData
namespace EquivFunApplyValIntCastTheory
variable {b : Module.Basis D ℤ (𝓞 L)}

theorem reprIdentity_6 (s : ℕ) (t : 𝓞 L) (j : D) : b.repr ((s : 𝓞 L) * t) j = s * b.repr t j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem reprIdentity_8 (f : D → ℤ) (j : D) : b.repr (b.equivFun.symm f) j = f j := by
  simpa [Module.Basis.equivFun_apply] using congrFun (b.equivFun.apply_symm_apply f) j

theorem tIdentity_19 {q : ℕ} [NeZero q] {t : 𝓞 L} (h : ∀ j, 0 ≤ b.repr t j ∧ b.repr t j < q) :
    lieLeNorm b (expIdentity_2 b q t) = t := by
  apply b.repr.injective
  ext j
  rw [reprIdentity b]
  simp only [expIdentity_2]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h j).1 (h j).2]

theorem zModIdentity_118 {q m : ℕ} (x : expIdentity D q) (j : D) :
    expIdentity_2 b m (lieLeNorm b x) j = (((x j).val : ℕ) : ZMod m) := by
  simp only [expIdentity_2]
  rw [reprIdentity b, Int.cast_natCast]

variable {c : ℝ} (G : BasisPrimesNeZeroData b c)

theorem factorialBoundIdentity_4 (ω : MixedSampleSpace) : G.factorialBound G.n ω = lieLeNorm b (G.Z ω) := by
  simp [BasisPrimesNeZeroData.factorialBound, BasisPrimesNeZeroData.submoduleInProof_125]

theorem factorialBoundIdentity_3 {k : ℕ} (hk : k < G.n) (ω : MixedSampleSpace) :
    G.factorialBound k ω = lieLeNorm b (expIdentity_2 b (G.M k) (lieLeNorm b (G.X k ω) + (G.s : 𝓞 L) * G.factorialBound (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [BasisPrimesNeZeroData.factorialBound, h, BasisPrimesNeZeroData.submoduleInProof_125]
  rw [h']

theorem smallEqTop (top : MixedSampleSpace → 𝓞 L) : G.small top G.n = top := by
  simp [BasisPrimesNeZeroData.small, BasisPrimesNeZeroData.submoduleInProof_124]

theorem smallIdentity (top : MixedSampleSpace → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : MixedSampleSpace) :
    G.small top k ω = lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 k) (lieLeNorm b (G.X k ω) + G.π k * G.small top (k + 1) ω)) := by
  have h : G.n - k = (G.n - (k + 1)) + 1 := by omega
  have h' : G.n - (G.n - (k + 1) + 1) = k := by omega
  simp only [BasisPrimesNeZeroData.small, h, BasisPrimesNeZeroData.submoduleInProof_124]
  rw [h']

theorem reprEq_2 : G.M G.n = G.B₀ := by
  simp [BasisPrimesNeZeroData.M]

theorem addEqSum_4 {k : ℕ} (hk : k < G.n) : G.M k = G.s * G.M (k + 1) := by
  simp only [BasisPrimesNeZeroData.M, BasisPrimesNeZeroData.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k = G.n - (k + 1) + 1 := by omega
  rw [this]
  ring_nf

theorem submoduleEqAdd_2 (k : ℕ) : G.submoduleInProof_18 k = G.u * G.M (k + 1) := by
  simp only [BasisPrimesNeZeroData.submoduleInProof_18, BasisPrimesNeZeroData.M, BasisPrimesNeZeroData.u]
  rw [← mul_assoc, ← pow_add, Nat.sub_sub]

theorem submoduleIdentity_152 {k : ℕ} (hk : k + 1 < G.n) : G.submoduleInProof_18 k = G.s * G.submoduleInProof_18 (k + 1) := by
  simp only [BasisPrimesNeZeroData.submoduleInProof_18, BasisPrimesNeZeroData.s]
  rw [← mul_assoc, ← pow_add]
  have : G.n - k - 1 = G.n - (k + 1) - 1 + 1 := by omega
  rw [this]
  ring_nf

theorem submoduleEqMul_4 {k : ℕ} (hk : k + 1 = G.n) : G.submoduleInProof_18 k = G.u * G.B₀ := by
  simp only [BasisPrimesNeZeroData.submoduleInProof_18, BasisPrimesNeZeroData.u]
  rw [show G.n - k - 1 = 0 by omega]
  simp

theorem mulIdentity_254 : G.s = G.u * G.u := by
  simp only [BasisPrimesNeZeroData.s, BasisPrimesNeZeroData.u]
  ring

theorem dvdDvdDvd (k : ℕ) : G.u ∣ G.M k := Dvd.dvd.mul_left G.hPowDivisibility _

theorem submoduleDivisibility (k : ℕ) : G.s ∣ G.submoduleInProof_18 k := by
  rw [submoduleEqAdd_2 G k, mulIdentity_254 G]
  exact mul_dvd_mul_left _ (dvdDvdDvd G _)

theorem valuePos_113 : 0 < G.u := pow_pos G.q₀.2.pos _

theorem valuePos_57 : 0 < G.s := pow_pos G.q₀.2.pos _

theorem reprNonneg_2 {k : ℕ} (hk : k ≤ G.n) (ω : MixedSampleSpace) (j : D) :
    0 ≤ b.repr (G.factorialBound k ω) j ∧ b.repr (G.factorialBound k ω) j < G.M k := by
  rcases Nat.lt_or_ge k G.n with h | h
  · rw [factorialBoundIdentity_3 G h ω, reprIdentity b]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · have hk' : k = G.n := le_antisymm hk h
    subst hk'
    rw [factorialBoundIdentity_4 G ω, reprIdentity b, reprEq_2 G]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem factorialBoundIdentity_5 {k : ℕ} (hk : k ≤ G.n) (ω : MixedSampleSpace) : lieLeNorm b (expIdentity_2 b (G.M k) (G.factorialBound k ω)) = G.factorialBound k ω :=
  tIdentity_19 fun j => reprNonneg_2 G hk ω j

theorem reprEqFactorialBound {k : ℕ} (hk : k ≤ G.n) (ω : MixedSampleSpace) (j : D) :
    b.repr (G.factorialBound k ω) j = ((expIdentity_2 b (G.M k) (G.factorialBound k ω) j).val : ℤ) := by
  conv_lhs => rw [← factorialBoundIdentity_5 G hk ω]
  rw [reprIdentity b]

theorem reprNonneg_3 (top : MixedSampleSpace → 𝓞 L) {k : ℕ} (hk : k < G.n) (ω : MixedSampleSpace) (j : D) :
    0 ≤ b.repr (G.small top k ω) j ∧ b.repr (G.small top k ω) j < G.submoduleInProof_18 k := by
  rw [smallIdentity G top hk ω, reprIdentity b]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

theorem succLeRflEq {j : ℕ} (hj : j ≤ G.n) {ω ω' : MixedSampleSpace}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (hZImpl : G.Z ω = G.Z ω') :
    G.submoduleInProof_125 j ω = G.submoduleInProof_125 j ω' := by
  induction j with
  | zero => simp [BasisPrimesNeZeroData.submoduleInProof_125, hZImpl]
  | succ j ih =>
    simp only [BasisPrimesNeZeroData.submoduleInProof_125]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem topIdentity_64 (top : MixedSampleSpace → 𝓞 L) {j : ℕ} (hj : j ≤ G.n) {ω ω' : MixedSampleSpace}
    (hX : ∀ i, G.n - j ≤ i → i < G.n → G.X i ω = G.X i ω') (ht : top ω = top ω') :
    G.submoduleInProof_124 top j ω = G.submoduleInProof_124 top j ω' := by
  induction j with
  | zero => simp [BasisPrimesNeZeroData.submoduleInProof_124, ht]
  | succ j ih =>
    simp only [BasisPrimesNeZeroData.submoduleInProof_124]
    rw [hX (G.n - (j + 1)) le_rfl (by omega), ih (by omega) (fun i hi hi' => hX i (by omega) hi')]

theorem factorialBoundGt_2 {k : ℕ} (hk : k ≤ G.n) :
    IsDeterminedBy (G.factorialBound k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  exact succLeRflEq G (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) (congrArg Prod.snd h)

theorem smallGt (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    IsDeterminedBy (G.small (G.submoduleInProof_73 c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) := by
  intro ω ω' h
  have hX : ∀ j : {j : Fin G.n // k ≤ (j : ℕ)}, G.X j ω = G.X j ω' :=
    fun j => congrFun (congrArg Prod.fst h) j
  have hR : G.R ω = G.R ω' := congrArg Prod.snd h
  refine topIdentity_64 G _ (by omega) (fun i hi hi' => hX ⟨⟨i, hi'⟩, by simp; omega⟩) ?_
  simp only [BasisPrimesNeZeroData.submoduleInProof_73, hR]

def blankInProof {k : ℕ} (hk : k < G.n) :=
  fun ω : MixedSampleSpace => ((fun j : {j : Fin G.n // j ≠ ⟨k, hk⟩} => G.X j ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.unpairPair j ω, G.ZcImpl j ω))

theorem blankInProof_2 {k : ℕ} (hk : k < G.n) : IsUniformLocal (pairVariables (G.X k) (blankInProof G hk)) := by
  have h := ExportDependsOnTheory.submoduleIndep G.valuationIdentity_2
    (((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n) fun j : Fin G.n =>
      expIdentity D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (j : ℕ) - 1)) * G.B₀)).prodCongr (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))
  exact h

theorem indepIffBlank {k : ℕ} (hk : k < G.n) : IsUniformLocal (G.X k) := (indepIff.1 (blankInProof_2 G hk)).1

theorem indepBlank {k : ℕ} (hk : k < G.n) : Indep (G.X k) (blankInProof G hk) :=
  (indepIff.1 (blankInProof_2 G hk)).2.2

theorem indepIffValuationIdentity_2 : IsUniformLocal G.Z :=
  ExportDependsOnTheory.submoduleSubmoduleHA (indepIff.1 G.valuationIdentity_2).2.1

theorem indepIffValuationIdentity : IsUniformLocal G.R :=
  ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleHASubmodule (indepIff.1 G.valuationIdentity_2).2.1)

theorem zInProof_2 {Γ Δ Θ : Type} {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {C : MixedSampleSpace → Θ} (h : IsDeterminedBy A B) (h' : IsDeterminedBy B C) :
    IsDeterminedBy A C :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

theorem blankGt_2 {k : ℕ} (hk : k < G.n) :
    IsDeterminedBy (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.Z ω)) (blankInProof G hk) := by
  intro ω ω' h
  simp only [blankInProof, Prod.mk.injEq] at h
  obtain ⟨hX, hZImpl, -, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hZImpl
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem blankGt {k : ℕ} (hk : k < G.n) :
    IsDeterminedBy (fun ω => ((fun j : {j : Fin G.n // k + 1 ≤ (j : ℕ)} => G.X j ω), G.R ω)) (blankInProof G hk) := by
  intro ω ω' h
  simp only [blankInProof, Prod.mk.injEq] at h
  obtain ⟨hX, -, hR, -⟩ := h
  refine Prod.ext (funext fun j => ?_) hR
  have hj := j.2
  exact congrFun hX ⟨j.1, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem indepGtFactorialBound {k : ℕ} (hk : k < G.n) :
    Indep (G.X k) (fun ω => expIdentity_2 b (G.M (k + 1)) (G.factorialBound (k + 1) ω)) :=
  (indepBlank G hk).mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    (zInProof_2 (ExportDependsOnTheory.dependsOnGt (G.factorialBound (k + 1)) (expIdentity_2 b (G.M (k + 1))))
      (zInProof_2 (factorialBoundGt_2 G (by omega)) (blankGt_2 G hk)))

theorem indepSmall (c₀ : ℤ) {k : ℕ} (hk : k < G.n) : Indep (G.X k) (G.small (G.submoduleInProof_73 c₀) (k + 1)) :=
  (indepBlank G hk).mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    (zInProof_2 (smallGt G c₀ (by omega)) (blankGt G hk))

end EquivFunApplyValIntCastTheory
end BasisPrimesNeZeroData
end ZeroFreeHalfPlane.Field
