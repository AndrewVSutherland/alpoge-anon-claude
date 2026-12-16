module
public import P.GaloisPrimeEstimates.ModulusChanges.EuclideanSpaceSpace
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix
public import P.GaloisPrimeEstimates.PrimeFamilies.IndepLeCard
public import P.Framework.PrimePowerFiltrations.EquivariantRules.LocLeAdd
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem existsIsUnit {P n : ℕ} (hP : P.Prime) (hMStrictBound_2 : m = P ^ n) (hn : n ≠ 0)
    (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : ∃ j, IsUnit (ρ (b j)) := by
  subst hMStrictBound_2
  haveI : NeZero (P ^ n) := ⟨pow_ne_zero _ hP.ne_zero⟩
  haveI : Fact (1 < P ^ n) := ⟨Nat.one_lt_pow hn hP.one_lt⟩
  by_contra h
  push_neg at h
  have hdvd : ∀ x : ZMod (P ^ n), ¬ IsUnit x → ∃ y, x = (P : ZMod (P ^ n)) * y := by
    intro x hx
    have hnc : ¬ (x.val).Coprime (P ^ n) := fun hc =>
      hx (by rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime _ _).2 hc)
    have hNatDegreeLeN : P ∣ x.val := by
      by_contra hnd
      exact hnc (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hP).2 hnd).symm)
    obtain ⟨k, hk⟩ := hNatDegreeLeN
    exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk]; push_cast; ring⟩
  choose y hy using fun j => hdvd _ (h j)
  have h1 : (1 : ZMod (P ^ n)) = ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * ρ (b j) := by
    conv_lhs => rw [← map_one ρ, ← b.sum_repr (1 : O)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
  have h2 : (1 : ZMod (P ^ n)) = P * ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j]
    ring
  have h0 : (1 : ZMod (P ^ n)) = 0 := by
    calc (1 : ZMod (P ^ n)) = 1 ^ n := (one_pow n).symm
      _ = (P : ZMod (P ^ n)) ^ n * (∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j) ^ n := by
          rw [← mul_pow, ← h2]
      _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact one_ne_zero h0

theorem zModIdentity_17 {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : expIdentity D q) :
    ρ (lieLeNorm b x) = ∑ j, (((x j).val : ℕ) : ZMod m) * ρ (b j) := by
  show ρ (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

namespace SumEqAddSumSubtypeNeIsUnitIffTheory

theorem zModIdentity_124 {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (x : expIdentity D q) :
    ρ (lieLeNorm b x) = (((x j₀).val : ℕ) : ZMod m) * ρ (b j₀) +
      ∑ i : {i // i ≠ j₀}, (((x i.1).val : ℕ) : ZMod m) * ρ (b i.1) := by
  rw [zModIdentity_17, Fintype.sum_eq_add_sum_subtype_ne _ j₀]

end SumEqAddSumSubtypeNeIsUnitIffTheory

theorem zModBound_18 {q : ℕ} [NeZero m] [NeZero q] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {X : MixedSampleSpace → expIdentity D q} (hX : IsUniformLocal X) {Δ : Type}
    {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hXZ : Indep X Z) (hm : m ≤ q) :
    ∃ E : MixedSampleSpace → ZMod m, IsUniformLocal E ∧ Indep E Z ∧ eventProbability (fun ω => E ω ≠ ρ (lieLeNorm b (X ω))) ≤ (m : ℝ) / q := by
  obtain ⟨j₀, hu⟩ := hρ
  have hIndepIdentity : IsUniformLocal (pairVariables (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) :=
    ExportDependsOnTheory.submoduleIndep hX (Equiv.piSplitAt j₀ fun _ => ZMod q)
  obtain ⟨hY, _, hIndepIff_50⟩ := indepIff.1 hIndepIdentity
  have hIndepIdentity_47 : Indep (pairVariables (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) Z :=
    hXZ.mono (fun ω ω' h => congrArg (fun x : expIdentity D q => (x j₀, fun i : {i // i ≠ j₀} => x i.1)) h)
      (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
  have hIndepIdentity_20 := (Indep.elimInProof hIndepIdentity_47.symm hIndepIff_50).2
  obtain ⟨E', hEImpl, hHA, hErrBound⟩ := AbsSubLeExpectEqSumDivCardTheory.subgroupEquivEqApp hm hY hIndepIdentity_20
  have hs := Indep.mvPolynomialDvdAeval hEImpl hHA fun w : Δ × ({i // i ≠ j₀} → ZMod q) =>
    (Units.mulRight hu.unit).trans
      (Equiv.addRight (∑ i : {i // i ≠ j₀}, (((w.2 i).val : ℕ) : ZMod m) * ρ (b i.1)))
  refine ⟨_, hs.1, hs.2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective _ _), ?_⟩
  refine (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hω => ?_).trans hErrBound
  intro heq
  apply hω
  rw [SumEqAddSumSubtypeNeIsUnitIffTheory.zModIdentity_124 b ρ j₀, ← heq]
  simp [IsUnit.unit_spec]

theorem indepLeCard {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → MixedSampleSpace → expIdentity D (q α)} (hX : IsUniformLocal fun o α => X α o)
    {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → MixedSampleSpace → expIdentity D m) (Q : (α : σ) → MixedSampleSpace → (D → Fin (q α / m))),
      IsUniformLocal (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, eventProbability (fun o => lieLeNorm (b α) (X α o) ≠
          lieLeNorm (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α :=
  HXSumEmptyTheory.indepLeCard_2 b hX hZImpl hXZ hm

end ZeroFreeHalfPlane.Field
