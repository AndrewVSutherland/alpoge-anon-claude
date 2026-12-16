module
public import P.GaloisPrimeEstimates.ModulusChanges.EuclideanSpaceSpace
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.HXSumEmptyTheory
open ArithmeticProofFramework ResidueGeometry

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem sumBound_122 {ι : Type} (s : Finset ι) (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ j ∈ s, A j o) ≤ ∑ j ∈ s, eventProbability (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 fun _ ⟨_, hj, _⟩ => by simp at hj).le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := A a) (C := fun o => ∃ j ∈ s, A j o) ?_).trans (by linarith)
    intro o h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem sumIdentity_381 (b : Module.Basis D ℤ O) {q : ℕ} (x : expIdentity D q) (y : expIdentity D m) (c : D → ℕ)
    (h : ∀ j, ((x j).val : ℤ) = ((y j).val : ℤ) + (m : ℤ) * (c j : ℤ)) :
    lieLeNorm b x = lieLeNorm b y + (m : ℤ) • ∑ j, ((c j : ℕ) : ℤ) • b j := by
  simp only [ZeroFreeHalfPlane.Field.lieLeNorm, h, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem indepLeCard_2 {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → MixedSampleSpace → expIdentity D (q α)} (hX : IsUniformLocal fun o α => X α o)
    {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → MixedSampleSpace → expIdentity D m) (Q : (α : σ) → MixedSampleSpace → (D → Fin (q α / m))),
      IsUniformLocal (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, eventProbability (fun o => lieLeNorm (b α) (X α o) ≠
          lieLeNorm (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α := by
  classical
  haveI : ∀ p : σ × D, NeZero (q p.1) := fun p => inferInstance
  let X' : (p : σ × D) → MixedSampleSpace → ZMod (q p.1) := fun p o => X p.1 o p.2
  let e : ((α : σ) → expIdentity D (q α)) ≃ ((p : σ × D) → ZMod (q p.1)) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g α j => g (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hX' : IsUniformLocal fun o p => X' p o := ExportDependsOnTheory.submoduleIndep hX e
  have hIndepEqBy_6 : Indep (fun o p => X' p o) Z := by
    refine AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 hXZ ?_
    intro o o' h
    funext p
    exact congrFun (congrFun h p.1) p.2
  obtain ⟨E, Q, hU, hI, hE⟩ := expIdentityLePow (q := fun p : σ × D => q p.1) hX' hZImpl hIndepEqBy_6 (m := m)
    (fun p => hm p.1)
  let e' : ((p : σ × D) → ZMod m × Fin (q p.1 / m)) ≃ ((α : σ) → expIdentity D m × (D → Fin (q α / m))) :=
    { toFun := fun g α => (fun j => (g (α, j)).1, fun j => (g (α, j)).2)
      invFun := fun f p => ((f p.1).1 p.2, (f p.1).2 p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α o j => E (α, j) o, fun α o j => Q (α, j) o, ?_, ?_, ?_⟩
  · exact ExportDependsOnTheory.submoduleIndep hU e'
  · refine AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 hI ?_
    intro o o' h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · funext α j
      exact congrFun h1 (α, j)
    · funext α j
      exact congrFun h2 (α, j)
    · funext α j
      exact congrFun h3 (α, j)
  · intro α
    have hsub : ∀ o, lieLeNorm (b α) (X α o) ≠
        lieLeNorm (b α) (fun j => E (α, j) o) + (m : ℤ) • ∑ j, (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) • b α j →
        ∃ j ∈ (Finset.univ : Finset D), ArithmeticProofFramework.ResidueGeometry.lieLeNorm (X' (α, j)) o ≠
          ArithmeticProofFramework.ResidueGeometry.lieLeNorm (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ) := by
      intro o hNeInProof
      by_contra hallImpl
      push_neg at hallImpl
      exact hNeInProof (sumIdentity_381 (b α) (X α o) (fun j => E (α, j) o) (fun j => (Q (α, j) o : ℕ))
        (fun j => hallImpl j (Finset.mem_univ j)))
    calc _ ≤ _ := AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hsub
      _ ≤ ∑ j : D, eventProbability (fun o => ArithmeticProofFramework.ResidueGeometry.lieLeNorm (X' (α, j)) o ≠
            ArithmeticProofFramework.ResidueGeometry.lieLeNorm (E (α, j)) o + (m : ℤ) * (((Q (α, j) o : Fin (q α / m)) : ℕ) : ℤ)) :=
          sumBound_122 _ _
      _ ≤ ∑ _j : D, (m : ℝ) / q α := Finset.sum_le_sum fun j _ => hE (α, j)
      _ = Fintype.card D * (m : ℝ) / q α := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ZeroFreeHalfPlane.Field.HXSumEmptyTheory
