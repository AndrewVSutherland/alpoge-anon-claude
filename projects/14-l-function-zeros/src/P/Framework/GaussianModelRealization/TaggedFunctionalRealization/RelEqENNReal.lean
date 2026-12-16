module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Below

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PreorderWithTopTheory
open SubmoduleSystem SubmoduleSystem.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem scalarColumnImageIff {v : ρ → R} {U : M.Sub Unit} {x : ρ → M.W} :
    x ∈ (columnImage v U).1 ↔ ∃ y ∈ U.1, (fun k => v k • y ()) = x := by
  simp [columnImage, Sub.map, funext_iff, arithmeticActionEqSum]

theorem matrixIdentity_133 [DecidableEq ρ] (V : M.Sub Unit) : isUnitGtElim (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  have hpowImpl : ∀ x : ρ → M.W, x ∈ (V.pow ρ).1 ↔ ∀ k, (fun _ : Unit => x k) ∈ V.1 := fun x => by
    simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  apply le_antisymm
  · refine Finset.sup_le fun i _ x hx => ?_
    obtain ⟨y, hy, rfl⟩ := scalarColumnImageIff.1 hx
    exact (hpowImpl _).2 fun k => V.1.smul_mem ((1 : Matrix ρ ρ R) k i) hy
  · intro x hx
    rw [show x = ∑ k, fun j => (1 : Matrix ρ ρ R) j k • x k by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Finset.le_sup (f := fun i => columnImage (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ k)
      (scalarColumnImageIff.2 ⟨_, (hpowImpl x).1 hx k, rfl⟩)

theorem matrixIdentity_663 [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = isUnitGtElim v U ⊔ V.pow ρ := by
  rw [← matrixIdentity_133]
  simp only [isUnitGtElim, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem appIdentity_34 {N : SubmoduleSystem.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (isUnitGtElim v U) = isUnitGtElim v fun i => ψ.app Unit (U i) := by
  simp only [isUnitGtElim, Hom.appEqSup, Hom.appIdentity_6]

variable {I : Type} {N : I → SubmoduleSystem.{u} R}

theorem aIdentityAppIdentityGt_2 (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    isUnitGtElim v (fun i => productSubmodulesSub fun p => U p i) = productSubmodulesSub fun p => isUnitGtElim v (U p) := by
  simp only [isUnitGtElim, columnImage, ← subTheoreGt]
  exact (map_finset_sup (⟨⟨productSubmodulesSub, mapSupSubEq⟩, subEqBot_11⟩ : SupBotHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg productSubmodulesSub (funext fun p => Finset.sup_apply _ _ p))

theorem aIdentityAppIdentityGt (V : ∀ p, (N p).Sub Unit) : (productSubmodulesSub V).pow ρ = productSubmodulesSub fun p => (V p).pow ρ := by
  simp only [powEqENNReal, ← comapSubmoduleIdentity_9]
  exact (map_finset_inf (⟨⟨productSubmodulesSub, mapInfSubEq⟩, subEqTop_8⟩ : InfTopHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg productSubmodulesSub (funext fun p => Finset.inf_apply _ _ p))
end Span

variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem submoduleEqDep (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteMassSubmoduleSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, BelowInProof 𝓛 (l i)) →
      FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, hU, -, hlg⟩ := (withTopInProof τ 𝓛 n).surjectiveEqRel
  refine ⟨M, fun l => U l, hU.comp WithTop.coe_mono, fun v l sumAssocInProof hl => ?_⟩
  have h := hlg (fun i => (l i : WithTop T)) v
  rw [← Finset.sup_univ_eq_iSup] at h
  rw [isUnitGtElim, h, ← coeSortSubmatrixIdentityGt τ 𝓛 n sumAssocInProof hl v]
  rfl

theorem relEqENNReal_24 (𝓛 : Finset T) (n : ℝ) : ∃ (M : FiniteMassSubmoduleSystem.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (isUnitGtElim v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  obtain ⟨M, U, hU, hlg⟩ := submoduleEqDep τ 𝓛 n
  refine ⟨M, U, hU, fun φ hφ ρ κ _ _ v l hw hl => ?_⟩
  classical
  set w := τ.sh (-φ) τ.o
  have key : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → T),
      (∀ i, l i ∈ 𝓛) → FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim v (fun i => U (l i)) ⊔ (U w).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := by
    intro ρ κ _ _ _ v l hl
    rw [← matrixIdentity_663, ← τ.matrixEqCard_3 φ n hφ v l, ← hlg _ _ ⟨w, hw⟩]
    · congr 2
      funext i
      cases i <;> rfl
    · rintro (i | i)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, hw⟩, le_rfl⟩]
  have hw1 : FiniteMassSubmoduleSystem.rank (M := M) (U w) = n - φ := by
    have h := key (ρ := Unit) (κ := Empty) (fun _ e => e.elim) (fun e => e.elim) (fun e => e.elim)
    have hr := τ.valueEqZero_86 φ (fun (_ : Unit) (e : Empty) => (e.elim : ℤ)) fun e => (e.elim : T)
    simpa [isUnitGtElim, hr, FiniteMassSubmoduleSystem.subEqCard_2] using h
  rw [FiniteMassSubmoduleSystem.relEqENNReal_2, RealValuedLattice.relEqSub_2, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, key v l hl, FiniteMassSubmoduleSystem.subEqCard_2, hw1,
    add_sub_cancel_right]

end ArithmeticProofFramework.PreorderWithTopTheory
