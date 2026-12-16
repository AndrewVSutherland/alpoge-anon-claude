module

public import P.Framework.SubmoduleSystems.MeasuredSystems.DepthConj
public import P.Framework.SubmoduleSystems.MeasuredSystems.SubApp

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function Set
universe u

variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {c : M.RealZMODCondition} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem elimInrEqInjective {n : ℕ} (x : Fin n → elimInr M) (T : M.Sub (Fin n ⊕ ι)) :
    ∃ (g : SubmoduleSystemSubElimInrDepthData M) (y : ι → elimInr M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.elimBound ∧ g.natDegreeIdentity = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (selImpl R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : SubmoduleSystemSubElimInrDepthData M := ⟨n, _, T.comap (selImpl R (Sum.map id e)), x⟩
  refine ⟨g, g.elimBound ∘ e, rfl, g.injectiveElimBound.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · show pull _ _ = _
    rw [← pullIdentity_9, Sum.elim_comp_map]
    rfl
  · show pull x ((T.comap (selImpl R (Sum.map id e))).map (selImpl R Sum.inl)) = _
    refine congrArg (pull x) (Sub.ext fun w => ?_)
    simp only [Sub.selIff, Sub.comapSubmoduleIff_2]
    refine ⟨fun ⟨z, hz, h⟩ => ⟨_, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z ∘ Sum.map id e.symm, ?_, h⟩⟩
    simpa [comp_assoc] using hz

def mvPolynomialDistinct_8 (c : M.RealZMODCondition) {α : Type} (S : M.Sub α) : Submodule R (α → elimInr M →₀ R) where
  carrier := {v | ValuationConditionConjCondition c (intermediateFieldGt v S)}
  zero_mem' := valuationSubringInProof_33.mono fun ω _ => by simp [iffInterIdentityInterSelf, depEqConstantCoeff]
  add_mem' h h' := (h.degreeOfLeN h').mono fun ω ⟨h1, h2⟩ => by
    rw [iffInterIdentityInterSelf, addIdentity_16]
    exact S.1.add_mem h1 h2
  smul_mem' r _ h := h.mono fun ω h1 => by
    rw [iffInterIdentityInterSelf, mvPolynomialIdentity_11]
    exact S.1.smul_mem r h1

theorem iffIff_9 {α : Type} {S : M.Sub α} {v : α → elimInr M →₀ R} :
    v ∈ mvPolynomialDistinct_8 c S ↔ ValuationConditionConjCondition c (intermediateFieldGt v S) := Iff.rfl

theorem submoduleMonoEq (A B : M.Sub ι) : mvPolynomialDistinct_8 c (A ⊓ B) = mvPolynomialDistinct_8 c A ⊓ mvPolynomialDistinct_8 c B := by
  ext v
  simp only [Submodule.mem_inf, iffIff_9, intermediateFieldGt, Sub.subMatrixEq, Submodule.comap_inf]
  exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.degreeOfLeN h.2⟩

theorem comapSubmoduleEqComap_4 (t : Matrix κ ι R) (B : M.Sub κ) :
    mvPolynomialDistinct_8 c (B.comap t) = (mvPolynomialDistinct_8 c B).comap (arithmeticAction (elimInr M →₀ R) t) := by
  ext
  simp only [Submodule.mem_comap, iffIff_9, arithmeticActionEqComapSubmodule]

private theorem comapSubmoduleIffInr {n : ℕ} (t : Matrix κ ι R) (V : Matrix κ (Fin n) R) (A : M.Sub ι)
    (z : Fin n ⊕ ι → M.W) :
    z ∈ (A.comap (selImpl R Sum.inr) ⊓ (⊥ : M.Sub κ).comap (t * selImpl R Sum.inr - V * selImpl R Sum.inl)).1 ↔
      z ∘ Sum.inr ∈ A.1 ∧ arithmeticAction M.W t (z ∘ Sum.inr) = arithmeticAction M.W V (z ∘ Sum.inl) := by
  simp only [Sub.subMatrixEq, Submodule.mem_inf, Sub.submoduleSystemIffArithmeticAction, Sub.subEqBot_3, Submodule.mem_bot, arithmeticActionIdentity_8,
    arithmeticActionIdentity_7, sub_eq_zero]
  rw [← arithmeticActionIdentity_7 (R := R) Sum.inr z, ← arithmeticActionIdentity_7 (R := R) Sum.inl z, arithmeticActionIdentity_4, arithmeticActionIdentity_4]
  rfl

theorem arithmeticActionBound_2 (t : Matrix κ ι R) (A : M.Sub ι) :
    mvPolynomialDistinct_8 c (A.map t) ≤ (mvPolynomialDistinct_8 c A).map (arithmeticAction (elimInr M →₀ R) t) ⊔ mvPolynomialDistinct_8 c (⊥ : M.Sub κ) := by
  intro v hvImpl
  obtain ⟨n, x, V, rfl⟩ := isUnitEqFinsupp v
  obtain ⟨g, y, -, -, -, hform, hpre⟩ := elimInrEqInjective x
    (A.comap (selImpl R Sum.inr) ⊓ (⊥ : M.Sub κ).comap (t * selImpl R Sum.inr - V * selImpl R Sum.inl))
  have hg : ValuationConditionConjCondition c g.natDegreeIdentity := ValuationConditionConjCondition.natDegreeIdentity <| hpre ▸ hvImpl.mono fun ω hω => by
    rw [iffInterIdentityInterSelf, arithmeticActionIdentity_61, liftIdentity_14, Sub.specIffTop] at hω
    obtain ⟨a, ha, addBoundCls⟩ := hω
    exact Sub.selIff.2 ⟨Sum.elim (ω ∘ x) a, (comapSubmoduleIffInr t V A _).2 ⟨ha, addBoundCls⟩, rfl⟩
  rw [hform] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨liftInProof_4 R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, iffIff_9, liftEqPull]
    exact hg.mono fun ω hω => ((comapSubmoduleIffInr t V A _).1 hω).1
  · refine hg.mono fun ω hω => ?_
    simpa [iffInterIdentityInterSelf, evalIdentity_16, arithmeticActionIdentity_61, liftIdentity_14, sub_eq_zero, comp_assoc] using
      ((comapSubmoduleIffInr t V A _).1 (frameIff.1 hω)).2.symm

def elimInr_67 (c : M.RealZMODCondition) : SubmoduleSystemSubSubmoduleData M (elimInr M →₀ R) where
  ψ := mvPolynomialDistinct_8 c
  subInProof_121 := submoduleMonoEq
  hComapSubmoduleEqComap := comapSubmoduleEqComap_4
  matrixSub_12 := arithmeticActionBound_2

theorem iffHformComapSubmodule {A B : M.Sub ι} : mvPolynomialDistinct_8 c A ≤ mvPolynomialDistinct_8 c B ↔ c.le A B := by
  obtain ⟨g, y, hn, hy, hyg, hform, hpre⟩ := elimInrEqInjective Fin.elim0 (A.comap (selImpl R Sum.inr))
  have hA : pull y A = g.natDegreeIdentity := by rw [hform, ← pullIdentity_9, Sum.elim_comp_inr]
  have hg : ValuationConditionConjCondition c g.natDegreeIdentity := ValuationConditionConjCondition.natDegreeIdentity <| hpre ▸ valuationSubringInProof_33.mono fun ω _ =>
    frameIff.2 (by convert Submodule.zero_mem _)
  refine ⟨fun h => Le.congr hy ?_, fun h v hvImpl => ValuationConditionConjCondition.depthInProof_13 hvImpl (pullComap v h)⟩
  rw [hA]
  exact ValuationConditionConjCondition.aevalIdentity_74 hn (subringPull hyg B) (liftEqPull y B ▸ h (iffIff_9.2 (by rwa [liftEqPull, hA])))

theorem surjectiveIff (M : SubmoduleSystem.{u} R) (c : M.RealZMODCondition) : ∃ (N : SubmoduleSystem.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(elimInr_67 c).cardIdentity, (elimInr_67 c).hom, fun _ _ => (elimInr_67 c).surjectiveApp,
    fun _ _ _ _ => (elimInr_67 c).appIff.trans iffHformComapSubmodule⟩

end ArithmeticProofFramework.ElimCompMapPullTheory
