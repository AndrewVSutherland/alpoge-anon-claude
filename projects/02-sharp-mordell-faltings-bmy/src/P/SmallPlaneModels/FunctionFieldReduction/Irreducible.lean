module
public import P.SmallPlaneModels.BranchClasses.ForallIrred
public import P.SmallPlaneModels.ChartEquations.Irreducible
public import P.SmallPlaneModels.ChartEquations.Isomorphic2

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k : Type} [Field k]

theorem irreducibleAlgebraMap_4 {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    Irreducible (G.map (algebraMap k[X] (RatFunc k))) :=
  (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).1 h

theorem existsSubmodule_12 {G : k[X][Y]} (hm : G.Monic) (h : Irreducible G) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : submoduleInProof_4 k K) (ξ υ : K), TranscendentalTranscendentalMonic ξ υ G := by
  set f := G.map (algebraMap k[X] (RatFunc k))
  have hf := irreducibleAlgebraMap_4 hm h
  have : Fact (Irreducible f) := ⟨hf⟩
  set ξ : AdjoinRoot f := algebraMap (RatFunc k) (AdjoinRoot f) RatFunc.X
  set υ : AdjoinRoot f := AdjoinRoot.root f
  have hinj : Function.Injective (algebraMap (RatFunc k) (AdjoinRoot f)) :=
    RingHom.injective (algebraMap (RatFunc k) (AdjoinRoot f))
  have hT : Transcendental k ξ := (transcendental_algebraMap_iff hinj).2 RatFunc.transcendental_X
  have hX : ∀ p : k[X], aeval ξ p = algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) := by
    intro p
    rw [aeval_algebraMap_apply, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
  have logHeightLeFinrank : ∀ u : k[X][Y], aevalAeval ξ υ u = aeval υ (u.map (algebraMap k[X] (RatFunc k))) := by
    intro u
    induction u using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Polynomial.map_add, map_add, hp, hq]
    | monomial n a =>
      rw [Polynomial.map_monomial, aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C,
        aevalAeval_Y, hX]
  have h0 : aevalAeval ξ υ G = 0 := by rw [logHeightLeFinrank, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have htop : adjoin k {ξ, υ} = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    have hξ : ξ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have hArithmeticIdentity : υ ∈ adjoin k {ξ, υ} := subset_adjoin _ _ (by simp)
    have fMembership : ∀ p : k[X], algebraMap (RatFunc k) (AdjoinRoot f) (algebraMap k[X] (RatFunc k) p) ∈
        adjoin k {ξ, υ} := by
      intro p
      rw [← hX]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hξ n)
    have logHeightLeNum : ∀ r : RatFunc k, algebraMap (RatFunc k) (AdjoinRoot f) r ∈ adjoin k {ξ, υ} := by
      intro r
      rw [← RatFunc.num_div_denom r, map_div₀]
      exact div_mem (fMembership _) (fMembership _)
    induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [aeval_monomial]
        exact mul_mem (logHeightLeNum a) (pow_mem hArithmeticIdentity n)
  have hP : TranscendentalTranscendentalMonic ξ υ G := aevalAdjoinSimple_2 hT hm h0 htop hf
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, ⟨⟨ξ, hT, hP.instFiniteDimensionalFractionRing⟩⟩, ξ, υ, hP⟩

theorem DepTauCardDepData.Core.irreducible {σ : DepTauCardDepData} {x : σ.EqnNumUnitIrredCases → k} (h : DepTauCardDepData.Core x) (hk : ArithmeticCondition_17 k σ.irredInProof)
    (c : σ.Γ) : Irreducible (DepTauCardDepData.kerEqIdeal x c) := by
  have hn := twoLeUnfoldLe σ
  refine irreducibleInProof_11 (monicInProof x c) (natDegreeIdentity_5 x c) (by omega)
    (fun j => ((coeffCondition_13 x c).coeffLeSub j).trans (Nat.sub_le _ _)) hk ?_
  intro u hY hXLeExp hdvd
  obtain ⟨a, rfl⟩ := sumIdentity_307 hY hXLeExp
  rw [sumIdentity_227] at hdvd
  rw [(h.irred c).cEqZero_4 (monicInProof x c) hdvd]
  simp

theorem DepTauCardDepData.Core.isAdmissibleEqRange {σ : DepTauCardDepData} {x : σ.EqnNumUnitIrredCases → k} (h : DepTauCardDepData.Core x) (hk : ArithmeticCondition_17 k σ.irredInProof) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : submoduleInProof_4 k K) (ξ υ : K),
      TranscendentalTranscendentalMonic ξ υ (DepTauCardDepData.polynomialMvPolynomial_12 x) :=
  existsSubmodule_12 (DepTauCardDepData.monicInProof x _) (h.irreducible hk _)

end Arithmetic.CurveReduction
