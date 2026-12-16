import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace endRangeInProof

open MvPolynomial
open Classical

def natDegreeNeEval (ι : Type) [Fintype ι] : (ι → ℂ) →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i, (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ).smulRight (X i)

lemma sumIdentity_784 {ι : Type} [Fintype ι] (w : ι → ℂ) : natDegreeNeEval ι w = ∑ i, w i • X i := by
  simp [natDegreeNeEval]

def natDegreeIdentity {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (f fun j => if i = j then 1 else 0) * X i

lemma mvPolynomialEqSum_3 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂ) :
    eval w (natDegreeIdentity f) = f w := by
  rw [LinearMap.pi_apply_eq_sum_univ f w]
  simp [natDegreeIdentity, mul_comm]

lemma isHomogeneousInProof_47 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) :
    (natDegreeIdentity f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

lemma formNeZero {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (hf : f ≠ 0) : natDegreeIdentity f ≠ 0 := by
  intro h
  apply hf
  refine LinearMap.ext fun w => ?_
  simpa [h] using (mvPolynomialEqSum_3 f w).symm

lemma rangeEqIdeal {M ι : Type} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    (φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M) (hk : ∀ q, (∀ i, φ (X i) q = 0) → q = 0)
    (s : Finset M) :
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, eval w P ≠ 0 →
      ∀ q ∈ Submodule.span ℂ (s : Set M), φ (natDegreeNeEval ι w) q = 0 → q = 0 := by
  let R := MvPolynomial ι ℂ
  let _ : Module R M := Module.compHom M φ.toRingHom
  have hsmImpl : ∀ (r : R) (m : M), r • m = φ r m := fun _ _ => rfl
  have : IsScalarTower ℂ R M := ⟨fun c r m => by simp [hsmImpl, map_smul]⟩
  let N := Submodule.span R (s : Set M)
  have hfin := associatedPrimes.finite R N
  let V : Ideal R → Submodule ℂ (ι → ℂ) := fun p => (p.restrictScalars ℂ).comap (natDegreeNeEval ι)
  have hex : ∀ p : Ideal R, ∃ f : (ι → ℂ) →ₗ[ℂ] ℂ, V p < ⊤ → f ≠ 0 ∧ V p ≤ LinearMap.ker f := by
    intro p
    by_cases h : V p < ⊤
    · obtain ⟨f, hf, hle⟩ := (V p).exists_le_ker_of_lt_top h
      exact ⟨f, fun _ => ⟨hf, hle⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hex
  have hlt : ∀ p ∈ associatedPrimes R N, V p < ⊤ := by
    intro p hp
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
    obtain ⟨hpr, x, rfl⟩ := hp
    rw [lt_top_iff_ne_top]
    intro htop
    apply hpr.ne_top
    rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    have hx : x = 0 := by
      apply Subtype.ext
      apply hk
      intro i
      have hi : (fun j => if i = j then (1 : ℂ) else 0) ∈ V (Submodule.colon ⊥ {x}) := by
        rw [htop]; trivial
      have hi' : natDegreeNeEval ι (fun j => if i = j then (1 : ℂ) else 0) = X i := by
        simp [sumIdentity_784]
      simp only [V, Submodule.mem_comap, Submodule.restrictScalars_mem, hi',
        Submodule.mem_colon_singleton, Submodule.mem_bot] at hi
      exact congrArg Subtype.val hi
    simp [hx]
  refine ⟨∏ p ∈ hfin.toFinset, natDegreeIdentity (f p), ∑ p ∈ hfin.toFinset, 1, ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    exact formNeZero _ (hf p (hlt p hp)).1
  · exact IsHomogeneous.prod _ _ _ fun p _ => isHomogeneousInProof_47 _
  · intro w hw q hq hq0Impl
    by_contra hNeInProof
    have hNatDegreeBound : q ∈ N := Submodule.span_le_restrictScalars ℂ R (s : Set M) hq
    have hreg : ¬ IsSMulRegular N (natDegreeNeEval ι w) := by
      intro hr
      apply hNeInProof
      have : (⟨q, hNatDegreeBound⟩ : N) = 0 := by
        apply hr
        apply Subtype.ext
        simp [hsmImpl, hq0Impl]
      exact congrArg Subtype.val this
    have hmem : natDegreeNeEval ι w ∈ ⋃ p ∈ associatedPrimes R N, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R N]
      exact hreg
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp, hwp⟩ := hmem
    apply hw
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨p, hfin.mem_toFinset.2 hp, ?_⟩
    rw [mvPolynomialEqSum_3]
    exact (hf p (hlt p hp)).2 (show w ∈ V p from hwp)

end endRangeInProof

theorem endRangeInProof : EndSubmoduleCondition_4 := by
  intro M ι _ _ _ T A hc hk hA
  classical
  obtain ⟨s, rfl⟩ := hA
  let S : Set (Module.End ℂ M) := Set.range T
  have hS : S.Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hc i j
  have := Algebra.isMulCommutative_adjoin ℂ hS
  let _ : CommRing (Algebra.adjoin ℂ S) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ S)) with
      mul_comm := fun a b => this.is_comm.comm a b }
  let ψ : MvPolynomial ι ℂ →ₐ[ℂ] Algebra.adjoin ℂ S :=
    MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M := (Algebra.adjoin ℂ S).val.comp ψ
  have hMvPolynomialEqMkQ : ∀ i, φ (MvPolynomial.X i) = T i := by
    intro i
    simp [φ, ψ]
  obtain ⟨P, e, hP, houseInProof_7, hMvPolynomialEqZero_2⟩ := endRangeInProof.rangeEqIdeal φ
    (fun q hq => hk q fun i => by simpa [hMvPolynomialEqMkQ] using hq i) s
  refine ⟨P, e, hP, houseInProof_7, fun w hw q hq hq0Impl => hMvPolynomialEqZero_2 w hw q hq ?_⟩
  simpa [endRangeInProof.sumIdentity_784, map_sum, map_smul, hMvPolynomialEqMkQ] using hq0Impl

end Arithmetic.MilnorWood.CountImpl
