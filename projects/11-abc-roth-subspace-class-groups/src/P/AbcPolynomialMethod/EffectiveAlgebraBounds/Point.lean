import P.AbcPolynomialMethod.EffectiveAlgebraBounds.MonotoneConditionCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
open Arithmetic MvPolynomial Matrix Arithmetic.V Arithmetic.V.EffectiveForm

namespace PrimeWittVectorCondition

def matrixDependent {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sumIdentity_39 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (hvImpl : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [hvImpl l l.2, zero_mul]),
    zero_add]

theorem aevalIff_34 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    AevalPderivCondition T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (matrixDependent T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (matrixDependent T ρ x *ᵥ fun l => v l) i := by
    intro v hvImpl i
    rw [sumIdentity_39 T v _ hvImpl]
    simp only [matrixDependent, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h hdetImpl => ?_, fun hdetImpl v hvImpl hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have hvImpl : v = 0 := h v hvT fun i hi => by rw [key v hvT ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun hvImpl j)
  · have hw : (matrixDependent T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v hvImpl i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra hNeInProof
      exact hdetImpl (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hNeInProof, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact hvImpl l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem aevalIdentity_15 {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst]
  | add f g hf hg => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem algebraMapEqMvPolynomial {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst]
  | add f g hf hg => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem mvPolynomialIdentity_16 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : Arithmetic.V.PointImpl K F)
    (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have hvalImpl : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [Arithmetic.V.PointImpl.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← hvalImpl]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← hvalImpl]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, hvalImpl, e2]
  exact ⟨(ev P).2, rfl⟩

def pointInProof_4 (F : Type) [Field F] : Arithmetic.V.PointImpl F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem pointEqF {F : Type} [Field F] (f : F) : (pointInProof_4 F).val f = f := by
  unfold Arithmetic.V.PointImpl.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem subfieldEqTop_2 (F : Type) [Field F] : Subfield.closure ((pointInProof_4 F).A : Set F) = ⊤ := by
  simp [pointInProof_4]

theorem algebraMapGt_3 {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : Arithmetic.V.PointImpl K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hzeroImpl : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : AevalPderivCondition T (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (ρ i)) x) :
    AevalPderivCondition T (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [aevalIff_34] at hx ⊢
  refine ⟨fun i hi => by rw [aevalIdentity_15]; exact hzeroImpl i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (ρ i))
  have hJ' : matrixDependent T (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [matrixDependent, Q, algebraMapEqMvPolynomial, pderiv_map, aeval_map_algebraMap]
  have hJImpl : matrixDependent T
      (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [matrixDependent, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [hJImpl, ← AlgHom.map_det, ← (mvPolynomialIdentity_16 z x x' hc hx' Q.det).2, h]
  simp only [Arithmetic.V.PointImpl.val, zero_mem, dite_true]
  exact z.φ.map_zero

end PrimeWittVectorCondition

theorem hliftHcomp : NumberFieldMvPolynomialCondition_25 := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (PrimeWittVectorCondition.pointInProof_4 F).val ∘ c = c :=
      funext fun k => PrimeWittVectorCondition.pointEqF (c k)
  obtain ⟨K, kappa3Impl, hHconstHcoord, x', z, hloc, hconst, hcoord, hzeroImpl, hind, -⟩ :=
    hlift F F γ ι (PrimeWittVectorCondition.pointInProof_4 F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (PrimeWittVectorCondition.subfieldEqTop_2 F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [PrimeWittVectorCondition.pointEqF] using hconst f (Subring.mem_top _)
  have hetale := PrimeWittVectorCondition.algebraMapGt_3 z c ρ x x' hconst' hcoord hzeroImpl hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have linearIndependentInProof_55 := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have hfunImpl : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [hfunImpl] at linearIndependentInProof_55
  exact ⟨K, kappa3Impl, hHconstHcoord, x', z, hloc, hconst', hcoord, hetale, linearIndependentInProof_55⟩

end ExplicitBounds.NumberFieldAbc.UniformEffectiveAlgebra
