module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ResidueFieldComap

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual IsLocalRing Polynomial ZModCarrier ArithmeticAbelianHeightsCondition_18
open scoped NNReal

namespace FilterCondition_8
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra AlgebraicClosureCarrier F] [Algebra AlgebraicClosureCarrier E] [Algebra AlgebraicClosureCarrier Ω]
  (s : FieldPointAbsoluteValueStrictData) (w : Valuation Ω ℝ≥0) (a : F →ₐ[AlgebraicClosureCarrier] Ω) (b : E →ₐ[AlgebraicClosureCarrier] Ω)

theorem isAlgebraicAdjoin_34 {k K Y : Type} [Field k] [Field K] [Field Y] [Algebra k K] [Algebra K Y]
    [Algebra k Y] [IsScalarTower k K Y] (S : Set Y) {y : Y} (h : IsAlgebraic (Algebra.adjoin k S) y) :
    IsAlgebraic (Algebra.adjoin K S) y := by
  have hle : Algebra.adjoin k S ≤ (Algebra.adjoin K S).restrictScalars k :=
    Algebra.adjoin_le fun z hz => (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin hz)
  let φ : Algebra.adjoin k S →+* Algebra.adjoin K S :=
    { toFun := fun z => ⟨z, (Subalgebra.mem_restrictScalars k).1 (hle z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (Algebra.adjoin k S) (Algebra.adjoin K S) := φ.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k S) (Algebra.adjoin K S) Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.extendScalars fun z z' hz => Subtype.ext (show (z : Y) = z' from congrArg Subtype.val hz)

theorem algebraicIndependent_54 {K Y : Type} [Field K] [Field Y] [Algebra K Y] {g : ℕ}
    (u t : Fin g → Y) (hu : AlgebraicIndependent K u)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range t)) (u i)) : AlgebraicIndependent K t := by
  set M := AlgebraicIndependent.matroid K Y
  have hI : M.Indep (Set.range u) :=
    AlgebraicIndependent.matroid_indep_iff.2 ((algebraicIndependent_subtype_range hu.injective).2 hu)
  have hclos : Set.range u ⊆ M.closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact halg i
  have h3 : (Set.range u).encard ≤ M.eRk (Set.range t) := by
    rw [← Matroid.eRk_closure_eq]
    exact hI.encard_le_eRk_of_subset hclos
  have hu' : (Set.range u).encard = (Set.univ : Set (Fin g)).encard := by
    rw [← Set.image_univ]
    exact hu.injective.encard_image _
  have ht' : (Set.univ.image t).encard ≤ (Set.univ : Set (Fin g)).encard := Set.encard_image_le _ _
  rw [Set.image_univ] at ht'
  have h4 := M.eRk_le_encard (Set.range t)
  have hfin : (Set.univ : Set (Fin g)).encard ≠ ⊤ := Set.encard_ne_top_iff.2 Set.finite_univ
  have heq : (Set.range t).encard = (Set.univ : Set (Fin g)).encard := le_antisymm ht' (hu' ▸ h3.trans h4)
  have hrk : M.eRk (Set.range t) = (Set.range t).encard := le_antisymm h4 (heq ▸ hu' ▸ h3)
  have hS : M.Indep (Set.range t) := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range t)).2 hrk
  have hinj : Function.Injective t := by
    rw [← Set.injOn_univ]
    refine Set.Finite.injOn_of_encard_image_eq Set.finite_univ ?_
    rw [Set.image_univ]
    exact heq
  exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1 hS)

theorem inrInlLetI (valuationSubringInProof_116 : IsAlgClosedIsSeparableCondition) (hW : AlgebraMapCondition_9 s w) (g : ℕ) (T : Fin g → F)
    (hch : ArithmeticAbelianHeightsCondition_42 s g (filterInProof_3 w a)) (hG : LetIToAlgebraCondition_2 b w (a ∘ T)) : LeadInlCarrier s w a b := by
  obtain ⟨inrInl, isPreconnectedInProof_12⟩ := hch
  have hcF := filterIdentity_17 s w a hW
  have hMulLeJ := filterIdentity_17 s w b hW
  letI fractionRingMvPolynomial_13 : Algebra (ResidueFieldValuationSubringCarrier s) (ResidueField (filterInProof_3 w a).valuationSubring) := residueFieldValuationSubring_2 s (filterInProof_3 w a) hcF
  letI letIResidueField_2 : Algebra (ResidueFieldValuationSubringCarrier s) (ResidueField w.valuationSubring) := residueFieldValuationSubring_2 s w hW.1
  letI hBoundedDegreeIdentity_2 : Algebra (ResidueField (filterInProof_3 w b).valuationSubring) (ResidueField w.valuationSubring) :=
    residueFieldComap w (b : E →+* Ω)
  letI iK : Algebra (ResidueFieldValuationSubringCarrier s) (ResidueField (filterInProof_3 w b).valuationSubring) := residueFieldValuationSubring_2 s (filterInProof_3 w b) hMulLeJ
  haveI : IsScalarTower (ResidueFieldValuationSubringCarrier s) (ResidueField (filterInProof_3 w b).valuationSubring)
      (ResidueField w.valuationSubring) := IsScalarTower.of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    change residue _ (valuationSubringInProof_18 s w hW.1 c) = residue _ (comapValuationSubring w (b : E →+* Ω) (valuationSubringInProof_18 s (filterInProof_3 w b) hMulLeJ c))
    congr 1
    exact Subtype.ext (b.commutes c).symm
  haveI := isAlgClosedInProof_5 s
  let a' : ResidueField (filterInProof_3 w a).valuationSubring →ₐ[ResidueFieldValuationSubringCarrier s] ResidueField w.valuationSubring :=
    { ResidueField.map (comapValuationSubring w (a : F →+* Ω)) with
      commutes' := fun c => by
        obtain ⟨c, rfl⟩ := residue_surjective c
        change residue _ (comapValuationSubring w (a : F →+* Ω) (valuationSubringInProof_18 s (filterInProof_3 w a) hcF c)) = residue _ (valuationSubringInProof_18 s w hW.1 c)
        congr 1
        exact Subtype.ext (a.commutes c) }
  have ha' : ∀ (y : F) (hy : filterInProof_3 w a y ≤ 1), a' (residue _ ⟨y, hy⟩) = residue _ ⟨a y, hy⟩ :=
    fun y hy => ResidueField.map_residue _ _
  have hFilterEqFrame : ∀ i, filterInProof_3 w a (inrInl i) ≤ 1 := isPreconnectedInProof_12.frame.mem
  set algebraMapIdentity_3 := residueFieldValuationSubring (filterInProof_3 w a) inrInl hFilterEqFrame
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin (ResidueFieldValuationSubringCarrier s) (Set.range algebraMapIdentity_3))
      (ResidueField (filterInProof_3 w a).valuationSubring) := ⟨fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective y
    obtain ⟨q, hq, h0, h1⟩ := isPreconnectedInProof_12.mvPolynomialInProof_17 x hx
    exact isSeparableResidueField s (filterInProof_3 w a) hcF inrInl hFilterEqFrame isPreconnectedInProof_12.algebraicIndependentIdentity hx q
      (fun i => (Subfield.closure_le (t := (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range inrInl)).toSubfield).2
        (IntermediateField.subset_adjoin AlgebraicClosureCarrier _) (hq i).1)) (fun i => (hq i).2) h0 h1⟩
  have hEqInProof_37 : ∀ i, w (a (T i)) ≤ 1 := fun i => by
    letI := (b : E →+* Ω).toAlgebra
    have h := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton] at h
    simp at h
    exact h.le
  have hind := toAlgebraComap w (b : E →+* Ω) (a ∘ T) hEqInProof_37 hG
  have hInrInlIdentity_2 : ∀ i, w ((a ∘ inrInl) i) ≤ 1 := hFilterEqFrame
  have hInrInlIdentity_3 : ContinuousOnPtsCondition s.v w (a ∘ inrInl) := fun P => by
    have h := isPreconnectedInProof_12.algebraicIndependentIdentity P
    change w (a (MvPolynomial.aeval inrInl P)) = _ at h
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h
  have hres : residueFieldValuationSubring w (a ∘ inrInl) hInrInlIdentity_2 = a' ∘ algebraMapIdentity_3 := funext fun j => (ha' (inrInl j) (hFilterEqFrame j)).symm
  have halg : ∀ i, IsAlgebraic (Algebra.adjoin (ResidueField (filterInProof_3 w b).valuationSubring)
      (Set.range (a' ∘ algebraMapIdentity_3))) (residueFieldValuationSubring w (a ∘ T) hEqInProof_37 i) := fun i => by
    obtain ⟨q, hq, h0, h1⟩ := isPreconnectedInProof_12.mvPolynomialInProof_17 (T i) (hEqInProof_37 i)
    have hclImpl : Subfield.closure (Set.range inrInl) ≤
        (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (a ∘ inrInl))).toSubfield.comap (a : F →+* Ω) :=
      Subfield.closure_le.2 fun _ ⟨j, hj⟩ => hj ▸ IntermediateField.subset_adjoin AlgebraicClosureCarrier _ ⟨j, rfl⟩
    have he : ∀ p : F[X], (p.map (a : F →+* Ω)).eval (a (T i)) = a (p.eval (T i)) := fun p => by
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_hom (a : F →+* Ω) (T i)
    have hs := isSeparableResidueField s w hW.1 (a ∘ inrInl) hInrInlIdentity_2 hInrInlIdentity_3 (x := a (T i)) (hEqInProof_37 i) (q.map (a : F →+* Ω))
      (fun j => by rw [Polynomial.coeff_map]; exact hclImpl (hq j).1) (fun j => by rw [Polynomial.coeff_map]; exact (hq j).2)
      (by rw [he]; exact h0) (by rw [Polynomial.derivative_map, he]; exact h1)
    rw [hres] at hs
    exact isAlgebraicAdjoin_34 (k := ResidueFieldValuationSubringCarrier s) _
      ((IntermediateField.isAlgebraic_adjoin_iff).1 hs.isIntegral.isAlgebraic)
  have hAlgebraicIndependentIdentity_25 : AlgebraicIndependent (ResidueField (filterInProof_3 w b).valuationSubring) (a' ∘ algebraMapIdentity_3) :=
    algebraicIndependent_54 _ _ hind halg
  have hdis := valuationSubringInProof_116 (ResidueFieldValuationSubringCarrier s) (ResidueField (filterInProof_3 w a).valuationSubring) (ResidueField (filterInProof_3 w b).valuationSubring)
    (ResidueField w.valuationSubring) a' g algebraMapIdentity_3 hsep hAlgebraicIndependentIdentity_25
  refine filterFilterIdentity s w a b hW fun n x h1 hli => ?_
  have h2 := hdis n (residueFieldValuationSubring (filterInProof_3 w a) x h1) hli
  convert h2 using 1
  exact funext fun i => (ha' (x i) (h1 i)).symm

end FilterCondition_8

public theorem filterCondition_5 : FilterConditionCondition_24 := by
  intro _ valuationSubringInProof_116 F E Ω _ _ _ _ _ _ a b s w hW g T hch hG
  exact FilterCondition_8.inrInlLetI s w a b valuationSubringInProof_116 hW g T hch hG

end Arithmetic.AbelianHeights.SmoothPlaces
