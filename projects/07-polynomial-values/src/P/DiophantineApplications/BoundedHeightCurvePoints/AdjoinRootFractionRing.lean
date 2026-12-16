module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ShiftConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial IntermediateField

namespace IrreducibleNatDegreeCondition_3

abbrev fractionRing_8 (G : ℚ[X][X]) : (FractionRing ℚ[X])[X] := G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))

abbrev adjoinRootFractionRing (G : ℚ[X][X]) : AdjoinRoot (fractionRing_8 G) := algebraMap ℚ[X] _ X

theorem irreducibleFractionRing_2 {G : ℚ[X][X]} (hG : Irreducible G) (hpos : 0 < G.natDegree) :
    Irreducible (fractionRing_8 G) :=
  (hG.isPrimitive hpos.ne').irreducible_iff_irreducible_map_fraction_map.mp hG

theorem aevalEqAlgebraMap_48 (G : ℚ[X][X]) (p : ℚ[X]) : aeval (adjoinRootFractionRing G) p = algebraMap ℚ[X] _ p := by
  rw [adjoinRootFractionRing, aeval_algebraMap_apply, aeval_X_left_apply]


theorem transcendentalInProof_66 (G : ℚ[X][X]) [Fact (Irreducible (fractionRing_8 G))] : Transcendental ℚ (adjoinRootFractionRing G) := by
  have hinj : Function.Injective (algebraMap ℚ[X] (AdjoinRoot (fractionRing_8 G))) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (fractionRing_8 G))]
    exact (algebraMap (FractionRing ℚ[X]) _).injective.comp (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [adjoinRootFractionRing, transcendental_algebraMap_iff hinj]
  exact transcendental_X ℚ

theorem evalEqZero_156 (G : ℚ[X][X]) :
    G.eval₂ (aeval (adjoinRootFractionRing G) : ℚ[X] →ₐ[ℚ] _).toRingHom (AdjoinRoot.root (fractionRing_8 G)) = 0 := by
  have h : (aeval (adjoinRootFractionRing G) : ℚ[X] →ₐ[ℚ] _).toRingHom =
      (AdjoinRoot.of (fractionRing_8 G)).comp (algebraMap ℚ[X] (FractionRing ℚ[X])) := by
    ext p
    · exact DFunLike.congr_fun (RingHom.ext_rat _ _) p
    · simp [adjoinRootFractionRing, IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (fractionRing_8 G))]
  rw [h, ← eval₂_map, AdjoinRoot.eval₂_root]

theorem algebraMapIff_36 (G : ℚ[X][X]) [Fact (Irreducible (fractionRing_8 G))] (z : AdjoinRoot (fractionRing_8 G)) :
    z ∈ ℚ⟮adjoinRootFractionRing G⟯ ↔ ∃ f, algebraMap (FractionRing ℚ[X]) _ f = z := by
  constructor
  · intro hz
    have hle : ℚ⟮adjoinRootFractionRing G⟯ ≤ (IsScalarTower.toAlgHom ℚ (FractionRing ℚ[X]) (AdjoinRoot (fractionRing_8 G))).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨algebraMap ℚ[X] _ X,
        (IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (fractionRing_8 G)) X).symm⟩
    exact hle hz
  · rintro ⟨f, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective ℚ[X] f
    have hmem (p : ℚ[X]) : algebraMap (FractionRing ℚ[X]) (AdjoinRoot (fractionRing_8 G))
        (algebraMap ℚ[X] _ p) ∈ ℚ⟮adjoinRootFractionRing G⟯ := by
      rw [← IsScalarTower.algebraMap_apply, ← aevalEqAlgebraMap_48]
      exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ (adjoinRootFractionRing G))
    rw [map_div₀]
    exact div_mem (hmem a) (hmem b)

theorem natDegreeEqFinrank (G : ℚ[X][X]) [Fact (Irreducible (fractionRing_8 G))] :
    G.natDegree = Module.finrank ℚ⟮adjoinRootFractionRing G⟯ (AdjoinRoot (fractionRing_8 G)) := by
  let i : FractionRing ℚ[X] ≃+* ℚ⟮adjoinRootFractionRing G⟯ := RingEquiv.ofBijective
    ((algebraMap (FractionRing ℚ[X]) _).codRestrict ℚ⟮adjoinRootFractionRing G⟯
      fun f => (algebraMapIff_36 G _).mpr ⟨f, rfl⟩)
    ⟨fun f g h => (algebraMap (FractionRing ℚ[X]) (AdjoinRoot (fractionRing_8 G))).injective
      (congrArg Subtype.val h),
     fun z => by
      obtain ⟨f, hf⟩ := (algebraMapIff_36 G z).mp z.2
      exact ⟨f, Subtype.ext hf⟩⟩
  have hNeInProof : fractionRing_8 G ≠ 0 := (Fact.out : Irreducible (fractionRing_8 G)).ne_zero
  rw [← Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) (RingHom.ext fun _ => rfl),
    (AdjoinRoot.powerBasis hNeInProof).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))]

theorem intermediateFieldEqTop (G : ℚ[X][X]) [Fact (Irreducible (fractionRing_8 G))] :
    ℚ⟮adjoinRootFractionRing G, AdjoinRoot.root (fractionRing_8 G)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => AdjoinRoot.induction_on _ z fun p => ?_
  have hcoeff (f : FractionRing ℚ[X]) : algebraMap (FractionRing ℚ[X]) _ f ∈
      ℚ⟮adjoinRootFractionRing G, AdjoinRoot.root (fractionRing_8 G)⟯ :=
    adjoin.mono ℚ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      ((algebraMapIff_36 G _).mpr ⟨f, rfl⟩)
  have oneLeExpExp : AdjoinRoot.root (fractionRing_8 G) ∈ ℚ⟮adjoinRootFractionRing G, AdjoinRoot.root (fractionRing_8 G)⟯ :=
    subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hcoeff _) (pow_mem oneLeExpExp _)

end IrreducibleNatDegreeCondition_3

open IrreducibleNatDegreeCondition_3 in
theorem irreducibleFractionRing : IrreducibleNatDegreeCondition_3 := by
  intro G hG hpos
  have : Fact (Irreducible (fractionRing_8 G)) := ⟨irreducibleFractionRing_2 hG hpos⟩
  exact ⟨AdjoinRoot (fractionRing_8 G), inferInstance, inferInstance, adjoinRootFractionRing G, AdjoinRoot.root (fractionRing_8 G),
    { transcendental := transcendentalInProof_66 G
      adjoin_eq := intermediateFieldEqTop G
      root := evalEqZero_156 G
      natDegree_pos := hpos
      natDegree_eq := natDegreeEqFinrank G }⟩

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
