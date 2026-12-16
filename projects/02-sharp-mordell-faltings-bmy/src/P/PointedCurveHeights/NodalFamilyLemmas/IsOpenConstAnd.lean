import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace integralInProof_3

open CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma genericPointMemU {U : X.Opens} {z : X} (hz : z ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).specializes (Set.mem_univ z)).mem_open U.isOpen hz

lemma algebraMapEqPresheaf {U : X.Opens} {z : X} (hz : z ∈ U) (h : genericPoint X ∈ U)
    (a : Γ(X, U)) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz a) =
      X.presheaf.germ U _ h a := by
  rw [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.germ_stalkSpecializes_apply hz _ a

lemma algebraMapIdentity_511 {y z : X} (h : z ⤳ y) (a : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk y) X.functionField a := by
  simp only [RingHom.algebraMap_toAlgebra]
  exact X.presheaf.stalkSpecializes_comp_apply _ _ a

lemma injectiveAlgebraMap (z : X) :
    Function.Injective (algebraMap (X.presheaf.stalk z) X.functionField) :=
  IsFractionRing.injective _ _

lemma algebraMapIffIsUnit_2 {z : X} (a : X.presheaf.stalk z) :
    IsUnitAt z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔ IsUnit a := by
  constructor
  · rintro ⟨hNeInProof, -, b, hb⟩
    refine IsUnit.of_mul_eq_one b (injectiveAlgebraMap z ?_)
    have h0 : algebraMap (X.presheaf.stalk z) X.functionField a ≠ 0 := hNeInProof
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    refine ⟨(map_ne_zero_iff _ (injectiveAlgebraMap z)).2 u.ne_zero, ⟨_, rfl⟩, ⟨(u⁻¹ : _), ?_⟩⟩
    exact map_units_inv (algebraMap (X.presheaf.stalk z) X.functionField) u

lemma algebraMapIffIsLocalRing {z : X} (a : X.presheaf.stalk z) :
    VanishesAt z (algebraMap (X.presheaf.stalk z) X.functionField a) ↔
      a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk z) := by
  constructor
  · rintro ⟨b, hb, hba⟩
    rwa [← injectiveAlgebraMap z hba]
  · exact fun ha => ⟨a, ha, rfl⟩

lemma isOpenMemLocalRing (f : X.functionField) : IsOpen {z | f ∈ localRing z} := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨a, rfl⟩
  obtain ⟨U, hz, s, rfl⟩ := X.presheaf.exists_germ_eq (x := z) a
  refine ⟨U, fun w hw => ⟨X.presheaf.germ U w hw s, ?_⟩, U.isOpen, hz⟩
  rw [algebraMapEqPresheaf hw (genericPointMemU hw), algebraMapEqPresheaf hz (genericPointMemU hz)]

end integralInProof_3

theorem isOpenConstAnd : ArithmeticSmoothCurveCondition_76 := by
  intro _ X _
  refine ⟨fun f => ⟨integralInProof_3.isOpenMemLocalRing f, ?_, ?_⟩, ?_, ?_⟩
  · exact isOpen_const.and ((integralInProof_3.isOpenMemLocalRing f).and (integralInProof_3.isOpenMemLocalRing f⁻¹))
  · rintro z ⟨a, rfl⟩
    rw [integralInProof_3.algebraMapIffIsUnit_2, integralInProof_3.algebraMapIffIsLocalRing, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  · rintro y z h _ ⟨a, rfl⟩
    exact ⟨_, integralInProof_3.algebraMapIdentity_511 h a⟩
  · intro U h a z hz
    rw [← integralInProof_3.algebraMapEqPresheaf hz h, integralInProof_3.algebraMapIffIsUnit_2,
      AlgebraicGeometry.Scheme.mem_basicOpen X a z hz]
    exact ⟨⟨_, rfl⟩, Iff.rfl⟩

end Arithmetic.SmoothCurve.NodalFamilyLemmas
