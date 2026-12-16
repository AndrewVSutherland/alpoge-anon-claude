import P.FunctionFieldValuations.UltraproductFunctionFields.FunctionFieldCastInvNat

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds
open CastInvNatKaehlerDifferentialTheory

namespace SpecializesRflSectionsTheory

theorem adjoinIntegralClosure {X : Scheme.{0}} (b : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType b] (O : X.Opens) (h : IsAffineOpen O)
    {L : Type} [Field L] (ρ : Γ(X, O) →+* L) : ∃ s : Finset Γ(X, O), ∀ C : Subring L, (∀ q : ℚ, (q : L) ∈ C) →
      (∀ x ∈ s, ρ x ∈ C) → ∀ x, ρ x ∈ C := by
  have f : (b.appLE ⊤ O le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType b inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨O, h⟩ le_top
  let _ := (b.appLE ⊤ O le_top).hom.toAlgebra
  obtain ⟨s, hs⟩ := f.out
  refine ⟨s, fun C hq hC x => ?_⟩
  have hx : x ∈ Algebra.adjoin Γ(Spec (.of ℚ), ⊤) (s : Set Γ(X, O)) := hs.ge trivial
  induction hx using Algebra.adjoin_induction with
  | mem x m => exact hC x m
  | algebraMap r =>
    obtain ⟨q, rfl⟩ := (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.surjective r
    have := eq_ratCast ((ρ.comp (algebraMap Γ(Spec (.of ℚ), ⊤) Γ(X, O))).comp
      (Scheme.ΓSpecIso (.of ℚ)).symm.commRingCatIsoToRingEquiv.toRingHom) q
    exact (show ρ _ = _ from this) ▸ hq q
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q

def cardEqLinearMap {K L : Type} [Field K] [Field L] [Algebra K L] (d : Derivation K L L) : Subring L where
  carrier := {x | d x = 0}
  mul_mem' p q := by simp_all
  one_mem' := by simp
  add_mem' p q := by simp_all
  zero_mem' := by simp
  neg_mem' p := by simp_all

end SpecializesRflSectionsTheory

theorem placeScheme (h : LogValuationData) : NumberFieldAddSubmonoidCondition := by
  classical
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.generalPosition_3 K L Φ d S
  obtain ⟨y, n⟩ := valuationLtOne_4 S hU
  obtain ⟨T, addMembership, hTMembership⟩ := (g y n.1).2.2.2
  have co := (bGt Φ.toPointedFamily).2.1
  have ul := locInProof_2.restrictInProof_2 Φ.X
  have ev : ∀ᶠ z in nhds y, IsUnitAt z (Φ.valuationBound_8 y / Φ.valuationBound_8 z) ∧ ∀ f ∈ T, f ∈ localRing z :=
    (co y).and ((eventually_all_finset T).2 fun f m => (ul.1 f).1.mem_nhds (addMembership f m))
  obtain ⟨_, ⟨O, existsDifferentiableOnMetric, rfl⟩, derivationGtGt, sub⟩ := Φ.X.isBasis_affineOpens.mem_nhds_iff.1 ev
  have toSubringInProof_2 : genericPoint Φ.X ∈ O := ((genericPoint_spec Φ.X).specializes (Set.mem_univ _)).mem_open O.2 derivationGtGt
  have hXMemValuationSubring := n.1.mem_open O.2 derivationGtGt
  obtain ⟨ρ, hρ⟩ := hom O toSubringInProof_2 hXMemValuationSubring
  obtain ⟨s, hs⟩ := SpecializesRflSectionsTheory.adjoinIntegralClosure (Φ.π ≫ Φ.b) O existsDifferentiableOnMetric ρ
  obtain ⟨-, sec, fr⟩ := locInProof_2.sections' ℚ Φ.X (Φ.π ≫ Φ.b) O toSubringInProof_2
  have reg := fun a z m => (ul.2.2 O toSubringInProof_2 a z m).1
  refine ⟨s.image ρ, γ y, ?_, ?_, fun U' r m => ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    exact coeffMemE (n.2 _ (reg a y derivationGtGt)) (hρ a)
  · by_contra! z
    have all : ∀ a, d (ρ a) = 0 := hs (SpecializesRflSectionsTheory.cardEqLinearMap d) (fun q => by
      rw [← map_ratCast (algebraMap K L)]; exact d.map_algebraMap _) fun x m => z _ (Finset.mem_image_of_mem _ m)
    obtain ⟨f, memSupportIffCoeffSum, e, sl, valuationIdentity_15⟩ := existsLocalRingValuationBound S
    obtain ⟨f', hf⟩ := ex memSupportIffCoeffSum
    obtain ⟨e', he⟩ := ex valuationIdentity_15.2.1
    obtain ⟨_, ⟨_, a, rfl⟩, a0, algebraicIndependentElim, _, b, evalIdentity⟩ := (fr existsDifferentiableOnMetric).1 _ hXMemValuationSubring f memSupportIffCoeffSum
    have hRootIdentity := (evalIff_8 (hρ a)).2 ⟨a0, reg a _ hXMemValuationSubring, algebraicIndependentElim⟩
    have := all b
    rw [toPIdentity (hρ b) (evalIdentity ▸ mul (hρ a) hf), d.leibniz, all, smul_zero, add_zero, smul_eq_mul] at this
    have k := (g _ specializes_rfl).2.2.1 f e f' e' sl hf he
    rw [(mul_eq_zero.1 this).resolve_left hRootIdentity, zero_pow Φ.pos.ne'] at k
    exact pow_ne_zero _ (mul_ne_zero ((evalIff_8 he).2 valuationIdentity_15) (g _ specializes_rfl).1) k.symm
  · have val : ∀ f, (∀ z ∈ O, f ∈ localRing z) → ∃ w ∈ U', Value S.q f w := fun f hf => by
      obtain ⟨_, a, rfl⟩ := (sec f).2 hf
      exact ⟨ρ a, hs U'.toSubring r (fun x valuationBound => m _ (Finset.mem_image_of_mem _ valuationBound)) a, hρ a⟩
    refine ⟨hTMembership U' fun f memSupportIffCoeffSum => val f fun z idealMvPolynomial => (sub idealMvPolynomial).2 f memSupportIffCoeffSum, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨a, -, rfl⟩
    have sl : ∀ z ∈ O, ∃ e ∈ localRing z, Φ.SubgroupEquivBoxPminData (Φ.valuationBound_8 y) (Φ.X.presheaf.germ O _ toSubringInProof_2 a) e := fun z idealMvPolynomial => by
      obtain ⟨e, toSubmoduleInProof_2, starIdentity_2⟩ := (locInProof_2.restrictInProof_4 Φ.toNodalFamily z).2.2.2 _ (reg a z idealMvPolynomial)
      refine ⟨_, mul_mem (mul_mem toSubmoduleInProof_2 ((bGt Φ.toPointedFamily).2.2 z).1) (sub idealMvPolynomial).1.2.2, starIdentity_2.trans ?_⟩
      rw [inv_div, mul_assoc, div_mul_cancel₀ _ (valueNeZero_92 co y), PointedFamily.valuationBound_8, mul_assoc,
        mul_div_cancel₀ _ (valueNeZero_92 (bGt _).1 z)]
    obtain ⟨e, -, starIdentity_2⟩ := sl y derivationGtGt
    obtain ⟨w, toSubmoduleInProof_3, hw⟩ := val e fun z idealMvPolynomial => by
      obtain ⟨e', toSubmoduleInProof_2, mulRightInProof_4⟩ := sl z idealMvPolynomial
      rwa [mul_right_cancel₀ (valueNeZero_92 co y) (smul_left_injective Φ.K Φ.ne (starIdentity_2.symm.trans mulRightInProof_4))]
    rw [valuationIdentity_5 g n.1 starIdentity_2 (hρ a) hw U']
    exact mul_le_of_le_one_left' ((U'.valuation_le_one_iff _).2 toSubmoduleInProof_3)

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
