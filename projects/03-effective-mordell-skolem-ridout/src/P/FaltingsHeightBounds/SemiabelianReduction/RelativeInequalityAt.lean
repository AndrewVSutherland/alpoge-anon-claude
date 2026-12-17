import Mathlib

noncomputable section
namespace Arithmetic.AbelianHeights.SpaceAnalyticAtCondition
open WeierstrassCurve WeierstrassCurve.Projective

variable {R F k : Type} [CommRing R] [Field F] [Field k] {a : R} {φ : R →+* F} {ρ : R →+* k}
def comapIffValuation (a : R) : Projective R := ⟨a, 0, 1, 0, 0⟩
abbrev Pt (a : R) (φ : R →+* F) : Type := ((comapIffValuation a).map φ).Point
def IdealIndRenameBindData (y z : Fin 3 → R) : Prop := ∀ i j, y i * z j = y j * z i
variable {P Q : Pt a φ} {P' Q' : Pt a ρ} {r : Ideal R} {y z : Fin 3 → R}

theorem aevalIff_7 {u v : Fin 3 → F} (hu : u ≠ 0) (hvImpl : v ≠ 0) : (⟦u⟧ : PointClass F) = ⟦v⟧ ↔ IdealIndRenameBindData u v := by
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := Quotient.exact h
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  obtain ⟨j, e⟩ := Function.ne_iff.1 hvImpl
  have : u = (u j / v j) • v := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ e]
  rw [this]
  exact smul_eq v (Ne.isUnit (left_ne_zero_of_smul (this ▸ hu)))
theorem algebraMapNeZero_6 {u : Fin 3 → F} (h : P.point = ⟦u⟧) : u ≠ 0 ∧ ((comapIffValuation a).map φ).Equation u := by
  have := (nonsingularLift_iff u).1 (h ▸ P.nonsingular)
  exact ⟨by rintro rfl; simp [nonsingular_iff] at this, this.1⟩
theorem cDistinct (hΔ : IsUnit (comapIffValuation a).Δ) (e : (comapIffValuation a).Equation z) (ne : ρ ∘ z ≠ 0) : ∃ P : Pt a ρ, P.point
    = ⟦ρ ∘ z⟧ := by
  refine ⟨⟨(nonsingularLift_iff _).2 ?_⟩, rfl⟩
  have e := e.map ρ
  generalize ρ ∘ z = u at e ne
  by_cases h : u 2 = 0
  · have x := X_eq_zero_of_Z_eq_zero e h
    refine (nonsingular_of_Z_eq_zero h).2 ⟨e, .inr fun q => ne (funext fun i => ?_)⟩
    fin_cases i
    exacts [x, by simpa [x] using q, h]
  · exact (nonsingular_of_Z_ne_zero h).2 ((Affine.equation_iff_nonsingular_of_Δ_ne_zero
      (((comapIffValuation a).map_Δ ρ).trans_ne (hΔ.map ρ).ne_zero)).1 ((equation_of_Z_ne_zero h).1 e))

def constantCoeffMemSubalgebra (a : R) (φ : R →+* F) : Pt a φ :=
  ⟨(nonsingularLift_iff (φ ∘ ![0, 0, 1])).2 (by simp [nonsingular_iff, equation_iff, comapIffValuation])⟩
theorem valueNeZero_551 : constantCoeffMemSubalgebra a φ ≠ 0 := fun h => by
  obtain ⟨u, hu⟩ := Quotient.exact (congrArg Point.point h)
  simpa using congrFun hu 2
theorem addIdentity_1097 : constantCoeffMemSubalgebra a φ + constantCoeffMemSubalgebra a φ = -constantCoeffMemSubalgebra a φ := Point.ext (by
  change (⟦((comapIffValuation a).map φ).add _ _⟧ : PointClass F) = ⟦((comapIffValuation a).map φ).neg _⟧
  rw [add_self]
  congr 1
  simp [dblXYZ, dblX, dblY, dblZ, negDblY, negY, Projective.neg, comapIffValuation])

def KillingFormToSubmoduleCondition (P : Pt a φ) (P' : Pt a ρ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ P'.point = ⟦ρ ∘ z⟧
theorem KillingFormToSubmoduleCondition.existsCharZeroIsAlgClosed : KillingFormToSubmoduleCondition P P' → KillingFormToSubmoduleCondition (-P) (-P') := fun ⟨z, h, h'⟩ => ⟨(comapIffValuation a).neg z, by
  rw [Point.neg_point, Point.neg_point, h, h', negMap_eq, negMap_eq, Projective.map_neg, Projective.map_neg]
  exact ⟨rfl, rfl⟩⟩
variable (hφ : Function.Injective φ)
include hφ
theorem lamInProof_9 (h : P.point = ⟦φ ∘ y⟧) (h' : P.point = ⟦φ ∘ z⟧) : IdealIndRenameBindData y z := fun i j => hφ (by
  simpa only [map_mul, Function.comp] using (aevalIff_7 (algebraMapNeZero_6 h).1 (algebraMapNeZero_6 h').1).1 (h.symm.trans h') i j)
theorem KillingFormToSubmoduleCondition.xRepIdentity_2 : KillingFormToSubmoduleCondition P P' → KillingFormToSubmoduleCondition Q Q' → P' ≠ Q' → KillingFormToSubmoduleCondition (P + Q) (P' + Q') := by
  rintro ⟨y, h, h'⟩ ⟨z, e, e'⟩ ne
  refine ⟨(comapIffValuation a).addXYZ y z, ?_⟩
  rw [Point.add_point, Point.add_point, h, h', e, e', addMap_eq, addMap_eq, add_of_not_equiv,
      add_of_not_equiv, map_addXYZ,
    map_addXYZ]
  · exact ⟨rfl, rfl⟩
  · exact fun q => ne (Point.ext (h'.trans ((Quotient.sound q).trans e'.symm)))
  · exact fun q => ne (Point.ext (h'.trans (((aevalIff_7 (algebraMapNeZero_6 h').1 (algebraMapNeZero_6 e').1).2 fun i j => by
      simpa only [map_mul, Function.comp] using congrArg ρ (lamInProof_9 hφ h (h.trans (Quotient.sound q)) i
          j)).trans e'.symm)))
theorem KillingFormToSubmoduleCondition.shift (h : KillingFormToSubmoduleCondition P P') : KillingFormToSubmoduleCondition (P + constantCoeffMemSubalgebra a φ) (P' + constantCoeffMemSubalgebra a ρ) := by
  have o : KillingFormToSubmoduleCondition (constantCoeffMemSubalgebra a φ) (constantCoeffMemSubalgebra a ρ) := ⟨_, rfl, rfl⟩
  rcases ne_or_eq P' (constantCoeffMemSubalgebra a ρ) with e | rfl
  · exact h.xRepIdentity_2 hφ o e
  have := (h.xRepIdentity_2 hφ o.existsCharZeroIsAlgClosed fun q => valueNeZero_551 (add_eq_left.1 (addIdentity_1097.trans q.symm))).xRepIdentity_2 hφ o.existsCharZeroIsAlgClosed (by
      simpa using valueNeZero_551)
  rwa [add_assoc, add_assoc, ← neg_add, ← neg_add, addIdentity_1097, addIdentity_1097, neg_neg, neg_neg] at this
theorem KillingFormToSubmoduleCondition.add (h : KillingFormToSubmoduleCondition P P') (h' : KillingFormToSubmoduleCondition Q Q') : KillingFormToSubmoduleCondition (P + Q) (P' + Q') := by
  rcases ne_or_eq P' Q' with e | rfl
  · exact h.xRepIdentity_2 hφ h' e
  have := ((h.xRepIdentity_2 hφ (h'.shift hφ) (by simpa using valueNeZero_551)).shift hφ).shift hφ
  simpa only [add_assoc, addIdentity_1097, neg_add_cancel, add_zero] using this

def HasPrimitiveRepModIdeal (r : Ideal R) (P : Pt a φ) : Prop := ∃ z : Fin 3 → R, P.point = ⟦φ ∘ z⟧ ∧ ∃ i, z i ∉ r
variable (hΔ : IsUnit (comapIffValuation a).Δ) [r.IsPrime]
include hΔ
theorem polynomialIdentity (h : P.point = ⟦φ ∘ z⟧) {i} (m : z i ∉ r) :
    ∃ P' : Pt a (algebraMap R r.ResidueField), P'.point = ⟦algebraMap R _ ∘ z⟧ :=
  cDistinct hΔ ((map_equation _ hφ z).1 (algebraMapNeZero_6 h).2) fun q => m (Ideal.algebraMap_residueField_eq_zero.1 (congrFun q i))
theorem HasPrimitiveRepModIdeal.intermediateFieldGt : HasPrimitiveRepModIdeal r P → HasPrimitiveRepModIdeal r Q → HasPrimitiveRepModIdeal r (P - Q) := by
  rintro ⟨y, h, _, m⟩ ⟨z, e, _, n⟩
  obtain ⟨_, h'⟩ := polynomialIdentity hφ hΔ h m
  obtain ⟨_, e'⟩ := polynomialIdentity hφ hΔ e n
  obtain ⟨v, p, q⟩ := KillingFormToSubmoduleCondition.add hφ ⟨y, h, h'⟩ (KillingFormToSubmoduleCondition.existsCharZeroIsAlgClosed ⟨z, e, e'⟩)
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, (Function.ne_iff.1 (algebraMapNeZero_6 q).1).imp fun i =>
    mt Ideal.algebraMap_residueField_eq_zero.2⟩
theorem isOpenMemTarget (h : P.point = ⟦φ ∘ y⟧) (e : Q.point = ⟦φ ∘ z⟧) (c : ∀ i, y i - z i ∈ r) {i} (m : y i ∉ r) :
    ∃ v : Fin 3 → R, (P - Q).point = ⟦φ ∘ v⟧ ∧ v 1 ∉ r := by
  obtain ⟨P', h'⟩ := polynomialIdentity hφ hΔ h m
  obtain ⟨v, p, q⟩ := KillingFormToSubmoduleCondition.add hφ ⟨y, h, h'⟩ (KillingFormToSubmoduleCondition.existsCharZeroIsAlgClosed ⟨z, e, h'.trans (congrArg _ (funext fun i => sub_eq_zero.1
    ((map_sub _ _ _).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 (c i)))))⟩)
  rw [add_neg_cancel] at q
  obtain ⟨u, hu⟩ := Quotient.exact q
  exact ⟨v, (sub_eq_add_neg P Q).symm ▸ p, fun s => by
    simpa [Ideal.algebraMap_residueField_eq_zero.2 s] using congrFun hu 1⟩

end Arithmetic.AbelianHeights.SpaceAnalyticAtCondition
