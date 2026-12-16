import P.AbcPolynomialMethod.FieldCountingCorollaries.CountingFieldsCondition

section

noncomputable section
namespace ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_6
open CountingFields NumberField Module IntermediateField Polynomial

variable {K : Type} [Field K] [Algebra K (AlgebraicClosure ℚ)] {l : ℕ} {z : K}
  {θ : AlgebraicClosure ℚ}

theorem isIntegralInProof_27 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : IsIntegral K θ :=
  IsIntegral.of_pow hl (h ▸ isIntegral_algebraMap)

theorem finiteDimensionalLeCard (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : finrank K K⟮θ⟯ ≤ l := by
  rw [adjoin.finrank (isIntegralInProof_27 hl h)]
  have hd := minpoly.degree_le_of_ne_zero (A := K) θ (X_pow_sub_C_ne_zero hl z)
    (by simp [h])
  have := Polynomial.natDegree_le_natDegree hd
  rwa [natDegree_X_pow_sub_C] at this

theorem finiteDimensionalInProof_3 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional K K⟮θ⟯ :=
  adjoin.finiteDimensional (isIntegralInProof_27 hl h)

theorem adjoinEqIntermediateField_2 (θ : AlgebraicClosure ℚ) : K⟮AdjoinSimple.gen K θ⟯ = ⊤ := by
  have hmapImpl : (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val = K⟮θ⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : AlgebraicClosure ℚ) ∈ (K⟮AdjoinSimple.gen K θ⟯).map (K⟮θ⟯).val := by
    rw [hmapImpl]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [show y = x from Subtype.ext hyx] at hy

variable [NumberField K]

theorem instNumberFieldAdjoin (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : NumberField K⟮θ⟯ :=
  have := finiteDimensionalInProof_3 hl h
  NumberField.of_module_finite K _

variable [IsScalarTower ℚ K (AlgebraicClosure ℚ)]

def restrictScalarsInProof (E : IntermediateField K (AlgebraicClosure ℚ)) :
    E ≃+* E.restrictScalars ℚ where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem finiteDimensionalRestrictScalars (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    FiniteDimensional ℚ ((K⟮θ⟯).restrictScalars ℚ) :=
  have := instNumberFieldAdjoin hl h
  (NumberField.of_ringEquiv _ _ (restrictScalarsInProof K⟮θ⟯)).to_finiteDimensional

def subfieldsInProof (hl : 0 < l) (z : K) (h : θ ^ l = algebraMap K _ z) : Subfields :=
  ⟨(K⟮θ⟯).restrictScalars ℚ, finiteDimensionalRestrictScalars hl h⟩

def subfieldsInProof_2 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) : K⟮θ⟯ ≃ₐ[ℚ] (subfieldsInProof hl z h).1 :=
  AlgEquiv.ofRingEquiv (f := restrictScalarsInProof K⟮θ⟯) fun x => by
    rw [eq_ratCast (algebraMap ℚ _), eq_ratCast (algebraMap ℚ _)]
    exact map_ratCast _ x

theorem discrIdentity_4 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) [NumberField K⟮θ⟯] :
    discr (subfieldsInProof hl z h).1 = discr K⟮θ⟯ :=
  (discr_eq_discr_of_algEquiv _ (subfieldsInProof_2 hl h)).symm

theorem finrankBound_74 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (subfieldsInProof hl z h).1 ≤ finrank ℚ K * l := by
  have := finiteDimensionalInProof_3 hl h
  rw [← (subfieldsInProof_2 hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]
  exact Nat.mul_le_mul_left _ (finiteDimensionalLeCard hl h)

theorem pDvdMul (root : NumberFieldAlgebraMapCondition_2) (hl : 0 < l) {m : ℕ} (hz : z ≠ 0)
    (hout : HeightOneSpectrumAsIdealCondition_2 m l z)
    (hD : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) (h : θ ^ l = algebraMap K _ z) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr (subfieldsInProof hl z h).1 → p ∣ l * m := by
  intro p hp hpd
  have := instNumberFieldAdjoin hl h
  rw [discrIdentity_4 hl h] at hpd
  rcases root K K⟮θ⟯ m l p z (AdjoinSimple.gen K θ) hz (Subtype.ext h)
      (adjoinEqIntermediateField_2 θ) hout hp hpd
    with h1 | h1
  · exact h1
  · exact Dvd.dvd.mul_left (hD p hp h1) l

open Classical in
theorem aevalEqEncard (roots : CharZeroFiniteDimensionalCondition_3) {ι : Type} [Fintype ι] (hl : 0 < l) {z : ι → K}
    (hz : ∀ i, z i ≠ 0) (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
    {θ : ι → AlgebraicClosure ℚ}
    (hθ : ∀ i, θ i ^ l = algebraMap K _ (z i)) (i₀ : ι) :
    (Finset.univ.filter fun i => subfieldsInProof hl (z i) (hθ i) = subfieldsInProof hl (z i₀) (hθ i₀)).card ≤
        l ^ l := by
  set s := Finset.univ.filter fun i => subfieldsInProof hl (z i) (hθ i) = subfieldsInProof hl (z i₀) (hθ i₀)
  have := finiteDimensionalInProof_3 hl (hθ i₀)
  have hmem : ∀ i ∈ s, θ i ∈ K⟮θ i₀⟯ := fun i hi => by
    have h1 : K⟮θ i⟯ = K⟮θ i₀⟯ :=
      restrictScalars_injective ℚ (congrArg Subtype.val (Finset.mem_filter.1 hi).2)
    exact h1 ▸ mem_adjoin_simple_self K (θ i)
  have hNeInProof : ∀ i, θ i ≠ 0 := fun i h0 => hz i ((algebraMap K (AlgebraicClosure ℚ)).injective
    (by rw [← hθ i, h0, zero_pow hl.ne', map_zero]))
  let θ' : s → K⟮θ i₀⟯ := fun i => ⟨θ i, hmem i i.2⟩
  have hcard := roots K K⟮θ i₀⟯ s l θ' hl
    (fun i => ⟨fun h0 => hNeInProof i (congrArg Subtype.val h0), z i, Subtype.ext (hθ i).symm⟩)
    (fun i j ⟨y, hy⟩ => Subtype.ext (hdist i j ⟨y, (algebraMap K (AlgebraicClosure ℚ)).injective (by
      have h2 : algebraMap K (AlgebraicClosure ℚ) y = θ i / θ j := congrArg Subtype.val hy
      rw [map_mul, map_pow, h2, ← hθ i, ← hθ j, div_pow]
      field_simp [pow_ne_zero l (hNeInProof j)])⟩))
  calc s.card = Fintype.card s := (Fintype.card_coe s).symm
    _ ≤ l ^ finrank K K⟮θ i₀⟯ := hcard
    _ ≤ l ^ l := Nat.pow_le_pow_right hl (finiteDimensionalLeCard hl (hθ i₀))

end ExplicitBounds.CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_6
