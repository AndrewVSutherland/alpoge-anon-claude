import P.AbcPolynomialMethod.FieldCountingCorollaries.ClassGroupTorsionWithCondition

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6.NumberFieldFinrankCondition_274
open Arithmetic Arithmetic.Variants Arithmetic.Variants.ExplicitInequalities Arithmetic.Variants.ExplicitInequalities.Torsion NumberField Module IntermediateField
  Polynomial CountingFields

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

theorem pDvdMul (root : CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.NumberFieldAlgebraMapCondition_2) (hl : 0 < l) {m : ℕ}
    (hz : z ≠ 0) (hout : CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.HeightOneSpectrumAsIdealCondition_2 m l z)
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
theorem aevalEqEncard (roots : CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CharZeroFiniteDimensionalCondition_3) {ι : Type} [Fintype ι]
    (hl : 0 < l) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (hdist : ∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j)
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

theorem finrankIdentity_83 (hl : 0 < l) (h : θ ^ l = algebraMap K _ z) :
    finrank ℚ (subfieldsInProof hl z h).1 = finrank ℚ K * finrank K K⟮θ⟯ := by
  have := finiteDimensionalInProof_3 hl h
  rw [← (subfieldsInProof_2 hl h).toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℚ K K⟮θ⟯]

theorem powLeL_7 {l : ℝ} (hl : 1 ≤ l) (g : ℕ) : l ^ (1 / (g + 1 : ℝ)) ≤ l := by
  calc l ^ (1 / (g + 1 : ℝ)) ≤ l ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hl
            (div_le_one_of_le₀ (by linarith [g.cast_nonneg (α := ℝ)])
          (by positivity))
    _ = l := Real.rpow_one l

end ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6.NumberFieldFinrankCondition_274

namespace ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
open Arithmetic Arithmetic.Variants Arithmetic.Variants.ExplicitInequalities Arithmetic.Variants.ExplicitInequalities.Torsion NumberField Module CountingFields
  NumberFieldFinrankCondition_274

theorem rootRoots : UnramifiedOutsideWithRangeCondition := by
  intro C root roots valuationIdentity_20 d l g hl K ι _ _ _ m z hd hm hD hz hdist
  classical
  have := NumberField.isAlgebraic K
  let τ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let _ : Algebra K (AlgebraicClosure ℚ) := τ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K (AlgebraicClosure ℚ) :=
      IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  choose θ hθ using fun i => IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure ℚ) (z i)) hl
  have hDPos : 0 < d := hd ▸ Module.finrank_pos
  set ε : ℝ := 1 / (g + 1 : ℝ)
  let Φ : ι → Subfields := fun i => NumberFieldFinrankCondition_274.subfieldsInProof hl (z i) (hθ i)
  let T := Finset.univ.image Φ
  have hSLeUniv : ∀ b ∈ T, (Finset.univ.filter fun i => Φ i = b).card ≤ l ^ l := fun b hb => by
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hb
    exact NumberFieldFinrankCondition_274.aevalEqEncard roots hl (fun i => (hz i).1) hdist hθ i₀
  have hcard : Fintype.card ι ≤ T.card * l ^ l := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image Φ Finset.univ]
    exact Finset.sum_le_card_nsmul _ _ _ hSLeUniv
  have hdegImpl : ∀ F ∈ T, ∃ j ≤ l, finrank ℚ F.1 = d * j := fun F hF => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hF
    exact ⟨_, NumberFieldFinrankCondition_274.finiteDimensionalLeCard hl (hθ i),
        by rw [NumberFieldFinrankCondition_274.finrankIdentity_83 hl (hθ i), hd]⟩
  have hsub : ∀ j, ((T.filter fun F : Subfields => finrank ℚ F.1 / d = j).card : ℝ) ≤
      C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    intro j
    obtain ⟨hfin, hle⟩ := valuationIdentity_20 (d * j) g (l * m) (Nat.mul_pos hl hm)
    refine le_trans ?_ hle
    rw [← Set.ncard_coe_finset]
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun F hF => ?_) hfin)
    obtain ⟨onePointZMod_41, subfieldInProof_128⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hF)
    refine ⟨?_, ?_⟩
    · obtain ⟨k, -, hk⟩ := hdegImpl F onePointZMod_41
      rw [hk, Nat.mul_div_cancel_left _ hDPos] at subfieldInProof_128
      rw [hk, subfieldInProof_128]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 onePointZMod_41
      exact NumberFieldFinrankCondition_274.pDvdMul root hl (hz i).1 (hz i).2 hD (hθ i)
  have hmaps : (T : Set Subfields).MapsTo (fun F : Subfields => finrank ℚ F.1 / d)
      (Finset.range (l + 1)) := by
    intro F hF
    obtain ⟨k, hk, iteratedDerivInProof_2⟩ := hdegImpl F (Finset.mem_coe.1 hF)
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [iteratedDerivInProof_2, Nat.mul_div_cancel_left _ hDPos]
    omega
  have hT : (T.card : ℝ) ≤ ∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => hsub j
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hLogBound_69 : (l : ℝ) ^ ε ≤ l := NumberFieldFinrankCondition_274.powLeL_7 hl1Impl g
  have h1 : (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := by exact_mod_cast hcard
  calc (Fintype.card ι : ℝ) ≤ (T.card : ℝ) * (l : ℝ) ^ l := h1
    _ ≤ (∑ j ∈ Finset.range (l + 1), C (d * j) g * ((l * m : ℕ) : ℝ) ^ ε) * (l : ℝ) ^ l := by gcongr
    _ = (l : ℝ) ^ l * (l : ℝ) ^ ε * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) *
        (m : ℝ) ^ ε := by
      rw [← Finset.sum_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    _ ≤ (l : ℝ) ^ l * l * (∑ j ∈ Finset.range (l + 1), (C (d * j) g : ℝ)) * (m : ℝ) ^ ε := by gcongr
    _ = (rangeInProof_29 C d l g : ℝ) * (m : ℝ) ^ ε := by
      simp [rangeInProof_29]

end ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6

end

end
