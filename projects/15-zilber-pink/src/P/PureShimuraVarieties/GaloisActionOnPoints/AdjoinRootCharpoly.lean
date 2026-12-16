import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.IsEpiEqMk'IffMulEqTheory
open Polynomial TensorProduct

section
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem isUnitInProof_48 (d : ℕ) (hd : ¬ 3 ∣ d) (T : R) (hT : IsIntegral ℤ T) : IsUnit ((d : R) + 3 * T) := by
  by_contra h
  obtain ⟨m, hm, hx⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 h)
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  have h0 : ((d : R ⧸ m) + 3 * Ideal.Quotient.mk m T) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 hx
    rwa [map_add, map_mul, map_natCast, map_ofNat] at this
  have hi : Function.Injective (algebraMap ℚ (R ⧸ m)) := (algebraMap ℚ (R ⧸ m)).injective
  have h3 : (algebraMap ℚ (R ⧸ m)) (3⁻¹) * 3 = 1 := by
    rw [← map_ofNat (algebraMap ℚ (R ⧸ m)) 3, ← map_mul]; norm_num
  have h1 : Ideal.Quotient.mk m T = algebraMap ℚ (R ⧸ m) (-(3⁻¹ * d)) := by
    rw [map_neg, map_mul, map_natCast]
    linear_combination (algebraMap ℚ (R ⧸ m)) (3⁻¹) * h0 - Ideal.Quotient.mk m T * h3
  have h2 : IsIntegral ℤ (Ideal.Quotient.mk m T) := hT.map (Ideal.Quotient.mk m).toIntAlgHom
  rw [h1] at h2
  have h4 : IsIntegral ℤ (-(3⁻¹ * d) : ℚ) := (isIntegral_algHom_iff (algebraMap ℚ (R ⧸ m)).toIntAlgHom hi).1 h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h4
  have h5 : (y : ℚ) = -(3⁻¹ * d) := by simpa using hy
  have h6Impl : ((d : ℤ) : ℚ) = ((3 * -y : ℤ) : ℚ) := by push_cast; rw [h5]; ring
  have h7 : (d : ℤ) = 3 * -y := by exact_mod_cast h6Impl
  omega

omit [Algebra ℚ R] in
theorem isIntegralEqAdd (a : R) (ha : IsIntegral ℤ a) (i : ℕ) : ∃ t, IsIntegral ℤ t ∧ (1 + 3 * a) ^ i = 1 + 3 * t := by
  induction i with
  | zero => exact ⟨0, isIntegral_zero, by simp⟩
  | succ i ih =>
    obtain ⟨t, ht, h⟩ := ih
    exact ⟨t + a + (t * a + t * a + t * a), (ht.add ha).add (((ht.mul ha).add (ht.mul ha)).add (ht.mul ha)),
      by rw [pow_succ, h]; ring⟩

omit [Algebra ℚ R] in
theorem cardEqAlgebraMap (a b : R) (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (d : ℕ) :
    ∃ T, IsIntegral ℤ T ∧ (1 + 3 * a) ^ d - (1 + 3 * b) ^ d = ((d : R) + 3 * T) * (3 * (a - b)) := by
  induction d with
  | zero => exact ⟨0, isIntegral_zero, by simp⟩
  | succ d ih =>
    obtain ⟨T, hT, h⟩ := ih
    obtain ⟨t, ht, h'⟩ := isIntegralEqAdd b hb d
    have hd : IsIntegral ℤ (d : R) := by simpa using isIntegral_algebraMap (R := ℤ) (A := R) (x := (d : ℤ))
    refine ⟨T + d * a + (T * a + T * a + T * a) + t,
      ((hT.add (hd.mul ha)).add (((hT.mul ha).add (hT.mul ha)).add (hT.mul ha))).add ht, ?_⟩
    rw [pow_succ, pow_succ]; push_cast
    linear_combination (1 + 3 * a) * h + 3 * (a - b) * h'

theorem optionEquivLeftEqZero_2 (d : ℕ) : 0 < d → ∀ a b : R, IsIntegral ℤ a → IsIntegral ℤ b → (1 + 3 * a) ^ d = (1 + 3 * b) ^ d → a = b := by
  have h3 : (algebraMap ℚ R) (3⁻¹) * 3 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
  have c3Impl : ∀ x : R, 3 * x = 0 → x = 0 := fun x hx => by
    linear_combination (algebraMap ℚ R) (3⁻¹) * hx - x * h3
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd a b ha hb h
    by_cases h0 : 3 ∣ d
    · obtain ⟨e, rfl⟩ := h0
      obtain ⟨s, hs, hs'⟩ := isIntegralEqAdd a ha 3
      obtain ⟨t, ht, ht'⟩ := isIntegralEqAdd b hb 3
      rw [pow_mul, pow_mul, hs', ht'] at h
      have hst := ih e (by omega) (by omega) s t hs ht h
      have hu := isUnitInProof_48 1 (by norm_num) (a + b + (a * a + a * b + b * b))
        ((ha.add hb).add (((ha.mul ha).add (ha.mul hb)).add (hb.mul hb)))
      refine sub_eq_zero.1 (c3Impl _ (c3Impl _ (hu.mul_right_eq_zero.1 ?_)))
      push_cast
      linear_combination hs' - ht' + 3 * hst
    · obtain ⟨T, hT, h'⟩ := cardEqAlgebraMap a b ha hb d
      rw [h, sub_self] at h'
      exact sub_eq_zero.1 (c3Impl _ ((isUnitInProof_48 d h0 T hT).mul_right_eq_zero.1 h'.symm))

theorem adjoinIffMvPolynomial [Module.Finite ℚ R] (d : ℕ) (hd : 0 < d) (a : R) (ha : IsIntegral ℤ a)
    (hg : ∀ s : R, s ∈ Algebra.adjoin ℚ {a}) (s : R) : s ∈ Algebra.adjoin ℚ {(1 + 3 * a) ^ d} := by
  set B := Algebra.adjoin ℚ {(1 + 3 * a) ^ d} with hB
  haveI : Module.Finite B R := Module.Finite.of_restrictScalars_finite ℚ B R
  let l : R →ₐ[B] R ⊗[B] R := Algebra.TensorProduct.includeLeft
  let r : R →ₐ[B] R ⊗[B] R := Algebra.TensorProduct.includeRight
  have hlr : ∀ x ∈ B, l x = r x := fun x hx => (l.commutes ⟨x, hx⟩).trans (r.commutes ⟨x, hx⟩).symm
  have h1 : l a = r a := by
    refine optionEquivLeftEqZero_2 d hd _ _ (ha.map l.toRingHom.toIntAlgHom) (ha.map r.toRingHom.toIntAlgHom) ?_
    have := hlr _ (Algebra.subset_adjoin (Set.mem_singleton _))
    simpa only [map_pow, map_add, map_mul, map_one, map_ofNat] using this
  have h2 : ∀ x : R, l x = r x := fun x => by
    induction hg x using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx, h1]
    | algebraMap q => exact hlr _ (B.algebraMap_mem q)
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  have h3 : Algebra.IsEpi B R := (Algebra.isEpi_iff_forall_one_tmul_eq B R).2 fun x => (h2 x).symm
  obtain ⟨x, rfl⟩ := Algebra.isEpi_iff_surjective_algebraMap_of_finite.1 h3 s
  exact x.2
end

theorem pow : NumberFieldSubfieldCondition := by
  intro n γ d hd h
  choose N hN using h
  let rootsInProof : FlipCondition n ℤ := Matrix.of N
  let degreeCarrier : FlipCondition n ℚ := rootsInProof.map (Int.castRingHom ℚ)
  have hγ : algebraMapIffMul γ = 1 + 3 * degreeCarrier := by
    ext i j
    have h1 : γ.1 i j = (1 : FlipCondition n ℤ) i j + 3 * N i j := by
      have := hN i j
      rw [Matrix.sub_apply] at this
      push_cast at this
      linarith
    have h3 : (3 : FlipCondition n ℚ) * degreeCarrier = degreeCarrier + degreeCarrier + degreeCarrier := by
      rw [show (3 : FlipCondition n ℚ) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    rw [h3]
    simp only [algebraMapIffMul, Matrix.map_apply, h1, Matrix.add_apply, degreeCarrier, rootsInProof, Matrix.of_apply, Matrix.one_apply, eq_intCast]
    split_ifs <;> push_cast <;> ring
  have hm := degreeCarrier.charpoly_monic
  haveI : Module.Finite ℚ (AdjoinRoot degreeCarrier.charpoly) := (AdjoinRoot.powerBasis' hm).finite
  let φ : AdjoinRoot degreeCarrier.charpoly →ₐ[ℚ] FlipCondition n ℚ := Ideal.Quotient.liftₐ (Ideal.span {degreeCarrier.charpoly}) (aeval degreeCarrier) fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    rw [map_mul, Matrix.aeval_self_charpoly, zero_mul]
  have hφ : φ (AdjoinRoot.root _) = degreeCarrier := aeval_X (R := ℚ) degreeCarrier
  have ha : IsIntegral ℤ (AdjoinRoot.root degreeCarrier.charpoly) := ⟨rootsInProof.charpoly, rootsInProof.charpoly_monic, by
    have h1 := AdjoinRoot.eval₂_root degreeCarrier.charpoly
    have h2 : degreeCarrier.charpoly = rootsInProof.charpoly.map (Int.castRingHom ℚ) := Matrix.charpoly_map rootsInProof _
    have h3 : algebraMap ℤ (AdjoinRoot degreeCarrier.charpoly) = (AdjoinRoot.of degreeCarrier.charpoly).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
    rw [h3, ← eval₂_map, ← h2]; exact h1⟩
  have h1 := adjoinIffMvPolynomial d hd _ ha (fun s => by rw [AdjoinRoot.adjoinRoot_eq_top]; trivial) (1 + 3 * AdjoinRoot.root degreeCarrier.charpoly)
  have h2 : φ (1 + 3 * AdjoinRoot.root degreeCarrier.charpoly) = algebraMapIffMul γ := by rw [map_add, map_mul, map_one, map_ofNat, hφ, hγ]
  have h3 := Subalgebra.mem_map.2 ⟨_, h1, h2⟩
  rwa [AlgHom.map_adjoin, Set.image_singleton, map_pow, h2] at h3

end PureShimura.GaloisActionOnPoints.IsEpiEqMk'IffMulEqTheory
