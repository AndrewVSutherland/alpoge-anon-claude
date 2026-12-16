import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



theorem arithmeticSmoothCurve_8 : ArithmeticSmoothCurveCondition_38 := by
  intro _ _ hV X _ n n' c s r k _ hP E _ p a b m ha hb
  obtain ⟨φ, hφ, hConstantCoeffEqZero⟩ := (hV X E p).1
  obtain ⟨u0, ⟨hs0, i0, hi0Impl⟩, ⟨hr0, j0Impl, hj0⟩⟩ := hP (comapAlgebraMap p)
  obtain ⟨ha0, u, hu⟩ := ha
  obtain ⟨hb0Impl, v, hvImpl⟩ := hb
  obtain ⟨i1Impl, hi1⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; exact ha0 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨j1Impl, hj1⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; exact hb0Impl (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have subfieldMatrix : ∀ f z, Value p f z → z ≠ 0 → IsUnitAt (comapAlgebraMap p) f := by
    intro f z hf hz
    obtain ⟨h, rfl⟩ := (hφ f z).1 hf
    exact (hConstantCoeffEqZero ⟨f, h⟩).1 hz
  have hLocalRingIdentity_3 : ∀ f z, Value p f z → f ∈ localRing (comapAlgebraMap p) := fun f z hf => ((hφ f z).1 hf).1
  have U1Impl := subfieldMatrix _ _ (hu i1Impl) hi1
  have Vleft := subfieldMatrix _ _ (hvImpl j1Impl) hj1
  have hu0 : u0 ≠ 0 := left_ne_zero_of_mul hi0Impl.1
  have hRightNeZeroOfMulDistinct_6 : s i0 ≠ 0 := right_ne_zero_of_mul hi0Impl.1
  have hTotalDegreeLePow : c (comapAlgebraMap p) ^ k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hj0.1)
  have hrj0 : r j0Impl ≠ 0 := right_ne_zero_of_mul hj0.1
  have hunImpl : u ≠ 0 := left_ne_zero_of_mul U1Impl.1
  have hRightNeZeroOfMulDistinct_7 : s i1Impl ≠ 0 := right_ne_zero_of_mul U1Impl.1
  have submoduleZMod_125 : v ≠ 0 := left_ne_zero_of_mul Vleft.1
  have hRightNeZeroOfMulDistinct_5 : r j1Impl ≠ 0 := right_ne_zero_of_mul Vleft.1
  set w := u * c (comapAlgebraMap p) ^ k / v with hw
  have hw1 : w = (u * s i0) * (u0 * s i0)⁻¹ * (u0 * c (comapAlgebraMap p) ^ k * r j1Impl) * (v * r j1Impl)⁻¹ := by
    rw [hw]; field_simp
  have hw2Impl : w⁻¹ = (v * r j0Impl) * (u0 * c (comapAlgebraMap p) ^ k * r j0Impl)⁻¹ * (u0 * s i1Impl) * (u * s i1Impl)⁻¹ := by
    rw [hw]; field_simp
  have hLogLeR : w ∈ localRing (comapAlgebraMap p) := by
    rw [hw1]
    exact mul_mem (mul_mem (mul_mem (hLocalRingIdentity_3 _ _ (hu i0)) hi0Impl.2.2) (hr0 j1Impl)) Vleft.2.2
  have hwI : w⁻¹ ∈ localRing (comapAlgebraMap p) := by
    rw [hw2Impl]
    exact mul_mem (mul_mem (mul_mem (hLocalRingIdentity_3 _ _ (hvImpl j0Impl)) hj0.2.2) (hs0 i1Impl)) U1Impl.2.2
  have hwUImpl : IsUnitAt (comapAlgebraMap p) w := ⟨div_ne_zero (mul_ne_zero hunImpl hTotalDegreeLePow) submoduleZMod_125, hLogLeR, hwI⟩
  have hω : φ ⟨w, hLogLeR⟩ ≠ 0 := (hConstantCoeffEqZero ⟨w, hLogLeR⟩).2 hwUImpl
  refine ⟨(φ ⟨w, hLogLeR⟩ ^ m)⁻¹, inv_ne_zero (pow_ne_zero _ hω), ?_⟩
  intro η G α G' i j hrel hG hα
  obtain ⟨emptyInProof_10, rfl⟩ := (hφ _ _).1 hG
  obtain ⟨hRightNeZeroOfMul, rfl⟩ := (hφ _ _).1 hα
  obtain ⟨haR, hae⟩ := (hφ _ _).1 (hu i)
  obtain ⟨finiteIndexInProof_16, hbe⟩ := (hφ _ _).1 (hvImpl j)
  rw [← hae, ← hbe]
  have hpowImpl : (c (comapAlgebraMap p) ^ k) ^ m * (η / c (comapAlgebraMap p) ^ m) ^ k = η ^ k := by
    rcases eq_or_ne (c (comapAlgebraMap p)) 0 with h0 | h0
    · have hk : k = 0 := by
        by_contra hk; exact hTotalDegreeLePow (by simp [h0, hk])
      subst hk; simp
    · rw [div_pow, ← pow_mul, ← pow_mul, mul_comm m k]
      field_simp
  have hidImpl : (u * s i) ^ m = w ^ m * ((v * r j) ^ m * (η / c (comapAlgebraMap p) ^ m) ^ k * G) := by
    have hwv : w * v = u * c (comapAlgebraMap p) ^ k := by rw [hw]; field_simp
    calc (u * s i) ^ m = u ^ m * (G * r j ^ m * η ^ k) := by rw [mul_pow, hrel]
      _ = u ^ m * r j ^ m * ((c (comapAlgebraMap p) ^ k) ^ m * (η / c (comapAlgebraMap p) ^ m) ^ k) * G := by
          rw [hpowImpl]; ring
      _ = (w * v) ^ m * r j ^ m * (η / c (comapAlgebraMap p) ^ m) ^ k * G := by
          rw [hwv]; ring
      _ = _ := by ring
  have hsub : (⟨(u * s i) ^ m, pow_mem haR m⟩ : localRing (comapAlgebraMap p)) =
      ⟨w, hLogLeR⟩ ^ m * (⟨v * r j, finiteIndexInProof_16⟩ ^ m * ⟨η / c (comapAlgebraMap p) ^ m, hRightNeZeroOfMul⟩ ^ k * ⟨G, emptyInProof_10⟩) :=
    Subtype.ext (by simpa using hidImpl)
  have hmapImpl := congrArg φ hsub
  simp only [map_mul, map_pow] at hmapImpl
  have hMvPolynomialIdentity_32 : φ ⟨(u * s i) ^ m, pow_mem haR m⟩ = φ ⟨u * s i, haR⟩ ^ m := by
    rw [← map_pow]; rfl
  rw [hMvPolynomialIdentity_32] at hmapImpl
  rw [hmapImpl]
  field_simp

end Arithmetic.SmoothCurve.NodalFamilyLemmas
