module
public import P.EffectiveFunctionFields.DivisorialForms.Subfield
import P.EffectiveFunctionFields.DivisorialForms.AlgebraicIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}

private theorem polynomialMemL {F : Type*} [Field F] {K L : Subfield F} (hKL : K ≤ L) (q : Polynomial K)
    {x : F} (hx : x ∈ L) : Polynomial.aeval x q ∈ L := by
  rw [Polynomial.aeval_eq_sum_range]
  refine L.sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact L.mul_mem (hKL (q.coeff i).2) (L.pow_mem hx i)

private theorem lMembership_3 {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    (D : Derivation ℚ F F) {K L : Subfield F} (hKL : K ≤ L) (hD : ∀ y ∈ K, D y ∈ L) {x : F} (hxL : x ∈ L)
    (hx : IsAlgebraic K x) : D x ∈ L := by
  classical
  have key : ∀ q : Polynomial K,
      D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x ∈ L := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have h : D (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * D x =
          (D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x) +
            (D (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * D x) := by
        simp only [map_add]
        ring
      rw [h]
      exact L.add_mem hp hq
    | monomial n c =>
      have h : D (Polynomial.aeval x (Polynomial.monomial n c)) -
          Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n c)) * D x =
            x ^ n * D (algebraMap K F c) := by
        simp only [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
          Polynomial.derivative_monomial, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
        ring
      rw [h]
      exact L.mul_mem (L.pow_mem hxL n) (hD _ c.2)
  have hint : IsIntegral K x := hx.isIntegral
  have hsep : (minpoly K x).Separable := (minpoly.irreducible hint).separable
  have hp : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hd := hsep.aeval_derivative_ne_zero hp
  have h1 := key (minpoly K x)
  rw [hp, map_zero, zero_sub] at h1
  have h2 := L.neg_mem h1
  rw [neg_neg] at h2
  have h3 := L.mul_mem (L.inv_mem (polynomialMemL hKL (Polynomial.derivative (minpoly K x)) hxL)) h2
  rwa [inv_mul_cancel_left₀ hd] at h3

private def subfieldInProof_100 {F : Type*} [Field F] [Algebra ℚ F] (D : Derivation ℚ F F) (L : Subfield F) :
    Subfield F where
  carrier := {y | y ∈ L ∧ D y ∈ L}
  zero_mem' := ⟨L.zero_mem, by rw [map_zero]; exact L.zero_mem⟩
  one_mem' := ⟨L.one_mem, by rw [Derivation.map_one_eq_zero]; exact L.zero_mem⟩
  add_mem' ha hb := ⟨L.add_mem ha.1 hb.1, by rw [map_add]; exact L.add_mem ha.2 hb.2⟩
  mul_mem' ha hb := ⟨L.mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact L.add_mem (L.mul_mem ha.1 hb.2) (L.mul_mem hb.1 ha.2)⟩
  neg_mem' ha := ⟨L.neg_mem ha.1, by rw [map_neg]; exact L.neg_mem ha.2⟩
  inv_mem' a ha := ⟨L.inv_mem ha.1, by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact L.mul_mem (L.neg_mem (L.pow_mem (L.inv_mem ha.1) 2)) ha.2⟩

private theorem isAlgebraicGt_5 (htrImpl : TrdegCardCondition g M) {f : Frame g M}
    (hf : subalgebraOpens_3 M f ≠ 0) {y : FractionRingSubalgebraOpensCarrier g} (hy : y ∈ subalgebraInProof_38 g M) :
    IsAlgebraic (Subfield.closure (Set.range fun i => algebraMapExp (g := g) M (f i))) y := by
  classical
  set θ : arithmeticAbelianHeights_4 g → FractionRingSubalgebraOpensCarrier g := fun i => algebraMapExp M (f i) with hθ
  have hjacImpl : MatrixConditionSubmonoidSingleData.subalgebraInProof_12.matrixDependent (fun s => expInProof_5 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [subalgebraOpens_3, subalgebraOpens_5, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (opensInProof g : Set (arithmeticAbelianHeights_4 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convexMatrix hx hy ha hb hab
  have hR : AlgebraicIndependent ℚ fun s => expInProof_5 (g := g) M (f s) :=
    (MatrixConditionSubmonoidSingleData.subalgebraInProof_12.algebraicIndependent_7 hconv.isPreconnected hjacImpl).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  have hF : AlgebraicIndependent ℚ θ :=
    hR.map' (f := IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))
      (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))
  obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hy
  have htrans : ¬ Transcendental (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) r) := by
    rw [← hF.option_iff_transcendental]
    intro hind
    let w : Option (arithmeticAbelianHeights_4 g) → subalgebraSubalgebraOpens g M := fun o =>
      o.elim ⟨r, hr⟩ fun s => ⟨expInProof_5 M (f s), expMembership_3 M _⟩
    have hw : AlgebraicIndependent ℚ w := by
      refine AlgebraicIndependent.of_comp
        ((IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)).comp (subalgebraSubalgebraOpens g M).val) ?_
      convert hind using 1
      funext o
      cases o <;> rfl
    have h1 := hw.cardinalMk_le_trdeg.trans htrImpl
    rw [Cardinal.mk_fintype, Fintype.card_option] at h1
    norm_cast at h1
    omega
  obtain ⟨p, hp0, hpx⟩ : IsAlgebraic (Algebra.adjoin ℚ (Set.range θ))
      (IsScalarTower.toAlgHom ℚ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) r) := not_not.1 htrans
  set K0 := Subfield.closure (Set.range θ)
  have hle : ∀ z ∈ Algebra.adjoin ℚ (Set.range θ), z ∈ K0 := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem z hz => exact Subfield.subset_closure hz
    | algebraMap q =>
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem K0 q
    | add _ _ _ _ h1 h2 => exact K0.add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact K0.mul_mem h1 h2
  let i : Algebra.adjoin ℚ (Set.range θ) →+* K0 :=
    (algebraMap (Algebra.adjoin ℚ (Set.range θ)) (FractionRingSubalgebraOpensCarrier g)).codRestrict K0 fun s => hle _ s.2
  have hi : Function.Injective i := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  refine ⟨p.map i, (Polynomial.map_ne_zero_iff hi).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap K0 (FractionRingSubalgebraOpensCarrier g)).comp i = algebraMap (Algebra.adjoin ℚ (Set.range θ)) (FractionRingSubalgebraOpensCarrier g) :=
    RingHom.ext fun _ => rfl
  rw [hcomp, ← Polynomial.aeval_def, hpx]

private theorem subalgebraMemMapMem (o : Option (CharZeroDerivationRankGermData g M ⊕ Frame g M ⊕
    (Fin g → CharZeroDerivationRankGermData g M))) : frameInProof_32 g M o ∈ subalgebraInProof_38 g M := by
  refine Subalgebra.mem_map.2 ⟨_, ?_, rfl⟩
  rcases o with _ | a | f | E
  · exact algebraMapMembership_5 M
  · exact expMembership_3 M a
  · exact subalgebraOpensMembership M f
  · exact subalgebraOpensMembership_2 M E

theorem derivationEqSum_5 (htrImpl : TrdegCardCondition g M) {f : Frame g M} (hf : subalgebraOpens_3 M f ≠ 0) :
    ∃ D : arithmeticAbelianHeights_4 g → Derivation ℚ (FractionRingSubalgebraOpensCarrier g) (FractionRingSubalgebraOpensCarrier g),
      (∀ i j, D i (algebraMapExp M (f j)) = if i = j then 1 else 0) ∧
      (∀ i, ∀ x ∈ subfieldInProof_36 g M, D i x ∈ subfieldInProof_36 g M) ∧
      ∀ t, ∀ x ∈ subfieldInProof_36 g M, derivationInProof_16 t x = ∑ i, derivationInProof_16 t (algebraMapExp M (f i)) * D i x := by
  classical
  set θ : arithmeticAbelianHeights_4 g → FractionRingSubalgebraOpensCarrier g := fun i => algebraMapExp M (f i) with hθ
  have : CharZero (FractionRingSubalgebraOpensCarrier g) := charZero_of_injective_algebraMap (algebraMap ℚ (FractionRingSubalgebraOpensCarrier g)).injective
  obtain ⟨A, hA⟩ : ∃ A : Matrix (arithmeticAbelianHeights_4 g) (arithmeticAbelianHeights_4 g) (FractionRingSubalgebraOpensCarrier g),
      A = Matrix.of fun t i => derivationInProof_16 t (θ i) := ⟨_, rfl⟩
  have hMatrixIdentity_136 : ∀ t i, A t i = derivationInProof_16 t (θ i) := fun t i => by rw [hA, Matrix.of_apply]
  have hdetImpl : A.det = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f) := by
    rw [hA]
    exact matrixEqAlgebraMap fun s => expInProof_5 M (f s)
  have hunit : IsUnit A.det := by
    rw [hdetImpl]
    exact ((map_ne_zero_iff _ (IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g))).2 hf).isUnit
  have hMulEqMatrix_2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hMulEqMatrix : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  let D : arithmeticAbelianHeights_4 g → Derivation ℚ (FractionRingSubalgebraOpensCarrier g) (FractionRingSubalgebraOpensCarrier g) := fun i =>
    ∑ t, A⁻¹ i t • derivationInProof_16 t
  have hD : ∀ i x, D i x = ∑ t, A⁻¹ i t * derivationInProof_16 t x := fun i x => by
    simp only [D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have hSpanGtWithLp : ∀ i j, D i (θ j) = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun hMulEqMatrix_2 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hD, ← h]
    simp only [hMatrixIdentity_136]
  refine ⟨D, hSpanGtWithLp, fun i => ?_, fun t x _ => ?_⟩
  · set L := subfieldInProof_36 g M
    have hIsIntegralIdentity_4 : ∀ j, θ j ∈ L := fun j => Subfield.subset_closure ⟨some (Sum.inl (f j)), rfl⟩
    have hK0 : Subfield.closure (Set.range θ) ≤ subfieldInProof_100 (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨hIsIntegralIdentity_4 j, ?_⟩
      rw [hSpanGtWithLp]
      split_ifs
      exacts [L.one_mem, L.zero_mem]
    have hT : L ≤ subfieldInProof_100 (D i) L := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨o, rfl⟩
      have hxL : frameInProof_32 g M o ∈ L := Subfield.subset_closure ⟨o, rfl⟩
      exact ⟨hxL, lMembership_3 (D i) (fun y hy => (hK0 hy).1) (fun y hy => (hK0 hy).2) hxL
        (isAlgebraicGt_5 htrImpl hf (subalgebraMemMapMem o))⟩
    exact fun x hx => (hT hx).2
  · calc derivationInProof_16 t x = ∑ s, (A * A⁻¹) t s * derivationInProof_16 s x := by
          rw [hMulEqMatrix]
          simp [Matrix.one_apply]
      _ = ∑ i, derivationInProof_16 t (θ i) * D i x := by
          simp only [Matrix.mul_apply, hD, Finset.mul_sum, Finset.sum_mul, mul_assoc, hMatrixIdentity_136]
          exact Finset.sum_comm

end Arithmetic.AbelianHeights.SizedThetaPresentations
