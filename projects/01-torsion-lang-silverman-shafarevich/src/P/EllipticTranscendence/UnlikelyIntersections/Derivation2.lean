import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.IsogenyEstimates.UnfoldIsSeparable
import P.EllipticTranscendence.UnlikelyIntersections.Std

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.S.SubsetIsBasisOfSubsetDegreeEqOneTheory

open Polynomial

noncomputable def sumInProof {A : Type} [CommRing A] (D : A → A) (p : A[X]) : A[X] :=
  p.sum fun n a => C (D a) * X ^ n

theorem sumEqCoeff_4 {A : Type} [CommRing A] (D : A → A) (hD : D 0 = 0) (p : A[X]) (m : ℕ) :
    (sumInProof D p).coeff m = D (p.coeff m) := by
  classical
  simp only [sumInProof, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Polynomial.mem_support_iff, not_not] at h
    rw [h, hD]

theorem aevalIdentity_185 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra A B] [Algebra R B]
    (D' : Derivation R B B) (D : A → A)
    (fIdentity : ∀ a, D' (algebraMap A B a) = algebraMap A B (D a)) (p : A[X]) (z : B) :
    D' (aeval z p) = aeval z (sumInProof D p) + aeval z (derivative p) * D' z := by
  have h1 : aeval z p = ∑ n ∈ p.support, algebraMap A B (p.coeff n) * z ^ n := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have h2 : aeval z (sumInProof D p) = ∑ n ∈ p.support, algebraMap A B (D (p.coeff n)) * z ^ n := by
    simp only [sumInProof, Polynomial.sum_def, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  have h3 : aeval z (derivative p) =
      ∑ n ∈ p.support, algebraMap A B (p.coeff n) * (n : B) * z ^ (n - 1) := by
    rw [derivative_apply, Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, aeval_C, map_pow, aeval_X, map_natCast]
  rw [h1, h2, h3, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, fIdentity]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

def intermediateFieldInProof_91 {K F : Type} [Field K] [Field F] [Algebra K F] (δ : Derivation K F F) :
    IntermediateField K F where
  carrier := {f | δ f = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def intermediateFieldInProof_107 {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) : IntermediateField C F where
  carrier := {f | f ∈ E ∧ δ f ∈ E}
  mul_mem' {a b} ha hb := by
    obtain ⟨ha1Impl, ha2Impl⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨mul_mem ha1Impl hb1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha1Impl hb2) (mul_mem hb1 ha2Impl)
  one_mem' := ⟨one_mem E, by rw [Derivation.map_one_eq_zero]; exact zero_mem E⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha1Impl, ha2Impl⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨add_mem ha1Impl hb1, by rw [map_add]; exact add_mem ha2Impl hb2⟩
  zero_mem' := ⟨zero_mem E, by rw [map_zero]; exact zero_mem E⟩
  algebraMap_mem' c := ⟨E.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact zero_mem E⟩
  inv_mem' a ha := by
    obtain ⟨ha1Impl, ha2Impl⟩ := ha
    refine ⟨inv_mem ha1Impl, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem ha1Impl) 2)) ha2Impl

def mulIdentity_44 {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) (hE : ∀ f ∈ E, δ f ∈ E) : Derivation C E E where
  toFun f := ⟨δ f, hE f f.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz])

def derivationInProof_105 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (D : Derivation R A A) : Derivation R B B where
  toFun b := e (D (e.symm b))
  map_add' x y := by simp
  map_smul' r x := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

theorem aevalElim {K F : Type} [Field K] [Field F] [CharZero K] [Algebra K F]
    (E : IntermediateField K F) (δ : Derivation K F F) (hE : ∀ e ∈ E, δ e = 0) (a : F)
    (ha : IsAlgebraic E a) : δ a = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hint : IsIntegral E a := ha.isIntegral
  have hsep : (minpoly E a).Separable := (minpoly.irreducible hint).separable
  have h := aevalIdentity_185 δ (fun _ : E => (0 : E)) (fun e => by rw [map_zero]; exact hE e e.2)
    (minpoly E a) a
  have h0 : sumInProof (fun _ : E => (0 : E)) (minpoly E a) = 0 := by
    simp [sumInProof, Polynomial.sum_def]
  simp only [h0, minpoly.aeval, map_zero, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval E a))

theorem isAlgebraicIntermediateField_5 {K F : Type} [Field K] [Field F] [Algebra K F] (B : Set F) (a : F)
    (h : IsAlgebraic (Algebra.adjoin K B) a) : IsAlgebraic (IntermediateField.adjoin K B) a :=
  h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin K B)

end UnlikelyIntersections.S.SubsetIsBasisOfSubsetDegreeEqOneTheory

namespace UnlikelyIntersections.S

open Polynomial UnlikelyIntersections.S.SubsetIsBasisOfSubsetDegreeEqOneTheory

theorem isIntegralIsIntegral_2 : UnlikelyIntersections.S.CharZeroDerivationCondition_34 := by
  intro K F _ _ _ _ δ y hy
  have hint : IsIntegral K y := hy.isIntegral
  have hsep : (minpoly K y).Separable := (minpoly.irreducible hint).separable
  have h := δ.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K y))

theorem intermediateFieldAdjoin_24 : UnlikelyIntersections.S.DerivationIntermediateFieldCondition_3 := by
  intro C F _ _ _ δ S hS
  have hle : IntermediateField.adjoin C S ≤ intermediateFieldInProof_107 δ (IntermediateField.adjoin C S) :=
    IntermediateField.adjoin_le_iff.mpr fun y hy =>
      ⟨IntermediateField.subset_adjoin C S hy, hS y hy⟩
  have hE : ∀ f ∈ IntermediateField.adjoin C S, δ f ∈ IntermediateField.adjoin C S :=
    fun f hf => (hle hf).2
  exact ⟨mulIdentity_44 δ _ hE, fun f => rfl⟩

theorem charZeroAlgebraMap_2 : UnlikelyIntersections.S.CharZeroDerivationCondition_29 := by
  intro C F _ _ _ _ δ L hL y hy
  have : CharZero L := ⟨fun m n h => by simpa using congrArg (algebraMap L F) h⟩
  have hint : IsIntegral L y := hy.isIntegral
  have hsep : (minpoly L y).Separable := (minpoly.irreducible hint).separable
  have h := aevalIdentity_185 δ (mulIdentity_44 δ L hL) (fun a => rfl) (minpoly L y) y
  rw [minpoly.aeval, map_zero] at h
  have hNeInProof := hsep.aeval_derivative_ne_zero (minpoly.aeval L y)
  have hmem : ∀ q : L[X], aeval y q ∈ IntermediateField.adjoin L {y} := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin L {y} (Polynomial.aeval_mem_adjoin_singleton L y)
  have key : δ y = -(aeval y (sumInProof (mulIdentity_44 δ L hL) (minpoly L y))) /
      aeval y (derivative (minpoly L y)) := by
    rw [eq_div_iff hNeInProof]
    linear_combination (-1 : F) * h
  rw [key]
  exact div_mem (neg_mem (hmem _)) (hmem _)

theorem charZeroCharZeroOfInjectiveAlgebra_40 (hG : IsogenyEstimates.G.CharZeroFiniteDimensionalCondition_4) : UnlikelyIntersections.S.IsAlgClosedCharZeroCondition_17 := by
  intro C F F' _ _ _ _ _ _ _ _ _ _ D hD
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨D', hD', -⟩ := hG C F F' D
  refine ⟨D', hD', fun f' hf' => ?_⟩
  have hint : IsIntegral F f' := Algebra.IsIntegral.isIntegral f'
  have h := aevalIdentity_185 D' D hD' (minpoly F f') f'
  rw [hf', mul_zero, add_zero, minpoly.aeval, map_zero] at h
  have hpD : sumInProof D (minpoly F f') = 0 := by
    by_contra hNeInProof
    have h1 := minpoly.degree_le_of_ne_zero F f' hNeInProof h.symm
    have h2 : (sumInProof D (minpoly F f')).degree < (minpoly F f').degree := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint),
        Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [sumEqCoeff_4 D (map_zero D)]
      rcases hm.lt_or_eq with hlt | heq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
      · rw [← heq, (minpoly.monic hint).coeff_natDegree, Derivation.map_one_eq_zero]
    exact absurd h1 (not_le.mpr h2)
  have hc : ∀ n, (minpoly F f').coeff n ∈ Set.range (algebraMap C F) := fun n => by
    have := congrArg (fun q => q.coeff n) hpD
    simp only [sumEqCoeff_4 D (map_zero D), Polynomial.coeff_zero] at this
    obtain ⟨c, hc⟩ := hD _ this
    exact ⟨c, hc⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts (f := algebraMap C F) (minpoly F f')).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap C F) (minpoly F f')).mpr hc)
  have hq0Impl : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero hint hq.symm
  have hqa : aeval f' q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]
  have hIsIntegralEqIsAlgebraic : IsIntegral C f' := IsAlgebraic.isIntegral (show IsAlgebraic C f' from ⟨q, hq0Impl, hqa⟩)
  have hdegImpl := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hIsIntegralEqIsAlgebraic)
  obtain ⟨c, hc⟩ := RingHom.mem_range.mp ((minpoly.degree_eq_one_iff).mp hdegImpl)
  exact ⟨c, hc⟩

theorem minpolyInProof_2 : UnlikelyIntersections.S.IsAlgClosedCharZeroCondition_17 := charZeroCharZeroOfInjectiveAlgebra_40 IsogenyEstimates.G.unfoldIsSeparable

theorem algebraicIndependentMatroid_7 : UnlikelyIntersections.S.CharZeroIntermediateFieldCondition_32 := by
  classical
  intro K F _ _ _ _ hfg
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid K F).exists_isBasis (↑S : Set F) (by simp)
  obtain ⟨hAlgebraicIndependentMatroidIsBasis, hBS, hAlgebraicIndependentMatroidIsBasis_2⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hCardinalIdentity : B.Finite := S.finite_toSet.subset hBS
  have : Fintype B := hCardinalIdentity.fintype
  let φ : Derivation K F F →ₗ[F] (B → F) :=
    { toFun := fun δ b => δ b
      map_add' := fun δ₁ δ₂ => by ext b; simp
      map_smul' := fun c δ => by ext b; simp }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro δ hδ
    have hB0 : ∀ b ∈ B, δ b = 0 := fun b hb => by
      simpa [φ] using congrFun hδ ⟨b, hb⟩
    have hle : IntermediateField.adjoin K B ≤ intermediateFieldInProof_91 δ := IntermediateField.adjoin_le_iff.mpr hB0
    have hS0 : ∀ a ∈ (↑S : Set F), δ a = 0 := fun a ha =>
      aevalElim (IntermediateField.adjoin K B) δ (fun e he => hle he) a (isAlgebraicIntermediateField_5 B a (hAlgebraicIndependentMatroidIsBasis_2 a ha))
    have htop : (⊤ : IntermediateField K F) ≤ intermediateFieldInProof_91 δ := by
      rw [← hS]
      exact IntermediateField.adjoin_le_iff.mpr hS0
    ext f
    rw [Derivation.zero_apply]
    exact htop IntermediateField.mem_top
  have : Module.Finite F (Derivation K F F) := Module.Finite.of_injective φ hinj
  refine ⟨inferInstance, ?_⟩
  have h1 : Module.finrank F (Derivation K F F) ≤ Fintype.card B := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have h2 : (Fintype.card B : ℕ∞) = setTrdeg K B := by
    unfold UnlikelyIntersections.setTrdeg
    rw [(AlgebraicIndependent.matroid_indep_iff.mpr hAlgebraicIndependentMatroidIsBasis).eRk_eq_encard,
      Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have h3 : setTrdeg K B ≤ setTrdeg K (Set.univ : Set F) :=
    (AlgebraicIndependent.matroid K F).eRk_mono (Set.subset_univ B)
  calc (Module.finrank F (Derivation K F F) : ℕ∞) ≤ Fintype.card B := by exact_mod_cast h1
    _ = setTrdeg K B := h2
    _ ≤ setTrdeg K (Set.univ : Set F) := h3

theorem hyindAlgebraicIndependent (hG1Impl : IsogenyEstimates.G.SubmonoidIsLocalizationCondition_2) (hG2Impl : IsogenyEstimates.G.CharZeroFiniteDimensionalCondition_4) : UnlikelyIntersections.S.CharZeroIntermediateFieldCondition_34 := by
  classical
  intro K F _ _ _ _ hfg y hy
  obtain ⟨S, hS⟩ := hfg
  have hyind : (AlgebraicIndependent.matroid K F).Indep {y} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_singleton_iff (⟨y, Set.mem_singleton y⟩ : ({y} : Set F))).mpr hy
  obtain ⟨B, hB, hyBImpl⟩ := hyind.subset_isBasis_of_subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert y (↑S : Set F))) (by simp)
  obtain ⟨hAlgebraicIndependentMatroidIsBasis, hBX, hAlgebraicIndependentMatroidIsBasis_2⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hMemSingletonIdentity : y ∈ B := hyBImpl (Set.mem_singleton y)
  let x : B → F := fun b => (b : F)
  have hx : AlgebraicIndependent K x := hAlgebraicIndependentMatroidIsBasis
  have hrange : Set.range x = B := Subtype.range_coe
  have hIsAlgebraicEqBy_13 : ∀ a ∈ insert y (↑S : Set F), IsAlgebraic (Algebra.adjoin K (Set.range x)) a := by
    rw [hrange]; exact hAlgebraicIndependentMatroidIsBasis_2
  let E := IntermediateField.adjoin K (Set.range x)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hIsAlgebraicIdentity_7 : ∀ a ∈ insert y (↑S : Set F), IsIntegral E a := fun a ha =>
    (isAlgebraicIntermediateField_5 (Set.range x) a (hIsAlgebraicEqBy_13 a ha)).isIntegral
  have hESImpl : IntermediateField.adjoin E (↑S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K (↑S : Set F) := by
      rw [hS]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin K (↑S : Set F) ≤
        (IntermediateField.adjoin E (↑S : Set F)).restrictScalars K :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E _ hs
    exact hle hz
  have : FiniteDimensional E (IntermediateField.adjoin E (↑S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun a ha => hIsAlgebraicIdentity_7 a (Set.mem_insert_of_mem y ha)
  have : FiniteDimensional E F :=
    ((IntermediateField.equivOfEq hESImpl).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  let e := hx.aevalEquivField
  let D0Impl : Derivation K (MvPolynomial B K) (MvPolynomial B K) := MvPolynomial.pderiv ⟨y, hMemSingletonIdentity⟩
  obtain ⟨D1, hD1, -⟩ := hG1Impl K (MvPolynomial B K) (FractionRing (MvPolynomial B K))
    (nonZeroDivisors _) D0Impl
  obtain ⟨MatrixIntermediateFieldCondition_2, frameInProof_9, -⟩ := hG2Impl K E F (derivationInProof_105 e D1)
  refine ⟨MatrixIntermediateFieldCondition_2, ?_⟩
  have isAlgebraicInProof_148 : y ∈ E := IntermediateField.subset_adjoin K (Set.range x) (⟨⟨y, hMemSingletonIdentity⟩, rfl⟩ : y ∈ Set.range x)
  have he : e (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
      (MvPolynomial.X ⟨y, hMemSingletonIdentity⟩)) = (⟨y, isAlgebraicInProof_148⟩ : E) := by
    apply Subtype.ext
    rw [hx.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  have hsymm : e.symm (⟨y, isAlgebraicInProof_148⟩ : E) =
      algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
        (MvPolynomial.X ⟨y, hMemSingletonIdentity⟩) :=
    e.symm_apply_eq.mpr he.symm
  have hvalImpl : derivationInProof_105 e D1 (⟨y, isAlgebraicInProof_148⟩ : E) = 1 := by
    show e (D1 (e.symm (⟨y, isAlgebraicInProof_148⟩ : E))) = 1
    rw [hsymm, hD1]
    simp [D0Impl]
  have h1 : MatrixIntermediateFieldCondition_2 y = MatrixIntermediateFieldCondition_2 (algebraMap E F (⟨y, isAlgebraicInProof_148⟩ : E)) := rfl
  rw [h1, frameInProof_9, hvalImpl, map_one]

theorem minpolyInProof : UnlikelyIntersections.S.CharZeroIntermediateFieldCondition_34 := hyindAlgebraicIndependent IsogenyEstimates.G.unfoldFormallyEtale IsogenyEstimates.G.unfoldIsSeparable

end UnlikelyIntersections.S
