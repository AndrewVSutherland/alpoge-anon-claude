module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
import P.DiophantineApplications.FunctionSizeBounds.IsIntegralIff

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def adjoinInProof_2 {t : K} (ht : Transcendental F t) : F[X] ≃ₐ[F] Algebra.adjoin F {t} :=
  (AlgEquiv.ofInjective (aeval t) (transcendental_iff_injective.mp ht)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval F t).symm)

private theorem adjoinEqAeval_2 {t : K} (ht : Transcendental F t) (p : F[X]) :
    ((adjoinInProof_2 ht p : Algebra.adjoin F {t}) : K) = aeval t p := rfl

private theorem wEqEval {t y w : K}
    (hw : w ∈ Algebra.adjoin (Algebra.adjoin F {t}) {y}) :
    ∃ W : F[X][X], w = W.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  let ev := eval₂RingHom (aeval t : F[X] →ₐ[F] K).toRingHom y
  suffices w ∈ ev.range by
    obtain ⟨W, hW⟩ := this
    exact ⟨W, hW.symm⟩
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨X, by simp [ev]⟩
  | algebraMap a =>
    have ha : (a : K) ∈ (aeval t : F[X] →ₐ[F] K).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact a.2
    obtain ⟨p, hp⟩ := ha
    exact ⟨C p, by simp [ev, ← hp]⟩
  | add u v _ _ hu hvImpl => exact add_mem hu hvImpl
  | mul u v _ _ hu hvImpl => exact mul_mem hu hvImpl

open IntermediateField in
private theorem algebraMapEqAeval_20 (t : K) :
    (algebraMap F⟮t⟯ K).comp (aeval (AdjoinSimple.gen F t)).toRingHom =
      (aeval t : F[X] →ₐ[F] K).toRingHom :=
  RingHom.ext fun p => AdjoinSimple.coe_aeval_gen_apply F t p

open IntermediateField in
private theorem finiteDimensionalEqMinpoly {P : F[X][X]} {t y : K} (hP : IsModel P t y) (hm : P.Monic) :
    FiniteDimensional F⟮t⟯ K ∧ Algebra.adjoin F⟮t⟯ {y} = ⊤ ∧
      minpoly F⟮t⟯ y = P.map (aeval (AdjoinSimple.gen F t)).toRingHom := by
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hP.natDegree_eq ▸ hP.natDegree_pos)
  have hint : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hP.adjoin_eq
  have hadj : Algebra.adjoin F⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop, top_toSubalgebra]
  refine ⟨hfin, hadj, ?_⟩
  have oneLeExpExp : aeval y (P.map (aeval (AdjoinSimple.gen F t)).toRingHom) = 0 := by
    rw [aeval_def, eval₂_map, algebraMapEqAeval_20]
    exact hP.root
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hm.map _)
    (minpoly.dvd _ _ oneLeExpExp) ?_).symm
  rw [hm.natDegree_map, hP.natDegree_eq, ← IntermediateField.adjoin.finrank hint, htop,
    IntermediateField.finrank_top']

private theorem aevalEqEval_59 [CharZero F] {P : F[X][X]} {t y : K} (hP : IsModel P t y)
    (hm : P.Monic) {z : K} (hz : IsIntegral (Algebra.adjoin F {t}) z) :
    ∃ A : F[X][X], aeval t P.discr * z = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  obtain ⟨hfin, hadj, hminImpl⟩ := finiteDimensionalEqMinpoly hP hm
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  let e := adjoinInProof_2 (F := F) hP.transcendental
  have : UniqueFactorizationMonoid (Algebra.adjoin F {t}) :=
    e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hyA : IsIntegral (Algebra.adjoin F {t}) y := by
    refine ⟨P.map e.toRingHom, hm.map _, ?_⟩
    have he : (algebraMap (Algebra.adjoin F {t}) K).comp e.toRingHom =
        (aeval t : F[X] →ₐ[F] K).toRingHom :=
      RingHom.ext fun p => adjoinEqAeval_2 hP.transcendental p
    rw [eval₂_map, he]
    exact hP.root
  open IntermediateField.algebraAdjoinAdjoin in
  have hSpanGtWithLp := traceForm_dualSubmodule_adjoin (Algebra.adjoin F {t})
    (IntermediateField.adjoin F {t}) hadj hyA
  have hc : aeval y (derivative (minpoly (IntermediateField.adjoin F {t}) y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable _ y).aeval_derivative_ne_zero (minpoly.aeval _ y)
  open IntermediateField.algebraAdjoinAdjoin in
  have hZMemTraceForm : z ∈ (Algebra.traceForm (IntermediateField.adjoin F {t}) K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin F {t}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    have hle : Algebra.adjoin (Algebra.adjoin F {t}) {y} ≤
        integralClosure (Algebra.adjoin F {t}) K :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hyA)
    have htrImpl := Algebra.isIntegral_trace (L := IntermediateField.adjoin F {t}) (hz.mul (hle hw))
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htrImpl
    exact Submodule.mem_one.mpr ⟨a, by rw [Algebra.traceForm_apply]; exact ha⟩
  rw [hSpanGtWithLp] at hZMemTraceForm
  obtain ⟨w, hw, hwz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hZMemTraceForm
  obtain ⟨W, rfl⟩ := wEqEval hw
  have hcP : aeval y (derivative (minpoly (IntermediateField.adjoin F {t}) y)) =
      (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
    rw [hminImpl, derivative_map, aeval_def, eval₂_map, algebraMapEqAeval_20]
  rw [hcP] at hc hwz
  have hpos := hP.natDegree_pos
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) le_rfl
    (natDegree_derivative_le P) (Or.inl hpos.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hm.leadingCoeff, mul_one] at hpq
  have logHeightLeFinrank := congrArg (eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) hpq
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_neg, eval₂_one, map_mul, map_pow,
    map_neg, map_one] at logHeightLeFinrank
  rw [hP.root, zero_mul, zero_add] at logHeightLeFinrank
  refine ⟨C ((-1) ^ (P.natDegree * (P.natDegree - 1) / 2)) * q * W, ?_⟩
  set u : K := (-1) ^ (P.natDegree * (P.natDegree - 1) / 2)
  set c := (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y
  have hu : u * u = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hMvPolynomialIdentity_3 : c * q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = u * aeval t P.discr := logHeightLeFinrank
  have hd : aeval t P.discr = u * (c * q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
    rw [hMvPolynomialIdentity_3, ← mul_assoc, hu, one_mul]
  have hs : (aeval t : F[X] →ₐ[F] K).toRingHom ((-1) ^ (P.natDegree * (P.natDegree - 1) / 2)) =
      u := by simp [u]
  rw [eval₂_mul, eval₂_mul, eval₂_C, hs, ← hwz, hd, smul_eq_mul]
  field_simp

private theorem aevalNeZero_69 [CharZero F] {P : F[X][X]} {t y : K} (hP : IsModel P t y)
    (hm : P.Monic) : aeval t P.discr ≠ 0 := by
  obtain ⟨hfin, -, hminImpl⟩ := finiteDimensionalEqMinpoly hP hm
  have hint : IsIntegral (IntermediateField.adjoin F {t}) y := Algebra.IsIntegral.isIntegral y
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  set φ : F[X] →+* IntermediateField.adjoin F {t} :=
    (aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have hsep : (P.map φ).Separable := hminImpl ▸ (minpoly.irreducible hint).separable
  have hpos : 0 < P.natDegree := hP.natDegree_pos
  have hOneGt : P.discr ≠ 0 := by
    intro h0
    have hres : resultant (P.map φ) (derivative (P.map φ)) = 0 := by
      have hCutEqMin : resultant (P.map φ) (derivative (P.map φ)) =
          resultant (P.map φ) (derivative (P.map φ)) P.natDegree (P.natDegree - 1) := by
        rw [natDegree_derivative, hm.natDegree_map]
      rw [hCutEqMin, derivative_map, resultant_map_map,
        resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), h0, mul_zero, map_zero]
    exact (resultant_eq_zero_iff.mp hres).2 hsep
  intro h
  exact hOneGt ((transcendental_iff_injective.mp hP.transcendental) (by rw [h, map_zero]))

private theorem isIntegralAdjoin_68 (t : K) (q : F[X]) :
    IsIntegral (Algebra.adjoin F {t}) (aeval t q) :=
  isIntegral_algebraMap (R := Algebra.adjoin F {t}) (A := K)
    (x := ⟨aeval t q, aeval_mem_adjoin_singleton F t⟩)

private theorem isIntegralAdjoin_46 {P : F[X][X]} {t y : K} (hP : IsModel P t y)
    (hm : P.Monic) : IsIntegral (Algebra.adjoin F {t}) y := by
  let ψ : F[X] →ₐ[F] Algebra.adjoin F {t} :=
    aeval (⟨t, Algebra.self_mem_adjoin_singleton F t⟩ : Algebra.adjoin F {t})
  have hcomp : (algebraMap (Algebra.adjoin F {t}) K).comp ψ.toRingHom =
      (aeval t : F[X] →ₐ[F] K).toRingHom := by
    ext q
    · simp [ψ]
    · simp [ψ]
  refine ⟨P.map ψ.toRingHom, hm.map _, ?_⟩
  rw [eval₂_map, hcomp]
  exact hP.root

private theorem existsNatDegreeDiscr [CharZero F] {P : F[X][X]} {t y : K} (hP : IsModel P t y)
    (hm : P.Monic) {z : K} (hz : IsIntegral (Algebra.adjoin F {t}) z) :
    ∃ c : Fin P.natDegree × Fin (2 * P.discr.natDegree) → F,
      IsIntegral (Algebra.adjoin F {t}) ((z - ∑ p, algebraMap F K (c p) *
        (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) / aeval t P.discr) := by
  classical
  set δ := aeval t P.discr with hδ
  have hValueNonneg : δ ≠ 0 := aevalNeZero_69 hP hm
  have hValueNonneg_26 : P.discr ≠ 0 := fun h => hValueNonneg (by rw [hδ, h, map_zero])
  obtain ⟨A, hA⟩ := aevalEqEval_59 hP hm hz
  have hP1 : P ≠ 1 := by
    intro h
    have := hP.natDegree_pos
    rw [h, natDegree_one] at this
    exact lt_irrefl 0 this
  have hNatDegreeEqNatDegreeModByMonicLt : (A %ₘ P).natDegree < P.natDegree := natDegree_modByMonic_lt A hm hP1
  have logHeightLeFinrank : A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
      (A %ₘ P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
    conv_lhs => rw [← modByMonic_add_div A P]
    rw [eval₂_add, eval₂_mul, hP.root, zero_mul, add_zero]
  set rem : ℕ → F[X] := fun j => (A %ₘ P).coeff j % P.discr ^ 2 with hrem
  set isHomogeneousEqEval : ℕ → F[X] := fun j => (A %ₘ P).coeff j / P.discr ^ 2
  have hexpImpl : ∀ j, aeval t (rem j) =
      ∑ i ∈ Finset.range (2 * P.discr.natDegree), (rem j).coeff i • t ^ i := by
    intro j
    by_cases h0 : rem j = 0
    · simp [h0]
    · refine aeval_eq_sum_range' ?_ t
      have hQ : (P.discr ^ 2).natDegree = 2 * P.discr.natDegree := by
        rw [natDegree_pow]
      by_cases hd : P.discr.natDegree = 0
      · exfalso
        apply h0
        rw [hrem]
        refine EuclideanDomain.mod_eq_zero.mpr ?_
        have hu : IsUnit (P.discr ^ 2) := by
          rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree (pow_ne_zero 2 hValueNonneg_26), hQ, hd]
          rfl
        exact hu.dvd
      · rw [← hQ]
        exact natDegree_mod_lt _ (by rw [hQ]; omega)
  have hsum : ∑ p : Fin P.natDegree × Fin (2 * P.discr.natDegree),
      algebraMap F K ((rem p.1).coeff p.2) * (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / δ) =
      (∑ j ∈ Finset.range P.natDegree, aeval t (rem j) * y ^ j) / δ := by
    rw [Fintype.sum_prod_type, Finset.sum_div,
      ← Fin.sum_univ_eq_sum_range (fun j => aeval t (rem j) * y ^ j / δ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hexpImpl, Finset.sum_mul, Finset.sum_div,
      ← Fin.sum_univ_eq_sum_range (fun i => (rem j).coeff i • t ^ i * y ^ (j : ℕ) / δ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    ring
  have h1 : δ * z = ∑ j ∈ Finset.range P.natDegree, aeval t ((A %ₘ P).coeff j) * y ^ j := by
    rw [hA, logHeightLeFinrank, eval₂_eq_sum_range' _ hNatDegreeEqNatDegreeModByMonicLt]
    rfl
  have h2 : ∀ j, aeval t ((A %ₘ P).coeff j) = δ ^ 2 * aeval t (isHomogeneousEqEval j) + aeval t (rem j) := by
    intro j
    rw [hδ, ← map_pow, ← map_mul, ← map_add]
    exact congrArg _ (EuclideanDomain.div_add_mod _ _).symm
  have h3 : ∑ j ∈ Finset.range P.natDegree, aeval t ((A %ₘ P).coeff j) * y ^ j =
      δ ^ 2 * (∑ j ∈ Finset.range P.natDegree, aeval t (isHomogeneousEqEval j) * y ^ j) +
        ∑ j ∈ Finset.range P.natDegree, aeval t (rem j) * y ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2]
    ring
  refine ⟨fun p => (rem p.1).coeff p.2, ?_⟩
  have hB : (z - ∑ p : Fin P.natDegree × Fin (2 * P.discr.natDegree),
      algebraMap F K ((rem p.1).coeff p.2) * (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / δ)) / δ =
      ∑ j ∈ Finset.range P.natDegree, aeval t (isHomogeneousEqEval j) * y ^ j := by
    rw [hsum]
    have hz' : z = (δ * z) / δ := by field_simp
    rw [hz', h1, h3]
    field_simp
    ring
  rw [hB]
  have hy : IsIntegral (Algebra.adjoin F {t}) y := isIntegralAdjoin_46 hP hm
  refine IsIntegral.sum _ fun j _ => ?_
  exact (isIntegralAdjoin_68 t (isHomogeneousEqEval j)).mul (hy.pow j)

private def submoduleInProof_562 (F : Type) [Field F] [Algebra F K] (t : K) : Submodule F K where
  carrier := {x | IsIntegral (Algebra.adjoin F {t}) x}
  add_mem' ha hb := IsIntegral.add ha hb
  zero_mem' := isIntegral_zero
  smul_mem' c x hx := by
    have hc : IsIntegral (Algebra.adjoin F {t}) (algebraMap F K c) := by
      rw [IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
      exact isIntegral_algebraMap
    change IsIntegral _ (c • x)
    rw [Algebra.smul_def]
    exact hc.mul hx

private theorem addIdentity_740 (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (a b : K) :
    aevalDerivative_3 D t r e i (a + b) = aevalDerivative_3 D t r e i a + aevalDerivative_3 D t r e i b := by
  simp only [aevalDerivative_3, map_add]
  ring

private theorem mapSmulSmulDefEq (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (c : F)
    (a : K) : aevalDerivative_3 D t r e i (c • a) = c • aevalDerivative_3 D t r e i a := by
  have h : D (c • a) = c • D a := D.map_smul c a
  rw [aevalDerivative_3, aevalDerivative_3, h]
  simp only [Algebra.smul_def]
  ring

private def toFunMapAdd_34 (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) : K →ₗ[F] K where
  toFun := aevalDerivative_3 D t r e i
  map_add' := addIdentity_740 D t r e i
  map_smul' := mapSmulSmulDefEq D t r e i

private def linearMapInProof_5 (D : Derivation F K K) (t : K) (r : F[X]) (i : ℕ) : ℕ → K →ₗ[F] K
  | 0 => LinearMap.id
  | n + 1 => toFunMapAdd_34 D t r (n + 1) i ∘ₗ linearMapInProof_5 D t r i n

private def linearMapLinearMap (D : Derivation F K K) (t : K) (r : F[X]) (n : ℕ) : ℕ → K →ₗ[F] K
  | 0 => LinearMap.id
  | M + 1 => linearMapLinearMap D t r n M ∘ₗ linearMapInProof_5 D t r (M + 1) n

private theorem linearMapIdentity_52 (D : Derivation F K K) (t : K) (r : F[X]) (i n : ℕ) :
    ⇑(linearMapInProof_5 D t r i n) = aevalDerivative_4 D t r i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext f
    simp only [linearMapInProof_5, aevalDerivative_4, LinearMap.coe_comp, Function.comp_apply, ih]
    rfl

private theorem succLinearMapEq (D : Derivation F K K) (t : K) (r : F[X]) (n M : ℕ) :
    ⇑(linearMapLinearMap D t r n M) = aevalDerivative_2 D t r n M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    funext f
    simp only [linearMapLinearMap, aevalDerivative_2, LinearMap.coe_comp, Function.comp_apply, ih,
      linearMapIdentity_52]

theorem aevalDiscr : LiftCondition_178 := by
  intro hL F K _ _ _ _ P t y r D k M hC hP hm hD hr hk _ x hx
  classical
  set δ := aeval t P.discr with hδ
  have hValueNonneg : δ ≠ 0 := aevalNeZero_69 hP hm
  have hIsIntegralEqBy_10 : IsIntegral (Algebra.adjoin F {t}) δ := by
    have h := Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := P.discr)
    exact isIntegral_algebraMap (x := (⟨δ, h⟩ : Algebra.adjoin F {t}))
  let R : Submodule F K := submoduleInProof_562 F t
  let N : Submodule F K := R.comap (LinearMap.mulRight F δ⁻¹)
  have placeCondition_2 : ∀ u, u ∈ R ↔ IsIntegral (Algebra.adjoin F {t}) u := fun u => Iff.rfl
  have bMembership_4 : ∀ u, u ∈ N ↔ IsIntegral (Algebra.adjoin F {t}) (u / δ) := fun u => by
    simp [N, R, submoduleInProof_562, div_eq_mul_inv]
  have realInProof_33 : ∀ u ∈ N, u ∈ R := fun u hu => by
    rw [bMembership_4] at hu
    have := hIsIntegralEqBy_10.mul hu
    rwa [mul_div_cancel₀ u hValueNonneg] at this
  let v : Fin P.natDegree × Fin (2 * P.discr.natDegree) → K :=
    fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / δ
  let w := Fintype.linearCombination F v
  have hw : ∀ c, w c = ∑ p, algebraMap F K (c p) * v p := fun c => by
    simp [w, Fintype.linearCombination_apply, Algebra.smul_def]
  let T := linearMapLinearMap D t r P.natDegree M
  have hT : ∀ u, T u = aevalDerivative_2 D t r P.natDegree M u := fun u => by
    simp [T, succLinearMapEq]
  let S := R.comap w
  have hS : ∀ z ∈ R, ∃ c : S, z - w c ∈ N := fun z hz => by
    obtain ⟨c, hc⟩ := existsNatDegreeDiscr hP hm hz
    have cardInProof_126 : z - w c ∈ N := by rw [bMembership_4, hw]; exact hc
    have hcR : w c ∈ R := by
      have := R.sub_mem hz (realInProof_33 _ cardInProof_126)
      rwa [sub_sub_cancel] at this
    exact ⟨⟨c, hcR⟩, cardInProof_126⟩
  let φ := N.mkQ ∘ₗ w ∘ₗ S.subtype
  let ψ := N.mkQ ∘ₗ T ∘ₗ w ∘ₗ S.subtype
  have hkerImpl : LinearMap.ker φ = LinearMap.ker ψ := by
    ext c
    simp only [LinearMap.mem_ker, φ, ψ, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, bMembership_4, hT]
    exact ((ZpowLeOneIffRightOfLtOneImpCongrTheory.isIntegralIff_8 hL hC hP hm hD hr hk P.natDegree M c.2).2).symm
  have hrank : Module.finrank F (LinearMap.range ψ) = Module.finrank F (LinearMap.range φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hkerImpl] at h1
    omega
  have hle : LinearMap.range ψ ≤ LinearMap.range φ := by
    rintro _ ⟨c, rfl⟩
    have isPreconnectedInProof_12 : T (w c) ∈ R := by
      rw [placeCondition_2, hT]
      exact (ZpowLeOneIffRightOfLtOneImpCongrTheory.isIntegralIff_8 hL hC hP hm hD hr hk P.natDegree M c.2).1
    obtain ⟨c', hc'⟩ := hS _ isPreconnectedInProof_12
    refine ⟨c', ?_⟩
    simp only [φ, ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    exact ((Submodule.Quotient.eq N).2 hc').symm
  have heq : LinearMap.range ψ = LinearMap.range φ :=
    Submodule.eq_of_le_of_finrank_eq hle hrank
  obtain ⟨c0, hc0⟩ := hS x hx
  have hx' : N.mkQ x ∈ LinearMap.range ψ := by
    rw [heq]
    refine ⟨c0, ?_⟩
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    exact ((Submodule.Quotient.eq N).2 hc0).symm
  obtain ⟨c, hc⟩ := hx'
  simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply] at hc
  have hdiff : x - T (w c) ∈ N := by
    have := (Submodule.Quotient.eq N).1 hc
    rw [← neg_sub]
    exact N.neg_mem this
  rw [bMembership_4] at hdiff
  obtain ⟨A, hA⟩ := aevalEqEval_59 hP hm hdiff
  rw [mul_div_cancel₀ _ hValueNonneg] at hA
  refine ⟨A, fun j i => if h : j < P.natDegree ∧ i < 2 * P.discr.natDegree then
    (c.1 : Fin P.natDegree × Fin (2 * P.discr.natDegree) → F) (⟨j, h.1⟩, ⟨i, h.2⟩) else 0, ?_⟩
  rw [← hA, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_right_inj]
  have hPointSubmoduleBound : T (w c) = ∑ p, algebraMap F K (c.1 p) * aevalDerivative_2 D t r P.natDegree M (v p) := by
    rw [show w c = ∑ p, c.1 p • v p by simp [w, Fintype.linearCombination_apply], map_sum]
    simp only [map_smul]
    simp only [hT, Algebra.smul_def]
  rw [hPointSubmoduleBound, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [v, j.2, i.2]

end Corollaries.Curves
