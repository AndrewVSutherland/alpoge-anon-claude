import P.DiophantineApplications.PolynomialValueRadicals.Count

noncomputable section

namespace Arithmetic.LevelSeven.Field

open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.ExplicitInequalitiesImpl IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers

namespace localInProof_3

theorem monomialEqPow {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    monomial m a = C a * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]

theorem finsuppEqAdd_3 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

def aevalMemSubmodule_2 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![1, Polynomial.X] (homogeneousComponent Q.totalDegree Q)

def mvPolynomialPolynomial_3 {k : Type} [Field k] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  aeval ![Polynomial.X, Polynomial.X * Polynomial.C Polynomial.X]

theorem aevalEqPolynomial_16 {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    aeval ![1, Polynomial.X] (monomial m a) = Polynomial.C a * Polynomial.X ^ m 1 := by
  rw [monomialEqPow]
  simp [Polynomial.algebraMap_eq]

theorem coeffEqAeval_11 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) (d : ℕ) :
    (mvPolynomialPolynomial_3 Q).coeff d = aeval ![1, Polynomial.X] (homogeneousComponent d Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a (finsuppEqAdd_3 m))]
    have e : mvPolynomialPolynomial_3 (monomial m a) =
        Polynomial.C (Polynomial.C a * Polynomial.X ^ m 1) * Polynomial.X ^ (m 0 + m 1) := by
      rw [monomialEqPow]
      simp [mvPolynomialPolynomial_3, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [aevalEqPolynomial_16]
    · simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]

theorem coeffIdentity_73 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    aevalMemSubmodule_2 Q = (mvPolynomialPolynomial_3 Q).coeff Q.totalDegree := (coeffEqAeval_11 Q _).symm

theorem natDegreeLeTotalDegree_8 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (mvPolynomialPolynomial_3 Q).natDegree ≤ Q.totalDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [coeffEqAeval_11, homogeneousComponent_eq_zero _ _ hN, map_zero]

theorem aevalLeN {k : Type} [Field k] (R : MvPolynomial (Fin 2) k) (N : ℕ)
    (h : ∀ m ∈ R.support, m 1 ≤ N) :
    (aeval ![(1 : Polynomial k), Polynomial.X] R).natDegree ≤ N := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aevalEqPolynomial_16]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h m hm)

theorem natDegreeLeTotalDegree_10 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (aevalMemSubmodule_2 Q).natDegree ≤ Q.totalDegree := by
  refine aevalLeN _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · rw [finsuppEqAdd_3] at h
    omega
  · exact absurd rfl hm

theorem natDegreeLeDegreeOf_2 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (aevalMemSubmodule_2 Q).natDegree ≤ degreeOf 1 Q := by
  refine aevalLeN _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · exact monomial_le_degreeOf 1 (mem_support_iff.2 hm)
  · exact absurd rfl hm

theorem natDegreeEqTotalDegree {k : Type} [Field k] (Φ G : MvPolynomial (Fin 2) k) (hΦ : Φ ≠ 0) (hG : G ≠ 0)
    (hn : (aevalMemSubmodule_2 (Φ * G)).natDegree = (Φ * G).totalDegree) :
    (aevalMemSubmodule_2 Φ).natDegree = Φ.totalDegree ∧ aevalMemSubmodule_2 Φ ∣ aevalMemSubmodule_2 (Φ * G) := by
  have hd := totalDegree_mul_of_isDomain hΦ hG
  have h1 := natDegreeLeTotalDegree_10 Φ
  have h2 := natDegreeLeTotalDegree_10 G
  by_cases h0 : aevalMemSubmodule_2 (Φ * G) = 0
  · rw [h0, Polynomial.natDegree_zero] at hn
    exact ⟨by omega, h0 ▸ dvd_zero _⟩
  have hsP : (mvPolynomialPolynomial_3 (Φ * G)).natDegree = (Φ * G).totalDegree :=
    le_antisymm (natDegreeLeTotalDegree_8 _) (Polynomial.le_natDegree_of_ne_zero (by rw [← coeffIdentity_73]; exact h0))
  have hMapMulDistinct : mvPolynomialPolynomial_3 Φ ≠ 0 := fun h => h0 (by rw [coeffIdentity_73, map_mul, h, zero_mul, Polynomial.coeff_zero])
  have hsG : mvPolynomialPolynomial_3 G ≠ 0 := fun h => h0 (by rw [coeffIdentity_73, map_mul, h, mul_zero, Polynomial.coeff_zero])
  have hm := Polynomial.natDegree_mul hMapMulDistinct hsG
  rw [← map_mul, hsP, hd] at hm
  have h3 := natDegreeLeTotalDegree_8 Φ
  have h4 := natDegreeLeTotalDegree_8 G
  have hRootIffIdentity : (mvPolynomialPolynomial_3 Φ).natDegree = Φ.totalDegree := by omega
  have hGeq : (mvPolynomialPolynomial_3 G).natDegree = G.totalDegree := by omega
  have hConeEquivFrame : aevalMemSubmodule_2 Φ = (mvPolynomialPolynomial_3 Φ).leadingCoeff := by rw [coeffIdentity_73, Polynomial.leadingCoeff, hRootIffIdentity]
  have hDLeG : aevalMemSubmodule_2 G = (mvPolynomialPolynomial_3 G).leadingCoeff := by rw [coeffIdentity_73, Polynomial.leadingCoeff, hGeq]
  have ePImpl : aevalMemSubmodule_2 (Φ * G) = (mvPolynomialPolynomial_3 (Φ * G)).leadingCoeff := by
    rw [coeffIdentity_73, Polynomial.leadingCoeff, hsP]
  rw [map_mul, Polynomial.leadingCoeff_mul, ← hConeEquivFrame, ← hDLeG] at ePImpl
  have mvPowerSeriesConstantCoeff_4 : aevalMemSubmodule_2 Φ ≠ 0 := fun h => h0 (by rw [ePImpl, h, zero_mul])
  have hG0Impl : aevalMemSubmodule_2 G ≠ 0 := fun h => h0 (by rw [ePImpl, h, mul_zero])
  have hn' := Polynomial.natDegree_mul mvPowerSeriesConstantCoeff_4 hG0Impl
  rw [← ePImpl, hn, hd] at hn'
  exact ⟨by omega, ⟨aevalMemSubmodule_2 G, ePImpl⟩⟩

theorem totalDegreeLeCard {k : Type} [Field k] {r : ℕ} (Φ : Fin r → MvPolynomial (Fin 2) k)
    (h : ∀ j, Φ j ≠ 0) : (∏ j, Φ j).totalDegree = ∑ j, (Φ j).totalDegree := by
  have key : ∀ s : Finset (Fin r), (∏ j ∈ s, Φ j).totalDegree = ∑ j ∈ s, (Φ j).totalDegree := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j s hj ih
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        totalDegree_mul_of_isDomain (h j) (Finset.prod_ne_zero_iff.2 fun i _ => h i), ih]
  exact key _

theorem oneLeTotalDegree_2 {k : Type} [Field k] (Φ : MvPolynomial (Fin 2) k) (hΦ : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  push Not at h
  have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
  apply hΦ.not_isUnit
  rw [e]
  refine (isUnit_iff_ne_zero.2 fun h0 => hΦ.ne_zero ?_).map C
  rw [e, h0, map_zero]

section
variable (P : MvPolynomial (Fin 2) ℂ) [hP : Fact (Irreducible P)]

theorem idealSpan_35 : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).2
    (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP.out)

attribute [local instance] idealSpan_35

abbrev constantZeroImpl := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}
abbrev submoduleFrame := FractionRing (constantZeroImpl P)
abbrev ι : MvPolynomial (Fin 2) ℂ →+* submoduleFrame P :=
  (algebraMap (constantZeroImpl P) (submoduleFrame P)).comp (Ideal.Quotient.mk _)

theorem existsIsFractionRingDivSurjective_2 (g : submoduleFrame P) : ∃ p q, ι P q ≠ 0 ∧ g = ι P p / ι P q := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := constantZeroImpl P) g
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨p, q, ?_, rfl⟩
  show algebraMap (constantZeroImpl P) (submoduleFrame P) (Ideal.Quotient.mk _ q) ≠ 0
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

omit hP in
theorem iffIdealMemSpanSingleton_2 (p : MvPolynomial (Fin 2) ℂ) : ι P p = 0 ↔ P ∣ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  simp only [ι, RingHom.coe_comp, Function.comp_apply]
  exact (IsFractionRing.injective (constantZeroImpl P) (submoduleFrame P)).eq_iff' (map_zero _)

omit hP in
theorem algebraMapIdentity_414 (c : ℂ) : ι P (C c) = algebraMap ℂ (submoduleFrame P) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (constantZeroImpl P) (submoduleFrame P)]
  rfl

theorem intermediateFieldEqTop_4 : ℂ⟮ι P (X 0), ι P (X 1)⟯ = ⊤ := by
  have h : ∀ p, ι P p ∈ ℂ⟮ι P (X 0), ι P (X 1)⟯ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [algebraMapIdentity_414]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin ℂ _ ?_)
      fin_cases i <;> simp
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨p, q, -, rfl⟩ := existsIsFractionRingDivSurjective_2 P g
  exact div_mem (h p) (h q)

theorem finiteDimensionalSubmoduleFrame (ht : Transcendental ℂ (ι P (X 0))) : FiniteDimensional ℂ⟮ι P (X 0)⟯ (submoduleFrame P) := by
  set x := ι P (X 0) with hx
  set y := ι P (X 1) with hy
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ⟮x⟯ := aeval fun _ => AdjoinSimple.gen ℂ x
  have eqnCutSubIff : Transcendental ℂ (AdjoinSimple.gen ℂ x) := by
    rw [← transcendental_algebraMap_iff (algebraMap ℂ⟮x⟯ (submoduleFrame P)).injective,
      AdjoinSimple.algebraMap_gen]
    exact ht
  have hφ : Function.Injective φ :=
    (algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => AdjoinSimple.gen ℂ x)).2 eqnCutSubIff
  let hcoordEach : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] submoduleFrame P :=
    ((Polynomial.aeval y).restrictScalars ℂ).comp ((Polynomial.mapAlgHom φ).comp
      ((finSuccEquiv ℂ 1).toAlgHom.comp (rename σ)))
  have hF1Impl : (hcoordEach : MvPolynomial (Fin 2) ℂ →+* submoduleFrame P) = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [show (C a : MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl]
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact (algebraMapIdentity_414 P a).symm
    · intro i
      fin_cases i
      · simp only [hcoordEach, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 0 = Fin.succ (0 : Fin 1) := by decide
        erw [e, finSuccEquiv_X_succ]
        simp [φ]
        rfl
      · simp only [hcoordEach, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
        erw [e, finSuccEquiv_X_zero]
        simp
        rfl
  let Q : Polynomial ℂ⟮x⟯ := Polynomial.map φ.toRingHom (finSuccEquiv ℂ 1 (rename σ P))
  have hQ : Q ≠ 0 := by
    intro h0
    have hP0 : finSuccEquiv ℂ 1 (rename σ P) = 0 :=
      Polynomial.map_injective _ hφ (by rw [Polynomial.map_zero]; exact h0)
    have : P = 0 := rename_injective σ σ.injective
      ((finSuccEquiv ℂ 1).injective (by rw [hP0, map_zero, map_zero]))
    exact hP.out.ne_zero this
  have halg : IsAlgebraic ℂ⟮x⟯ y := by
    refine ⟨Q, hQ, ?_⟩
    have h1 : hcoordEach P = ι P P := by rw [← hF1Impl]; rfl
    have h2 : ι P P = 0 := (iffIdealMemSpanSingleton_2 P P).2 dvd_rfl
    rw [← h2, ← h1]
    rfl
  have htop : ℂ⟮x⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact intermediateFieldEqTop_4 P
  have hfin : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional halg.isIntegral
  rw [htop] at hfin
  exact (topEquiv (F := ℂ⟮x⟯) (E := submoduleFrame P)).toLinearEquiv.finiteDimensional

omit hP in
theorem aevalIdentity_529 (p : MvPolynomial (Fin 2) ℂ) : aeval ![ι P (X 0), ι P (X 1)] p = ι P p := by
  have : (aeval ![ι P (X 0), ι P (X 1)] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] submoduleFrame P).toRingHom = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [algebraMapIdentity_414]
    · intro i
      fin_cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →+* submoduleFrame P => φ p) this

theorem nontrivialTensorProduct (z : submoduleFrame P) (hz : IsAlgebraic ℂ z) : ∃ c : ℂ, algebraMap ℂ (submoduleFrame P) c = z := by
  have hi : IsIntegral ℂ z := hz.isIntegral
  have h1 : (minpoly ℂ z).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi))
  exact minpoly.natDegree_eq_one_iff.1 h1

theorem degreeOfEqZero_4 (p : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro m hm
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  have hsub : (p.coeff i • (X 0 : MvPolynomial (Fin 2) ℂ) ^ i).support ⊆
      {Finsupp.single 0 i} := by
    rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    exact support_monomial_subset
  rw [Finset.mem_singleton.1 (hsub hi), Finsupp.single_apply]
  simp

theorem transcendentalInProof_40 (hn : (aevalMemSubmodule_2 P).natDegree = P.totalDegree) (hpos : 1 ≤ P.totalDegree) :
    Transcendental ℂ (ι P (X 0)) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hp0
  have e0 := Polynomial.aeval_algHom_apply (aeval ![ι P (X 0), ι P (X 1)])
    (X 0 : MvPolynomial (Fin 2) ℂ) p
  simp only [aeval_X, Matrix.cons_val_zero] at e0
  rw [e0, aevalIdentity_529, iffIdealMemSpanSingleton_2] at hp
  obtain ⟨G, hG⟩ := hp
  have hQ : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p ≠ 0 :=
    fun h => hp0 ((transcendental_iff.1 (transcendental_X ℂ (0 : Fin 2))) p h)
  have hG0Impl : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hQ hG
  have hd := degreeOf_mul_eq (n := (1 : Fin 2)) hP.out.ne_zero hG0Impl
  rw [← hG, degreeOfEqZero_4] at hd
  have := natDegreeLeDegreeOf_2 P
  omega

end

theorem totalDegreeIdentity_16 {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} (Q : MvPolynomial (Fin 2) R)
    (hφ : Function.Injective φ) : (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ hφ]

theorem bindEqAlgebraMap_2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Q : MvPolynomial (Fin 2) R)
    (d : ℕ) : homogeneousComponent d (map φ Q) = map φ (homogeneousComponent d Q) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem castRingHomEqTop (Ψ : MvPolynomial (Fin 2) ℤ) :
    aevalMemSubmodule_2 (map (Int.castRingHom ℂ) Ψ) = (top Ψ).map (algebraMap ℚ ℂ) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [aevalMemSubmodule_2, totalDegreeIdentity_16 _ hinj, bindEqAlgebraMap_2, top]
  set hcoordEach : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ := (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp
    (aeval ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom with hF1Impl
  set NumberFieldLamCondition : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ :=
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]).toRingHom.comp (map (Int.castRingHom ℂ)) with hMap_2
  have h : hcoordEach = NumberFieldLamCondition := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int (hcoordEach.comp C) (NumberFieldLamCondition.comp C)) a
    · intro i
      fin_cases i <;> simp [hcoordEach, NumberFieldLamCondition]
  exact (congrArg (fun g => g (homogeneousComponent Ψ.totalDegree Ψ)) h).symm

def mvPolynomialInProof_127 (K : Type) [Field K] (a b c : ℤ) : MvPolynomial (Fin 2) K :=
  C (a : K) + C (b : K) * X 0 + C (c : K) * X 1

theorem mvPolynomialLeOne_56 {K : Type} [Field K] (a b c : ℤ) : (mvPolynomialInProof_127 K a b c).totalDegree ≤ 1 := by
  unfold mvPolynomialInProof_127
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_C _).le.trans zero_le_one
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem bIdentity_33 {K : Type} [Field K] [CharZero K] (a b c : ℤ) (r : K) (h : mvPolynomialInProof_127 K a b c = C r) :
    b = 0 ∧ c = 0 := by
  have e1 := congrArg (eval ![(0 : K), 0]) h
  have e2 := congrArg (eval ![(1 : K), 0]) h
  have e3Impl := congrArg (eval ![(0 : K), 1]) h
  simp only [mvPolynomialInProof_127, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero] at e1 e2 e3Impl
  constructor
  · exact_mod_cast (show (b : K) = 0 by linear_combination e2 - e1)
  · exact_mod_cast (show (c : K) = 0 by linear_combination e3Impl - e1)

theorem aevalEqAdd {F : Type} [Field F] [CharZero F] (x y : F) (a b c : ℤ) :
    aeval ![x, y] (mvPolynomialInProof_127 ℚ a b c) = (a : F) + b * x + c * y := by
  simp [mvPolynomialInProof_127]

theorem algebraMapEqMvPolynomial_6 (a b c : ℤ) : map (algebraMap ℚ ℂ) (mvPolynomialInProof_127 ℚ a b c) = mvPolynomialInProof_127 ℂ a b c := by
  simp [mvPolynomialInProof_127]

theorem algebraMapEqCastRingHom (Ψ : MvPolynomial (Fin 2) ℤ) :
    map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) Ψ) = map (Int.castRingHom ℂ) Ψ := by
  rw [MvPolynomial.map_map]
  congr 1

theorem aevalIdentity_31 (R : MvPolynomial (Fin 2) ℚ) (u v : Polynomial ℚ) :
    aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)] (map (algebraMap ℚ ℂ) R) =
      (aeval ![u, v] R).map (algebraMap ℚ ℂ) := by
  set hcoordEach : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]).toRingHom.comp
      (map (algebraMap ℚ ℂ)) with hF1Impl
  set NumberFieldLamCondition : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp (aeval ![u, v]).toRingHom with hMap_2
  have h : hcoordEach = NumberFieldLamCondition := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_rat (hcoordEach.comp C) (NumberFieldLamCondition.comp C)) r
    · intro i
      fin_cases i <;> simp [hcoordEach, NumberFieldLamCondition]
  exact congrArg (fun g => g R) h

theorem subDvdIoi {K : Type} [Field K] (ℓ P : MvPolynomial (Fin 2) K) (u v : Polynomial K)
    (j : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K) (h0 : ℓ ∣ X 0 - j u) (h1 : ℓ ∣ X 1 - j v)
    (hP : aeval ![u, v] P = 0) : ℓ ∣ P := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have key : (Ideal.Quotient.mkₐ K (Ideal.span {ℓ})) =
      ((Ideal.Quotient.mkₐ K (Ideal.span {ℓ})).comp j).comp (aeval ![u, v]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h0
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h1
  have := congrArg (fun φ => φ P) key
  simp only [AlgHom.comp_apply, hP, map_zero, Ideal.Quotient.mkₐ_eq_mk] at this
  exact this

theorem aevalIff_4 (a b c : ℤ) (hbc : ¬ (b = 0 ∧ c = 0)) :
    ∃ (u v : Polynomial ℚ) (j : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ),
      mvPolynomialInProof_127 ℚ a b c ∣ X 0 - j u ∧ mvPolynomialInProof_127 ℚ a b c ∣ X 1 - j v ∧ aeval ![u, v] (mvPolynomialInProof_127 ℚ a b c) = 0 := by
  by_cases hc : c = 0
  · subst hc
    have hb : b ≠ 0 := fun h => hbc ⟨h, rfl⟩
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have e1 : C (b : ℚ) * C (b : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    have e2 : Polynomial.C (b : ℚ) * Polynomial.C (b : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    refine ⟨Polynomial.C (-(a : ℚ) / b), Polynomial.X, Polynomial.aeval (X 1), ⟨C (b : ℚ)⁻¹, ?_⟩,
      ⟨0, by simp⟩, ?_⟩
    · simp only [mvPolynomialInProof_127, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_mul,
        map_neg, Int.cast_zero, map_zero, zero_mul, add_zero]
      linear_combination (-(X 0 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [mvPolynomialInProof_127, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Polynomial.algebraMap_eq, div_eq_mul_inv, Int.cast_zero, map_zero, zero_mul, add_zero,
        map_neg]
      linear_combination (-(Polynomial.C (a : ℚ))) * e2
  · have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    have e1 : C (c : ℚ) * C (c : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    have e2 : Polynomial.C (c : ℚ) * Polynomial.C (c : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    refine ⟨Polynomial.X, Polynomial.C (-(a : ℚ) / c) + Polynomial.C (-(b : ℚ) / c) * Polynomial.X,
      Polynomial.aeval (X 0), ⟨0, by simp⟩, ⟨C (c : ℚ)⁻¹, ?_⟩, ?_⟩
    · simp only [mvPolynomialInProof_127, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(X 1 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [mvPolynomialInProof_127, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Polynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X)) * e2

theorem mvPolynomialDivisibility_2 {F : Type} [Field F] [CharZero F] (Ψ : MvPolynomial (Fin 2) ℤ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) Ψ)) (x y : F) (hptImpl : aeval ![x, y] Ψ = 0)
    (Φ : MvPolynomial (Fin 2) ℂ) (hΦ : ¬ IsUnit Φ) (hdvd : Φ ∣ map (Int.castRingHom ℂ) Ψ)
    (a b c : ℤ) (hvImpl : (a : F) + b * x + c * y ≠ 0) : ¬ Φ ∣ mvPolynomialInProof_127 ℂ a b c := by
  intro hl
  by_cases hbc : b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hbc
    have ha : (a : ℂ) ≠ 0 := by
      intro h
      apply hvImpl
      have : a = 0 := by exact_mod_cast h
      simp [this]
    apply hΦ
    refine isUnit_of_dvd_unit hl ?_
    have e : mvPolynomialInProof_127 ℂ a 0 0 = C (a : ℂ) := by simp [mvPolynomialInProof_127]
    rw [e]
    exact (isUnit_iff_ne_zero.2 ha).map C
  have hAlgebraMapNeZero : mvPolynomialInProof_127 ℂ a b c ≠ 0 := fun h0 => hbc (bIdentity_33 (K := ℂ) a b c 0 (by rw [h0, map_zero]))
  obtain ⟨G', hG'⟩ := hl
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by rintro rfl; rw [zero_mul] at hG'; exact hAlgebraMapNeZero hG'
  have hMulZeroDistinct : G' ≠ 0 := by rintro rfl; rw [mul_zero] at hG'; exact hAlgebraMapNeZero hG'
  have hd := totalDegree_mul_of_isDomain mvPowerSeriesConstantCoeff_4 hMulZeroDistinct
  rw [← hG'] at hd
  have hd1Impl := mvPolynomialLeOne_56 (K := ℂ) a b c
  have hpos : 1 ≤ Φ.totalDegree := by
    by_contra h
    push Not at h
    have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
    apply hΦ
    rw [e]
    refine (isUnit_iff_ne_zero.2 fun h0 => mvPowerSeriesConstantCoeff_4 ?_).map C
    rw [e, h0, map_zero]
  obtain ⟨g, differentiableAtInProof_33⟩ : ∃ g, G' = C g := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  have hg : g ≠ 0 := by rintro rfl; apply hMulZeroDistinct; rw [differentiableAtInProof_33, map_zero]
  have hValueNonneg_30 : mvPolynomialInProof_127 ℂ a b c ∣ map (Int.castRingHom ℂ) Ψ := by
    refine dvd_trans ⟨C g⁻¹, ?_⟩ hdvd
    rw [hG', differentiableAtInProof_33, mul_assoc, ← map_mul, mul_inv_cancel₀ hg, map_one, mul_one]
  obtain ⟨u, v, j, h0, h1, hℓ⟩ := aevalIff_4 a b c hbc
  have hρ : aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]
      (map (Int.castRingHom ℂ) Ψ) = 0 := by
    obtain ⟨H, hH⟩ := hValueNonneg_30
    rw [hH, map_mul, ← algebraMapEqMvPolynomial_6, aevalIdentity_31, hℓ, Polynomial.map_zero, zero_mul]
  rw [← algebraMapEqCastRingHom, aevalIdentity_31] at hρ
  have hLamBound_4 : aeval ![u, v] (map (Int.castRingHom ℚ) Ψ) = 0 :=
    Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by rw [hρ, Polynomial.map_zero])
  obtain ⟨H, hH⟩ := subDvdIoi _ _ u v j h0 h1 hLamBound_4
  rcases hirr.isUnit_or_isUnit hH with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    exact hbc (bIdentity_33 a b c r hr)
  · obtain ⟨r, hr0, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    apply hvImpl
    have e := congrArg (aeval ![x, y]) hH
    rw [← algebraMap_int_eq, aeval_map_algebraMap, hptImpl, map_mul, hr, aeval_C, aevalEqAdd] at e
    have hr' : algebraMap ℚ F r ≠ 0 := (map_ne_zero _).2 hr0.ne_zero
    exact (mul_eq_zero.1 e.symm).resolve_right hr'

theorem elimCondition_13 {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ G P : MvPolynomial (Fin 2) ℂ}
    (h : ElimCondition_2 c f P) (hP : Φ * G = P) : ElimCondition_2 c f Φ := by
  intro x y h0 h1
  subst hP
  apply h x y (by rw [map_mul, h0, zero_mul])
  rcases h1 with h1 | h1
  · left
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h0, h1]
    ring
  · exact Or.inr h1

theorem prodEqIrreducible {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (P : R)
    (h0 : P ≠ 0) (h1 : ¬ IsUnit P) : ∃ l : List R, l.prod = P ∧ ∀ q ∈ l, Irreducible q := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h0
  have hNeInProof : UniqueFactorizationMonoid.factors P ≠ 0 := by
    intro h
    apply h1
    rw [h, Multiset.prod_zero, one_mul] at hu
    rw [← hu]
    exact u.isUnit
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hNeInProof
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have hirr : ∀ q ∈ UniqueFactorizationMonoid.factors P, Irreducible q :=
    fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨(a * u) :: t.toList, ?_, ?_⟩
  · rw [List.prod_cons, Multiset.prod_toList, ← hu, ht, Multiset.prod_cons]
    ring
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Associated.irreducible ⟨u, rfl⟩ (hirr a ha)
    · exact hirr q (by rw [ht]; exact Multiset.mem_cons_of_mem (Multiset.mem_toList.1 hq))

attribute [local instance] idealSpan_35

theorem existsIrreducibleNeZero {F : Type} [Field F] [NumberField F] {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    {c : Fin 4 → Fin 3 → ℤ} {s : Fin 4 → F} {b x y : F} (hF : Frame n Ψ c s b x y)
    {f : Polynomial ℤ} (hf : MatrixDerivationCondition n f) (hcov : ElimCondition_2 c f (map (Int.castRingHom ℂ) Ψ))
    (hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0) {Φ G : MvPolynomial (Fin 2) ℂ} (hΦ : Irreducible Φ)
    (hG : Φ * G = map (Int.castRingHom ℂ) Ψ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), CardSubmoduleCondition_3 n c f Φ L x y := by
  have : Fact (Irreducible Φ) := ⟨hΦ⟩
  have mvPowerSeriesConstantCoeff_4 := hΦ.ne_zero
  have hG0Impl : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hP0 hG.symm
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hnPImpl : (aevalMemSubmodule_2 (Φ * G)).natDegree = (Φ * G).totalDegree := by
    rw [hG, castRingHomEqTop, Polynomial.natDegree_map, totalDegreeIdentity_16 _ hinj]
    exact hF.inf.1
  obtain ⟨hMulIdentity_40, hdvd⟩ := natDegreeEqTotalDegree Φ G mvPowerSeriesConstantCoeff_4 hG0Impl hnPImpl
  rw [hG, castRingHomEqTop] at hdvd
  have hpos := oneLeTotalDegree_2 Φ hΦ
  have hTotalDegreeEqBy_12 : Φ.totalDegree ≤ n := by
    have h1 := totalDegree_mul_of_isDomain mvPowerSeriesConstantCoeff_4 hG0Impl
    rw [hG, totalDegreeIdentity_16 _ hinj] at h1
    have h2 := hF.size.1.1
    omega
  have htrImpl := transcendentalInProof_40 Φ hMulIdentity_40 hpos
  refine ⟨submoduleFrame Φ, inferInstance, inferInstance, ι Φ (X 0), ι Φ (X 1),
    ⟨⟨hΦ, hTotalDegreeEqBy_12⟩, ?_, hF.gEqInl, ⟨hf, elimCondition_13 hcov hG⟩, ?_⟩⟩
  · intro t ht
    rw [ht]
    refine ⟨hMulIdentity_40, (hF.inf.2.1.map (f := algebraMap ℚ ℂ)).of_dvd hdvd, fun i => ?_⟩
    have h3 := (hF.inf.2.2 i).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    rw [Polynomial.coe_mapRingHom] at h3
    have h4 := h3.of_isCoprime_of_dvd_left hdvd
    convert h4 using 2 <;> simp [natDegreeNeEval, aevalMemSubmodule_2]
  · have hι : ∀ a b' c' : ℤ, ι Φ (mvPolynomialInProof_127 ℂ a b' c') =
        (a : submoduleFrame Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) := by
      intro a b' c'
      simp [mvPolynomialInProof_127]
    have hvImpl : ∀ a b' c' : ℤ, (a : F) + b' * x + c' * y ≠ 0 →
        (a : submoduleFrame Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) ≠ 0 := by
      intro a b' c' h h0
      rw [← hι, iffIdealMemSpanSingleton_2] at h0
      exact mvPolynomialDivisibility_2 Ψ hF.vanishingIdealEqIdeal x y hF.point.2.2 Φ hΦ.not_isUnit ⟨G, hG.symm⟩ a b' c' h h0
    refine ⟨⟨⟨_, htrImpl, finiteDimensionalSubmoduleFrame Φ htrImpl⟩, nontrivialTensorProduct Φ⟩, htrImpl, intermediateFieldEqTop_4 Φ,
      by rw [aevalIdentity_529, (iffIdealMemSpanSingleton_2 Φ Φ).2 dvd_rfl], ?_, fun i => ?_, fun i j hij => ?_⟩
    · have e : ∀ j, (∑ i, (c i j : submoduleFrame Φ)) = 0 := fun j => by
        rw [← Int.cast_sum, hF.sum j, Int.cast_zero]
      simp only [natDegreeNeEval, Finset.sum_add_distrib, ← Finset.sum_mul, e, zero_mul, add_zero]
    · refine hvImpl _ _ _ fun h => hF.point.1.2.1 i ?_
      rw [hF.point.2.1 i]
      simp only [natDegreeNeEval, mul_one]
      rw [h, mul_zero]
    · have h4 := hvImpl (c i 0 + c j 0) (c i 1 + c j 1) (c i 2 + c j 2) (fun h => by
        apply hF.point.1.2.2 i j hij
        rw [hF.point.2.1 i, hF.point.2.1 j]
        simp only [natDegreeNeEval]
        push_cast at h
        linear_combination b * h)
      intro h5
      apply h4
      simp only [natDegreeNeEval] at h5
      push_cast
      linear_combination h5

end localInProof_3

theorem localInProof_3 : ArithmeticCondition := by
  intro F _ _ n Ψ c s b x y hF f hf hcov
  have hInjectiveIdentity_8 : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hXIdentity_4 : Ψ ≠ 0 := by
    rintro rfl
    exact hF.vanishingIdealEqIdeal.ne_zero (map_zero _)
  have hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h
    exact hXIdentity_4 (map_injective _ hInjectiveIdentity_8 (by rw [h, map_zero]))
  have hCastRingHomEqTotalDegree : (map (Int.castRingHom ℂ) Ψ).totalDegree = Ψ.totalDegree :=
    localInProof_3.totalDegreeIdentity_16 _ hInjectiveIdentity_8
  have hpos : 1 ≤ Ψ.totalDegree := by
    have := localInProof_3.oneLeTotalDegree_2 _ hF.vanishingIdealEqIdeal
    rwa [localInProof_3.totalDegreeIdentity_16 _ Int.cast_injective] at this
  have hIsUnitEqBy_24 : ¬ IsUnit (map (Int.castRingHom ℂ) Ψ) := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have : (map (Int.castRingHom ℂ) Ψ).totalDegree = 0 := by rw [hr, totalDegree_C]
    omega
  obtain ⟨l, hLocal_3, hLocal_2⟩ := localInProof_3.prodEqIrreducible _ hP0 hIsUnitEqBy_24
  have hprodImpl : ∏ j : Fin l.length, l.get j = map (Int.castRingHom ℂ) Ψ := by
    rw [← Fin.prod_ofFn, List.ofFn_get, hLocal_3]
  have hmem : ∀ j : Fin l.length, Irreducible (l.get j) := fun j => hLocal_2 _ (List.get_mem l j)
  refine ⟨l.length, ?_, fun j => l.get j, hprodImpl, fun j => ?_⟩
  · have hsum := localInProof_3.totalDegreeLeCard (fun j => l.get j) fun j => (hmem j).ne_zero
    rw [hprodImpl, hCastRingHomEqTotalDegree] at hsum
    calc l.length = ∑ _j : Fin l.length, 1 := by simp
      _ ≤ ∑ j : Fin l.length, (l.get j).totalDegree :=
        Finset.sum_le_sum fun j _ => localInProof_3.oneLeTotalDegree_2 _ (hmem j)
      _ = Ψ.totalDegree := hsum.symm
      _ ≤ n := hF.size.1.1
  · obtain ⟨G, hG⟩ := Finset.dvd_prod_of_mem (fun j => l.get j) (Finset.mem_univ j)
    rw [hprodImpl] at hG
    exact localInProof_3.existsIrreducibleNeZero hF hf hcov hP0 (hmem j) hG.symm

end Arithmetic.LevelSeven.Field
