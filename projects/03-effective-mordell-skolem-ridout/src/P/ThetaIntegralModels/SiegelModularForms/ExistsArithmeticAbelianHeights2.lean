module
public import P.ThetaIntegralModels.SiegelModularForms.MvPolynomialIdentity2
public import P.ThetaIntegralModels.SiegelModularForms.IntermediateFieldAdjoin
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private def submoduleSubalgebraOpens_3 (g M D : ℕ) : Submodule ℂ (subalgebraOpens g) :=
  Submodule.span ℂ {F | F ∈ subalgebraSubalgebraOpens g M ∧ ∃ e < D, MatrixOpensCondition e F}

private theorem submoduleSpanMonoLe_7 {M A B : ℕ} (h : A ≤ B) : submoduleSubalgebraOpens_3 g M A ≤ submoduleSubalgebraOpens_3 g M B :=
  Submodule.span_mono fun _ ⟨hF, e, he, hd⟩ => ⟨hF, e, he.trans_le h, hd⟩

private theorem fMembership_33 {M D e : ℕ} {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M)
    (hd : MatrixOpensCondition e F) (he : e < D) : F ∈ submoduleSubalgebraOpens_3 g M D :=
  Submodule.subset_span ⟨hF, e, he, hd⟩

private theorem botIdentity_44 (g M : ℕ) : submoduleSubalgebraOpens_3 g M 0 = ⊥ := by
  rw [submoduleSubalgebraOpens_3, Submodule.span_eq_bot]
  rintro _ ⟨_, e, he, _⟩
  exact absurd he (Nat.not_lt_zero e)

private theorem addIdentity_1231 (g M D : ℕ) : submoduleSubalgebraOpens_3 g M (D + 1) = submoduleSubalgebraOpens_3 g M D ⊔ submoduleSubalgebraOpens g M D := by
  rw [submoduleSubalgebraOpens_3, submoduleSubalgebraOpens_3, submoduleSubalgebraOpens, ← Submodule.span_union]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hF, e, he, hd⟩
    rcases Nat.lt_add_one_iff_lt_or_eq.1 he with he | rfl
    · exact Or.inl ⟨hF, e, he, hd⟩
    · exact Or.inr ⟨hF, hd⟩
  · rintro (⟨hF, e, he, hd⟩ | ⟨hF, hd⟩)
    · exact ⟨hF, e, he.trans (Nat.lt_add_one D), hd⟩
    · exact ⟨hF, D, Nat.lt_add_one D, hd⟩

private theorem finiteDimensionalLePow_3 {M C n : ℕ} (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleSubalgebraOpens g M d) ∧
      Module.finrank ℂ (submoduleSubalgebraOpens g M d) ≤ C * (d + 1) ^ n) (D : ℕ) :
    FiniteDimensional ℂ (submoduleSubalgebraOpens_3 g M D) ∧ Module.finrank ℂ (submoduleSubalgebraOpens_3 g M D) ≤ D * (C * D ^ n) := by
  induction D with
  | zero =>
    rw [botIdentity_44]
    exact ⟨inferInstance, by simp⟩
  | succ D ih =>
    obtain ⟨hfin, hle⟩ := ih
    obtain ⟨hfin', hle'⟩ := hC D
    rw [addIdentity_1231]
    refine ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_⟩
    have hp : D ^ n ≤ (D + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ D) n
    calc Module.finrank ℂ (submoduleSubalgebraOpens_3 g M D) + Module.finrank ℂ (submoduleSubalgebraOpens g M D)
        ≤ D * (C * D ^ n) + C * (D + 1) ^ n := add_le_add hle hle'
      _ ≤ D * (C * (D + 1) ^ n) + C * (D + 1) ^ n := by gcongr
      _ = (D + 1) * (C * (D + 1) ^ n) := by ring

private theorem mulMemAdd_32 {M A B : ℕ} {F G : subalgebraOpens g} (hF : F ∈ submoduleSubalgebraOpens_3 g M A)
    (hG : G ∈ submoduleSubalgebraOpens_3 g M B) : F * G ∈ submoduleSubalgebraOpens_3 g M (A + B) := by
  have h : submoduleSubalgebraOpens_3 g M A * submoduleSubalgebraOpens_3 g M B ≤ submoduleSubalgebraOpens_3 g M (A + B) := by
    rw [submoduleSubalgebraOpens_3, submoduleSubalgebraOpens_3, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨F, ⟨hF, e, he, hd⟩, G, ⟨hG, e', heImpl, hd'⟩, rfl⟩
    exact fMembership_33 (mul_mem hF hG) (hd.mul hd') (by omega)
  exact h (Submodule.mul_mem_mul hF hG)

private theorem subalgebraOpensMembership_6 (g M : ℕ) : (1 : subalgebraOpens g) ∈ submoduleSubalgebraOpens_3 g M 1 :=
  fMembership_33 (one_mem _) (by simpa using algebraMapSubalgebraOpens_2 (g := g) 1) Nat.zero_lt_one

private theorem powMemAdd_12 {M D : ℕ} {F : subalgebraOpens g} (hF : F ∈ submoduleSubalgebraOpens_3 g M D) (a : ℕ) :
    F ^ a ∈ submoduleSubalgebraOpens_3 g M (D * a + 1) := by
  induction a with
  | zero => simpa using subalgebraOpensMembership_6 g M
  | succ a ih =>
    rw [pow_succ]
    have h := mulMemAdd_32 ih hF
    rwa [show D * a + 1 + D = D * (a + 1) + 1 by ring] at h

private theorem fMembership_63 {M : ℕ} {F : subalgebraOpens g} (hF : F ∈ subalgebraInProof_40 g M) :
    ∃ D, F ∈ submoduleSubalgebraOpens_3 g M D := by
  rw [subalgebraInProof_40] at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨D, G, hG, rfl⟩ := subalgebraAlgebraMapMem g M F hF
    exact ⟨D, Submodule.sum_mem _ fun d hd => fMembership_33 (hG d).1 (hG d).2 (Finset.mem_range.1 hd)⟩
  | algebraMap c =>
    refine ⟨1, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (subalgebraOpensMembership_6 g M)
  | add F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, add_mem (submoduleSpanMonoLe_7 (Nat.le_add_right A B) hA)
      (submoduleSpanMonoLe_7 (Nat.le_add_left B A) hB)⟩
  | mul F G _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨A + B, mulMemAdd_32 hA hB⟩

private theorem submoduleSumMemMem_4 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (i : arithmeticAbelianHeights_4 g) :
    N.natDegreeIdentity i ∈ submoduleSubalgebraOpens_3 g M 2 :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
    (fMembership_33 (expMembership_3 M a) (expInProof_23 M a) one_lt_two)

private theorem prodMemCard_7 {M : ℕ} (N : CoeffAlgebraicIndependentExpIhzData g M) (k : ℕ)
    (f : arithmeticAbelianHeights_4 g → Fin (k + 1)) :
    ∏ i, N.natDegreeIdentity i ^ (f i : ℕ) ∈ submoduleSubalgebraOpens_3 g M (Fintype.card (arithmeticAbelianHeights_4 g) * (2 * k + 1) + 1) := by
  classical
  have key : ∀ s : Finset (arithmeticAbelianHeights_4 g),
      ∏ i ∈ s, N.natDegreeIdentity i ^ (f i : ℕ) ∈ submoduleSubalgebraOpens_3 g M (s.card * (2 * k + 1) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using subalgebraOpensMembership_6 g M
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hpowImpl : N.natDegreeIdentity a ^ (f a : ℕ) ∈ submoduleSubalgebraOpens_3 g M (2 * k + 1) :=
        submoduleSpanMonoLe_7 (by have := (f a).is_lt; omega) (powMemAdd_12 (submoduleSumMemMem_4 N a) (f a))
      have h := mulMemAdd_32 hpowImpl ih
      refine submoduleSpanMonoLe_7 (le_of_eq ?_) h
      ring
  exact key Finset.univ

private theorem cardBound_142 {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleSubalgebraOpens g M d) ∧
      Module.finrank ℂ (submoduleSubalgebraOpens g M d) ≤ C * (d + 1) ^ Fintype.card (arithmeticAbelianHeights g))
    (N : CoeffAlgebraicIndependentExpIhzData g M) {ι : Type*} [Fintype ι] (y : ι → subalgebraOpens g)
    (hy : ∀ i, y i ∈ subalgebraInProof_40 g M)
    (hind : ∀ p : ι → MvPolynomial (arithmeticAbelianHeights_4 g) ℂ,
      ∑ i, MvPolynomial.aeval N.natDegreeIdentity (p i) * y i = 0 → ∀ i, p i = 0) :
    Fintype.card ι ≤ C * (2 * Fintype.card (arithmeticAbelianHeights_4 g) + 1) ^ Fintype.card (arithmeticAbelianHeights_4 g) := by
  classical
  choose D hD using fun i => fMembership_63 (hy i)
  set k := ∑ i, D i with hk
  set m := Fintype.card (arithmeticAbelianHeights_4 g) with hm
  set n := Fintype.card (arithmeticAbelianHeights g) with hn
  have hmn : m = n + 1 := by simp [hm, hn]
  set L := m * (2 * k + 1) + 1 + k with hL
  let v : (arithmeticAbelianHeights_4 g → Fin (k + 1)) × ι → subalgebraOpens g := fun p => (∏ i, N.natDegreeIdentity i ^ (p.1 i : ℕ)) * y p.2
  have hvImpl : ∀ p, v p ∈ submoduleSubalgebraOpens_3 g M L := fun p =>
    mulMemAdd_32 (prodMemCard_7 N k p.1)
      (submoduleSpanMonoLe_7 (Finset.single_le_sum (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ p.2)) (hD p.2))
  let e : (arithmeticAbelianHeights_4 g → Fin (k + 1)) → (arithmeticAbelianHeights_4 g →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have he : Function.Injective e := by
    intro f f' h
    funext i
    exact Fin.ext (by simpa [e] using DFunLike.congr_fun h i)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    let q : ι → MvPolynomial (arithmeticAbelianHeights_4 g) ℂ := fun i => ∑ f, MvPolynomial.monomial (e f) (c (f, i))
    have hq : ∑ i, MvPolynomial.aeval N.natDegreeIdentity (q i) * y i = 0 := by
      rw [← hc, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Algebra.smul_def,
        mul_assoc]
      simp [e, v]
    have h := congrArg (fun r : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ => r.coeff (e p.1)) (hind q hq p.2)
    simpa [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, he.eq_iff] using h
  obtain ⟨hfin, hle⟩ := finiteDimensionalLePow_3 hC L
  have hw : LinearIndependent ℂ (fun p => (⟨v p, hvImpl p⟩ : submoduleSubalgebraOpens_3 g M L)) :=
    LinearIndependent.of_comp (submoduleSubalgebraOpens_3 g M L).subtype hli
  have hcard := hw.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  have hPowBound_81 : L ≤ (2 * m + 1) * (k + 1) := by rw [hL]; nlinarith
  have h1 : (k + 1) ^ m * Fintype.card ι ≤ C * L ^ m := by
    calc (k + 1) ^ m * Fintype.card ι ≤ L * (C * L ^ n) := hcard.trans hle
      _ = C * L ^ m := by rw [hmn, pow_succ]; ring
  have h2 : C * L ^ m ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := by
    rw [mul_assoc, ← mul_pow]
    gcongr
  have hpos : 0 < (k + 1) ^ m := by positivity
  have h3 : (k + 1) ^ m * Fintype.card ι ≤ (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by
    calc (k + 1) ^ m * Fintype.card ι ≤ C * (2 * m + 1) ^ m * (k + 1) ^ m := h1.trans h2
      _ = (k + 1) ^ m * (C * (2 * m + 1) ^ m) := by ring
  exact Nat.le_of_mul_le_mul_left h3 hpos

universe u in
private theorem injectiveAlgebraMap_18 {P : Type*} {A : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [CharZero P] [CommRing A] [IsDomain A] [Algebra P A]
    (hinj : Function.Injective (algebraMap P A)) (hint : ∀ a : A, IsIntegral P a) (n : ℕ)
    (hcountImpl : ∀ (ι : Type u) [Fintype ι] (y : ι → A),
      (∀ p : ι → P, ∑ i, p i • y i = 0 → ∀ i, p i = 0) → Fintype.card ι ≤ n) :
    Module.Finite P A := by
  classical
  have hCoeffMemL : Function.Injective (algebraMap A (FractionRing A)) := IsFractionRing.injective A _
  have hPL : Function.Injective (algebraMap P (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq P A (FractionRing A)]
    exact hCoeffMemL.comp hinj
  have : FaithfulSMul P (FractionRing A) := (faithfulSMul_iff_algebraMap_injective _ _).2 hPL
  let _ : Algebra (FractionRing P) (FractionRing A) := FractionRing.liftAlgebra P _
  have : CharZero (FractionRing P) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective P (FractionRing P))
  have hfd : FiniteDimensional (FractionRing P) (FractionRing A) := by
    refine Module.rank_lt_aleph0_iff.1
      ((rank_le (n := n) fun s hs => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) s
    choose z hz using hb
    have hb0Impl : algebraMap A (FractionRing A) b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have hc := hcountImpl s (fun x => z x x.2) fun p hp x => ?_
    · simpa using hc
    apply IsFractionRing.injective P (FractionRing P)
    rw [map_zero]
    refine Fintype.linearIndependent_iff.1 hs (fun x => algebraMap P (FractionRing P) (p x)) ?_ x
    have h1 := congrArg (algebraMap A (FractionRing A)) hp
    rw [map_sum, map_zero] at h1
    apply mul_right_injective₀ hb0Impl
    simp only [mul_zero, Finset.mul_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Algebra.smul_def (p x), map_mul, hz x x.2, Algebra.smul_def (b : A) (x : FractionRing A),
      ← IsScalarTower.algebraMap_apply P A (FractionRing A),
      IsScalarTower.algebraMap_apply P (FractionRing P) (FractionRing A), Algebra.smul_def]
    ring
  have : Module.Finite P (integralClosure P (FractionRing A)) :=
    IsIntegralClosure.finite P (FractionRing P) (FractionRing A) (integralClosure P (FractionRing A))
  let ψ : A →ₗ[P] integralClosure P (FractionRing A) :=
    { toFun := fun a => ⟨algebraMap A (FractionRing A) a, (hint a).map (IsScalarTower.toAlgHom P A _)⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun r a => Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply P A (FractionRing A)]) }
  have hψ : Function.Injective ψ := fun a b hab => hCoeffMemL (congrArg Subtype.val hab)
  have : IsNoetherian P A := isNoetherian_of_ker_bot ψ (LinearMap.ker_eq_bot.2 hψ)
  exact Module.IsNoetherian.finite P A

private theorem finiteTypeSubalgebra_5 {M C : ℕ}
    (hC : ∀ d : ℕ, FiniteDimensional ℂ (submoduleSubalgebraOpens g M d) ∧
      Module.finrank ℂ (submoduleSubalgebraOpens g M d) ≤ C * (d + 1) ^ Fintype.card (arithmeticAbelianHeights g))
    (N : CoeffAlgebraicIndependentExpIhzData g M)
    (hν : ∀ y ∈ subalgebraInProof_40 g M, ∃ ν : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom y ν = 0) :
    Algebra.FiniteType ℂ (subalgebraInProof_40 g M) := by
  classical
  have hSubalgebraIdentity_59 : ∀ i, N.natDegreeIdentity i ∈ subalgebraInProof_40 g M := fun i =>
    Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (expMembership_3 M a)) _
  let φ : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ →ₐ[ℂ] subalgebraInProof_40 g M :=
    MvPolynomial.aeval fun i => (⟨N.natDegreeIdentity i, hSubalgebraIdentity_59 i⟩ : subalgebraInProof_40 g M)
  have hcomp : (subalgebraInProof_40 g M).val.comp φ = MvPolynomial.aeval N.natDegreeIdentity :=
    MvPolynomial.algHom_ext fun i => by simp [φ]
  have hSubalgebraOpensEqMvPolynomial : ∀ p, (φ p : subalgebraOpens g) = MvPolynomial.aeval N.natDegreeIdentity p := fun p =>
    congrArg (fun ψ : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ →ₐ[ℂ] subalgebraOpens g => ψ p) hcomp
  have hInjectiveEqHahnSeries : Function.Injective φ := by
    intro p q hpq
    have h := congrArg (fun a : subalgebraInProof_40 g M => (a : subalgebraOpens g)) hpq
    simp only [hSubalgebraOpensEqMvPolynomial] at h
    exact N.algebraicIndependent_3 h
  let _ : Algebra (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) (subalgebraInProof_40 g M) := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) (subalgebraInProof_40 g M) :=
    IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have hint : ∀ a : subalgebraInProof_40 g M, IsIntegral (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) a := by
    intro a
    obtain ⟨ν, hmonImpl, logHeightLeFinrank⟩ := hν a a.2
    refine ⟨ν, hmonImpl, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ ν (algebraMap (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) (subalgebraInProof_40 g M))
      (subalgebraInProof_40 g M).val.toRingHom a
    have hrh : (subalgebraInProof_40 g M).val.toRingHom.comp (algebraMap (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) (subalgebraInProof_40 g M)) =
        (MvPolynomial.aeval N.natDegreeIdentity).toRingHom :=
      RingHom.ext hSubalgebraOpensEqMvPolynomial
    change (subalgebraInProof_40 g M).val.toRingHom
      (Polynomial.eval₂ (algebraMap (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) (subalgebraInProof_40 g M)) a ν) = 0
    rw [h1, hrh]
    exact logHeightLeFinrank
  have : Module.Finite (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) (subalgebraInProof_40 g M) :=
    injectiveAlgebraMap_18 hInjectiveEqHahnSeries hint _ fun ι _ y hy => by
      refine cardBound_142 hC N (fun i => (y i : subalgebraOpens g)) (fun i => (y i).2) fun p hp => hy p ?_
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, MulMemClass.coe_mul]
      exact congrArg (· * (y i : subalgebraOpens g)) (hSubalgebraOpensEqMvPolynomial (p i))
  exact Algebra.FiniteType.trans (S := MvPolynomial (arithmeticAbelianHeights_4 g) ℂ) inferInstance inferInstance

theorem finiteTypeSubalgebra_2 {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) :
    Algebra.FiniteType ℂ (subalgebraInProof_40 g M) := by
  obtain ⟨N⟩ := expCard_3 hL
  obtain ⟨C, hC⟩ := finiteDimensionalLeCard_3 hL
  refine finiteTypeSubalgebra_5 hC N fun y hy => ?_
  obtain ⟨ν, δ, hmonImpl, -, logHeightLeFinrank, -⟩ := CoeffAlgebraicIndependentExpIhzData.mvPolynomialIdentity_127 hL N y hy
  exact ⟨ν, hmonImpl, logHeightLeFinrank⟩

theorem finiteTypeDivisibility (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Algebra.FiniteType ℂ (subalgebraInProof_40 g M) := by
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 => finiteTypeSubalgebra_2 (hOneBound_23 M hM hM0Impl h4)⟩

private abbrev subalgebraSubalgebraOpens_4 (g M : ℕ) : Subalgebra ℚ (subalgebraOpens g) :=
  Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))

private theorem isPrimitiveRoot_9 {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (expInProof_7 M) (8 * M ^ 2) := by
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) hN
  rw [expInProof_7]
  convert h using 3
  push_cast
  ring

private theorem adjoinMembership_24 {M : ℕ} (hM : 0 < M) (k : IntermediateField.adjoin ℚ {expInProof_7 M}) :
    (k : ℂ) ∈ Algebra.adjoin ℚ {expInProof_7 M} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((isPrimitiveRoot_9 hM).isIntegral (by positivity)).tower_top.isAlgebraic]
  exact k.2

private theorem algebraMapMemS_2 {M : ℕ} {S : Subalgebra ℚ (subalgebraOpens g)}
    (hS : algebraMap ℂ (subalgebraOpens g) (expInProof_7 M) ∈ S) {k : ℂ} (hk : k ∈ Algebra.adjoin ℚ {expInProof_7 M}) :
    algebraMap ℂ (subalgebraOpens g) k ∈ S := by
  induction hk using Algebra.adjoin_induction with
  | mem k hk => rwa [Set.mem_singleton_iff.1 hk]
  | algebraMap q =>
    rw [← IsScalarTower.algebraMap_apply]
    exact S.algebraMap_mem q
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

private theorem xMemSubmodule_9 {M : ℕ} (hM : 0 < M) {T : Set (subalgebraOpens g)} (hT : T ⊆ subalgebraSubalgebraOpens g M)
    {y : subalgebraOpens g} (hy : y ∈ subalgebraSubalgebraOpens g M) (hyT : y ∈ Submodule.span ℂ T) :
    y ∈ Submodule.span (IntermediateField.adjoin ℚ {expInProof_7 M}) T := by
  classical
  set K := IntermediateField.adjoin ℚ {expInProof_7 M}
  obtain ⟨b, hbT, hspanImpl, hli⟩ := exists_linearIndependent K T
  by_contra hnot
  rw [← hspanImpl] at hnot
  have hyb : y ∉ b := fun h => hnot (Submodule.subset_span h)
  have linearIndependentInProof_54 : LinearIndepOn K id (insert y b) := (linearIndepOn_id_insert hyb).2 ⟨hli, hnot⟩
  have hmem : ∀ x : (insert y b : Set (subalgebraOpens g)), (x : subalgebraOpens g) ∈ subalgebraSubalgebraOpens g M := by
    rintro ⟨x, hx | hx⟩
    · exact hx ▸ hy
    · exact hT (hbT hx)
  have hC : LinearIndepOn ℂ id (insert y b) := intermediateFieldAdjoin_7 hM _ _ hmem linearIndependentInProof_54
  refine ((linearIndepOn_id_insert hyb).1 hC).2 ((Submodule.span_le.2 fun x hx => ?_) hyT)
  have hx : x ∈ Submodule.span K b := hspanImpl ▸ Submodule.subset_span hx
  exact Submodule.span_le_restrictScalars K ℂ b hx

private theorem isIntegralInProof_166 {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {y : B} {m : ℕ}
    (c : ℕ → B) (hc : ∀ i, c i ∈ integralClosure R B) (hy : y ^ m = ∑ i ∈ Finset.range m, c i * y ^ i) :
    IsIntegral R y := by
  let c' : Fin m → integralClosure R B := fun j => -⟨c j, hc j⟩
  have hyA : IsIntegral (integralClosure R B) y := by
    refine ⟨Polynomial.X ^ m + ∑ j : Fin m, Polynomial.C (c' j) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c'), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    rw [hy, Finset.sum_range, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    change c j * y ^ (j : ℕ) + ((-⟨c j, hc j⟩ : integralClosure R B) : B) * y ^ (j : ℕ) = 0
    rw [NegMemClass.coe_neg, neg_mul, add_neg_cancel]
  exact isIntegral_trans y hyA

private theorem yMemIntegralClosure {M : ℕ} (hM : 0 < M) (N : CoeffAlgebraicIndependentExpIhzData g M)
    (hν : ∀ y ∈ subalgebraInProof_40 g M, ∃ ν : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom y ν = 0)
    {y : subalgebraOpens g} (hy : y ∈ subalgebraSubalgebraOpens g M) : y ∈ integralClosure (subalgebraSubalgebraOpens_4 g M) (subalgebraOpens g) := by
  classical
  obtain ⟨ν, hmonImpl, logHeightLeFinrank⟩ := hν y (Algebra.subset_adjoin hy)
  set m := ν.natDegree
  have hSubalgebraOpensIdentity : (subalgebraSubalgebraOpens_4 g M : Set (subalgebraOpens g)) ⊆ subalgebraSubalgebraOpens g M :=
    Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact expMembership_3 M a)
  have hform : ∀ p : MvPolynomial (arithmeticAbelianHeights_4 g) ℂ,
      MvPolynomial.aeval N.natDegreeIdentity p ∈ Submodule.span ℂ (subalgebraSubalgebraOpens_4 g M : Set (subalgebraOpens g)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span (one_mem _))
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      have hf : N.natDegreeIdentity i ∈ Submodule.span ℂ (subalgebraSubalgebraOpens_4 g M : Set (subalgebraOpens g)) :=
        Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Algebra.subset_adjoin ⟨a, rfl⟩))
      have h := Submodule.mul_mem_mul hp hf
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem ha hb
  let T : Set (subalgebraOpens g) := {z | ∃ r ∈ subalgebraSubalgebraOpens_4 g M, ∃ i < m, z = r * y ^ i}
  have hT : T ⊆ subalgebraSubalgebraOpens g M := by
    rintro _ ⟨r, hr, i, -, rfl⟩
    exact mul_mem (hSubalgebraOpensIdentity hr) (pow_mem hy i)
  have hSubmoduleSubfieldValuation : ∀ z ∈ Submodule.span ℂ (subalgebraSubalgebraOpens_4 g M : Set (subalgebraOpens g)), ∀ i < m,
      z * y ^ i ∈ Submodule.span ℂ T := by
    intro z hz i hi
    induction hz using Submodule.span_induction with
    | mem r hr => exact Submodule.subset_span ⟨r, hr, i, hi, rfl⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  have hyT : y ^ m ∈ Submodule.span ℂ T := by
    rw [hmonImpl.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at logHeightLeFinrank
    rw [eq_neg_of_add_eq_zero_left logHeightLeFinrank]
    refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact hSubmoduleSubfieldValuation _ (hform _) i (Finset.mem_range.1 hi)
  have hIsIntegralIdentity := xMemSubmodule_9 hM hT (pow_mem hy m) hyT
  have hRA : ∀ r ∈ subalgebraSubalgebraOpens_4 g M, r ∈ integralClosure (subalgebraSubalgebraOpens_4 g M) (subalgebraOpens g) :=
    fun r hr => isIntegral_algebraMap (x := (⟨r, hr⟩ : subalgebraSubalgebraOpens_4 g M))
  have hAlgebraMapEqBy_6 : algebraMap ℂ (subalgebraOpens g) (expInProof_7 M) ∈ integralClosure (subalgebraSubalgebraOpens_4 g M) (subalgebraOpens g) := by
    have h := ((isPrimitiveRoot_9 hM).isIntegral (by positivity)).map
      (algebraMap ℂ (subalgebraOpens g)).toIntAlgHom
    exact h.tower_top
  have hsum : ∀ z ∈ Submodule.span (IntermediateField.adjoin ℚ {expInProof_7 M}) T,
      ∃ c : ℕ → subalgebraOpens g, (∀ i, c i ∈ integralClosure (subalgebraSubalgebraOpens_4 g M) (subalgebraOpens g)) ∧
        z = ∑ i ∈ Finset.range m, c i * y ^ i := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, i, hi, rfl⟩ := hz
      refine ⟨fun j => if j = i then r else 0, fun j => ?_, ?_⟩
      · show (if j = i then r else 0) ∈ integralClosure (subalgebraSubalgebraOpens_4 g M) (subalgebraOpens g)
        split_ifs
        · exact hRA r hr
        · exact zero_mem _
      · simp [Finset.mem_range.2 hi]
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨c', hc', rfl⟩ := hb
      exact ⟨c + c', fun i => add_mem (hc i) (hc' i), by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul k a _ ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      have hk : algebraMap ℂ (subalgebraOpens g) (k : ℂ) ∈ integralClosure (subalgebraSubalgebraOpens_4 g M) (subalgebraOpens g) :=
        algebraMapMemS_2 (S := (integralClosure (subalgebraSubalgebraOpens_4 g M) (subalgebraOpens g)).restrictScalars ℚ) hAlgebraMapEqBy_6
          (adjoinMembership_24 hM k)
      refine ⟨fun i => algebraMap ℂ (subalgebraOpens g) (k : ℂ) * c i, fun i => mul_mem hk (hc i), ?_⟩
      change algebraMap ℂ (subalgebraOpens g) (k : ℂ) * _ = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  obtain ⟨c, hc, hcyImpl⟩ := hsum _ hIsIntegralIdentity
  exact isIntegralInProof_166 c hc hcyImpl

private theorem subalgebraOpensLeAdjoin {M : ℕ} (hM : 0 < M) (hfin : Algebra.FiniteType ℂ (subalgebraInProof_40 g M)) :
    ∃ G : Finset (subalgebraOpens g), (G : Set (subalgebraOpens g)) ⊆ subalgebraSubalgebraOpens g M ∧
      subalgebraSubalgebraOpens g M ≤ Algebra.adjoin ℚ (G : Set (subalgebraOpens g)) := by
  classical
  obtain ⟨t, ht⟩ := hfin.out
  have hspanImpl : ∀ a : subalgebraInProof_40 g M, ∃ T : Finset (subalgebraOpens g), (T : Set (subalgebraOpens g)) ⊆ subalgebraSubalgebraOpens g M ∧
      (a : subalgebraOpens g) ∈ Submodule.span ℂ (T : Set (subalgebraOpens g)) := by
    intro a
    have ha : (a : subalgebraOpens g) ∈ Algebra.adjoin ℂ (subalgebraSubalgebraOpens g M : Set (subalgebraOpens g)) := a.2
    have hclImpl : Submonoid.closure (subalgebraSubalgebraOpens g M : Set (subalgebraOpens g)) = (subalgebraSubalgebraOpens g M).toSubmonoid :=
      Submonoid.closure_eq (subalgebraSubalgebraOpens g M).toSubmonoid
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, hclImpl] at ha
    exact Submodule.mem_span_finite_of_mem_span ha
  choose T hT hEqInProof_37 using hspanImpl
  set S := t.biUnion T
  have hS : (S : Set (subalgebraOpens g)) ⊆ subalgebraSubalgebraOpens g M := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.1 hx
    exact hT a hxa
  have hCS : subalgebraInProof_40 g M ≤ Algebra.adjoin ℂ (S : Set (subalgebraOpens g)) := by
    intro y hy
    have hy' : (⟨y, hy⟩ : subalgebraInProof_40 g M) ∈ Algebra.adjoin ℂ (t : Set (subalgebraInProof_40 g M)) :=
      ht ▸ Algebra.mem_top
    have hmapImpl : y ∈ (Algebra.adjoin ℂ (t : Set (subalgebraInProof_40 g M))).map (subalgebraInProof_40 g M).val :=
      Subalgebra.mem_map.2 ⟨_, hy', rfl⟩
    rw [AlgHom.map_adjoin] at hmapImpl
    refine Algebra.adjoin_le ?_ hmapImpl
    rintro _ ⟨a, ha, rfl⟩
    exact (Submodule.span_le (p := Subalgebra.toSubmodule (Algebra.adjoin ℂ (S : Set (subalgebraOpens g))))).2
      (fun x hx => Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)) (hEqInProof_37 a)
  set ζ := algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)
  refine ⟨insert ζ S, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset (algebraMapMembership_5 M) hS
  have hSubmonoidBound : Submonoid.closure (S : Set (subalgebraOpens g)) ≤
      (Algebra.adjoin ℚ ((insert ζ S : Finset (subalgebraOpens g)) : Set (subalgebraOpens g))).toSubmonoid :=
    Submonoid.closure_le.2 fun x hx => Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
  have hζ : ζ ∈ Algebra.adjoin ℚ ((insert ζ S : Finset (subalgebraOpens g)) : Set (subalgebraOpens g)) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self ζ S))
  intro y hy
  have hyCImpl : y ∈ Algebra.adjoin ℂ (S : Set (subalgebraOpens g)) := hCS (Algebra.subset_adjoin hy)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hyCImpl
  obtain ⟨U, hUsubImpl, hyU⟩ := Submodule.mem_span_finite_of_mem_span hyCImpl
  have hUInclusion : (U : Set (subalgebraOpens g)) ⊆ subalgebraSubalgebraOpens g M := fun x hx =>
    (Submonoid.closure_le.2 hS : Submonoid.closure (S : Set (subalgebraOpens g)) ≤ (subalgebraSubalgebraOpens g M).toSubmonoid) (hUsubImpl hx)
  have hIsIntegralIdentity := xMemSubmodule_9 hM hUInclusion hy hyU
  clear hy hyCImpl hyU
  induction hIsIntegralIdentity using Submodule.span_induction with
  | mem x hx => exact hSubmonoidBound (hUsubImpl hx)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul k x _ hx =>
    change algebraMap ℂ (subalgebraOpens g) (k : ℂ) * x ∈ _
    exact mul_mem (algebraMapMemS_2 hζ (adjoinMembership_24 hM k)) hx

theorem aIdentityExpCard {g M : ℕ} {c : ℝ} (hL : FactorialConditionCondition g c M) : SubalgebraOpensSubmoduleCondition g M := by
  classical
  have hM0Impl : 0 < M := hL.aIdentity
  obtain ⟨N⟩ := expCard_3 hL
  have hν : ∀ y ∈ subalgebraInProof_40 g M, ∃ ν : Polynomial (MvPolynomial (arithmeticAbelianHeights_4 g) ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval N.natDegreeIdentity).toRingHom y ν = 0 := fun y hy => by
    obtain ⟨ν, δ, hmonImpl, -, logHeightLeFinrank, -⟩ := CoeffAlgebraicIndependentExpIhzData.mvPolynomialIdentity_127 hL N y hy
    exact ⟨ν, hmonImpl, logHeightLeFinrank⟩
  obtain ⟨G, emptyInProof_10, isOfFinAddOrderInProof_5⟩ := subalgebraOpensLeAdjoin hM0Impl (finiteTypeSubalgebra_2 hL)
  obtain ⟨s, hs⟩ := fg_adjoin_of_finite (R := subalgebraSubalgebraOpens_4 g M) G.finite_toSet
    fun x hx => yMemIntegralClosure hM0Impl N hν (emptyInProof_10 hx)
  refine ⟨s, ?_⟩
  rw [hs, Subalgebra.coe_toSubmodule]
  ext y
  constructor
  · intro hy
    have hsub : (G : Set (subalgebraOpens g)) ⊆
        ((Algebra.adjoin (subalgebraSubalgebraOpens_4 g M) (G : Set (subalgebraOpens g))).restrictScalars ℚ : Set (subalgebraOpens g)) :=
      Algebra.subset_adjoin
    exact Algebra.adjoin_le hsub (isOfFinAddOrderInProof_5 hy)
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact emptyInProof_10 hx
    | algebraMap r =>
      exact Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact expMembership_3 M a) r.2
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb

theorem existsArithmeticAbelianHeights_3 (h : ArithmeticAbelianHeightsCondition_7) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    SubalgebraOpensSubmoduleCondition g M := by
  obtain ⟨c, M₀, hOneBound_23⟩ := existsRangeMemRange h g
  exact ⟨M₀, fun M hM hM0Impl h4 => aIdentityExpCard (hOneBound_23 M hM hM0Impl h4)⟩

end Arithmetic.AbelianHeights
