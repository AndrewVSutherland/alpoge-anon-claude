module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HaveIIsDomain
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem aevalIdentity_69 {E K ι : Type} [CommRing E] [CommRing K] [Algebra E K] (v : ι → K)
    (p : MvPolynomial ι ℤ) : aeval v (MvPolynomial.map (algebraMap ℤ E) p) = aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

theorem hwEqZero {E Ω ι κ ν : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω] [Finite ν]
    (W : ι → Ω) (x : ι → E) (hWx : MvPolynomialAevalCondition_3 E W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → Ω)
    (hb : ∀ j, aeval x (b j) ≠ 0) (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (η : ν → Ω)
    (R : ν → Polynomial (MvPolynomial κ ℤ)) (hR : ∀ l, (R l).eval₂ (aeval w).toRingHom (η l) = 0)
    (hlead : ∀ l, aeval (fun j => aeval x (a j) / aeval x (b j)) (R l).leadingCoeff ≠ 0) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A) (hw' : ∀ j, w j ∈ A) (hη : ∀ l, η l ∈ A),
      (∀ i, φ ⟨W i, hW i⟩ = x i) ∧ (∀ j, φ ⟨w j, hw' j⟩ = aeval x (a j) / aeval x (b j)) ∧
      ∀ l, (R l).eval₂ (aeval fun j => φ ⟨w j, hw' j⟩).toRingHom (φ ⟨η l, hη l⟩) = 0 := by
  classical
  let mvPolynomialMonomial : MvPolynomial ι E →ₐ[E] E := aeval x
  let wittVector_22 : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker mvPolynomialMonomial.toRingHom
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (mvPolynomialMonomial s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have hIsUnitEqBy : ∀ s : P.primeCompl, IsUnit (wittVector_22 s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let liftInProof : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom hIsUnitEqBy
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have hMvPolynomialPrimeCompl : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      liftInProof (IsLocalization.mk' Lp t s) = v ↔ wittVector_22 t = wittVector_22 s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have hLogLeLx : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ mvPolynomialMonomial t = mvPolynomialMonomial s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let dEqAdd : Subalgebra E Ω := liftInProof.range
  let rr : Lp →+* dEqAdd := (liftInProof.rangeRestrict : Lp →+* dEqAdd)
  have hrrImpl : Function.Surjective rr := liftInProof.rangeRestrict_surjective
  let hEqInProof_70 : Lp →+* E := lx
  have hkerImpl : RingHom.ker rr ≤ RingHom.ker hEqInProof_70 := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : liftInProof (IsLocalization.mk' Lp t s) = 0 := by
      have := congrArg Subtype.val hz
      exact this
    rw [hMvPolynomialPrimeCompl, mul_zero] at h0
    exact (hLogLeLx t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let finiteIndexInProof_29 : dEqAdd →+* E := rr.liftOfSurjective hrrImpl ⟨hEqInProof_70, hkerImpl⟩
  have hRangeMembership : ∀ z, finiteIndexInProof_29 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply hrrImpl ⟨hEqInProof_70, hkerImpl⟩ z
  have hunit : ∀ z : dEqAdd, finiteIndexInProof_29 z ≠ 0 → IsUnit z := by
    intro z hz
    obtain ⟨y, rfl⟩ := hrrImpl z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [hRangeMembership] at hz
    have ht : t ∈ P.primeCompl := fun ht =>
      hz ((hLogLeLx t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  have hembImpl : ∀ p, (rr (algebraMap _ Lp p) : Ω) = wittVector_22 p := fun p => IsLocalization.lift_eq _ _
  have hAlgebraMapEqIsLocalization_3 : ∀ p, finiteIndexInProof_29 (rr (algebraMap _ Lp p)) = mvPolynomialMonomial p := fun p => (hRangeMembership _).trans (IsLocalization.lift_eq _ _)
  have hBNotMemRoots : ∀ j, MvPolynomial.map (algebraMap ℤ E) (b j) ∈ P.primeCompl := fun j h =>
    hb j (by rw [← aevalIdentity_69 (E := E)]; exact RingHom.mem_ker.1 h)
  let isLocalizationMk : κ → dEqAdd := fun j => rr (IsLocalization.mk' Lp (MvPolynomial.map (algebraMap ℤ E) (a j)) ⟨_, hBNotMemRoots j⟩)
  have hLogLeR : ∀ j, (isLocalizationMk j : Ω) = w j := fun j => by
    show liftInProof _ = w j
    rw [hMvPolynomialPrimeCompl]
    show aeval W (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval W (MvPolynomial.map (algebraMap ℤ E) (b j)) * w j
    rw [aevalIdentity_69, aevalIdentity_69]
    exact (hw j).symm
  have hAevalIdentity_148 : ∀ j, finiteIndexInProof_29 (isLocalizationMk j) = aeval x (a j) / aeval x (b j) := fun j => by
    rw [hRangeMembership, hLogLeLx]
    have := hb j
    show aeval x (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval x (MvPolynomial.map (algebraMap ℤ E) (b j)) * _
    rw [aevalIdentity_69, aevalIdentity_69]
    field_simp
  let subringWittVector_2 : ι → dEqAdd := fun i => rr (algebraMap (MvPolynomial ι E) Lp (X i))
  have extInProof_6 : ∀ i, (subringWittVector_2 i : Ω) = W i := fun i => (hembImpl _).trans (by simp [wittVector_22])
  have hGInProof_7 : ∀ i, finiteIndexInProof_29 (subringWittVector_2 i) = x i := fun i => (hAlgebraMapEqIsLocalization_3 _).trans (by simp [mvPolynomialMonomial])
  let ρ : MvPolynomial κ ℤ →+* dEqAdd := (aeval isLocalizationMk : MvPolynomial κ ℤ →ₐ[ℤ] dEqAdd).toRingHom
  have hρ : (algebraMap dEqAdd Ω).comp ρ = (aeval w).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, hLogLeR])
  have hAevalIdentity_46 : finiteIndexInProof_29.comp ρ = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, hAevalIdentity_148])
  have hint : ∀ l, IsIntegral dEqAdd (η l) := by
    intro l
    have hu0 : finiteIndexInProof_29 (ρ (R l).leadingCoeff) ≠ 0 := by
      rw [← RingHom.comp_apply, hAevalIdentity_46]; exact hlead l
    obtain ⟨u, hu⟩ := hunit _ hu0
    have hNeInProof : ρ (R l).leadingCoeff ≠ 0 := fun h => hu0 (by rw [h, map_zero])
    have hlc : ((R l).map ρ).leadingCoeff = ρ (R l).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ρ hNeInProof
    refine ⟨Polynomial.C (↑u⁻¹ : dEqAdd) * (R l).map ρ,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc, ← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, hρ, hR l, mul_zero]
  let S' : Subalgebra dEqAdd Ω := Algebra.adjoin dEqAdd (Set.range η)
  have hS' : ∀ y : S', IsIntegral dEqAdd (y : Ω) := fun y =>
    (mem_integralClosure_iff dEqAdd Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff dEqAdd Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := Corollaries.LogCotangent.IsDomainFiniteTypeCondition_2.castSuccEqLast (R := dEqAdd) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) finiteIndexInProof_29 (by simp)
  let A : Subalgebra E Ω := S'.restrictScalars E
  have hcomm : ∀ e : E, ψ (algebraMap dEqAdd S' (algebraMap E dEqAdd e)) = e := fun e => by
    rw [← RingHom.comp_apply, hψ]
    have : algebraMap E dEqAdd e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [hembImpl]; simp [wittVector_22])
    rw [this, hAlgebraMapEqIsLocalization_3]
    simp [mvPolynomialMonomial]
  let f : A →+* S' := RingHom.codRestrict (A.val : A →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have hf : ∀ z : A, (f z : Ω) = z := fun z => rfl
  have hCNotMemAdjoin : ∀ e : E, (ψ.comp f) (algebraMap E A e) = e := fun e => by
    have h : f (algebraMap E A e) = algebraMap dEqAdd S' (algebraMap E dEqAdd e) := Subtype.ext (by
      rw [hf, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
      exact (IsScalarTower.algebraMap_apply E dEqAdd Ω e))
    rw [RingHom.comp_apply, h]
    exact hcomm e
  obtain ⟨φ, hφψ⟩ : ∃ φ : A →ₐ[E] E, ∀ (v : Ω) (h : v ∈ A), φ ⟨v, h⟩ = ψ ⟨v, h⟩ :=
    ⟨{ toRingHom := ψ.comp f, commutes' := hCNotMemAdjoin }, fun v h => rfl⟩
  have hRS : ∀ r : dEqAdd, (r : Ω) ∈ A := fun r => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem r)
  have hAMembership : ∀ i, W i ∈ A := fun i => by rw [← extInProof_6 i]; exact hRS _
  have hwA : ∀ j, w j ∈ A := fun j => by rw [← hLogLeR j]; exact hRS _
  have algebraMapInProof_165 : ∀ l, η l ∈ A := fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩)
  have hvalImpl : ∀ (v : Ω) (r : dEqAdd), (r : Ω) = v → ∀ h : v ∈ A, φ ⟨v, h⟩ = finiteIndexInProof_29 r := by
    rintro v r rfl h
    have e : (⟨r, h⟩ : S') = algebraMap dEqAdd S' r := Subtype.ext (Subalgebra.coe_algebraMap S' r).symm
    exact (hφψ _ h).trans ((congrArg ψ e).trans (RingHom.congr_fun hψ r))
  have hφw : (fun j => φ ⟨w j, hwA j⟩) = fun j => aeval x (a j) / aeval x (b j) :=
    funext fun j => by rw [hvalImpl (w j) (isLocalizationMk j) (hLogLeR j) (hwA j), hAevalIdentity_148 j]
  refine ⟨A, φ, hAMembership, hwA, algebraMapInProof_165, fun i => by rw [hvalImpl (W i) (subringWittVector_2 i) (extInProof_6 i) (hAMembership i), hGInProof_7 i],
    fun j => by rw [hvalImpl (w j) (isLocalizationMk j) (hLogLeR j) (hwA j), hAevalIdentity_148 j], fun l => ?_⟩
  rw [hφw, hφψ]
  let ρ' : MvPolynomial κ ℤ →+* S' := (algebraMap dEqAdd S').comp ρ
  have hval' : ∀ p, (ρ' p : Ω) = aeval w p := fun p => by
    rw [RingHom.comp_apply, Subalgebra.coe_algebraMap]
    exact RingHom.congr_fun hρ p
  have h0 : (R l).eval₂ ρ' ⟨η l, algebraMapInProof_165 l⟩ = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ (R l) ρ' S'.val.toRingHom ⟨η l, algebraMapInProof_165 l⟩
    have hc : S'.val.toRingHom.comp ρ' = (aeval w).toRingHom := RingHom.ext fun p => hval' p
    rw [hc] at h1
    exact h1.trans (hR l)
  have h2 := Polynomial.hom_eval₂ (R l) ρ' ψ ⟨η l, algebraMapInProof_165 l⟩
  have hc : ψ.comp ρ' = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    RingHom.ext fun p => by
      have h3 := RingHom.congr_fun hψ (ρ p)
      have h4 := RingHom.congr_fun hAevalIdentity_46 p
      rw [RingHom.comp_apply] at h3 h4
      rw [RingHom.comp_apply, ← h4, ← h3]
      rfl
  rw [h0, map_zero, hc] at h2
  exact h2.symm

private def finsuppMapDomain {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem inlIdentity_30 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : finsuppMapDomain d m (Sum.inl j) = m j :=
  rfl

private theorem inrEqSub {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    finsuppMapDomain d m (Sum.inr j) = d - m j :=
  rfl

private theorem injectiveInProof_50 {κ : Type} [Fintype κ] (d : ℕ) : Function.Injective (finsuppMapDomain (κ := κ) d) :=
  fun m m' h => Finsupp.ext fun j => by simpa [inlIdentity_30] using congrArg (fun s => s (Sum.inl j)) h

private def evalDistinct_2 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (finsuppMapDomain d m) (f.coeff m)

private theorem evalDistinctEqCoeff {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (evalDistinct_2 d f).coeff (finsuppMapDomain d m) = f.coeff m := by
  classical
  simp only [evalDistinct_2, coeff_sum, coeff_monomial, (injectiveInProof_50 d).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

private theorem supportEqS {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∀ s ∈ (evalDistinct_2 d f).support, ∃ m ∈ f.support, finsuppMapDomain d m = s := by
  classical
  intro s hs
  obtain ⟨m, hm, hs'⟩ := Finset.mem_biUnion.1 (support_sum hs)
  exact ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset hs')).symm⟩

private theorem evalDistinctLeSupport {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∑ s ∈ (evalDistinct_2 d f).support, ((evalDistinct_2 d f).coeff s).natAbs ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
  calc ∑ s ∈ (evalDistinct_2 d f).support, ((evalDistinct_2 d f).coeff s).natAbs
      ≤ ∑ s ∈ f.support.image (finsuppMapDomain d), ((evalDistinct_2 d f).coeff s).natAbs :=
        Finset.sum_le_sum_of_subset fun s hs => by
          obtain ⟨m, hm, rfl⟩ := supportEqS d f s hs
          exact Finset.mem_image.2 ⟨m, hm, rfl⟩
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => injectiveInProof_50 d h]
        simp only [evalDistinctEqCoeff]

private theorem addLeTotalDegree {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem evalDistinctLeCard {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d) :
    (evalDistinct_2 d f).totalDegree ≤ d + Fintype.card κ * d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type]
  simp only [id, inlIdentity_30, inrEqSub]
  refine Nat.add_le_add (addLeTotalDegree hf hm) ?_
  calc ∑ j, (d - m j) ≤ ∑ _j : κ, d := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
    _ = Fintype.card κ * d := by simp

private theorem aevalEqAlgebraMap_5 {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (evalDistinct_2 d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [evalDistinct_2, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmjImpl : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (addLeTotalDegree hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [inlIdentity_30, inrEqSub, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hmjImpl j)]
  rw [this]
  ring

theorem aevalNeZero_14 {E Ω ι κ : Type} [Field E] [Field Ω] [Algebra E Ω] [Fintype κ] {G : ℕ → ℕ} (hG : ValuationCondition G)
    {M g' g'' : ℕ} (hM : G (g' + g'' + Fintype.card κ) ≤ M) (W : ι → Ω) (x : ι → E)
    (hAevalNeZero_3 : ∀ h : MvPolynomial ι ℤ, Bounded M h → aeval W h ≠ 0 → aeval x h ≠ 0) (a b : κ → MvPolynomial ι ℤ)
    (hab : ∀ j, Bounded g' (a j) ∧ Bounded g' (b j)) (w : κ → Ω) (hb : ∀ j, aeval W (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (f : MvPolynomial κ ℤ) (hf : Bounded g'' f)
    (hfw : aeval w f ≠ 0) : aeval (fun j => aeval x (a j) / aeval x (b j)) f ≠ 0 := by
  classical
  set c := Fintype.card κ
  set B := g' + g'' + c
  have h1 : B ≤ (B + 2) ^ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h]; exact Nat.zero_le _
    · exact (Nat.le_add_right B 2).trans (Nat.le_self_pow (by omega) _)
  have hpowImpl : (B + 2) ^ (B + 2) = (B + 2) ^ B * ((B + 2) * (B + 2)) := by rw [pow_add, sq]
  have hMBound_8 : (B + 2) ^ (B + 2) ≤ M := (hG.2 B).trans hM
  have key : (g'' + c * g'') + (g'' + c * g'') * g' ≤ M := by
    refine le_trans ?_ hMBound_8
    rw [hpowImpl]
    calc (g'' + c * g'') + (g'' + c * g'') * g' = g'' * ((1 + c) * (1 + g')) := by ring
      _ ≤ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (B + 2) ^ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul h1 le_rfl
  have hGLeM : g' ≤ M := le_trans (by omega) (h1.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans hMBound_8))
  have hbx : ∀ j, aeval x (b j) ≠ 0 := fun j =>
    hAevalNeZero_3 (b j) ((boundedDegree_2 ι ι g' M (b j) (b j)).1 hGLeM (hab j).2) (hb j)
  have hF : Bounded (g'' + c * g'') (evalDistinct_2 g'' f) :=
    ⟨evalDistinctLeCard hf.1, (evalDistinctLeSupport g'' f).trans
      (hf.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))⟩
  have hsum : ∀ n, Bounded g' (Sum.elim a b n) := Sum.rec (fun j => (hab j).1) (fun j => (hab j).2)
  have hH := (boundedDegree_2 (κ ⊕ κ) ι (g'' + c * g'') g' (evalDistinct_2 g'' f) (evalDistinct_2 g'' f)).2.2.2.2.2.2.2.2.2.2.2.1
    hF (Sum.elim a b) hsum
  have hcomp : ∀ {F : Type} [CommRing F] (v : ι → F), aeval v (aeval (Sum.elim a b) (evalDistinct_2 g'' f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (evalDistinct_2 g'' f) := by
    intro F _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun n => aeval v (Sum.elim a b n)) = Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j) :=
      funext fun n => by cases n <;> rfl
    rw [e]
  have argumentInProof_12 : aeval W (aeval (Sum.elim a b) (evalDistinct_2 g'' f)) ≠ 0 := by
    rw [hcomp, aevalEqAlgebraMap_5 hf.1 _ _ w fun j => (hw j).symm]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)) hfw
  have hxH := hAevalNeZero_3 _ ((boundedDegree_2 ι ι _ M (aeval (Sum.elim a b) (evalDistinct_2 g'' f)) (aeval (Sum.elim a b) (evalDistinct_2 g'' f))).1 key hH) argumentInProof_12
  rw [hcomp, aevalEqAlgebraMap_5 hf.1 _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hbx j; field_simp] at hxH
  exact right_ne_zero_of_mul hxH

end Corollaries.LogCotangent.GPointConditionCondition_2
