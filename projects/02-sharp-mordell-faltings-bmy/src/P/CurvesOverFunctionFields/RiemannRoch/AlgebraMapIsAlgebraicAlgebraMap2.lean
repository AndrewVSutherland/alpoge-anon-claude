import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical
open IntermediateField.algebraAdjoinAdjoin

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

private theorem isDedekindDomainIntegralClosure_2 {x : F} (hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k {x}) F] :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F) := by
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  exact integralClosure.isDedekindDomain (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F

private theorem mulIdentity_1443 {A : Subring F} (p : Ideal A) [p.IsPrime]
    {b : F} (hb : b ∈ (LocalSubring.ofPrime A p).toSubring) :
    ∃ g s : A, s ∉ p ∧ b = (g : F) * (s : F)⁻¹ := by
  obtain ⟨z, rfl⟩ := hb
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  refine ⟨g, s, s.2, ?_⟩
  simp [IsLocalization.lift_mk', IsUnit.coe_liftRight]


private theorem integralClosureNeMul (hI : AlgebraMapIntegralClosureCondition) (hX : AlgebraMapTranscendentalCondition)
    (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) (hR : PlaceCondition_3) (hV : PlaceAlgebraMapCondition)
    (P : PlaceImpl k F) {x : F} (hnc : ∀ c : k, x ≠ algebraMap k F c) (hxP : P.oneLeFinrank 0 x)
    {f : F} (hf : f ∈ P.R) :
    ∃ g ∈ integralClosure (Algebra.adjoin k {x}) F, ∃ h ∈ integralClosure (Algebra.adjoin k {x}) F,
      h ≠ 0 ∧ h⁻¹ ∈ P.R ∧ f = g * h⁻¹ := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have hAddIdentity_17 := isDedekindDomainIntegralClosure_2 (k := k) hx
  have hIsFractionRingEqHB : IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F :=
    integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {x})
      (IntermediateField.adjoin k {x}) F
  have subfieldInvFun : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ P.R := fun g hg =>
    (hR k F P g).2 (((hI k F x g hnc).1 hg) P hxP)
  let CsImpl : Subring F := (integralClosure (Algebra.adjoin k {x}) F).toSubring
  have : IsDedekindDomain CsImpl := hAddIdentity_17
  have : IsFractionRing CsImpl F := hIsFractionRingEqHB
  let ψ : CsImpl →+* P.R := (CsImpl.subtype).codRestrict P.R (fun g => subfieldInvFun g.1 g.2)
  let p : Ideal CsImpl := (IsLocalRing.maximalIdeal P.R).comap ψ
  have hinv : ∀ g : CsImpl, g ∉ p → (g : F)⁻¹ ∈ P.R := by
    intro g hg
    have hu : IsUnit (ψ g) := by
      by_contra h
      exact hg ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨v, hvImpl⟩ := isUnit_iff_exists_inv.mp hu
    have hv' : (g : F) * (v : F) = 1 := congrArg Subtype.val hvImpl
    rw [inv_eq_of_mul_eq_one_right hv']
    exact v.2
  have hpne : p ≠ ⊥ := by
    set y : F := x - algebraMap k F (P.val x) with hy
    have hyCImpl : y ∈ CsImpl := (hI k F x y hnc).2 fun Q hQ => Q.subEqAddNeg hM hA hQ (Q.algebraMapInProof_4 hC _)
    have hy0 : y ≠ 0 := fun h => hnc (P.val x) (sub_eq_zero.mp h)
    have hy1 : 1 ≤ P.valuationIdentity y := (P.valuationIdentityIff hy0).1 (P.algebraMapInProof_8 hV hxP)
    intro hbot
    have hyp : (⟨y, hyCImpl⟩ : CsImpl) ∉ p := by
      rw [hbot, Ideal.mem_bot]
      exact fun h => hy0 (congrArg Subtype.val h)
    have hyi := hinv _ hyp
    have hDistIdentity_5 : (y⁻¹ : F) ≠ 0 := inv_ne_zero hy0
    have h1 := hM k F P y y⁻¹ hy0 hDistIdentity_5
    rw [mul_inv_cancel₀ hy0, P.valuationIdentityIffExp hM] at h1
    have h2 : 0 ≤ P.valuationIdentity y⁻¹ := (P.valuationIdentityIff hDistIdentity_5).1 ((hR k F P _).1 hyi)
    omega
  let B := LocalSubring.ofPrime CsImpl p
  have hIsDiscreteValuationRingIdentity : IsDiscreteValuationRing B.toSubring :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain CsImpl hpne B.toSubring
  by_cases rEqZero : f = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp, by simp [rEqZero]⟩
  obtain ⟨g0Impl, h0, listHeightLog, hfe⟩ := IsFractionRing.div_surjective (A := CsImpl) f
  have hAlgebraMapDistinct_2 : (h0 : F) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero ⟨h0, listHeightLog⟩ (Subtype.ext h)
  have hFormallyEtaleEqHfe : f = (g0Impl : F) / (h0 : F) := hfe.symm
  have hDivNeZeroDistinct : (g0Impl : F) ≠ 0 := fun h => rEqZero (by rw [hFormallyEtaleEqHfe, h, zero_div])
  have hle := LocalSubring.le_ofPrime CsImpl p
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨g0Impl, hle g0Impl.2⟩ : B.toSubring) ⟨h0, hle h0.2⟩
  ·
    have hc' : (g0Impl : F) * (c : F) = h0 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := mulIdentity_1443 p c.2
    have hcf : (c : F) = f⁻¹ := by
      rw [hFormallyEtaleEqHfe, inv_div]; field_simp; linear_combination hc'
    have hHgIdentity : (g' : F) ≠ 0 := by
      intro h; rw [h, zero_mul, hcf] at hcs; exact inv_ne_zero rEqZero hcs
    have hFinitePlaceIdentity_2 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    have hfg : f = (s' : F) * (g' : F)⁻¹ := by
      rw [← inv_inv f, ← hcf, hcs, mul_inv, inv_inv, mul_comm]
    by_cases hPMembership_3 : g' ∈ p
    · exfalso
      apply hs'
      have : ψ s' = ⟨f, hf⟩ * ψ g' := by
        apply Subtype.ext
        change (s' : F) = f * (g' : F)
        rw [hfg]; field_simp
      change ψ s' ∈ IsLocalRing.maximalIdeal P.R
      rw [this]
      exact Ideal.mul_mem_left _ _ hPMembership_3
    · exact ⟨s', s'.2, g', g'.2, hHgIdentity, hinv g' hPMembership_3, hfg⟩
  ·
    have hc' : (h0 : F) * (c : F) = g0Impl := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := mulIdentity_1443 p c.2
    have hcf : (c : F) = f := by
      rw [hFormallyEtaleEqHfe]; field_simp; linear_combination hc'
    have hFinitePlaceIdentity_2 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    exact ⟨g', g'.2, s', s'.2, hFinitePlaceIdentity_2, hinv s' hs', by rw [← hcf, hcs]⟩

private theorem integralClosureMembership_2 (hX : AlgebraMapTranscendentalCondition) {x : F}
    (hnc : ∀ c : k, x ≠ algebraMap k F c) :
    ∃ s : Finset F, (∀ g ∈ s, g ∈ integralClosure (Algebra.adjoin k {x}) F) ∧
      ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ Algebra.adjoin k (insert x (s : Set F)) := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  have hdmemInProof_2 : Module.Finite (Algebra.adjoin k {x}) (integralClosure (Algebra.adjoin k {x}) F) :=
    IsIntegralClosure.finite (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F _
  obtain ⟨t, ht⟩ := hdmemInProof_2.fg_top
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hg
    exact g'.2
  · intro g hg
    have hmem : (⟨g, hg⟩ : integralClosure (Algebra.adjoin k {x}) F) ∈
        Submodule.span (Algebra.adjoin k {x}) (t : Set _) := by
      rw [ht]; trivial
    refine Submodule.span_induction
      (p := fun (y : integralClosure (Algebra.adjoin k {x}) F) _ => (y : F) ∈ Algebra.adjoin k (insert x ((t.image Subtype.val : Finset F) : Set F)))
      ?_ ?_ ?_ ?_ hmem
    · intro y hy
      apply Algebra.subset_adjoin
      apply Set.mem_insert_of_mem
      simp only [Finset.coe_image]
      exact ⟨y, hy, rfl⟩
    · simp
    · intro y z _ _ hy hz
      simpa using add_mem hy hz
    · intro r y _ hy
      change (r : F) * (y : F) ∈ _
      exact mul_mem (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) r.2) hy

theorem algebraMapIsAlgebraicAlgebraMap : FrameConditionPlaceCondition_3 := by
  intro hI hX _ hM hA hC hR hV _ k F _ _ _ _ P a b hab
  obtain ⟨x0, hx0, -⟩ := IrreducibleSubmoduleCondition.heightOneSpectrumEqAsIdeal (k := k) (F := F)
  have hX0NeAlgebraMap : ∀ c : k, x0 ≠ algebraMap k F c := fun c h => hx0 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨x, hnc, hxP⟩ : ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.oneLeFinrank 0 x := by
    rcases P.R.mem_or_inv_mem x0 with h | h
    · exact ⟨x0, hX0NeAlgebraMap, (hR k F P x0).1 h⟩
    · refine ⟨x0⁻¹, fun c hc => ?_, (hR k F P _).1 h⟩
      apply hX0NeAlgebraMap c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨s, hsC, hCs⟩ := integralClosureMembership_2 hX hnc
  set c0 : ℤ := (((insert x s).sup fun y => (-(P.valuationIdentity (a y))).toNat : ℕ) : ℤ) with matroidInProof_15
  have hc0 : 0 ≤ c0 := Int.natCast_nonneg _
  have hgen : ∀ y ∈ insert x s, P.oneLeFinrank (-c0) (a y) := by
    intro y hy
    by_cases h0 : a y = 0
    · exact Or.inl h0
    · right
      have h1 := Finset.le_sup (f := fun y => (-(P.valuationIdentity (a y))).toNat) hy
      have h2 : (-(P.valuationIdentity (a y))) ≤ ((-(P.valuationIdentity (a y))).toNat : ℤ) := Int.self_le_toNat _
      have h3 : (((-(P.valuationIdentity (a y))).toNat : ℕ) : ℤ) ≤ c0 := by rw [matroidInProof_15]; exact_mod_cast h1
      omega
  let T : Subalgebra k F :=
    { carrier := {g | P.oneLeFinrank 0 g ∧ P.oneLeFinrank (-c0) (a g)}
      mul_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨listHeightLog, hh1Impl⟩
        refine ⟨by simpa using P.algebraMapInProof_3 hM hg0 listHeightLog, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine hA k F P _ _ _ ?_ ?_
        · simpa using P.algebraMapInProof_3 hM hg0 hh1Impl
        · simpa using P.algebraMapInProof_3 hM listHeightLog hg1
      add_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨listHeightLog, hh1Impl⟩
        exact ⟨hA k F P _ _ _ hg0 listHeightLog, by rw [map_add]; exact hA k F P _ _ _ hg1 hh1Impl⟩
      algebraMap_mem' := by
        intro c
        refine ⟨P.algebraMapInProof_4 hC c, ?_⟩
        show P.oneLeFinrank (-c0) (a (algebraMap k F c))
        rw [hab c]
        exact P.leTransInProof (by omega) (P.algebraMapInProof_4 hC (b c)) }
  have hadj : Algebra.adjoin k (insert x (s : Set F)) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    refine ⟨?_, hgen y (by simpa using hy)⟩
    rcases hy with rfl | hy
    · exact hxP
    · exact (hI k F x y hnc).1 (hsC y hy) P hxP
  have evalEvalInProof_14 : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, P.oneLeFinrank (-c0) (a g) :=
    fun g hg => (hadj (hCs g hg)).2
  refine ⟨c0, fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, listHeightLog, hhi, rfl⟩ :=
    integralClosureNeMul hI hX hM hA hC hR hV P hnc hxP ((hR k F P f).2 hf)
  have hkeyImpl : a (g * h⁻¹) = (a g - g * h⁻¹ * a h) * h⁻¹ := by
    have h1 : a (g * h⁻¹ * h) = a g := by rw [inv_mul_cancel_right₀ listHeightLog]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : h * a (g * h⁻¹) = a g - g * h⁻¹ * a h := by linear_combination h1
    calc a (g * h⁻¹) = h⁻¹ * (h * a (g * h⁻¹)) := by rw [← mul_assoc, inv_mul_cancel₀ listHeightLog, one_mul]
      _ = (a g - g * h⁻¹ * a h) * h⁻¹ := by rw [h2, mul_comm]
  rw [hkeyImpl]
  have hLtOfLtOfLeIdentity_2 : P.oneLeFinrank 0 h⁻¹ := (hR k F P _).1 hhi
  simpa using P.algebraMapInProof_3 hM (P.subEqAddNeg hM hA (evalEvalInProof_14 g hg) (by simpa using P.algebraMapInProof_3 hM hf (evalEvalInProof_14 h hh))) hLtOfLtOfLeIdentity_2

end Arithmetic.FunctionFieldCurves
