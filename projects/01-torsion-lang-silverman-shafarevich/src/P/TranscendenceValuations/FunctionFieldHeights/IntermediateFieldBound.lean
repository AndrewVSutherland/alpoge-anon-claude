import P.TranscendenceValuations.FunctionFieldHeights.CoeMkSubsetAdjoin
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section
variable {S : EvenAevalIdentityValuationData AlgebraicClosureCarrier} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω]

theorem aevalIdentity_481 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω)
    (P : MvPolynomial ι k) (n : ℕ) :
    (aeval (fun i => Polynomial.C (w i) * Polynomial.X) P).coeff n = aeval w (homogeneousComponent n P) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [homogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [aeval_monomial, aeval_monomial]
  have hp : (d.prod fun i e => (Polynomial.C (w i) * Polynomial.X) ^ e) =
      Polynomial.C (d.prod fun i e => w i ^ e) * Polynomial.X ^ d.degree := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, map_prod,
      Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hp, Polynomial.algebraMap_apply, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  by_cases h : d.degree = n
  · subst h; simp
  · simp [h, Ne.symm h]

theorem trdegEqOne_3 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Ω)
    (hx : Transcendental K x) : Algebra.trdeg K K⟮x⟯ = 1 := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have h1 := trdeg_add_eq K (Algebra.adjoin K {x}) (A := K⟮x⟯)
  rw [(trdeg_eq_zero_iff (R := Algebra.adjoin K {x}) (A := K⟮x⟯)).mpr inferInstance, add_zero] at h1
  rw [← h1]
  have e : Polynomial K ≃ₐ[K] Algebra.adjoin K {x} :=
    (AlgEquiv.ofInjective (Polynomial.aeval x) (transcendental_iff_injective.mp hx)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval K x).symm)
  rw [← e.trdeg_eq, Polynomial.trdeg_of_isDomain]


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem transcendentalIntermediateField_3 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (hw : Hom (colLeSpan k w))
    (j : ι) (hj : w j ≠ 0) : Transcendental (IntermediateField.adjoin k (totalDegreeEqAeval w)) (w j) := by
  classical
  rw [IntermediateField.transcendental_adjoin_iff]
  have hAevalEqBy : ∀ P : MvPolynomial ι k, aeval w P ∈ Algebra.adjoin k (Set.range w) := by
    intro P; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  let f : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (Set.range w) := (aeval w).codRestrict _ hAevalEqBy
  have hfsImpl : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨P, rfl⟩ := hx
    exact ⟨P, rfl⟩
  let ψ : MvPolynomial ι k →ₐ[k] Polynomial Ω := aeval (fun i => Polynomial.C (w i) * Polynomial.X)
  have hψ : ∀ P, ψ P = aeval (fun i => Polynomial.C (w i) * Polynomial.X) P := fun _ => rfl
  have hkerImpl : RingHom.ker f.toRingHom ≤ RingHom.ker ψ.toRingHom := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have h0 : aeval w P = 0 := congrArg Subtype.val hP
    show ψ P = 0
    ext n
    rw [hψ, aevalIdentity_481, Polynomial.coeff_zero]
    exact RingHom.mem_ker.mp (hw P (RingHom.mem_ker.mpr h0) n)
  let g : Algebra.adjoin k (Set.range w) →+* Polynomial Ω := (f.toRingHom.liftOfSurjective hfsImpl) ⟨ψ.toRingHom, hkerImpl⟩
  have hg : ∀ P, g (f P) = ψ P := fun P => f.toRingHom.liftOfSurjective_comp_apply hfsImpl ⟨ψ.toRingHom, hkerImpl⟩ P
  have logHeightLeFinrank : ∀ P : MvPolynomial ι k, Polynomial.eval 1 (ψ P) = aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [ψ, Polynomial.algebraMap_apply]
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, map_mul]; simp [ψ]
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := hfsImpl x
    rw [hg] at hx
    apply Subtype.ext
    show aeval w P = 0
    rw [← logHeightLeFinrank, hx, Polynomial.eval_zero]
  let G : Algebra.adjoin k (Set.range w) →+* FractionRing (Polynomial Ω) :=
    (algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω))).comp g
  have hGinj : Function.Injective G := (IsFractionRing.injective (Polynomial Ω) _).comp hginj
  let σ : IntermediateField.adjoin k (Set.range w) →+* FractionRing (Polynomial Ω) :=
    IsFractionRing.lift (A := Algebra.adjoin k (Set.range w)) hGinj
  have hσ : ∀ a, σ (algebraMap (Algebra.adjoin k (Set.range w)) (IntermediateField.adjoin k (Set.range w)) a) = G a :=
    fun a => IsFractionRing.lift_algebraMap hGinj a
  let fractionRingPolynomial : Ω →+* FractionRing (Polynomial Ω) := (algebraMap (Polynomial Ω) _).comp Polynomial.C
  have hMem_33 : ∀ P (h : aeval w P ∈ IntermediateField.adjoin k (Set.range w)),
      σ ⟨aeval w P, h⟩ = algebraMap (Polynomial Ω) _ (ψ P) := by
    intro P h
    have : (⟨aeval w P, h⟩ : IntermediateField.adjoin k (Set.range w)) =
        algebraMap (Algebra.adjoin k (Set.range w)) (IntermediateField.adjoin k (Set.range w)) (f P) := rfl
    rw [this, hσ]
    show algebraMap _ _ (g (f P)) = _
    rw [hg]
  have hL : ∀ x ∈ Algebra.adjoin k (totalDegreeEqAeval w), x ∈ IntermediateField.adjoin k (Set.range w) := by
    intro x hx
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k (Set.range w)).toSubalgebra) ?_) hx
    rintro _ ⟨a, b, rfl⟩
    show _ ∈ IntermediateField.adjoin k (Set.range w)
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b, rfl⟩)
  have algebraMapInProof_169 : ∀ i (h : w i ∈ IntermediateField.adjoin k (Set.range w)),
      σ ⟨w i, h⟩ = algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) (Polynomial.C (w i) * Polynomial.X) := by
    intro i h
    have h' : aeval w (MvPolynomial.X i : MvPolynomial ι k) ∈ IntermediateField.adjoin k (Set.range w) := by rw [aeval_X]; exact h
    have := hMem_33 (MvPolynomial.X i : MvPolynomial ι k) h'
    simp only [aeval_X, hψ] at this
    exact this
  have hX : algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)) Polynomial.X ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω)))]
    exact fun h => Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial Ω) _ h)
  have hkeyImpl : ∀ r (hr : r ∈ Algebra.adjoin k (totalDegreeEqAeval w)), σ ⟨r, hL r hr⟩ = fractionRingPolynomial r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      have ha : w a ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨a, rfl⟩
      have hb : w b ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨b, rfl⟩
      have : (⟨w a / w b, hL _ (Algebra.subset_adjoin ⟨a, b, rfl⟩)⟩ : IntermediateField.adjoin k (Set.range w)) =
          ⟨w a, ha⟩ / ⟨w b, hb⟩ := rfl
      rw [this, map_div₀, algebraMapInProof_169, algebraMapInProof_169]
      by_cases h0 : w b = 0
      · simp [h0, fractionRingPolynomial]
      · rw [map_mul, map_mul, mul_div_mul_right _ _ hX, map_div₀]
        rfl
    | algebraMap c =>
      have h' : aeval w (MvPolynomial.C c) ∈ IntermediateField.adjoin k (Set.range w) := by
        rw [aeval_C]; exact hL _ (Subalgebra.algebraMap_mem _ c)
      have := hMem_33 (MvPolynomial.C c) h'
      simp only [aeval_C, hψ, Polynomial.algebraMap_apply] at this
      exact this
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hL _ (add_mem hx hy)⟩ : IntermediateField.adjoin k (Set.range w)) = ⟨x, hL x hx⟩ + ⟨y, hL y hy⟩ := rfl
      rw [this, map_add, ihx, ihy, map_add]
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hL _ (mul_mem hx hy)⟩ : IntermediateField.adjoin k (Set.range w)) = ⟨x, hL x hx⟩ * ⟨y, hL y hy⟩ := rfl
      rw [this, map_mul, ihx, ihy, map_mul]
  rintro ⟨p, hp0, hp⟩
  let complexInProof_18 : Algebra.adjoin k (totalDegreeEqAeval w) →+* IntermediateField.adjoin k (Set.range w) :=
    { toFun := fun r => ⟨r.1, hL r.1 r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hIntermediateFieldIdentity_39 : w j ∈ IntermediateField.adjoin k (Set.range w) := IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  have h1 : p.eval₂ complexInProof_18 ⟨w j, hIntermediateFieldIdentity_39⟩ = 0 := by
    apply Subtype.ext
    have e1 := Polynomial.hom_eval₂ p complexInProof_18 (algebraMap (IntermediateField.adjoin k (Set.range w)) Ω) ⟨w j, hIntermediateFieldIdentity_39⟩
    rw [Polynomial.aeval_def] at hp
    exact e1.trans hp
  have h2 : p.eval₂ (σ.comp complexInProof_18) (σ ⟨w j, hIntermediateFieldIdentity_39⟩) = 0 := by rw [← Polynomial.hom_eval₂, h1, map_zero]
  have h3 : σ.comp complexInProof_18 = fractionRingPolynomial.comp (algebraMap (Algebra.adjoin k (totalDegreeEqAeval w)) Ω) := RingHom.ext (fun r => hkeyImpl r.1 r.2)
  rw [h3, algebraMapInProof_169 j hIntermediateFieldIdentity_39] at h2
  have h4 : algebraMap (Polynomial Ω) (FractionRing (Polynomial Ω))
      (p.eval₂ (Polynomial.C.comp (algebraMap (Algebra.adjoin k (totalDegreeEqAeval w)) Ω)) (Polynomial.C (w j) * Polynomial.X)) = 0 := by
    rw [Polynomial.hom_eval₂]; exact h2
  have h5 : (p.map (algebraMap (Algebra.adjoin k (totalDegreeEqAeval w)) Ω)).comp (Polynomial.C (w j) * Polynomial.X) = 0 := by
    have := IsFractionRing.injective (Polynomial Ω) (FractionRing (Polynomial Ω)) (h4.trans (map_zero _).symm)
    rw [Polynomial.comp, Polynomial.eval₂_map]; exact this
  have h6Impl : p.map (algebraMap (Algebra.adjoin k (totalDegreeEqAeval w)) Ω) = 0 := by
    have := congrArg (fun q => q.comp (Polynomial.C (w j)⁻¹ * Polynomial.X)) h5
    simp only [Polynomial.comp_assoc, Polynomial.zero_comp] at this
    have hZImpl : (Polynomial.C (w j) * Polynomial.X).comp (Polynomial.C (w j)⁻¹ * Polynomial.X) = Polynomial.X := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hj, Polynomial.C_1, one_mul]
    rwa [hZImpl, Polynomial.comp_X] at this
  exact hp0 (Polynomial.map_injective _ Subtype.val_injective (h6Impl.trans (Polynomial.map_zero _).symm))

theorem trdegIdentity_18 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (hw : Hom (colLeSpan k w))
    (j : ι) (hj : w j ≠ 0) : Algebra.trdeg k (IntermediateField.adjoin k (Set.range w)) =
      Algebra.trdeg k (IntermediateField.adjoin k (totalDegreeEqAeval w)) + 1 := by
  classical
  set K := IntermediateField.adjoin k (totalDegreeEqAeval w) with hK
  set L := IntermediateField.adjoin k (Set.range w) with hL
  have hKL : K ≤ L := by
    rw [hK, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, b, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin k _ ⟨b, rfl⟩)
  let L' : IntermediateField K Ω := IntermediateField.adjoin K {w j}
  have h1 : ∀ y, y ∈ L' → y ∈ L := by
    have : L' ≤ IntermediateField.extendScalars hKL := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, IntermediateField.mem_extendScalars]
      exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
    intro y hy
    exact (IntermediateField.mem_extendScalars hKL).mp (this hy)
  have h2 : ∀ y, y ∈ L → y ∈ L' := by
    have : L ≤ L'.restrictScalars k := by
      rw [hL, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, ← div_mul_cancel₀ (w i) hj]
      have hr : w i / w j ∈ K := IntermediateField.subset_adjoin k _ ⟨i, j, rfl⟩
      exact mul_mem (IntermediateField.algebraMap_mem L' (⟨w i / w j, hr⟩ : K))
        (IntermediateField.mem_adjoin_simple_self K (w j))
    intro y hy
    exact (IntermediateField.mem_restrictScalars k).mp (this hy)
  let e : L' ≃ₐ[k] L :=
    { toFun := fun y => ⟨y.1, h1 _ y.2⟩
      invFun := fun y => ⟨y.1, h2 _ y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : FaithfulSMul K L' := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  rw [← e.trdeg_eq, ← trdeg_add_eq k K (A := L'), trdegEqOne_3 (w j) (transcendentalIntermediateField_3 w hw j hj)]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem isAlgebraicAdjoin_30 {k Ω ι β : Type} [Field k] [Field Ω] [Algebra k Ω] (w : ι → Ω) (s : β → Ω)
    (hw : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range w)) Ω)
    (hc : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (w i)) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) Ω ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) Ω := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range w)) Ω :=
    Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k (Set.range w)) _
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) Ω := by
    refine ⟨fun x => IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range w) ?_ (h1.isAlgebraic x)⟩
    rintro y ⟨⟨i, rfl⟩, -⟩
    exact (hc i).isAlgebraic
  exact ⟨h2, Algebra.IsAlgebraic.extendScalars (R := Algebra.adjoin k (Set.range s))
    (FaithfulSMul.algebraMap_injective _ _)⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem derivationIdentity_85 {k Ω β : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [DecidableEq β]
    (s : β → Ω) (hs : AlgebraicIndependent k s)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range s)) Ω] :
    ∃ D : β → Derivation k Ω Ω, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range s)) Ω :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have h1 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) (IntermediateField.adjoin k (Set.range s)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  have h2 : Algebra.FormallyEtale (IntermediateField.adjoin k (Set.range s)) Ω :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have h3 : Algebra.FormallyEtale (Algebra.adjoin k (Set.range s)) Ω :=
    Algebra.FormallyEtale.comp _ (IntermediateField.adjoin k (Set.range s)) _
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Algebra.adjoin k (Set.range s)) Ω
  let d : β → Derivation k (Algebra.adjoin k (Set.range s)) Ω := fun a =>
    { toFun := fun x => aeval s (pderiv a (hs.repr x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        change aeval s (pderiv a (hs.repr (x * y))) =
          x • aeval s (pderiv a (hs.repr y)) + y • aeval s (pderiv a (hs.repr x))
        rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          hs.aeval_repr, hs.aeval_repr, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul] }
  refine ⟨fun a => ((d a).liftKaehlerDifferential.liftBaseChange Ω ∘ₗ e.symm.toLinearMap).compDer
    (KaehlerDifferential.D k Ω), fun a b => ?_⟩
  have hm : s b ∈ Algebra.adjoin k (Set.range s) := Algebra.subset_adjoin (Set.mem_range_self b)
  have hb : s b = algebraMap (Algebra.adjoin k (Set.range s)) Ω ⟨s b, hm⟩ := rfl
  have hr : hs.repr ⟨s b, hm⟩ = X b := by
    apply hs.aevalEquiv.symm_apply_eq.mpr
    apply Subtype.ext
    change s b = algebraMap (Algebra.adjoin k (Set.range s)) Ω (hs.aevalEquiv (X b))
    rw [hs.algebraMap_aevalEquiv, aeval_X]
  change ((d a).liftKaehlerDifferential.liftBaseChange Ω ∘ₗ e.symm.toLinearMap) (KaehlerDifferential.D k Ω (s b)) = _
  rw [hb, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Derivation.liftKaehlerDifferential_comp_D]
  change aeval s (pderiv a (hs.repr _)) = _
  rw [hr, pderiv_X, Pi.single_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem derivationIdentity (w : S.ι → Ω) (hw : Hom (colLeSpan AlgebraicClosureCarrier w)) [Algebra.IsAlgebraic (S.detIdentity_2 w) Ω] (t : ℕ) (ht : 0 < t)
    (h : algebraicIndependentEqZero AlgebraicClosureCarrier (totalDegreeEqAeval w) = t) : ∃ (s : Fin (t + 1) → Ω) (D : Fin (t + 1) → Derivation AlgebraicClosureCarrier Ω Ω),
      (∀ a, s a ∈ Submodule.span AlgebraicClosureCarrier (Set.range w)) ∧ (∀ i, IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range s)) (w i)) ∧
      ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  have minpolyInProof_5 : Algebra.IsAlgebraic (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range w)) Ω := ‹Algebra.IsAlgebraic (S.detIdentity_2 w) Ω›
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Algebra.IsAlgebraic AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (totalDegreeEqAeval w)) := by
      apply IntermediateField.isAlgebraic_adjoin
      rintro x ⟨a, b, rfl⟩
      rw [hcon a, zero_div]
      exact isIntegral_zero
    have h0 : algebraicIndependentEqZero AlgebraicClosureCarrier (totalDegreeEqAeval w) = 0 := trdeg_eq_zero
    rw [h0] at h
    exact absurd (by exact_mod_cast h : (0 : ℕ) = t) ht.ne
  have htrImpl : Algebra.trdeg AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range w)) = ((t + 1 : ℕ) : Cardinal) := by
    rw [trdegIdentity_18 w hw j hj]
    change algebraicIndependentEqZero AlgebraicClosureCarrier (totalDegreeEqAeval w) + 1 = _
    rw [h]
    push_cast
    rfl
  have mvPowerSeriesPderiv : Algebra.trdeg AlgebraicClosureCarrier Ω = ((t + 1 : ℕ) : Cardinal) := by
    have : FaithfulSMul AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range w)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range w))).injective
    have : FaithfulSMul (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range w)) Ω :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range w)) Ω).injective
    have h0 : Algebra.trdeg (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range w)) Ω = 0 := trdeg_eq_zero
    rw [← trdeg_add_eq AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range w)) (A := Ω), h0, add_zero, htrImpl]
  obtain ⟨c, -, hc⟩ := spanBound_3 (k := AlgebraicClosureCarrier) (K := AlgebraicClosureCarrier) (Ω := Ω) w (t + 1) htrImpl
    (1 : MvPolynomial (Fin (t + 1) × S.ι) Ω) one_ne_zero
  set mvPolynomialInProof_9 : Fin (t + 1) → Ω := fun a => ∑ i, c (a, i) • w i with hsvImpl
  obtain ⟨halg, algebraMapSubscheme⟩ := isAlgebraicAdjoin_30 w mvPolynomialInProof_9 minpolyInProof_5 hc
  have hT : IsTranscendenceBasis AlgebraicClosureCarrier mvPolynomialInProof_9 :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite AlgebraicClosureCarrier mvPolynomialInProof_9 (by rw [Cardinal.mk_fin, mvPowerSeriesPderiv])
  obtain ⟨D, hD⟩ := derivationIdentity_85 mvPolynomialInProof_9 hT.1
  refine ⟨mvPolynomialInProof_9, D, fun a => ?_, hc, hD⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)


namespace SubringAppAlgCoeMkData
variable (T : SubringAppAlgCoeMkData S Ω) {u n m : ℕ}
theorem aevalIdentity_480 {k A σ : Type} [Field k] [Field A] [Algebra k A] [DecidableEq σ] (x : σ → A)
    (D : Derivation k A A) (a : σ) (h : ∀ b, D (x b) = if a = b then 1 else 0)
    (P : MvPolynomial σ k) : D (aeval x P) = aeval x (pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, pderiv_X]
    by_cases hab : a = b
    · subst hab; simp [mul_comm]
    · simp [hab, mul_comm, Pi.single_apply, Ne.symm hab]

theorem pderivLeN {k σ : Type} [CommSemiring k] (P : MvPolynomial σ k) (a : σ) (n : ℕ)
    (h : P.totalDegree ≤ n + 1) : (pderiv a P).totalDegree ≤ n := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single a 1 ∈ P.support := by
    rw [mem_support_iff]; intro h0; apply hm; rw [h0, zero_mul]
  have h2 := le_totalDegree h1
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at h2
  omega

theorem algebraicIndependent_36 {k A σ : Type} [Field k] [CharZero k] [Field A] [Algebra k A] [DecidableEq σ] (x : σ → A)
    (D : σ → Derivation k A A) (h : ∀ a b, D a (x b) = if a = b then 1 else 0) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff]
  have base : ∀ P : MvPolynomial σ k, P = C (P.coeff 0) → aeval x P = 0 → P = 0 := by
    intro P hc hP
    rw [hc, aeval_C] at hP
    rw [hc, (map_eq_zero_iff _ (algebraMap k A).injective).mp hP, C_0]
  suffices H : ∀ n : ℕ, ∀ P : MvPolynomial σ k, P.totalDegree ≤ n → aeval x P = 0 → P = 0 from
    fun P hP => H _ P le_rfl hP
  intro n
  induction n with
  | zero =>
    intro P hd hP
    exact base P (totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)) hP
  | succ n ih =>
    intro P hd hP
    have hpd : ∀ a, pderiv a P = 0 := fun a =>
      ih _ (pderivLeN P a n hd) (by rw [← aevalIdentity_480 x (D a) a (h a), hP, map_zero])
    refine base P ?_ hP
    ext m
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hm (Finsupp.ext hcon).symm
      have h3 : P.coeff (m - Finsupp.single i 1 + Finsupp.single i 1) *
          ((((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : k) + 1) = 0 := by
        rw [← coeff_pderiv, hpd i]; simp
      have hm' : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      rw [hm'] at h3
      exact (mul_eq_zero.mp h3).resolve_right (Nat.cast_add_one_ne_zero _)

theorem adjoinMembership_33 (T : SubringAppAlgCoeMkData S Ω) (u : ℕ) (i : S.ι) :
    T.w 0 i ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.w u)) := by
  induction u generalizing i with
  | zero => exact Algebra.subset_adjoin ⟨i, rfl⟩
  | succ u ih =>
    refine Algebra.adjoin_le ?_ (ih i)
    rintro _ ⟨j, rfl⟩
    rw [← T.app u]
    show aeval (T.w (u + 1)) (S.F j) ∈ _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem isAlgebraicAdjoin_31 (T : SubringAppAlgCoeMkData S Ω) (u : ℕ) :
    Algebra.IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) Ω := by
  have hw : ∀ j, IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) (T.w u j) :=
    fun j => (T.dNeAdd u j).isAlgebraic
  have h0 : ∀ i, IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) (T.w 0 i) := by
    intro i
    have h1 : IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.w u))) (T.w 0 i) :=
      isAlgebraic_algebraMap (⟨_, T.adjoinMembership_33 u i⟩ : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.w u)))
    exact h1.adjoin_of_forall_isAlgebraic (fun x hx => by obtain ⟨j, rfl⟩ := hx.1; exact hw j)
  have halg := T.alg
  constructor
  intro a
  have ha : IsAlgebraic (S.detIdentity_2 (T.w 0)) a := halg.isAlgebraic a
  have ha' : IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.w 0))) a :=
    IntermediateField.isAlgebraic_adjoin_iff.mp ha
  exact ha'.adjoin_of_forall_isAlgebraic (fun x hx => by obtain ⟨j, rfl⟩ := hx.1; exact h0 j)

theorem valuationEqOne_4 (u : ℕ) : IsTranscendenceBasis AlgebraicClosureCarrier (T.s u) := by
  have := T.isAlgebraicAdjoin_31 u
  exact (algebraicIndependent_36 (T.s u) (T.D u) (T.dual u)).isTranscendenceBasis_iff_isAlgebraic.mpr this
theorem aevalIdentity_614 {ι : Type} (P : MvPolynomial ι AlgebraicClosureCarrier) (n : ℕ) (hP : P.IsHomogeneous n)
    (c : Ω) (x : ι → Ω) : aeval (fun i => c * x i) P = c ^ n * aeval x P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : m.degree = n := by
    have := hP (mem_support_iff.mp hm)
    rwa [Finsupp.degree_eq_weight_one]
  simp only [aeval_monomial, Finsupp.prod]
  have hd' : ∑ i ∈ m.support, m i = n := by rw [← hd]; rfl
  rw [← hd', ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

theorem sumMemRange_22 {ι : Type} (G : MvPolynomial ι AlgebraicClosureCarrier) (N : ℕ) (j : ι) :
    (∑ e ∈ Finset.range (N + 1), homogeneousComponent e G * X j ^ (N - e)).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (homogeneousComponent_isHomogeneous (n := e) (φ := G)).mul (isHomogeneous_X_pow j (N - e))
  have heImpl : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  rwa [Nat.add_sub_cancel' heImpl] at h

theorem aevalIdentity_871 {ι : Type} (y : ι → Ω) (j : ι) (hj : y j ≠ 0) (G : MvPolynomial ι AlgebraicClosureCarrier)
    (N : ℕ) (hN : G.totalDegree ≤ N) :
    aeval y (∑ e ∈ Finset.range (N + 1), homogeneousComponent e G * X j ^ (N - e)) =
      y j ^ N * aeval (fun i => y i / y j) G := by
  have hy : y = fun i => y j * (y i / y j) := funext fun i => by rw [mul_div_cancel₀ _ hj]
  have key : ∀ e ∈ Finset.range (N + 1), aeval y (homogeneousComponent e G * X j ^ (N - e)) =
      y j ^ N * aeval (fun i => y i / y j) (homogeneousComponent e G) := by
    intro e he
    have heImpl : e ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    rw [map_mul, map_pow, aeval_X]
    have h1 : aeval y (homogeneousComponent e G) =
        y j ^ e * aeval (fun i => y i / y j) (homogeneousComponent e G) := by
      rw [← aevalIdentity_614 _ e (homogeneousComponent_isHomogeneous e G), ← hy]
    rw [h1, mul_right_comm, ← pow_add, Nat.add_sub_cancel' heImpl]
  rw [map_sum, Finset.sum_congr rfl key, ← Finset.mul_sum, ← map_sum]
  congr 2
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hN))
    (fun e _ he => homogeneousComponent_eq_zero _ _ (by simpa using he)), sum_homogeneousComponent]

theorem aevalEqZero_161 {ι : Type} (y : ι → Ω) (hH : Hom (colLeSpan AlgebraicClosureCarrier y)) (j : ι) (hj : y j ≠ 0)
    (G : ℕ → MvPolynomial ι AlgebraicClosureCarrier) (n : ℕ)
    (h : ∑ k ∈ Finset.range n, aeval (fun i => y i / y j) (G k) * y j ^ k = 0) :
    ∀ k < n, aeval (fun i => y i / y j) (G k) = 0 := by
  set N := (Finset.range n).sup fun k => (G k).totalDegree with hXIdentity_2
  have hN : ∀ k ∈ Finset.range n, (G k).totalDegree ≤ N := fun k hk =>
    Finset.le_sup (f := fun k => (G k).totalDegree) hk
  set H : ℕ → MvPolynomial ι AlgebraicClosureCarrier := fun k =>
    ∑ e ∈ Finset.range (N + 1), homogeneousComponent e (G k) * X j ^ (N - e) with hHImpl
  have hQ : (∑ k ∈ Finset.range n, X j ^ k * H k) ∈ colLeSpan AlgebraicClosureCarrier y := by
    unfold colLeSpan
    rw [RingHom.mem_ker, map_sum]
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [map_mul, map_pow, aeval_X, hHImpl, aevalIdentity_871 y j hj (G k) N (hN k hk)])]
    rw [← mul_zero (y j ^ N), ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  intro k hk
  have hRangeEqMemRange : k ∈ Finset.range n := Finset.mem_range.mpr hk
  have hc : homogeneousComponent (N + k) (∑ k ∈ Finset.range n, X j ^ k * H k) = X j ^ k * H k := by
    have hhom : ∀ b, (X j ^ b * H b).IsHomogeneous (b + N) := fun b =>
      (isHomogeneous_X_pow j b).mul (sumMemRange_22 (G b) N j)
    rw [map_sum, Finset.sum_eq_single k]
    · rw [homogeneousComponent_of_mem (hhom k)]
      simp [Nat.add_comm]
    · intro b _ hbkImpl
      rw [homogeneousComponent_of_mem (hhom b)]
      simp only [ite_eq_right_iff]
      omega
    · intro hk'; exact absurd hRangeEqMemRange hk'
  have h2 := hH _ hQ (N + k)
  rw [hc] at h2
  unfold colLeSpan at h2
  rw [RingHom.mem_ker, map_mul, map_pow, aeval_X, hHImpl, aevalIdentity_871 y j hj (G k) N (hN k hRangeEqMemRange)] at h2
  simpa [hj] using h2

theorem transcendentalAdjoin_2 {ι : Type} (y : ι → Ω) (hH : Hom (colLeSpan AlgebraicClosureCarrier y)) (j : ι) (hj : y j ≠ 0) :
    Transcendental (adjoin AlgebraicClosureCarrier (totalDegreeEqAeval y)) (y j) := by
  have hE : adjoin AlgebraicClosureCarrier (totalDegreeEqAeval y) = adjoin AlgebraicClosureCarrier (Set.range fun i => y i / y j) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨a, b, rfl⟩
      rw [← div_div_div_cancel_right₀ hj]
      exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨b, rfl⟩)
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact subset_adjoin _ _ ⟨i, j, rfl⟩
  rw [hE, transcendental_adjoin_iff, Algebra.adjoin_range_eq_range_aeval]
  rintro ⟨p, hp0, hp⟩
  apply hp0
  have hc : ∀ k, ∃ G, aeval (fun i => y i / y j) G = (p.coeff k : Ω) := fun k => (p.coeff k).2
  choose G hG using hc
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1), aeval (fun i => y i / y j) (G k) * y j ^ k = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG, Algebra.smul_def]
    rfl
  ext k
  by_cases hk : k < p.natDegree + 1
  · have := aevalEqZero_161 y hH j hj G _ hsum k hk
    rw [hG] at this
    simpa using this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem adjoinInclusion_2 (y : S.ι → Ω) : totalDegreeEqAeval (S.eNNRealIdentity y) ⊆ adjoin AlgebraicClosureCarrier (totalDegreeEqAeval y) := by
  rintro _ ⟨a, b, rfl⟩
  by_cases h : ∀ i, y i = 0
  · have h0 : ∀ c, S.eNNRealIdentity y c = 0 := by
      intro c
      have hy : y = fun i => (0 : Ω) * y i := funext fun i => by simp [h i]
      have hd : S.d ≠ 0 := by have := S.two_le; omega
      show aeval y (S.F c) = 0
      rw [hy, aevalIdentity_614 _ _ (S.isHomogeneousInProof c), zero_pow hd, zero_mul]
    rw [h0 a, h0 b, zero_div]
    exact zero_mem _
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have e : ∀ c, S.eNNRealIdentity y c = y j ^ S.d * aeval (fun i => y i / y j) (S.F c) := by
      intro c
      rw [← aevalIdentity_614 _ _ (S.isHomogeneousInProof c),
        show (fun i => y j * (y i / y j)) = y from funext fun i => mul_div_cancel₀ _ hj]
      rfl
    have m : ∀ c, aeval (fun i => y i / y j) (S.F c) ∈ adjoin AlgebraicClosureCarrier (totalDegreeEqAeval y) := by
      intro c
      have h1 : aeval (fun i => y i / y j) (S.F c) ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range fun i => y i / y j) := by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨_, rfl⟩
      have h2 : Algebra.adjoin AlgebraicClosureCarrier (Set.range fun i => y i / y j) ≤ (adjoin AlgebraicClosureCarrier (totalDegreeEqAeval y)).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact subset_adjoin _ _ ⟨i, j, rfl⟩
      exact h2 h1
    rw [e a, e b, mul_div_mul_left _ _ (pow_ne_zero _ hj)]
    exact div_mem (m a) (m b)

theorem adjoinBound_3 (u : ℕ) : adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w 0)) ≤ adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w u)) := by
  induction u with
  | zero => exact le_rfl
  | succ u ih =>
    refine ih.trans (adjoin_le_iff.mpr ?_)
    rw [← T.app u]
    exact adjoinInclusion_2 _

theorem isAlgebraicInProof_127 {K L : IntermediateField AlgebraicClosureCarrier Ω} (h : K ≤ L) {x : Ω} (hx : IsAlgebraic K x) :
    IsAlgebraic L x :=
  IsAlgebraic.tower_top_of_subalgebra_le (A := K.toSubalgebra) (B := L.toSubalgebra) h hx

theorem trdegIdentity_6 (u : ℕ) : Algebra.trdeg AlgebraicClosureCarrier (T.Φ u) = T.t := by
  have mvPowerSeriesPderiv : Algebra.trdeg AlgebraicClosureCarrier Ω = T.t + 1 := by
    rw [← (T.valuationEqOne_4 u).cardinalMk_eq_trdeg]
    simp
  obtain ⟨j, hj⟩ : ∃ j, T.w u j ≠ 0 := by
    by_contra h
    push Not at h
    have hr : Set.range (T.w u) ⊆ ((⊥ : Submodule AlgebraicClosureCarrier Ω) : Set Ω) := by
      rintro _ ⟨i, rfl⟩
      simp [h i]
    have h0 : T.s u 0 = 0 := by
      have := Submodule.span_le.mpr hr (T.inlDualMem u 0)
      simpa using this
    exact (T.valuationEqOne_4 u).1.ne_zero 0 h0
  have hE : adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w u)) ≤ T.Φ u :=
    adjoin_le_iff.mpr fun x hx => subset_adjoin _ _ (Or.inl hx)
  have htrImpl : Transcendental (T.Φ u) (T.w u j) := by
    intro halg
    have hclosureImpl : T.Φ u ≤ (algebraicClosure (adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w u))) Ω).restrictScalars AlgebraicClosureCarrier := by
      refine adjoin_le_iff.mpr ?_
      rintro x (hx | hx)
      · exact mem_algebraicClosure_iff.mpr
          (isAlgebraic_algebraMap (⟨x, subset_adjoin _ _ hx⟩ : adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w u))))
      · exact mem_algebraicClosure_iff.mpr (isAlgebraicInProof_127 (T.adjoinBound_3 u) (T.isAlgebraicAdjoin_20 x hx))
    have h1 : IsAlgebraic (algebraicClosure (adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w u))) Ω) (T.w u j) :=
      isAlgebraicInProof_127 hclosureImpl halg
    exact transcendentalAdjoin_2 (T.w u) (T.hom u) j hj (h1.restrictScalars _)
  have : FaithfulSMul AlgebraicClosureCarrier (T.Φ u) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap AlgebraicClosureCarrier (T.Φ u)).injective
  have : FaithfulSMul (T.Φ u) Ω :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (T.Φ u) Ω).injective
  have haddImpl := _root_.trdeg_add_eq AlgebraicClosureCarrier (T.Φ u) (A := Ω)
  have : Algebra.Transcendental (T.Φ u) Ω := ⟨⟨_, htrImpl⟩⟩
  have h1 : 1 ≤ Algebra.trdeg (T.Φ u) Ω := Cardinal.one_le_iff_pos.mpr (_root_.trdeg_pos (T.Φ u) Ω)
  have lower : (T.t : Cardinal) ≤ Algebra.trdeg AlgebraicClosureCarrier (T.Φ u) := by
    have hle := (T.adjoinBound_3 u).trans hE
    have := _root_.trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    rw [← T.trdeg]
    exact this
  have ha : Algebra.trdeg AlgebraicClosureCarrier (T.Φ u) + 1 ≤ T.t + 1 := by
    rw [← mvPowerSeriesPderiv, ← haddImpl]
    gcongr
  have hlt : Algebra.trdeg AlgebraicClosureCarrier (T.Φ u) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans ha) (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := T.t + 1))
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hn] at ha lower ⊢
  norm_cast at ha lower ⊢
  omega
theorem valueNeZero_427 (u : ℕ) : T.s u 0 ≠ 0 := by
  intro h
  have := T.dual u 0 0
  rw [h, map_zero] at this
  simp at this

theorem submoduleSpanInductionMem_3 (u : ℕ) (i : S.ι) (x : Ω) (hx : x ∈ Submodule.span AlgebraicClosureCarrier (Set.range (T.w u))) :
    x / T.w u i ∈ T.Φ u := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact subset_adjoin AlgebraicClosureCarrier _ (Or.inl ⟨j, i, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [add_div]; exact add_mem hy hz
  | smul c y _ hy => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ c) hy

theorem leAntisymmSupLeEq_14 (u : ℕ) : T.Φ u ⊔ AlgebraicClosureCarrier⟮T.s u 0⟯ = T.polynomialMvPolynomial_6 u := by
  apply le_antisymm
  · exact sup_le (T.unfoldAdjoinLeIffLe u) (adjoin_simple_le_iff.2 (T.submoduleSpanMem u 0))
  · apply adjoin_le_iff.2
    rintro x (⟨i, rfl⟩ | hz)
    · by_cases hw : T.w u i = 0
      · rw [hw]; exact zero_mem _
      · have h1 := T.submoduleSpanInductionMem_3 u i (T.s u 0) (T.inlDualMem u 0)
        have h2 : T.w u i = (T.s u 0 / T.w u i)⁻¹ * T.s u 0 := by
          field_simp [T.valueNeZero_427 u]
        rw [h2]
        exact mul_mem ((le_sup_left : T.Φ u ≤ _) (inv_mem h1))
          ((le_sup_right : AlgebraicClosureCarrier⟮T.s u 0⟯ ≤ _) (mem_adjoin_simple_self AlgebraicClosureCarrier _))
    · exact (le_sup_left : T.Φ u ≤ _) (subset_adjoin AlgebraicClosureCarrier _ (Or.inr hz))

theorem isAlgebraicInProof_121 (u : ℕ) (h : IsAlgebraic (T.Φ u) (T.s u 0)) : Algebra.IsAlgebraic (T.Φ u) Ω := by
  let K : IntermediateField (T.Φ u) Ω := (T.Φ u)⟮T.s u 0⟯
  have hK : K.restrictScalars AlgebraicClosureCarrier = T.polynomialMvPolynomial_6 u := by
    rw [← T.leAntisymmSupLeEq_14 u]
    exact IntermediateField.restrictScalars_adjoin_eq_sup AlgebraicClosureCarrier (T.Φ u) {T.s u 0}
  have hle : ∀ b ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)), b ∈ K := by
    intro b hb
    have : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) ≤ (T.polynomialMvPolynomial_6 u).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact T.submoduleSpanMem u a
    have hb' := this hb
    rw [← hK] at hb'
    exact hb'
  let B := Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))
  let f : B →+* K :=
    { toFun := fun b => ⟨b.1, hle b.1 b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra B K := f.toAlgebra
  have : IsScalarTower B K Ω := .of_algebraMap_eq fun _ => rfl
  have hB : Algebra.IsAlgebraic B Ω := (T.valuationEqOne_4 u).isAlgebraic
  have : Algebra.IsAlgebraic K Ω :=
    ⟨fun x => (hB.isAlgebraic x).extendScalars (fun a b hab => Subtype.ext (show (a : Ω) = b from congrArg (fun k : K => (k : Ω)) hab))⟩
  have : Algebra.IsAlgebraic (T.Φ u) K := isAlgebraic_adjoin_simple h.isIntegral
  exact Algebra.IsAlgebraic.trans (T.Φ u) K Ω

theorem transcendentalIdentity (u : ℕ) : Transcendental (T.Φ u) (T.s u 0) ∧ T.Φ u ⊔ AlgebraicClosureCarrier⟮T.s u 0⟯ = T.polynomialMvPolynomial_6 u := by
  refine ⟨fun h => ?_, T.leAntisymmSupLeEq_14 u⟩
  have := T.isAlgebraicInProof_121 u h
  have : FaithfulSMul AlgebraicClosureCarrier (T.Φ u) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul (T.Φ u) Ω := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h1 := trdeg_add_eq AlgebraicClosureCarrier (T.Φ u) (A := Ω)
  rw [trdeg_eq_zero (R := T.Φ u) (A := Ω), add_zero, T.trdegIdentity_6 u, ← (T.valuationEqOne_4 u).cardinalMk_eq_trdeg,
    Cardinal.mk_fin] at h1
  exact absurd (Nat.cast_injective h1) (by omega)
theorem adjoinBound_5 (u : ℕ) : adjoin AlgebraicClosureCarrier (Set.range (T.w 0)) ≤ adjoin AlgebraicClosureCarrier (Set.range (T.w u)) := by
  induction u with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans (adjoin_le_iff.mpr ?_)
    rintro _ ⟨i, rfl⟩
    rw [← T.app k]
    show (aeval (T.w (k + 1))) (S.F i) ∈ adjoin AlgebraicClosureCarrier (Set.range (T.w (k + 1)))
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem liftEqAdjoin (u : ℕ) : lift (adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) = adjoin AlgebraicClosureCarrier (Set.range (T.s u)) := by
  rw [lift_adjoin, ← Set.range_comp]
  rfl



theorem restrictScalarsIdentity (u : ℕ) : restrictScalars AlgebraicClosureCarrier (adjoin (lift (adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))))
    (Set.range (T.w u) ∪ (T.Z : Set Ω))) = T.polynomialMvPolynomial_6 u := by
  rw [restrictScalars_adjoin]
  refine le_antisymm (adjoin_le_iff.mpr (Set.union_subset (lift_le _) (subset_adjoin _ _))) ?_
  exact adjoin.mono _ _ _ Set.subset_union_right

theorem finiteDimensionalLift (u : ℕ) : FiniteDimensional (lift (adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))))
    (adjoin (lift (adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω))) := by
  set K := lift (adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) with hK
  have hKs : K = adjoin AlgebraicClosureCarrier (Set.range (T.s u)) := T.liftEqAdjoin u
  have hw : ∀ i, IsIntegral K (T.w u i) := by
    intro i
    have hle : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) ≤ K.toSubalgebra := by
      rw [hKs]; exact algebra_adjoin_le_adjoin _ _
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hle).toRingHom (RingHom.id Ω)
      (RingHom.ext fun _ => rfl) (T.dNeAdd u i)
  have distInProof_12 : FiniteDimensional K (adjoin K (Set.range (T.w u))) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact hw i
  apply finiteDimensional_adjoin
  rintro x (⟨i, rfl⟩ | hx)
  · exact hw i
  · set E₀ := adjoin K (Set.range (T.w u))
    have hM : (adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w 0))).toSubalgebra ≤ (restrictScalars AlgebraicClosureCarrier E₀).toSubalgebra := by
      show adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w 0)) ≤ restrictScalars AlgebraicClosureCarrier E₀
      have h1 : adjoin AlgebraicClosureCarrier (Set.range (T.w u)) ≤ restrictScalars AlgebraicClosureCarrier E₀ := by
        rw [restrictScalars_adjoin]; exact adjoin.mono _ _ _ Set.subset_union_right
      have h2 := (T.adjoinBound_5 u).trans h1
      refine adjoin_le_iff.mpr ?_
      rintro _ ⟨i, j, rfl⟩
      exact div_mem (h2 (subset_adjoin _ _ ⟨i, rfl⟩)) (h2 (subset_adjoin _ _ ⟨j, rfl⟩))
    have ha : IsAlgebraic E₀ x := (T.isAlgebraicAdjoin_20 x hx).tower_top_of_subalgebra_le hM
    exact isIntegral_trans (R := K) (A := E₀) x (isAlgebraic_iff_isIntegral.mp ha)

theorem finiteDimensionalAdjoin_4 (u : ℕ) : FiniteDimensional (adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (T.polynomialMvPolynomial_6 u) := by
  have hmem : ∀ x, x ∈ adjoin (lift (adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω)) ↔
      x ∈ T.polynomialMvPolynomial_6 u := fun x => by
    have h := SetLike.ext_iff.mp (T.restrictScalarsIdentity u) x
    rwa [mem_restrictScalars] at h
  have := T.finiteDimensionalLift u
  let e : adjoin (lift (adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)))) (Set.range (T.w u) ∪ (T.Z : Set Ω)) ≃+* T.polynomialMvPolynomial_6 u :=
    { toFun := fun x => ⟨x.1, (hmem x.1).1 x.2⟩, invFun := fun x => ⟨x.1, (hmem x.1).2 x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl,
      map_add' := fun _ _ => rfl }
  exact Module.Finite.of_equiv_equiv (liftAlgEquiv (adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)))).symm.toRingEquiv e
    (RingHom.ext fun _ => rfl)
theorem valueEqZero_1027 (u : ℕ) (E : Derivation AlgebraicClosureCarrier Ω Ω) (hE : ∀ c, E (T.s u c) = 0) (x : Ω) : E x = 0 := by
  classical
  have h0 : ∀ y ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)), E y = 0 := by
    intro y hy
    have := E.eqOn_adjoin (D2 := 0) (s := Set.range (T.s u)) (by rintro _ ⟨c, rfl⟩; simpa using hE c) hy
    simpa using this
  let E' : Derivation (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) Ω Ω :=
    { toFun := E, map_add' := E.map_add,
      map_smul' := fun k y => by
        show E ((k : Ω) * y) = (k : Ω) * E y
        rw [E.leibniz, h0 _ k.2, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := E.map_one_eq_zero,
      leibniz' := E.leibniz }
  have hEImpl : ∀ y, E' y = E y := fun _ => rfl
  have := (T.valuationEqOne_4 u).isAlgebraic
  obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) x
  have hex : ∃ n, ∃ q : Polynomial (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))),
      q ≠ 0 ∧ Polynomial.aeval x q = 0 ∧ q.natDegree = n := ⟨_, p, hp0, hpx, rfl⟩
  obtain ⟨q, hq0Impl, evalDerivative_2, hqnImpl⟩ := Nat.find_spec hex
  have hPolynomialIdentity_14 : ∀ r : Polynomial (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))), r ≠ 0 → Polynomial.aeval x r = 0 →
      q.natDegree ≤ r.natDegree := fun r hr hrx => hqnImpl ▸ Nat.find_min' hex ⟨r, hr, hrx, rfl⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Ω).injective
  have hdegImpl : q.natDegree ≠ 0 := by
    intro h
    have hValuation_7 := evalDerivative_2
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.aeval_C] at hValuation_7
    have hc : q.coeff 0 = 0 := Subtype.ext hValuation_7
    exact hq0Impl (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
  have hPolynomialDistinct_5 : Polynomial.derivative q ≠ 0 := fun h =>
    hdegImpl (Polynomial.derivative_eq_zero.1 h)
  have hlt : (Polynomial.derivative q).natDegree < q.natDegree := Polynomial.natDegree_derivative_lt hdegImpl
  have hdx : Polynomial.aeval x (Polynomial.derivative q) ≠ 0 := fun h =>
    absurd (hPolynomialIdentity_14 _ hPolynomialDistinct_5 h) (not_le.2 hlt)
  have key := E'.map_aeval q x
  rw [evalDerivative_2, map_zero] at key
  rw [← hEImpl]
  exact (smul_eq_zero.1 key.symm).resolve_left hdx

theorem derivationCommutatorApplyEq (u : ℕ) (a b : Fin (T.t + 1)) (z : Ω) : T.D u a (T.D u b z) = T.D u b (T.D u a z) := by
  have h := T.valueEqZero_1027 u ⁅T.D u a, T.D u b⁆ (fun c => by
    rw [Derivation.commutator_apply, T.dual u b c, T.dual u a c]
    split_ifs <;> simp) z
  rw [Derivation.commutator_apply, sub_eq_zero] at h
  exact h

theorem nilConsEq_15 (u : ℕ) {l l' : List (Fin (T.t + 1))} (h : l.Perm l') (g : Ω) : aevalEqPolynomial (T.D u) l g = aevalEqPolynomial (T.D u) l' g := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (T.D u x) ih
  | swap x y l => exact T.derivationCommutatorApplyEq u y x _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem lMembership_11 (K L : IntermediateField AlgebraicClosureCarrier Ω) (hKL : K ≤ L) (D : Derivation AlgebraicClosureCarrier Ω Ω)
    (hD : ∀ y ∈ K, D y ∈ K) (f : Ω) (hf : f ∈ L) (ha : IsAlgebraic K f) : D f ∈ L := by
  have key : ∀ p : Polynomial K, Polynomial.aeval f p ∈ L ∧
      D (Polynomial.aeval f p) - Polynomial.aeval f (Polynomial.derivative p) * D f ∈ L := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      refine ⟨by simpa using add_mem hp.1 hq.1, ?_⟩
      have := add_mem hp.2 hq.2
      convert this using 1
      simp only [map_add, Polynomial.derivative_add]
      ring
    | monomial n c =>
      have hc : (c : Ω) ∈ L := hKL c.2
      have hDrestrict : D c ∈ L := hKL (hD c c.2)
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
      refine ⟨mul_mem hc (pow_mem hf n), ?_⟩
      have e : D (algebraMap K Ω c * f ^ n) - algebraMap K Ω (c * n) * f ^ (n - 1) * D f = f ^ n * D c := by
        rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply]
        ring
      rw [e]
      exact mul_mem (pow_mem hf n) hDrestrict
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective
  have hsep : (minpoly K f).Separable := (minpoly.irreducible ha.isIntegral).separable
  have hq := hsep.aeval_derivative_ne_zero (minpoly.aeval K f)
  obtain ⟨-, h2⟩ := key (minpoly K f)
  obtain ⟨h3, -⟩ := key (Polynomial.derivative (minpoly K f))
  rw [minpoly.aeval, map_zero, zero_sub] at h2
  have h4 := neg_mem h2
  rw [neg_neg] at h4
  have h5 : D f = (Polynomial.aeval f (Polynomial.derivative (minpoly K f)))⁻¹ *
      (Polynomial.aeval f (Polynomial.derivative (minpoly K f)) * D f) := by
    field_simp
  rw [h5]
  exact mul_mem (inv_mem h3) h4

theorem powIdentity_1217 (D : Derivation AlgebraicClosureCarrier Ω Ω) (z : Ω) (hz : z ≠ 0) (e : ℤ) :
    D (z ^ e) = (e : Ω) * z ^ e / z * D z := by
  cases e with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      field_simp
  | negSucc n =>
    rw [zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Int.cast_negSucc, Nat.add_sub_cancel]
    rw [pow_succ]
    field_simp
    ring

theorem submoduleSpanInductionMem (T : SubringAppAlgCoeMkData S Ω) (u : ℕ) (z : Ω) (hz : ∀ i, T.w u i / z ∈ T.Φ u) (y : Ω)
    (hy : y ∈ Submodule.span AlgebraicClosureCarrier (Set.range (T.w u))) : y / z ∈ T.Φ u := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hz i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_div_assoc]
    exact (T.Φ u).smul_mem hx

theorem adjoinBound_6 (T : SubringAppAlgCoeMkData S Ω) (u : ℕ) :
    adjoin AlgebraicClosureCarrier (Set.range fun b => T.s u b / T.s u 0) ≤ T.Φ u := by
  rw [adjoin_le_iff]
  rintro _ ⟨b, rfl⟩
  have h1 : ∀ i, T.s u 0 / T.w u i ∈ T.Φ u := fun i =>
    submoduleSpanInductionMem T u (T.w u i) (fun j => subset_adjoin _ _ (Or.inl ⟨j, i, rfl⟩)) _ (T.inlDualMem u 0)
  have h2 : ∀ i, T.w u i / T.s u 0 ∈ T.Φ u := fun i => by
    rw [← inv_div]
    exact inv_mem (h1 i)
  exact submoduleSpanInductionMem T u (T.s u 0) h2 _ (T.inlDualMem u b)

theorem adjoinMembership_26 (T : SubringAppAlgCoeMkData S Ω) (u : ℕ) (a : Fin (T.t + 1)) (y : Ω)
    (hy : y ∈ adjoin AlgebraicClosureCarrier (Set.range fun b => T.s u b / T.s u 0)) :
    (T.s u 0 • T.D u a) y ∈ adjoin AlgebraicClosureCarrier (Set.range fun b => T.s u b / T.s u 0) := by
  have hs0 : T.s u 0 ≠ 0 := (T.transcendentalIdentity u).1.ne_zero
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    have e : (T.s u 0 • T.D u a) (T.s u b / T.s u 0) =
        (if a = b then 1 else 0) - T.s u b / T.s u 0 * (if a = 0 then 1 else 0) := by
      rw [Derivation.smul_apply, Derivation.leibniz_div, T.dual, T.dual]
      simp only [smul_eq_mul]
      field_simp
    rw [e]
    refine sub_mem ?_ (mul_mem (subset_adjoin _ _ ⟨b, rfl⟩) ?_)
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
  | algebraMap x =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem transcendentalInProof_41 (K : IntermediateField AlgebraicClosureCarrier Ω) (A : Subalgebra K Ω) (L : IntermediateField AlgebraicClosureCarrier Ω)
    (h : ∀ y ∈ A, y ∈ L) (x : Ω) (hx : Transcendental L x) : Transcendental A x := by
  let i : A →+* L :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact Transcendental.of_ringHom_of_comp_eq i (RingHom.id Ω) hx
    (fun y z hyz => Subtype.ext (congrArg Subtype.val hyz :)) (RingHom.ext fun _ => rfl)

theorem isAlgebraicInProof_84 (B : Subalgebra AlgebraicClosureCarrier Ω) (K : IntermediateField AlgebraicClosureCarrier Ω) (A : Subalgebra K Ω)
    (h : ∀ y ∈ B, y ∈ A) (x : Ω) (hx : IsAlgebraic B x) : IsAlgebraic A x := by
  let i : B →+* A :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact hx.ringHom_of_comp_eq i (RingHom.id Ω)
    (fun y z hyz => Subtype.ext (congrArg Subtype.val hyz :)) (RingHom.ext fun _ => rfl)

theorem transcendentalAdjoin_3 (K : IntermediateField AlgebraicClosureCarrier Ω) (x y : Ω) (hx : Transcendental K x)
    (hy : Transcendental (Algebra.adjoin K {x}) y) : Transcendental (Algebra.adjoin K {y}) x := by
  have hvImpl : AlgebraicIndependent K (fun o : Option Unit => o.elim y (fun _ => x)) := by
    refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 hx, ?_⟩
    rw [Set.range_const]
    exact hy
  have hg : Function.Injective (fun o : Option Unit => o.elim (some ()) (fun _ => none)) := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have hw : AlgebraicIndependent K (fun o : Option Unit => o.elim x (fun _ => y)) := by
    convert hvImpl.comp _ hg using 1
    funext o
    cases o <;> rfl
  have h2 := (AlgebraicIndependent.option_iff.1 hw).2
  rw [Set.range_const] at h2
  exact h2

theorem isAlgebraicGt_4 (T : SubringAppAlgCoeMkData S Ω) (u : ℕ) (f : Ω) (hf : f ∈ T.Φ u) :
    IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range fun b => T.s u b / T.s u 0)) f := by
  have hs0 : T.s u 0 ≠ 0 := (T.transcendentalIdentity u).1.ne_zero
  have hAdjoinBoundIdentity := adjoinBound_6 T u
  by_contra htrImpl
  have hsub : ∀ y ∈ Algebra.adjoin (adjoin AlgebraicClosureCarrier (Set.range fun b => T.s u b / T.s u 0)) {f}, y ∈ T.Φ u := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hf
    | algebraMap r => exact hAdjoinBoundIdentity r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have ht2Impl := transcendentalAdjoin_3 _ f (T.s u 0) htrImpl
    (transcendentalInProof_41 _ _ (T.Φ u) hsub _ (T.transcendentalIdentity u).1)
  have hsub2 : ∀ y ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)),
      y ∈ Algebra.adjoin (adjoin AlgebraicClosureCarrier (Set.range fun b => T.s u b / T.s u 0)) {T.s u 0} := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      have e : T.s u b = algebraMap (adjoin AlgebraicClosureCarrier (Set.range fun b => T.s u b / T.s u 0)) Ω
          ⟨T.s u b / T.s u 0, subset_adjoin _ _ ⟨b, rfl⟩⟩ * T.s u 0 := by
        simp [IntermediateField.algebraMap_apply, div_mul_cancel₀ _ hs0]
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply AlgebraicClosureCarrier (adjoin AlgebraicClosureCarrier (Set.range fun b => T.s u b / T.s u 0)) Ω]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have halg : Algebra.IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) Ω := (T.valuationEqOne_4 u).isAlgebraic
  exact ht2Impl (isAlgebraicInProof_84 _ _ _ hsub2 f (halg.isAlgebraic f))

theorem neZeroHD {g : Ω} {e : ℤ} (h : T.IsIntegralAdjoinCondition_2 u g e) (a) : T.IsIntegralAdjoinCondition_2 u (T.D u a g) (e - 1) := by
  have hs0 : T.s u 0 ≠ 0 := (T.transcendentalIdentity u).1.ne_zero
  have hf : g / T.s u 0 ^ e ∈ T.Φ u := h
  have hD' : (T.s u 0 • T.D u a) (g / T.s u 0 ^ e) ∈ T.Φ u :=
    lMembership_11 _ (T.Φ u) (adjoinBound_6 T u) _ (adjoinMembership_26 T u a) _ hf
      (isAlgebraicGt_4 T u _ hf)
  show T.D u a g / T.s u 0 ^ (e - 1) ∈ T.Φ u
  have key : T.D u a g / T.s u 0 ^ (e - 1) = (T.s u 0 • T.D u a) (g / T.s u 0 ^ e) +
      (e : Ω) * (if a = 0 then 1 else 0) * (g / T.s u 0 ^ e) := by
    rw [Derivation.smul_apply, Derivation.leibniz_div, powIdentity_1217 _ _ hs0, T.dual]
    simp only [smul_eq_mul]
    rw [zpow_sub_one₀ hs0]
    have hz : T.s u 0 ^ e ≠ 0 := zpow_ne_zero e hs0
    field_simp
    ring
  rw [key]
  refine add_mem hD' (mul_mem (mul_mem (intCast_mem _ e) ?_) hf)
  split_ifs
  · exact one_mem _
  · exact zero_mem _
theorem aevalMembership_42 (u : ℕ) (j : S.ι) (P : S.R) (m : ℕ) (hP : P.IsHomogeneous m) :
    aeval (T.w u) P / T.w u j ^ m ∈ T.Φ u := by
  have hr : ∀ i, T.w u i / T.w u j ∈ T.Φ u := fun i =>
    (subset_adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w u) ∪ T.Z) (Or.inl ⟨i, j, rfl⟩) : _)
  rw [P.as_sum]
  rw [map_sum, Finset.sum_div]
  refine sum_mem fun α hα => ?_
  have hdegImpl : α.degree = m := by
    have := hP (mem_support_iff.mp hα)
    rw [Finsupp.degree_eq_weight_one]; exact this
  rw [aeval_monomial, mul_div_assoc]
  refine mul_mem (IntermediateField.algebraMap_mem _ _) ?_
  have hp : (α.prod fun i k => T.w u i ^ k) / T.w u j ^ m = α.prod fun i k => (T.w u i / T.w u j) ^ k := by
    have coeffInProof_54 : ∑ i ∈ α.support, α i = m := hdegImpl
    rw [← coeffInProof_54, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_pow]
  rw [hp]
  exact prod_mem fun i _ => pow_mem (hr i) _

theorem kMembership_17 {ι : Type} (K : IntermediateField AlgebraicClosureCarrier Ω) (f : ι → Ω) (c y : Ω)
    (hy : y ∈ Submodule.span AlgebraicClosureCarrier (Set.range f)) (hf : ∀ i, f i / c ∈ K) : y / c ∈ K := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hf i
  | zero => rw [zero_div]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_div_assoc]; exact K.smul_mem hx

theorem powMemAdd_14 (u : ℕ) (hs : T.s (u + 1) 0 ≠ 0) :
    T.s u 0 / T.s (u + 1) 0 ^ S.d ∈ T.Φ (u + 1) := by
  obtain ⟨j, hj⟩ : ∃ j, T.w (u + 1) j ≠ 0 := by
    by_contra h
    push Not at h
    apply hs
    have h0 := T.inlDualMem (u + 1) 0
    have : Set.range (T.w (u + 1)) ⊆ {0} := by
      rintro _ ⟨i, rfl⟩; exact h i
    have h1 := Submodule.span_mono (R := AlgebraicClosureCarrier) this h0
    simpa using h1
  have h1 : T.s u 0 / T.w (u + 1) j ^ S.d ∈ T.Φ (u + 1) := by
    refine kMembership_17 _ (T.w u) _ _ (T.inlDualMem u 0) fun i => ?_
    have : T.w u i = aeval (T.w (u + 1)) (S.F i) := by
      rw [← T.app u]; rfl
    rw [this]
    exact aevalMembership_42 T (u + 1) j _ _ (S.isHomogeneousInProof i)
  have h2 : T.s (u + 1) 0 / T.w (u + 1) j ∈ T.Φ (u + 1) := by
    refine kMembership_17 _ (T.w (u + 1)) _ _ (T.inlDualMem (u + 1) 0) fun i => ?_
    exact (subset_adjoin AlgebraicClosureCarrier (totalDegreeEqAeval (T.w (u + 1)) ∪ T.Z) (Or.inl ⟨i, j, rfl⟩) : _)
  have he : T.s u 0 / T.s (u + 1) 0 ^ S.d =
      (T.s u 0 / T.w (u + 1) j ^ S.d) / (T.s (u + 1) 0 / T.w (u + 1) j) ^ S.d := by
    rw [div_pow]
    field_simp
  rw [he]
  exact div_mem h1 (pow_mem h2 _)

theorem powMemAdd_15 (u : ℕ) (hs : ∀ v, T.s v 0 ≠ 0) (J : ℕ) :
    T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
  induction J with
  | zero => simp [div_self (hs u)]
  | succ J ih =>
    have he : T.s u 0 / T.s (u + (J + 1)) 0 ^ (S.d ^ (J + 1)) =
        (T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J)) * (T.s (u + J) 0 / T.s (u + J + 1) 0 ^ S.d) ^ (S.d ^ J) := by
      have h1 := hs (u + J)
      have h2 := hs (u + J + 1)
      rw [← add_assoc, pow_succ, pow_mul', div_pow, ← pow_mul]
      field_simp
    rw [he]
    exact mul_mem (T.leInductionLeRflLe (by omega) ih) (pow_mem (powMemAdd_14 T (u + J) (hs _)) _)

theorem transcendentalNeZero_2 {g : Ω} {e : ℤ} (h : T.IsIntegralAdjoinCondition_2 u g e) (J : ℕ) : T.IsIntegralAdjoinCondition_2 (u + J) g (S.d ^ J * e) := by
  have hs : ∀ v, T.s v 0 ≠ 0 := fun v => ((T.valuationEqOne_4 v).1.transcendental 0).ne_zero
  have hx := powMemAdd_15 T u hs J
  have hg : g / T.s u 0 ^ e ∈ T.Φ (u + J) := T.leInductionLeRflLe (by omega) h
  have he : g / T.s (u + J) 0 ^ ((S.d : ℤ) ^ J * e) =
      g / T.s u 0 ^ e * (T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J)) ^ e := by
    have h1 := hs u
    have h2 := hs (u + J)
    rw [div_zpow, ← zpow_natCast (T.s (u + J) 0) (S.d ^ J), ← zpow_mul]
    push_cast
    field_simp
  show g / T.s (u + J) 0 ^ ((S.d : ℤ) ^ J * e) ∈ T.Φ (u + J)
  rw [he]
  exact mul_mem hg (zpow_mem hx e)
theorem kMembership_21 (w : S.ι → Ω) (K : IntermediateField AlgebraicClosureCarrier Ω) (hK : totalDegreeEqAeval w ⊆ K) (j : S.ι)
    (s : Ω) (hs : s ∈ Submodule.span AlgebraicClosureCarrier (Set.range w)) : s / w j ∈ K := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hK ⟨i, j, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem K c) hx

theorem valueNeZero_431 (w : S.ι → Ω) (s : Ω) (hs : s ∈ Submodule.span AlgebraicClosureCarrier (Set.range w))
    (h : s ≠ 0) : ∃ j, w j ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  clear h
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hc i
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | smul c x _ hx => rw [hx, smul_zero]

theorem aevalMemK_2 (w : S.ι → Ω) (K : IntermediateField AlgebraicClosureCarrier Ω) (hK : totalDegreeEqAeval w ⊆ K) (s : Ω)
    (hs : s ∈ Submodule.span AlgebraicClosureCarrier (Set.range w)) (m : ℕ) (P : S.R) (hP : P.IsHomogeneous m) :
    aeval w P / s ^ m ∈ K := by
  rw [aeval_def, eval₂_eq', Finset.sum_div]
  refine sum_mem fun d hd => ?_
  have hdm : ∑ i, d i = m := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hP (mem_support_iff.mp hd)
  by_cases hs0 : s = 0
  · subst hs0
    by_cases hm : m = 0
    · subst hm
      have hd0Impl : ∀ i, d i = 0 := fun i => by
        have := Finset.sum_eq_zero_iff.mp hdm i (Finset.mem_univ i)
        exact this
      have : ∏ i, w i ^ d i = 1 := Finset.prod_eq_one fun i _ => by rw [hd0Impl i, pow_zero]
      rw [this, pow_zero, mul_one, div_one]
      exact IntermediateField.algebraMap_mem K _
    · rw [zero_pow hm, _root_.div_zero]
      exact zero_mem K
  · obtain ⟨j, hj⟩ := valueNeZero_431 w s hs hs0
    have hsj := kMembership_21 w K hK j s hs
    have h1 : ∏ i, (w i / w j) ^ d i = (∏ i, w i ^ d i) / w j ^ m := by
      simp_rw [div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum Finset.univ d (w j), hdm]
    have key : (algebraMap AlgebraicClosureCarrier Ω (P.coeff d) * ∏ i, w i ^ d i) / s ^ m =
        algebraMap AlgebraicClosureCarrier Ω (P.coeff d) * (∏ i, (w i / w j) ^ d i) / (s / w j) ^ m := by
      rw [h1, div_pow]
      field_simp
    rw [key]
    exact div_mem (mul_mem (IntermediateField.algebraMap_mem K _) (prod_mem fun i _ => pow_mem (hK ⟨i, j, rfl⟩) _))
      (pow_mem hsj _)

theorem isIntegralAeval_6 (A : Subalgebra AlgebraicClosureCarrier Ω) (w : S.ι → Ω) (hw : ∀ i, IsIntegral A (w i)) (P : S.R) :
    IsIntegral A (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply AlgebraicClosureCarrier A Ω a]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hw i)

theorem aevalInProof_36 {P : S.R} (h : P.IsHomogeneous m) : T.IsIntegralAdjoinCondition_2 u (aeval (T.w u) P) m ∧ T.Int u (aeval (T.w u) P) := by
  refine ⟨?_, isIntegralAeval_6 _ (T.w u) (T.dNeAdd u) P⟩
  unfold IsIntegralAdjoinCondition_2 Φ
  rw [zpow_natCast]
  exact aevalMemK_2 (T.w u) _ (fun x hx => subset_adjoin _ _ (Or.inl hx)) (T.s u 0) (T.inlDualMem u 0) m P h
theorem isIntegralInProof_125 (A B : Type) [CommRing A] [CommRing B] [Algebra A Ω] [Algebra B Ω] (f : A →+* B)
    (hf : ∀ a, algebraMap B Ω (f a) = algebraMap A Ω a) {g : Ω} (hg : IsIntegral A g) : IsIntegral B g := by
  have := IsIntegral.map_of_comp_eq f (RingHom.id Ω) (RingHom.ext fun a => by simp [hf]) hg
  simpa using this

theorem gMemV_2 (V : ValuationSubring Ω) {g : Ω} (hg : IsIntegral V g) : g ∈ V := by
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hg
  exact y.2

theorem xMemV_7 (X : Set Ω) (V : ValuationSubring Ω) (hV : Over AlgebraicClosureCarrier V) (hX : X ⊆ V) :
    ∀ x ∈ Algebra.adjoin AlgebraicClosureCarrier X, x ∈ V := by
  intro x hx
  let W : Subalgebra AlgebraicClosureCarrier Ω := { V.toSubring with algebraMap_mem' := hV }
  exact Algebra.adjoin_le (S := W) hX hx

theorem gMemV (X : Set Ω) (g : Ω) : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier X) g ↔
    ∀ V : ValuationSubring Ω, Over AlgebraicClosureCarrier V → X ⊆ V → g ∈ V := by
  constructor
  · intro hg V hV hX
    apply gMemV_2 V
    let f : Algebra.adjoin AlgebraicClosureCarrier X →+* V :=
      { toFun := fun a => ⟨a.1, xMemV_7 X V hV hX a.1 a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact isIntegralInProof_125 _ _ f (fun _ => rfl) hg
  · intro h
    have hmem : g ∈ (integralClosure (Subring.closure (Set.range (algebraMap AlgebraicClosureCarrier Ω) ∪ X)) Ω).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      intro V
      exact h V.1 (fun c => V.2 (Or.inl ⟨c, rfl⟩)) (fun x hx => V.2 (Or.inr hx))
    have hI : IsIntegral (Subring.closure (Set.range (algebraMap AlgebraicClosureCarrier Ω) ∪ X)) g := hmem
    have hsub : ∀ x ∈ Subring.closure (Set.range (algebraMap AlgebraicClosureCarrier Ω) ∪ X), x ∈ Algebra.adjoin AlgebraicClosureCarrier X := by
      intro x hx
      rw [← Algebra.adjoin_eq_ring_closure] at hx
      exact hx
    let f : Subring.closure (Set.range (algebraMap AlgebraicClosureCarrier Ω) ∪ X) →+* Algebra.adjoin AlgebraicClosureCarrier X :=
      { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact isIntegralInProof_125 _ _ f (fun _ => rfl) hI

theorem rangeIff_22 (u : ℕ) (V : ValuationSubring Ω) (hV : Over AlgebraicClosureCarrier V) :
    Set.range (T.s u) ⊆ V ↔ Set.range (T.w u) ⊆ V := by
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact (gMemV _ _).mp (T.dNeAdd u i) V hV h
  · rintro h _ ⟨a, rfl⟩
    exact xMemV_7 _ V hV h _ (Algebra.span_le_adjoin AlgebraicClosureCarrier _ (T.inlDualMem u a))

theorem rangeIff_30 (u : ℕ) (V : ValuationSubring Ω) (hV : Over AlgebraicClosureCarrier V) :
    Set.range (T.w u) ⊆ V ↔ Set.range (T.w (u + 1)) ⊆ V := by
  constructor
  · intro h
    have happ : ∀ i, aeval (T.w (u + 1)) (S.F i) = T.w u i := fun i => congrFun (T.app u) i
    have hinImpl : ∀ i, T.w (u + 1) (.inl i) ∈ V := by
      have hp := S.pole Ω (T.w (u + 1)) V hV (T.on (u + 1))
      have h1 : valueGroupInProof V (fun i => aeval (T.w (u + 1)) (S.F (.inl i))) ≤ 1 :=
        Finset.sup_le fun i _ => (V.valuation_le_one_iff _).mpr (by
          show aeval (T.w (u + 1)) (S.F (.inl i)) ∈ V
          rw [happ]; exact h ⟨_, rfl⟩)
      rw [max_eq_left h1] at hp
      have h2 : max 1 (valueGroupInProof V fun i => T.w (u + 1) (.inl i)) ≤ 1 :=
        calc _ ≤ (max 1 (valueGroupInProof V fun i => T.w (u + 1) (.inl i))) ^ S.d :=
              le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
          _ = 1 := hp.symm
      intro i
      exact (V.valuation_le_one_iff _).mp ((Finset.le_sup (f := fun i => V.valuation (T.w (u + 1) (.inl i)))
        (Finset.mem_univ i)).trans ((le_max_right _ _).trans h2))
    rintro _ ⟨j, rfl⟩
    rcases j with i | j
    · exact hinImpl i
    · obtain ⟨χ, hχ, hI⟩ := S.integral j
      have h0 := T.on (u + 1) hI
      rw [colLeSpan, RingHom.mem_ker] at h0
      let φ : MvPolynomial (Fin S.n) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] Algebra.adjoin AlgebraicClosureCarrier (Set.range fun i => T.w (u + 1) (.inl i)) :=
        aeval fun i => ⟨T.w (u + 1) (.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩
      have hc : ((Algebra.adjoin AlgebraicClosureCarrier (Set.range fun i => T.w (u + 1) (.inl i))).val.comp φ) =
          (aeval (T.w (u + 1))).comp (rename Sum.inl) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [φ]
      have hint : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range fun i => T.w (u + 1) (.inl i))) (T.w (u + 1) (.inr j)) := by
        refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hc' : (algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range fun i => T.w (u + 1) (.inl i))) Ω).comp φ.toRingHom =
            (aeval (T.w (u + 1))).toRingHom.comp (rename Sum.inl : MvPolynomial (Fin S.n) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] _).toRingHom := by
          have := congrArg AlgHom.toRingHom hc
          exact this
        rw [hc']
        have e := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] _).toRingHom
          (aeval (T.w (u + 1))).toRingHom (X (.inr j))
        convert e.symm.trans h0 using 2
        all_goals simp
      exact (gMemV _ _).mp hint V hV (by rintro _ ⟨i, rfl⟩; exact hinImpl i)
  · rintro h _ ⟨i, rfl⟩
    rw [← T.app u]
    apply xMemV_7 _ V hV h
    show aeval (T.w (u + 1)) (S.F i) ∈ _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem addIff_44 (u : ℕ) (g : Ω) : T.Int u g ↔ T.Int (u + 1) g := by
  simp only [SubringAppAlgCoeMkData.Int]
  rw [gMemV, gMemV]
  exact forall_congr' fun V => forall_congr' fun hV => by
    rw [rangeIff_22 T u V hV, rangeIff_22 T (u + 1) V hV, rangeIff_30 T u V hV]

theorem iffSuccAddIff (u : ℕ) (g : Ω) : T.Int 0 g ↔ T.Int u g := by
  induction u with
  | zero => rfl
  | succ u ih => exact ih.trans (addIff_44 T u g)

theorem isIntegralIffPolynomial (u u' : ℕ) (g : Ω) : T.Int u g ↔ T.Int u' g :=
  (iffSuccAddIff T u g).symm.trans (iffSuccAddIff T u' g)
theorem polynomialEqG {K L : Type} [Field K] [Field L] [Algebra K L] (f : L) (hf : Transcendental K f)
    {g : L} (hg : g ∈ K⟮f⟯) (M : Polynomial (Polynomial K)) (hM : M.Monic)
    (h : M.eval₂ (Polynomial.aeval f).toRingHom g = 0) : ∃ p : Polynomial K, Polynomial.aeval f p = g := by
  let e := RatFunc.algEquivOfTranscendental f hf
  let ι : RatFunc K →+* L := (K⟮f⟯).val.toRingHom.comp (e : RatFunc K →+* K⟮f⟯)
  have hι : ∀ p : Polynomial K, ι (algebraMap _ _ p) = Polynomial.aeval f p := by
    intro p
    simp [ι, e]
  have hInjectiveEqIsFractionRing : Function.Injective ι := ι.injective
  obtain ⟨r, hr⟩ : ∃ r, ι r = g := ⟨e.symm ⟨g, hg⟩, by simp [ι]⟩
  have hcomp : ι.comp (algebraMap (Polynomial K) (RatFunc K)) = (Polynomial.aeval f).toRingHom :=
    RingHom.ext hι
  have hint : IsIntegral (Polynomial K) r := by
    refine ⟨M, hM, hInjectiveEqIsFractionRing ?_⟩
    rw [Polynomial.hom_eval₂, hcomp, hr, map_zero]
    exact h
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨p, by rw [← hι, hp, hr]⟩

theorem polynomialMonomial_2 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] (P : Polynomial K → Prop)
    (h0 : P 0) (hsub : ∀ a b, P a → P b → P (a - b))
    (hsmImpl : ∀ (c : k) a, P a → P (Polynomial.C (algebraMap k K c) * a)) (q : Polynomial K)
    (hq : ∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) (e : ℕ) :
    P (Polynomial.monomial e (q.coeff e)) := by
  classical
  have haddImpl : ∀ a b, P a → P b → P (a + b) := fun a b ha hb => by
    have := hsub a (0 - b) ha (hsub 0 b h0 hb)
    simpa using this
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial K), (∀ i ∈ s, P (f i)) → P (∑ i ∈ s, f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact haddImpl _ _ (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))
  have honeImpl : ∀ q : Polynomial K, (∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) → P q := by
    intro q hP
    simpa using hP 1
  have key : ∀ N (q : Polynomial K), q.natDegree ≤ N →
      (∀ c : k, P (q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X))) →
      ∀ e, P (Polynomial.monomial e (q.coeff e)) := by
    intro N
    induction N with
    | zero =>
      intro q hq hP e
      have hq1Impl : P q := honeImpl q hP
      rcases Nat.eq_zero_or_pos e with rfl | he
      · have h2 : Polynomial.monomial 0 (q.coeff 0) = q := by
          rw [Polynomial.monomial_zero_left]
          exact (Polynomial.eq_C_of_natDegree_le_zero hq).symm
        rw [h2]; exact hq1Impl
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact h0
    | succ N ih =>
      intro q hq hP
      set q' := q.comp (Polynomial.C (algebraMap k K 2) * Polynomial.X) -
        Polynomial.C (algebraMap k K (2 ^ (N + 1))) * q with hq'
      have hcoefImpl : ∀ e, q'.coeff e = (algebraMap k K (2 ^ e - 2 ^ (N + 1))) * q.coeff e := by
        intro e
        simp only [q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
        rw [map_sub, map_pow, map_pow, map_ofNat]
        ring
      have hdegImpl : q'.natDegree ≤ N := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro e he
        rw [hcoefImpl]
        rcases Nat.lt_or_ge (N + 1) e with h | h
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        · have : e = N + 1 := by
            have : N < e := by exact_mod_cast he
            omega
          subst this; simp
      have hP' : ∀ c : k, P (q'.comp (Polynomial.C (algebraMap k K c) * Polynomial.X)) := by
        intro c
        have e1 : q'.comp (Polynomial.C (algebraMap k K c) * Polynomial.X) =
            q.comp (Polynomial.C (algebraMap k K (2 * c)) * Polynomial.X) -
              Polynomial.C (algebraMap k K (2 ^ (N + 1))) *
                q.comp (Polynomial.C (algebraMap k K c) * Polynomial.X) := by
          ext n
          simp only [q', Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
          rw [map_mul, mul_pow]
          ring
        rw [e1]
        exact hsub _ _ (hP _) (hsmImpl _ _ (hP c))
      have hlowImpl : ∀ e, e ≤ N → P (Polynomial.monomial e (q.coeff e)) := by
        intro e he
        have hNeInProof : (2 : k) ^ e - 2 ^ (N + 1) ≠ 0 := by
          intro h
          have h3 : ((2 ^ e : ℕ) : k) = ((2 ^ (N + 1) : ℕ) : k) := by
            push_cast; exact sub_eq_zero.mp h
          have h4 := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h3)
          omega
        have h1 := hsmImpl ((2 ^ e - 2 ^ (N + 1))⁻¹) _ (ih q' hdegImpl hP' e)
        convert h1 using 1
        rw [Polynomial.C_mul_monomial, hcoefImpl, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hNeInProof, map_one, one_mul]
      intro e
      rcases Nat.lt_or_ge (N + 1) e with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact h0
      rcases Nat.lt_or_ge e (N + 1) with h' | h'
      · exact hlowImpl e (by omega)
      have he : e = N + 1 := by omega
      subst he
      have hs := Polynomial.as_sum_range' q (N + 2) (by omega)
      rw [Finset.sum_range_succ] at hs
      have h5 : Polynomial.monomial (N + 1) (q.coeff (N + 1)) =
          q - ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (q.coeff i) := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact hs.symm
      rw [h5]
      exact hsub _ _ (honeImpl q hP) (hsum _ _ fun i hi => hlowImpl i (by simp at hi; omega))
  exact key _ q le_rfl hq e

theorem submoduleSpanInductionMem_6 {y : Ω} (hy : y ∈ Submodule.span AlgebraicClosureCarrier (Set.range (T.w u))) (i : S.ι) :
    y / T.w u i ∈ T.Φ u := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact subset_adjoin _ _ (Or.inl ⟨j, i, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) hx

theorem pushNotMem_3 (a : Fin (T.t + 1)) : T.s u a / T.s u 0 ∈ T.Φ u := by
  by_cases h0 : T.s u 0 = 0
  · simp [h0]
  obtain ⟨i, hi⟩ : ∃ i, T.w u i ≠ 0 := by
    by_contra hNeInProof
    push Not at hNeInProof
    apply h0
    have hspImpl := T.inlDualMem u 0
    have : Set.range (T.w u) ⊆ ({0} : Set Ω) := by
      rintro _ ⟨j, rfl⟩
      exact hNeInProof j
    have := Submodule.span_mono (R := AlgebraicClosureCarrier) this hspImpl
    simpa using this
  rw [← div_div_div_cancel_right₀ hi]
  exact div_mem (T.submoduleSpanInductionMem_6 (T.inlDualMem u a) i) (T.submoduleSpanInductionMem_6 (T.inlDualMem u 0) i)

theorem gEqSum {g : Ω} (hg : g ∈ T.polynomialMvPolynomial_6 u) (h : T.Int u g) : ∃ c : ℕ →₀ Ω, g = c.sum (fun _ x => x) ∧
    ∀ e, T.Int u (c e) ∧ T.IsIntegralAdjoinCondition_2 u (c e) e := by
  obtain ⟨htrImpl, hsup⟩ := T.transcendentalIdentity u
  have hAlgebraMapNeZero : T.s u 0 ≠ 0 := htrImpl.ne_zero
  let r : Fin (T.t + 1) → T.Φ u := fun a => ⟨T.s u a / T.s u 0, T.pushNotMem_3 a⟩
  have hr : ∀ a, (r a : Ω) * T.s u 0 = T.s u a := fun a => div_mul_cancel₀ _ hAlgebraMapNeZero
  let ψ : MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] Polynomial (T.Φ u) :=
    MvPolynomial.aeval (fun a => Polynomial.C (r a) * Polynomial.X)
  have hψ : ((Polynomial.aeval (T.s u 0)).restrictScalars AlgebraicClosureCarrier).comp ψ = MvPolynomial.aeval (T.s u) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [ψ, hr]
  let B := Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))
  let φ : MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] B :=
    MvPolynomial.aeval (fun a => ⟨T.s u a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
  have hφ : B.val.comp φ = MvPolynomial.aeval (T.s u) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp [φ]
  have hasCompactSupportInProof_6 : Function.Surjective φ := by
    rintro ⟨b, hb⟩
    have hb' : b ∈ (MvPolynomial.aeval (R := AlgebraicClosureCarrier) (T.s u)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact hb
    obtain ⟨P, hP⟩ := hb'
    refine ⟨P, Subtype.ext ?_⟩
    show (φ P : Ω) = b
    rw [← hP, ← hφ]
    rfl
  have hcomp : (Polynomial.aeval (T.s u 0)).toRingHom.comp ψ.toRingHom = (algebraMap (↥B) Ω).comp φ.toRingHom := by
    apply RingHom.ext
    intro P
    have h1 := congrArg (fun F => F P) hψ
    have h2 := congrArg (fun F => F P) hφ
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h1 h2
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, ← h2]
    rfl
  obtain ⟨M0, hM0Impl, hDescFactorial_7⟩ := h
  obtain ⟨M1Impl, hPolynomialLiftsAndDegreeEqAndMonic_4, -, hM1⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := φ.toRingHom)
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => hasCompactSupportInProof_6 _) hM0Impl
  have logHeightLeFinrank : ∀ q : Polynomial (T.Φ u), Polynomial.aeval (T.s u 0) q = g →
      Polynomial.aeval (T.s u 0) (M1Impl.eval₂ ψ.toRingHom q) = 0 := by
    intro q hq
    calc Polynomial.aeval (T.s u 0) (M1Impl.eval₂ ψ.toRingHom q)
        = (Polynomial.aeval (T.s u 0)).toRingHom (M1Impl.eval₂ ψ.toRingHom q) := rfl
      _ = M1Impl.eval₂ ((Polynomial.aeval (T.s u 0)).toRingHom.comp ψ.toRingHom)
          ((Polynomial.aeval (T.s u 0)).toRingHom q) := Polynomial.hom_eval₂ _ _ _ _
      _ = M1Impl.eval₂ ((algebraMap (↥B) Ω).comp φ.toRingHom) g := by
          rw [hcomp]
          congr 1
      _ = 0 := by
          rw [← Polynomial.eval₂_map, hPolynomialLiftsAndDegreeEqAndMonic_4]
          exact hDescFactorial_7
  have hToNatIdentity : g ∈ (T.Φ u)⟮T.s u 0⟯ := by
    rw [← IntermediateField.mem_restrictScalars (K := AlgebraicClosureCarrier), restrictScalars_adjoin_eq_sup, hsup]
    exact hg
  have hM2 : (M1Impl.map ψ.toRingHom).eval₂ (Polynomial.aeval (T.s u 0)).toRingHom g = 0 := by
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval₂_map, hPolynomialLiftsAndDegreeEqAndMonic_4]
    exact hDescFactorial_7
  obtain ⟨p, hp⟩ := polynomialEqG (T.s u 0) htrImpl hToNatIdentity (M1Impl.map ψ.toRingHom) (hM1.map _) hM2
  have hinj : Function.Injective (Polynomial.aeval (R := T.Φ u) (T.s u 0)) :=
    (transcendental_iff_injective).mp htrImpl
  have hEvalEqMapZero : M1Impl.eval₂ ψ.toRingHom p = 0 := hinj (by rw [logHeightLeFinrank p hp, map_zero])
  let _ : Algebra (MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier) (Polynomial (T.Φ u)) := ψ.toRingHom.toAlgebra
  have hIsIntegralMvPolynomial : ∀ c : AlgebraicClosureCarrier, IsIntegral (MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier)
      (p.comp (Polynomial.C (algebraMap AlgebraicClosureCarrier (T.Φ u) c) * Polynomial.X)) := by
    intro c
    let τ : Polynomial (T.Φ u) →+* Polynomial (T.Φ u) :=
      Polynomial.compRingHom (Polynomial.C (algebraMap AlgebraicClosureCarrier (T.Φ u) c) * Polynomial.X)
    let ρ : MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier :=
      MvPolynomial.aeval (fun a => MvPolynomial.C c * MvPolynomial.X a)
    have hTendstoEqTendstoAtTop : τ.comp ψ.toRingHom = ψ.toRingHom.comp ρ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp [τ, ρ, ψ]
      · intro a
        simp [τ, ρ, ψ]
        ring
    refine ⟨M1Impl.map ρ.toRingHom, hM1.map _, ?_⟩
    show Polynomial.eval₂ ψ.toRingHom (τ p) (M1Impl.map ρ.toRingHom) = 0
    rw [Polynomial.eval₂_map, ← hTendstoEqTendstoAtTop, ← Polynomial.hom_eval₂, hEvalEqMapZero, map_zero]
  have hIsIntegralEqBy_6 : ∀ e, IsIntegral (MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier) (Polynomial.monomial e (p.coeff e)) := by
    intro e
    refine polynomialMonomial_2 (k := AlgebraicClosureCarrier) (fun q => IsIntegral (MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier) q)
      isIntegral_zero (fun a b ha hb => ha.sub hb) ?_ p hIsIntegralMvPolynomial e
    intro c a ha
    have hC : Polynomial.C (algebraMap AlgebraicClosureCarrier (T.Φ u) c) =
        algebraMap (MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier) (Polynomial (T.Φ u)) (MvPolynomial.C c) := by
      show _ = ψ (MvPolynomial.C c)
      simp [ψ, Polynomial.algebraMap_apply]
    rw [hC]
    exact isIntegral_algebraMap.mul ha
  refine ⟨Finsupp.onFinset p.support (fun e => (p.coeff e : Ω) * T.s u 0 ^ e) ?_, ?_, ?_⟩
  · intro e he
    rw [Polynomial.mem_support_iff]
    intro h0
    apply he
    simp [h0]
  · rw [Finsupp.onFinset_sum _ (fun _ => rfl), ← hp, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def]
    rfl
  · intro e
    simp only [Finsupp.onFinset_apply]
    constructor
    · obtain ⟨N, hN, hNe⟩ := hIsIntegralEqBy_6 e
      have hEvalIdentity_32 : N.eval₂ ψ.toRingHom (Polynomial.monomial e (p.coeff e)) = 0 := hNe
      refine ⟨N.map φ.toRingHom, hN.map _, ?_⟩
      have key : (p.coeff e : Ω) * T.s u 0 ^ e =
          (Polynomial.aeval (T.s u 0)).toRingHom (Polynomial.monomial e (p.coeff e)) := by
        simp [Polynomial.aeval_monomial]
      rw [key, Polynomial.eval₂_map, ← hcomp, ← Polynomial.hom_eval₂, hEvalIdentity_32, map_zero]
    · show (p.coeff e : Ω) * T.s u 0 ^ e / T.s u 0 ^ (e : ℤ) ∈ T.Φ u
      rw [zpow_natCast, mul_div_cancel_right₀ _ (pow_ne_zero _ hAlgebraMapNeZero)]
      exact (p.coeff e).2
theorem valueNeZero_432 (u : ℕ) : T.s u 0 ≠ 0 := (T.transcendentalIdentity u).1.ne_zero

theorem gMembership_28 (u : ℕ) {g : Ω} {e : ℤ} (h : T.IsIntegralAdjoinCondition_2 u g e) : g ∈ T.polynomialMvPolynomial_6 u := by
  have hs : T.s u 0 ^ e ≠ 0 := zpow_ne_zero _ (T.valueNeZero_432 u)
  have h1 : g / T.s u 0 ^ e ∈ T.polynomialMvPolynomial_6 u := T.unfoldAdjoinLeIffLe u h
  have h2 : T.s u 0 ^ e ∈ T.polynomialMvPolynomial_6 u := zpow_mem (T.submoduleSpanMem u 0) e
  have : g = g / T.s u 0 ^ e * T.s u 0 ^ e := (div_mul_cancel₀ g hs).symm
  rw [this]
  exact mul_mem h1 h2

theorem unfoldZpowAdd_2 (u : ℕ) {g h : Ω} {e f : ℤ} (hg : T.IsIntegralAdjoinCondition_2 u g e) (hh : T.IsIntegralAdjoinCondition_2 u h f) : T.IsIntegralAdjoinCondition_2 u (g * h) (e + f) := by
  unfold IsIntegralAdjoinCondition_2 at *
  rw [zpow_add₀ (T.valueNeZero_432 u), mul_div_mul_comm]
  exact mul_mem hg hh

theorem unfoldAddDiv (u : ℕ) {g h : Ω} {e : ℤ} (hg : T.IsIntegralAdjoinCondition_2 u g e) (hh : T.IsIntegralAdjoinCondition_2 u h e) : T.IsIntegralAdjoinCondition_2 u (g + h) e := by
  unfold IsIntegralAdjoinCondition_2 at *
  rw [add_div]
  exact add_mem hg hh

theorem submoduleMemSpanRangeIffExistsFun (u : ℕ) (a : Fin (T.t + 1)) : T.IsIntegralAdjoinCondition_2 u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).mp (T.inlDualMem u a)
  have hP : (∑ i, c i • X i : S.R).IsHomogeneous 1 := by
    apply (mem_homogeneousSubmodule _ _).mp
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X _ _))
  have h := (T.aevalInProof_36 (u := u) hP).1
  have he : aeval (T.w u) (∑ i, c i • X i : S.R) = T.s u a := by
    rw [← hc, map_sum]
    simp [map_smul, aeval_X]
  rw [he] at h
  exact_mod_cast h

theorem unfoldZpowZero (u : ℕ) : T.IsIntegralAdjoinCondition_2 u 1 0 := by
  unfold IsIntegralAdjoinCondition_2
  simp only [zpow_zero, div_one]
  exact one_mem _

theorem succPowSucc_29 (u : ℕ) (a : Fin (T.t + 1)) (k : ℕ) : T.IsIntegralAdjoinCondition_2 u (T.s u a ^ k) (k : ℤ) := by
  induction k with
  | zero => simpa using T.unfoldZpowZero u
  | succ k ih =>
    rw [pow_succ]
    have := T.unfoldZpowAdd_2 u ih (T.submoduleMemSpanRangeIffExistsFun u a)
    exact_mod_cast this

theorem aevalMonomial_2 (u : ℕ) (α : Fin (T.t + 1) →₀ ℕ) : T.IsIntegralAdjoinCondition_2 u (aeval (T.s u) (monomial α (1 : AlgebraicClosureCarrier))) (α.degree : ℤ) := by
  induction α using Finsupp.induction with
  | zero => simpa using T.unfoldZpowZero u
  | single_add a k β ha hk ih =>
    have e1 : (monomial (Finsupp.single a k + β) (1 : AlgebraicClosureCarrier) : MvPolynomial (Fin (T.t + 1)) AlgebraicClosureCarrier) =
        monomial (Finsupp.single a k) 1 * monomial β 1 := by rw [monomial_mul_monomial, one_mul]
    rw [e1, map_mul, ← X_pow_eq_monomial, map_pow, aeval_X, map_add, Finsupp.degree_single]
    have := T.unfoldZpowAdd_2 u (T.succPowSucc_29 u a k) ih
    exact_mod_cast this

theorem valueEqZero_1307 (u : ℕ) (D : Finset ℤ) (x : ℤ → Ω) (hx : ∀ d ∈ D, T.IsIntegralAdjoinCondition_2 u (x d) d) (hs : ∑ d ∈ D, x d = 0) : ∀ d ∈ D, x d = 0 := by
  set s0 := T.s u 0 with evalIff_76
  have hs0 : s0 ≠ 0 := T.valueNeZero_432 u
  set m0 : ℤ := -∑ d ∈ D, |d| with hm0
  have hle : ∀ d ∈ D, m0 ≤ d := by
    intro d hd
    have h1 : |d| ≤ ∑ d ∈ D, |d| := Finset.single_le_sum (f := fun d => |d|) (fun i _ => abs_nonneg i) hd
    have h2 := neg_abs_le d
    linarith
  let φ : ℤ → T.Φ u := fun d => if h : d ∈ D then ⟨x d / s0 ^ d, hx d h⟩ else 0
  have hφ : ∀ d ∈ D, ((φ d : T.Φ u) : Ω) = x d / s0 ^ d := by
    intro d hd
    simp [φ, hd]
  let p : Polynomial (T.Φ u) := ∑ d ∈ D, Polynomial.C (φ d) * Polynomial.X ^ (d - m0).toNat
  have hp : Polynomial.aeval s0 p = 0 := by
    have : Polynomial.aeval s0 p = (∑ d ∈ D, x d) * s0 ^ (-m0) := by
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      have h0 : (0 : ℤ) ≤ d - m0 := by linarith [hle d hd]
      have : s0 ^ (d - m0).toNat = s0 ^ (d - m0) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg h0]
      rw [this, IntermediateField.algebraMap_apply, hφ d hd, sub_eq_add_neg, zpow_add₀ hs0]
      field_simp
    rw [this, hs, zero_mul]
  have hp0 : p = 0 := by
    by_contra hNeInProof
    exact (T.transcendentalIdentity u).1 ⟨p, hNeInProof, hp⟩
  intro d hd
  have hc := congrArg (fun q => Polynomial.coeff q (d - m0).toNat) hp0
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d] at hc
  · simp only [ite_true] at hc
    have h1 := hφ d hd
    rw [hc] at h1
    simp only [ZeroMemClass.coe_zero] at h1
    have := (div_eq_zero_iff.mp h1.symm)
    rcases this with h | h
    · exact h
    · exact absurd h (zpow_ne_zero _ hs0)
  · intro b hb hbdImpl
    rw [if_neg]
    intro heq
    apply hbdImpl
    have h1 : (0 : ℤ) ≤ d - m0 := by linarith [hle d hd]
    have h2 : (0 : ℤ) ≤ b - m0 := by linarith [hle b hb]
    have := congrArg (fun n : ℕ => (n : ℤ)) heq
    simp only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    linarith
  · intro h; exact absurd hd h


theorem adjoinIdentity_24 (u : ℕ) :
    (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))).map (T.polynomialMvPolynomial_6 u).val = Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem isIntegralIff_18 (u : ℕ) (x : T.polynomialMvPolynomial_6 u) :
    IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) x ↔ T.Int u (x : Ω) := by
  have hmem : ∀ r : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)),
      ((r : T.polynomialMvPolynomial_6 u) : Ω) ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) := by
    intro r
    rw [← T.adjoinIdentity_24 u]
    exact ⟨r, r.2, rfl⟩
  let f : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)) →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) :=
    { toFun := fun r => ⟨((r : T.polynomialMvPolynomial_6 u) : Ω), hmem r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) => (z : Ω)) h
    · intro r
      have hr : (r : Ω) ∈ (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))).map (T.polynomialMvPolynomial_6 u).val := by
        rw [T.adjoinIdentity_24 u]
        exact r.2
      obtain ⟨a, ha, h⟩ := hr
      exact ⟨⟨a, ha⟩, Subtype.ext h⟩
  have hcomp : (algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) Ω).comp f =
      ((T.polynomialMvPolynomial_6 u).val : T.polynomialMvPolynomial_6 u →+* Ω).comp (algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (T.polynomialMvPolynomial_6 u)) := by
    ext r
    rfl
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq f ((T.polynomialMvPolynomial_6 u).val : T.polynomialMvPolynomial_6 u →+* Ω) hcomp h
  · rintro ⟨p, hp, hx⟩
    let e := RingEquiv.ofBijective f hf
    refine ⟨p.map (e.symm : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))),
      hp.map _, ?_⟩
    have hidImpl : f.comp (e.symm : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) =
        RingHom.id _ := by
      ext r
      exact congrArg Subtype.val (e.apply_symm_apply r)
    have key : ((T.polynomialMvPolynomial_6 u).val : T.polynomialMvPolynomial_6 u →+* Ω)
        ((p.map (e.symm : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)))).eval₂
          (algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (T.polynomialMvPolynomial_6 u)) x) = 0 := by
      rw [Polynomial.hom_eval₂, ← hcomp, Polynomial.eval₂_map, RingHom.comp_assoc, hidImpl, RingHom.comp_id]
      exact hx
    exact ((T.polynomialMvPolynomial_6 u).val : T.polynomialMvPolynomial_6 u →+* Ω).injective (by rw [key, map_zero])

open Classical in
theorem submoduleMembership_188 (u : ℕ) : ∃ Z : Finset (Ω × ℕ), (∀ p ∈ Z, T.IsIntegralAdjoinCondition_2 u p.1 p.2) ∧ ∀ g ∈ T.polynomialMvPolynomial_6 u, T.Int u g →
    g ∈ Submodule.span (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) ((Z.image Prod.fst : Finset Ω) : Set Ω) := by
  have := T.finiteDimensionalAdjoin_4 u
  obtain ⟨SubalgebraAddBoundMatrixIdentityData, hZ0⟩ := isIntegralIffSubmodule (k := AlgebraicClosureCarrier) (T.placeValuationIdentity u)
  have hc : ∀ z : T.polynomialMvPolynomial_6 u, ∃ c : ℕ →₀ Ω, T.Int u (z : Ω) →
      ((z : Ω) = c.sum (fun _ x => x) ∧ ∀ e, T.Int u (c e) ∧ T.IsIntegralAdjoinCondition_2 u (c e) e) := by
    intro z
    by_cases h : T.Int u (z : Ω)
    · obtain ⟨c, hc1, hc2Impl⟩ := T.gEqSum z.2 h
      exact ⟨c, fun _ => ⟨hc1, hc2Impl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  have hint : ∀ z ∈ SubalgebraAddBoundMatrixIdentityData, T.Int u (z : Ω) := fun z hz =>
    (T.isIntegralIff_18 u z).1 ((hZ0 z).2 (Submodule.subset_span hz))
  refine ⟨SubalgebraAddBoundMatrixIdentityData.biUnion (fun z => (c z).support.image (fun e => (c z e, e))), ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨z, hz, e, -, rfl⟩ := hp
    exact ((hc z (hint z hz)).2 e).2
  · have key : ∀ x : T.polynomialMvPolynomial_6 u, x ∈ Submodule.span (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (SubalgebraAddBoundMatrixIdentityData : Set (T.polynomialMvPolynomial_6 u)) →
        (x : Ω) ∈ Submodule.span (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)))
          (((SubalgebraAddBoundMatrixIdentityData.biUnion (fun z => (c z).support.image (fun e => (c z e, e)))).image Prod.fst : Finset Ω) : Set Ω) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rw [(hc x (hint x hx)).1, Finsupp.sum]
        refine Submodule.sum_mem _ (fun e he => Submodule.subset_span ?_)
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨(c x e, e), ⟨x, hx, e, he, rfl⟩, rfl⟩
      | zero => simp
      | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        have hr : ((r : T.polynomialMvPolynomial_6 u) : Ω) ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) := by
          rw [← T.adjoinIdentity_24 u]
          exact ⟨r, r.2, rfl⟩
        have : ((r • x : T.polynomialMvPolynomial_6 u) : Ω) =
            (⟨((r : T.polynomialMvPolynomial_6 u) : Ω), hr⟩ : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) • ((x : T.polynomialMvPolynomial_6 u) : Ω) := rfl
        rw [this]
        exact Submodule.smul_mem _ _ hx
    intro g hg hgi
    exact key ⟨g, hg⟩ ((hZ0 _).1 ((T.isIntegralIff_18 u ⟨g, hg⟩).2 hgi))

theorem unfoldNegDiv (u : ℕ) {g : Ω} {e : ℤ} (hg : T.IsIntegralAdjoinCondition_2 u g e) : T.IsIntegralAdjoinCondition_2 u (-g) e := by
  unfold IsIntegralAdjoinCondition_2 at *
  rw [neg_div]
  exact neg_mem hg

open Classical in
theorem gMemSubmodule_9 (u : ℕ) (Z : Finset (Ω × ℕ)) (hZImpl : ∀ p ∈ Z, T.IsIntegralAdjoinCondition_2 u p.1 p.2) {g : Ω} {e : ℤ} (hg : T.IsIntegralAdjoinCondition_2 u g e)
    (h : g ∈ Submodule.span (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) ((Z.image Prod.fst : Finset Ω) : Set Ω)) :
    g ∈ Submodule.span AlgebraicClosureCarrier {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ, (α.degree : ℤ) + p.2 = e ∧
      x = aeval (T.s u) (monomial α (1 : AlgebraicClosureCarrier)) * p.1} := by
  let V : ℤ → Submodule AlgebraicClosureCarrier Ω := fun d => Submodule.span AlgebraicClosureCarrier {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ,
    (α.degree : ℤ) + p.2 = d ∧ x = aeval (T.s u) (monomial α (1 : AlgebraicClosureCarrier)) * p.1}
  show g ∈ V e
  have hV : ∀ d, ∀ x ∈ V d, T.IsIntegralAdjoinCondition_2 u x d := by
    intro d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, α, hα, rfl⟩ := hx
      rw [← hα]
      exact T.unfoldZpowAdd_2 u (T.aevalMonomial_2 u α) (hZImpl p hp)
    | zero =>
      show (0 : Ω) / _ ∈ T.Φ u
      rw [zero_div]
      exact zero_mem _
    | add x y _ _ hx hy => exact T.unfoldAddDiv u hx hy
    | smul c x _ hx =>
      unfold IsIntegralAdjoinCondition_2 at hx ⊢
      rw [smul_div_assoc]
      exact IntermediateField.smul_mem _ hx
  have hS : ∀ a d, ∀ x ∈ V d, T.s u a * x ∈ V (d + 1) := by
    intro a d x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, α, hα, rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨p, hp, α + Finsupp.single a 1, ?_, ?_⟩
      · rw [map_add, Finsupp.degree_single]
        push_cast
        omega
      · rw [monomial_add_single, map_mul, map_pow, aeval_X, pow_one]
        ring
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  let W : Submodule AlgebraicClosureCarrier Ω := ⨆ d, V d
  have hSW : ∀ a, ∀ x ∈ W, T.s u a * x ∈ W := by
    intro a x hx
    exact Submodule.iSup_induction V (motive := fun x => T.s u a * x ∈ W) hx
      (fun d x hx => Submodule.mem_iSup_of_mem (d + 1) (hS a d x hx)) (by simp)
      (fun x y hx hy => by rw [mul_add]; exact add_mem hx hy)
  have schemeInProof_21 : ∀ r ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)), ∀ x ∈ W, r * x ∈ W := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact hSW a
    | algebraMap c =>
      intro x hx
      rw [← Algebra.smul_def]
      exact W.smul_mem c hx
    | add y z _ _ hy hz =>
      intro x hx
      rw [add_mul]
      exact add_mem (hy x hx) (hz x hx)
    | mul y z _ _ hy hz =>
      intro x hx
      rw [mul_assoc]
      exact hy _ (hz x hx)
  have hspanImpl : ∀ x ∈ Submodule.span (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)))
      ((Z.image Prod.fst : Finset Ω) : Set Ω), x ∈ W := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      apply Submodule.mem_iSup_of_mem (p.2 : ℤ)
      apply Submodule.subset_span
      exact ⟨p, hp, 0, by simp, by simp⟩
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact schemeInProof_21 r r.2 x hx
  have hdec : ∀ x ∈ W, ∃ f : ℤ →₀ Ω, (∀ d, f d ∈ V d) ∧ x = f.sum (fun _ y => y) := by
    intro x hx
    refine Submodule.iSup_induction V (motive := fun x => ∃ f : ℤ →₀ Ω, (∀ d, f d ∈ V d) ∧
      x = f.sum (fun _ y => y)) hx ?_ ?_ ?_
    · intro d x hx
      refine ⟨Finsupp.single d x, fun d' => ?_, by simp [Finsupp.sum_single_index]⟩
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact hx
      · exact zero_mem _
    · exact ⟨0, fun _ => by simp, by simp⟩
    · rintro x y ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
      refine ⟨f + f', fun d => by simpa using add_mem (hf d) (hf' d), ?_⟩
      rw [Finsupp.sum_add_index'] <;> simp
  obtain ⟨f, hf, hfg⟩ := hdec g (hspanImpl g h)
  have key := T.valueEqZero_1307 u (insert e f.support) (fun d => f d - if d = e then g else 0) ?_ ?_ e
    (Finset.mem_insert_self _ _)
  · have hfe : f e = g := by simpa [sub_eq_zero] using key
    rw [← hfe]
    exact hf e
  · intro d _
    split_ifs with hd
    · subst hd
      rw [sub_eq_add_neg]
      exact T.unfoldAddDiv u (hV _ _ (hf _)) (T.unfoldNegDiv u hg)
    · rw [sub_zero]
      exact hV _ _ (hf d)
  · rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (insert e f.support) e (fun _ => g)]
    simp only [Finset.mem_insert_self, ite_true, sub_eq_zero]
    rw [hfg, Finsupp.sum]
    exact (Finset.sum_subset (Finset.subset_insert _ _)
      (fun d _ hd => Finsupp.notMem_support_iff.mp hd)).symm

theorem existsToFunMapAdd_2 (u : ℕ) (l : List (Fin (T.t + 1))) : ∃ f : Ω →ₗ[AlgebraicClosureCarrier] Ω, ∀ g, f g = aevalEqPolynomial (T.D u) l g := by
  refine ⟨{ toFun := fun g => aevalEqPolynomial (T.D u) l g, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y
    induction l with
    | nil => simp [aevalEqPolynomial]
    | cons i l ih => simp only [aevalEqPolynomial, List.foldr_cons] at ih ⊢; rw [ih, map_add]
  · intro c x
    induction l with
    | nil => simp [aevalEqPolynomial]
    | cons i l ih => simp only [aevalEqPolynomial, List.foldr_cons, RingHom.id_apply] at ih ⊢; rw [ih, Derivation.map_smul]

theorem valueEqZero_1148 (u : ℕ) (l : List (Fin (T.t + 1))) : aevalEqPolynomial (T.D u) l 0 = 0 := by
  obtain ⟨f, hf⟩ := T.existsToFunMapAdd_2 u l
  rw [← hf, map_zero]

theorem powBoundInProof_1071 (M : Submodule AlgebraicClosureCarrier Ω) (hM : 1 ≤ M) {a b : ℕ} (h : a ≤ b) : M ^ a ≤ M ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc M ^ a = M ^ a * 1 := (mul_one _).symm
    _ ≤ M ^ a * M ^ c := mul_le_mul_right (Left.one_le_pow_of_le hM c) _

theorem gMemV_3 (u : ℕ) (e : ℤ) : ∃ V : Submodule AlgebraicClosureCarrier Ω, FiniteDimensional AlgebraicClosureCarrier V ∧ (e < 0 → V = ⊥) ∧
    ∀ g, T.Int u g → T.IsIntegralAdjoinCondition_2 u g e → g ∈ V := by
  classical
  obtain ⟨Z, hZImpl, hspanImpl⟩ := T.submoduleMembership_188 u
  refine ⟨Submodule.span AlgebraicClosureCarrier {x | ∃ p ∈ Z, ∃ α : Fin (T.t + 1) →₀ ℕ, (α.degree : ℤ) + p.2 = e ∧
      x = aeval (T.s u) (monomial α (1 : AlgebraicClosureCarrier)) * p.1}, ?_, ?_, ?_⟩
  · apply FiniteDimensional.span_of_finite
    let F : Finset (Ω × (Fin (T.t + 1) →₀ ℕ)) := Z.biUnion fun p =>
      ((Finset.univ : Finset (Fin (T.t + 1))).finsuppAntidiag (e - p.2).toNat).image fun α => (p.1, α)
    refine (F.finite_toSet.image fun q => aeval (T.s u) (monomial q.2 (1 : AlgebraicClosureCarrier)) * q.1).subset ?_
    rintro x ⟨p, hp, α, hα, rfl⟩
    refine ⟨(p.1, α), ?_, rfl⟩
    simp only [F, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
    refine ⟨p, hp, α, ?_, rfl⟩
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have : α.degree = (e - p.2).toNat := by omega
    rw [← this, Finsupp.degree_eq_sum]
  · intro he
    rw [Submodule.span_eq_bot]
    rintro x ⟨p, -, α, hα, -⟩
    omega
  · intro g hi hh
    exact T.gMemSubmodule_9 u Z hZImpl hh (hspanImpl g (T.gMembership_28 u hh) hi)

theorem gMemQ (u : ℕ) : ∃ Q : Subalgebra AlgebraicClosureCarrier Ω, FiniteDimensional AlgebraicClosureCarrier (Subalgebra.toSubmodule Q) ∧
    ∀ g, T.Int u g → T.IsIntegralAdjoinCondition_2 u g 0 → g ∈ Q := by
  obtain ⟨V, hV, -, hMonotoneEqMono⟩ := T.gMemV_3 u 0
  let Q : Subalgebra AlgebraicClosureCarrier Ω := (T.Φ u).toSubalgebra ⊓
    (integralClosure (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) Ω).restrictScalars AlgebraicClosureCarrier
  have hQ : ∀ g, g ∈ Q ↔ T.Int u g ∧ T.IsIntegralAdjoinCondition_2 u g 0 := by
    intro g
    simp only [Q, Algebra.mem_inf, Subalgebra.mem_restrictScalars, mem_integralClosure_iff, IsIntegralAdjoinCondition_2, Int,
      zpow_zero, div_one, IntermediateField.mem_toSubalgebra]
    exact and_comm
  refine ⟨Q, ?_, fun g h1 h2 => (hQ g).2 ⟨h1, h2⟩⟩
  exact Submodule.finiteDimensional_of_le (S₂ := V) fun g hg => hMonotoneEqMono g ((hQ g).1 hg).1 ((hQ g).1 hg).2

theorem prodMemSubalgebra (u n : ℕ) (Q : Subalgebra AlgebraicClosureCarrier Ω) (hQ : ∀ g, T.Int u g → T.IsIntegralAdjoinCondition_2 u g 0 → g ∈ Q)
    (W : Submodule AlgebraicClosureCarrier Ω) (hW : ∀ (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ), T.Int u g → T.IsIntegralAdjoinCondition_2 u g e →
      0 ≤ e → l.length ≤ n → e ≤ 2 * n → aevalEqPolynomial (T.D u) l g ∈ W)
    (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (hL : ∀ p ∈ L, T.Int u p.2.1 ∧ T.IsIntegralAdjoinCondition_2 u p.2.1 p.2.2)
    (h0 : ∀ p ∈ L, aevalEqPolynomial (T.D u) p.1 p.2.1 ≠ 0) (hb : ∀ p ∈ L, p.1.length ≤ n ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 2 * n) :
    (L.map fun p => aevalEqPolynomial (T.D u) p.1 p.2.1).prod ∈
      Subalgebra.toSubmodule Q * (1 ⊔ W) ^ (L.map fun p => p.1.length + p.2.2.toNat).sum := by
  induction L with
  | nil => simpa using Submodule.mul_mem_mul (Subalgebra.one_mem Q) (Submodule.one_le.mp le_sup_left)
  | cons p L ih =>
    have ih' := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) (fun q hq => h0 q (List.mem_cons_of_mem _ hq))
      (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set k := (L.map fun p => p.1.length + p.2.2.toNat).sum
    have hp := hL p List.mem_cons_self
    have hp0 := h0 p List.mem_cons_self
    have hpb := hb p List.mem_cons_self
    by_cases hc : p.1.length = 0 ∧ p.2.2 = 0
    · have hl : p.1 = [] := List.length_eq_zero_iff.mp hc.1
      have hmem : aevalEqPolynomial (T.D u) p.1 p.2.1 ∈ Q := by
        rw [hl]
        exact hQ _ hp.1 (hc.2 ▸ hp.2)
      have : p.1.length + p.2.2.toNat + k = k := by rw [hc.1, hc.2]; simp
      rw [this]
      have h2 := Submodule.mul_mem_mul (show aevalEqPolynomial (T.D u) p.1 p.2.1 ∈ Subalgebra.toSubmodule Q from hmem) ih'
      rw [← mul_assoc] at h2
      have hAddBound_19 : Subalgebra.toSubmodule Q * Subalgebra.toSubmodule Q ≤ Subalgebra.toSubmodule Q := by
        simpa using Subalgebra.mul_toSubmodule_le Q Q
      exact mul_le_mul_left hAddBound_19 _ h2
    · have hmem : aevalEqPolynomial (T.D u) p.1 p.2.1 ∈ 1 ⊔ W :=
        Submodule.mem_sup_right (hW _ _ _ hp.1 hp.2 hpb.2.1 hpb.1 hpb.2.2)
      have h2 := Submodule.mul_mem_mul hmem ih'
      rw [mul_left_comm, ← pow_succ'] at h2
      have hk : k + 1 ≤ p.1.length + p.2.2.toNat + k := by omega
      exact mul_le_mul_right (powBoundInProof_1071 _ le_sup_left hk) _ h2

theorem toNatEqSum_2 (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (h : ∀ p ∈ L, 0 ≤ p.2.2) :
    (((L.map fun p => p.1.length + p.2.2.toNat).sum : ℕ) : ℤ) =
      (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum + 2 * (((L.map fun p => p.1.length).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h2 := h p List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [h1, Int.toNat_of_nonneg h2]
    ring

theorem sumBound_223 (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) (h : ∀ p ∈ L, 0 ≤ p.2.2) :
    ∀ p ∈ L, p.2.2 ≤ (L.map fun p => p.2.2).sum ∧ p.1.length ≤ (L.map fun p => p.1.length).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    intro p hp
    have h1 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hs : 0 ≤ (L.map fun p => p.2.2).sum :=
      List.sum_nonneg (by simpa using fun c a b hc => h (a, b, c) (List.mem_cons_of_mem _ hc))
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by linarith, by omega⟩
    · have := h1 p hp
      have := h q List.mem_cons_self
      exact ⟨by linarith, by omega⟩

theorem sumIdentity_728 (L : List (List (Fin (T.t + 1)) × Ω × ℤ)) :
    (L.map fun p => p.2.2).sum = (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum + (((L.map fun p => p.1.length).sum : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih]
    ring

theorem finiteDimensionalInProof_26 (u n : ℕ) : FiniteDimensional AlgebraicClosureCarrier (T.A u n) := by
  classical
  choose F hF using fun l => T.existsToFunMapAdd_2 u l
  obtain ⟨Q, hQf, hQ⟩ := T.gMemQ u
  choose V hVfImpl hDominantPartEqBy hMonotoneEqMono using fun e : ℤ => T.gMemV_3 u e
  let Ls : Finset (List (Fin (T.t + 1))) := (Finset.range (n + 1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Fin (T.t + 1))).image List.ofFn
  let W : Submodule AlgebraicClosureCarrier Ω := (Finset.Icc (0 : ℤ) (2 * n) ×ˢ Ls).sup fun q => (V q.1).map (F q.2)
  have hWfg : W.FG := by
    apply Submodule.fg_finset_sup
    intro q _
    exact (Module.Finite.iff_fg.mp (hVfImpl q.1)).map _
  have hW : ∀ (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ), T.Int u g → T.IsIntegralAdjoinCondition_2 u g e →
      0 ≤ e → l.length ≤ n → e ≤ 2 * n → aevalEqPolynomial (T.D u) l g ∈ W := by
    intro l g e hi hh he hl he2Impl
    have hq : (e, l) ∈ Finset.Icc (0 : ℤ) (2 * n) ×ˢ Ls := by
      rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨he, he2Impl⟩, Finset.mem_biUnion.mpr ⟨l.length, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩⟩⟩
    refine Finset.le_sup (f := fun q => (V q.1).map (F q.2)) hq ?_
    rw [← hF]
    exact Submodule.mem_map_of_mem (hMonotoneEqMono e g hi hh)
  let M : Submodule AlgebraicClosureCarrier Ω := Subalgebra.toSubmodule Q * (1 ⊔ W) ^ (3 * n)
  have hM : M.FG := (Module.Finite.iff_fg.mp hQf).mul
    (((show (1 : Submodule AlgebraicClosureCarrier Ω).FG from ⟨{1}, by rw [Submodule.one_eq_span]; simp⟩).sup hWfg).pow _)
  have : FiniteDimensional AlgebraicClosureCarrier M := Module.Finite.iff_fg.mpr hM
  refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
  rw [A, Submodule.span_le]
  rintro x ⟨L, hL, hlen, hsum, rfl⟩
  by_cases hz : ∃ p ∈ L, aevalEqPolynomial (T.D u) p.1 p.2.1 = 0
  · obtain ⟨p, hp, h0⟩ := hz
    rw [SetLike.mem_coe, List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, h0⟩)]
    exact zero_mem _
  simp only [not_exists, not_and] at hz
  have hpos : ∀ p ∈ L, 0 ≤ p.2.2 := by
    intro p hp
    by_contra hneg
    have hm := hMonotoneEqMono _ _ (hL p hp).1 (hL p hp).2
    rw [hDominantPartEqBy p.2.2 (by omega), Submodule.mem_bot] at hm
    apply hz p hp
    rw [hm]
    exact T.valueEqZero_1148 u _
  have hS := T.toNatEqSum_2 L hpos
  have hE := T.sumBound_223 L hpos
  have hESImpl := T.sumIdentity_728 L
  have hlen' : (((L.map fun p => p.1.length).sum : ℕ) : ℤ) ≤ n := by exact_mod_cast hlen
  have hmem := T.prodMemSubalgebra u n Q hQ W hW L hL hz (fun p hp => by
    have hMaxEqBy := hE p hp
    have hpp := hpos p hp
    refine ⟨le_trans hMaxEqBy.2 hlen, hpp, ?_⟩
    linarith [hMaxEqBy.1])
  refine mul_le_mul_right (powBoundInProof_1071 _ le_sup_left ?_) _ hmem
  have : (((L.map fun p => p.1.length + p.2.2.toNat).sum : ℕ) : ℤ) ≤ 3 * n := by
    rw [hS, hsum]
    linarith
  omega
theorem valueNeZero_683 (u : ℕ) : T.s u 0 ≠ 0 := by
  intro h
  have h1 := T.dual u 0 0
  rw [h, map_zero] at h1
  simp at h1

theorem existsSubmodule_59 (u : ℕ) (m : ℤ) : ∃ p : Submodule AlgebraicClosureCarrier Ω, ∀ g, g ∈ p ↔ T.IsIntegralAdjoinCondition_2 u g m :=
  ⟨(T.Φ u).toSubalgebra.toSubmodule.comap (LinearMap.mulRight AlgebraicClosureCarrier (T.s u 0 ^ m)⁻¹), fun g => by
    simp [SubringAppAlgCoeMkData.IsIntegralAdjoinCondition_2, div_eq_mul_inv]⟩

theorem nilCons_4 (u : ℕ) (l : List (Fin (T.t + 1))) (g : Ω) (e : ℤ) (h : T.IsIntegralAdjoinCondition_2 u g e) :
    T.IsIntegralAdjoinCondition_2 u (aevalEqPolynomial (T.D u) l g) (e - l.length) := by
  induction l with
  | nil => simpa [aevalEqPolynomial] using h
  | cons a l ih =>
    show T.IsIntegralAdjoinCondition_2 u (T.D u a (aevalEqPolynomial (T.D u) l g)) (e - ((a :: l).length : ℤ))
    have h2 := T.neZeroHD ih a
    rw [List.length_cons, Nat.cast_succ, ← sub_sub]
    exact h2

theorem unfoldZpowAdd (u : ℕ) (a b : Ω) (e f : ℤ) (ha : T.IsIntegralAdjoinCondition_2 u a e) (hb : T.IsIntegralAdjoinCondition_2 u b f) :
    T.IsIntegralAdjoinCondition_2 u (a * b) (e + f) := by
  unfold SubringAppAlgCoeMkData.IsIntegralAdjoinCondition_2 at *
  rw [zpow_add₀ (T.valueNeZero_683 u), ← div_mul_div_comm]
  exact mul_mem ha hb

theorem prodGt_77 (u : ℕ) (L : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L, T.IsIntegralAdjoinCondition_2 u p.2.1 p.2.2) :
    T.IsIntegralAdjoinCondition_2 u (L.map fun p => aevalEqPolynomial (T.D u) p.1 p.2.1).prod (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum := by
  induction L with
  | nil => simp [SubringAppAlgCoeMkData.IsIntegralAdjoinCondition_2, one_mem]
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact T.unfoldZpowAdd u _ _ _ _ (T.nilCons_4 u p.1 p.2.1 p.2.2 (hL p (by simp)))
      (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

theorem mulLeAdd_23 (u n m : ℕ) : T.A u n * T.A u m ≤ T.A u (n + m) := by
  unfold SubringAppAlgCoeMkData.A
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨a, ⟨L, hL, hl, hs, rfl⟩, b, ⟨M, hM, hm, hs', rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨L ++ M, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    exacts [hL p hp, hM p hp]
  · simp only [List.map_append, List.sum_append]
    omega
  · simp only [List.map_append, List.sum_append]
    omega
  · simp [List.map_append, List.prod_append]
theorem existsSubmoduleUnfold {g : Ω} (h : g ∈ T.A u n) : T.IsIntegralAdjoinCondition_2 u g n := by
  obtain ⟨p, hp⟩ := T.existsSubmodule_59 u n
  rw [← hp]
  unfold SubringAppAlgCoeMkData.A at h
  refine Submodule.span_le.mpr ?_ h
  rintro x ⟨L, hL, -, hsum, rfl⟩
  rw [SetLike.mem_coe, hp, ← hsum]
  exact T.prodGt_77 u L fun q hq => (hL q hq).2
theorem iffCoordIffFiniteDimensional {g : Ω} (h : T.Int u g) (h' : T.IsIntegralAdjoinCondition_2 u g n) : g ∈ T.A u n := by
  unfold SubringAppAlgCoeMkData.A
  refine Submodule.subset_span ⟨[(([] : List (Fin (T.t + 1))), g, (n : ℤ))], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨h, h'⟩
  · simp
  · simp
  · simp [aevalEqPolynomial]
theorem valueEqZero_1232 (F : Finset ℕ) (d : ℕ → Ω) (hd : ∀ e ∈ F, T.IsIntegralAdjoinCondition_2 u (d e) e)
    (hs : ∑ e ∈ F, d e = 0) : ∀ e ∈ F, d e = 0 := by
  classical
  intro e he
  have h0 : T.s u 0 ≠ 0 := by
    intro h0
    apply (T.transcendentalIdentity u).1
    rw [h0]
    exact isAlgebraic_zero
  let φ : ℕ → T.Φ u := fun e => if h : e ∈ F then ⟨d e / T.s u 0 ^ (e : ℤ), hd e h⟩ else 0
  let p : Polynomial (T.Φ u) := ∑ e ∈ F, Polynomial.monomial e (φ e)
  have hp : Polynomial.aeval (T.s u 0) p = 0 := by
    simp only [p, map_sum, Polynomial.aeval_monomial]
    rw [← hs]
    apply Finset.sum_congr rfl
    intro b hb
    simp only [φ, hb, ↓reduceDIte, zpow_natCast]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hp0 : p = 0 := by
    by_contra hNeInProof
    exact (T.transcendentalIdentity u).1 ⟨p, hNeInProof, hp⟩
  have hc : p.coeff e = φ e := by
    simp [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, he]
  have h2 : ((φ e : T.Φ u) : Ω) = 0 := by
    rw [← hc, hp0, Polynomial.coeff_zero]
    rfl
  simp only [φ, he, ↓reduceDIte] at h2
  calc d e = d e / T.s u 0 ^ (e : ℤ) * T.s u 0 ^ (e : ℤ) := (div_mul_cancel₀ _ (zpow_ne_zero _ h0)).symm
    _ = 0 := by rw [h2, zero_mul]

theorem existsIsAlgebraicIsAlgebraic {g : Ω} (h : g ∈ T.Φ u) : ∃ (n : ℕ) (a b : Ω), T.Int u a ∧ T.IsIntegralAdjoinCondition_2 u a n ∧ T.Int u b ∧ T.IsIntegralAdjoinCondition_2 u b n ∧
    b ≠ 0 ∧ g = a / b := by
  classical
  have hB := T.valuationEqOne_4 u
  have := hB.isAlgebraic
  obtain ⟨y, hy0, hyi⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) g).exists_integral_multiple
  have hByIdentity_387 : (y : Ω) ∈ T.polynomialMvPolynomial_6 u := by
    have hle : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) ≤ (T.polynomialMvPolynomial_6 u).toSubalgebra := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, rfl⟩
      exact T.submoduleSpanMem u a
    exact hle y.2
  have hDescFactorial_2 : g ∈ T.polynomialMvPolynomial_6 u := T.unfoldAdjoinLeIffLe u h
  have hyI : T.Int u (y : Ω) := isIntegral_algebraMap (x := y)
  have hMulEqBy_251 : T.Int u ((y : Ω) * g) := by
    have := hyi
    rwa [Subalgebra.smul_def] at this
  obtain ⟨c1, hc1, hOneLeC_3⟩ := T.gEqSum hByIdentity_387 hyI
  obtain ⟨c2, hc2Impl, hC2NeNonZeroDivisors⟩ := T.gEqSum (mul_mem hByIdentity_387 hDescFactorial_2) hMulEqBy_251
  let F := c1.support ∪ c2.support
  have e1 : (y : Ω) = ∑ e ∈ F, c1 e := by
    rw [hc1, Finsupp.sum_of_support_subset c1 Finset.subset_union_left _ (fun _ _ => rfl)]
  have e2 : (y : Ω) * g = ∑ e ∈ F, c2 e := by
    rw [hc2Impl, Finsupp.sum_of_support_subset c2 Finset.subset_union_right _ (fun _ _ => rfl)]
  have hsum : ∑ e ∈ F, (c2 e - c1 e * g) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← e1, ← e2, sub_self]
  have hz := T.valueEqZero_1232 F (fun e => c2 e - c1 e * g) (fun e _ => by
    show (c2 e - c1 e * g) / T.s u 0 ^ (e : ℤ) ∈ T.Φ u
    rw [sub_div, mul_div_right_comm]
    exact sub_mem (hC2NeNonZeroDivisors e).2 (mul_mem (hOneLeC_3 e).2 h)) hsum
  have hy' : (y : Ω) ≠ 0 := fun h' => hy0 (Subtype.ext h')
  have hAddNeNe : c1 ≠ 0 := by
    rintro rfl
    apply hy'
    rw [hc1]
    simp
  obtain ⟨e, he⟩ := Finsupp.ne_iff.mp hAddNeNe
  have heImpl : c1 e ≠ 0 := by simpa using he
  have heF : e ∈ F := Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr heImpl)
  have hce : c2 e = c1 e * g := sub_eq_zero.mp (hz e heF)
  refine ⟨e, c2 e, c1 e, (hC2NeNonZeroDivisors e).1, (hC2NeNonZeroDivisors e).2, (hOneLeC_3 e).1, (hOneLeC_3 e).2, heImpl, ?_⟩
  rw [hce, mul_div_cancel_left₀ _ heImpl]
theorem valueEqZero_1319 (X : Set Ω) (D : Derivation AlgebraicClosureCarrier Ω Ω) (hD : ∀ x ∈ X, D x = 0) :
    ∀ x ∈ adjoin AlgebraicClosureCarrier X, D x = 0 := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

theorem fMembership_55 (X : Set Ω) (F : IntermediateField AlgebraicClosureCarrier Ω) (indepInProof_44 : X ⊆ F) (D : Derivation AlgebraicClosureCarrier Ω Ω)
    (hD : ∀ x ∈ X, D x ∈ F) : ∀ x ∈ adjoin AlgebraicClosureCarrier X, D x ∈ F := by
  have hle : adjoin AlgebraicClosureCarrier X ≤ F := adjoin_le_iff.mpr indepInProof_44
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap x => rw [D.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem (hle hx)) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (hle hx) ihy) (mul_mem (hle hy) ihx)

theorem polynomialMemF_2 (K F : IntermediateField AlgebraicClosureCarrier Ω) (D : Derivation AlgebraicClosureCarrier Ω Ω)
    (hK : ∀ x ∈ K, D x ∈ F) (x : Ω) (hx : x ∈ F) (p : Polynomial K) :
    D (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * D x ∈ F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := add_mem hp hq
    simp only [map_add, Polynomial.derivative_add]
    convert h using 1
    ring
  | monomial n a =>
    have ha : D (algebraMap K Ω a) ∈ F := hK _ (by simp)
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    convert mul_mem (pow_mem hx n) ha using 1
    ring

theorem polynomialIdentity_210 (K : IntermediateField AlgebraicClosureCarrier Ω) (D : Derivation AlgebraicClosureCarrier Ω Ω)
    (hK : ∀ x ∈ K, D x = 0) (x : Ω) (p : Polynomial K) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n a =>
    have ha : D (algebraMap K Ω a) = 0 := hK _ (by simp)
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, ha]
    ring

theorem polynomialMemF (K F : IntermediateField AlgebraicClosureCarrier Ω) (hKLeF : K ≤ F) (x : Ω) (hx : x ∈ F)
    (p : Polynomial K) : Polynomial.aeval x p ∈ F := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (hKLeF (by simp)) (pow_mem hx n)

theorem polynomialNeZero_33 (K : IntermediateField AlgebraicClosureCarrier Ω) (hA : Algebra.IsAlgebraic K Ω) (x : Ω) :
    Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Ω).injective
  have : CharZero K := RingHom.charZero (algebraMap K Ω)
  have := hA
  have : Algebra.IsSeparable K Ω := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)

theorem valueEqZero_881 (K : IntermediateField AlgebraicClosureCarrier Ω) (hA : Algebra.IsAlgebraic K Ω) (D : Derivation AlgebraicClosureCarrier Ω Ω)
    (hK : ∀ x ∈ K, D x = 0) (x : Ω) : D x = 0 := by
  have h := polynomialIdentity_210 K D hK x (minpoly K x)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (polynomialNeZero_33 K hA x)

theorem fMembership_34 (K F : IntermediateField AlgebraicClosureCarrier Ω) (hKLeF : K ≤ F) (hA : Algebra.IsAlgebraic K Ω)
    (D : Derivation AlgebraicClosureCarrier Ω Ω) (hK : ∀ x ∈ K, D x ∈ F) : ∀ x ∈ F, D x ∈ F := by
  intro x hx
  have h := polynomialMemF_2 K F D hK x hx (minpoly K x)
  rw [minpoly.aeval, map_zero, zero_sub, neg_mem_iff] at h
  have hq := polynomialMemF K F hKLeF x hx (Polynomial.derivative (minpoly K x))
  have hNeInProof := polynomialNeZero_33 K hA x
  have e : D x = (Polynomial.aeval x (Polynomial.derivative (minpoly K x)))⁻¹ *
      (Polynomial.aeval x (Polynomial.derivative (minpoly K x)) * D x) := by
    rw [← mul_assoc, inv_mul_cancel₀ hNeInProof, one_mul]
  rw [e]
  exact mul_mem (inv_mem hq) h

theorem sumIdentity_453 (ι : Type) (s : Finset ι) (f : ι → Derivation AlgebraicClosureCarrier Ω Ω) (y : Ω) :
    (∑ c ∈ s, f c) y = ∑ c ∈ s, f c y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem sumIdentity_529 (u v : ℕ) (a : Fin (T.t + 1)) (x : Ω) :
    T.D u a x = ∑ c, T.D u a (T.s v c) * T.D v c x := by
  let E : Derivation AlgebraicClosureCarrier Ω Ω := T.D u a - ∑ c, (T.D u a (T.s v c)) • T.D v c
  have hE : ∀ y, E y = T.D u a y - ∑ c, T.D u a (T.s v c) * T.D v c y := by
    intro y
    simp only [E, Derivation.sub_apply, sumIdentity_453, Derivation.smul_apply, smul_eq_mul]
  have h0 : ∀ y ∈ Set.range (T.s v), E y = 0 := by
    rintro _ ⟨c', rfl⟩
    rw [hE]
    simp [T.dual]
  have h1 := valueEqZero_1319 (Set.range (T.s v)) E h0
  have h2 := valueEqZero_881 _ (T.valuationEqOne_4 v).isAlgebraic_field E h1 x
  rw [hE, sub_eq_zero] at h2
  exact h2

theorem rangeAdjoinMem (v : ℕ) (c : Fin (T.t + 1)) (x : Ω) (hx : x ∈ T.polynomialMvPolynomial_6 v) : T.D v c x ∈ T.polynomialMvPolynomial_6 v := by
  have hsub : Set.range (T.s v) ⊆ (T.polynomialMvPolynomial_6 v : Set Ω) := by
    rintro _ ⟨c', rfl⟩
    exact T.submoduleSpanMem v c'
  have hKLeF : adjoin AlgebraicClosureCarrier (Set.range (T.s v)) ≤ T.polynomialMvPolynomial_6 v := adjoin_le_iff.mpr hsub
  refine fMembership_34 _ _ hKLeF (T.valuationEqOne_4 v).isAlgebraic_field (T.D v c) ?_ x hx
  refine fMembership_55 _ _ hsub (T.D v c) ?_
  rintro _ ⟨c', rfl⟩
  rw [T.dual]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem xMemSubmodule_17 (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x : Ω) (hm : m = m') (hk : k = k')
    (hx : x ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) : x ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  subst hm; subst hk; exact hx

theorem submoduleBound_79 (v : ℕ) (m : ℤ) (k k' : ℕ) (h : k ≤ k') : Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} ≤ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.span_mono
  rintro x ⟨L, h1, h2, h3, h4⟩
  exact ⟨L, h1, h2.trans h, h3, h4⟩

theorem prodMemSubmodule_9 (v : ℕ) (L1 L2 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L1, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) (hL' : ∀ p ∈ L2, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) :
    (L1.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod * (L2.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod ∈
      Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((L1.map fun p => p.1.length).sum + (L2.map fun p => p.1.length).sum) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum + (L2.map fun p => p.2.2 - (p.1.length : ℤ)).sum) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  refine ⟨L1 ++ L2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hL p h
    · exact hL' p h
  · simp only [List.map_append, List.sum_append, le_refl]
  · simp only [List.map_append, List.sum_append]
  · simp only [List.map_append, List.prod_append]

theorem mulMemSubmodule_45 (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x y : Ω) (hx : x ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod})
    (hy : y ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) : x * y ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (k + k') ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + m') ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨L, h1, h2, h3, rfl⟩ := hx'
      obtain ⟨L', h1Impl, h2', h3Impl, rfl⟩ := hy'
      have h4 := prodMemSubmodule_9 T v L L' h1 h1Impl
      have h5 := xMemSubmodule_17 T v _ (m + m') _ _ _ (by rw [h3, h3Impl]) rfl h4
      exact submoduleBound_79 T v (m + m') _ (k + k') (Nat.add_le_add h2 h2') h5
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul r x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

theorem submoduleMembership_175 (v : ℕ) : (1 : Ω) ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 0 ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  exact ⟨[], by simp, by simp, by simp, by simp⟩

theorem submoduleMembership_129 (v : ℕ) (l : List (Fin (T.t + 1))) (f : Ω) (e : ℤ) (hI : T.Int v f) (hH : T.IsIntegralAdjoinCondition_2 v f e) :
    aevalEqPolynomial (T.D v) l f ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ l.length ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (e - (l.length : ℤ)) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  apply Submodule.subset_span
  refine ⟨[(l, f, e)], ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨hI, hH⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, le_refl]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem prodMemSubmodule_6 (v : ℕ) (c : Fin (T.t + 1)) (L1 : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ L1, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) :
    T.D v c (L1.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod ∈
      Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((L1.map fun p => p.1.length).sum + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum - 1) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  induction L1 with
  | nil => simp
  | cons p L1 ih =>
    have hp := hL p (by simp)
    have ih' := ih (fun q hq => hL q (by simp [hq]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Derivation.leibniz]
    apply add_mem
    · have h1 := submoduleMembership_129 T v p.1 p.2.1 p.2.2 hp.1 hp.2
      have := mulMemSubmodule_45 T v (p.2.2 - (p.1.length : ℤ)) ((L1.map fun p => p.2.2 - (p.1.length : ℤ)).sum - 1)
        p.1.length ((L1.map fun p => p.1.length).sum + 1) _ _ h1 ih'
      rw [smul_eq_mul]
      refine xMemSubmodule_17 T v _ _ _ _ _ ?_ ?_ this
      · ring
      · omega
    · have hg : T.D v c (aevalEqPolynomial (T.D v) p.1 p.2.1) * (L1.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod ∈
          Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((((c :: p.1, p.2.1, p.2.2) :: L1).map fun p => p.1.length).sum) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((((c :: p.1, p.2.1, p.2.2) :: L1).map fun p => p.2.2 - (p.1.length : ℤ)).sum) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
        apply Submodule.subset_span
        refine ⟨(c :: p.1, p.2.1, p.2.2) :: L1, ?_, le_rfl, rfl, rfl⟩
        intro q hq
        rcases List.mem_cons.mp hq with h | h
        · subst h; exact hp
        · exact hL q (by simp [h])
      rw [smul_eq_mul, mul_comm]
      refine xMemSubmodule_17 T v _ _ _ _ _ ?_ ?_ hg
      · simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; ring
      · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem submoduleMembership_192 (v : ℕ) (c : Fin (T.t + 1)) (m : ℤ) (k : ℕ) (x : Ω) (hx : x ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) :
    T.D v c x ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (k + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m - 1) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨L, h1, h2, h3, rfl⟩ := hx'
    have := prodMemSubmodule_6 T v c L h1
    exact submoduleBound_79 T v (m - 1) _ _ (by omega) (xMemSubmodule_17 T v _ (m - 1) _ _ _ (by rw [h3]) rfl this)
  | zero => simp
  | add x z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul r x _ h => rw [Derivation.map_smul]; exact Submodule.smul_mem _ r h

theorem powMemSubmodule_22 (v : ℕ) (m : ℤ) (k : ℕ) (x : Ω) (n : ℕ) (hx : x ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) :
    x ^ n ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (n * k) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n * m) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact xMemSubmodule_17 T v 0 _ 0 _ 1 (by simp) (by simp) (submoduleMembership_175 T v)
  | succ n ih =>
    rw [pow_succ]
    refine xMemSubmodule_17 T v _ _ _ _ _ ?_ ?_ (mulMemSubmodule_45 T v (n * m) m (n * k) k _ _ ih hx)
    · push_cast; ring
    · ring

theorem prodMemSubmodule_11 (v : ℕ) (ι : Type) (s : Finset ι) (f : ι → Ω) (δ : ι → ℤ) (len : ι → ℕ)
    (h : ∀ i ∈ s, f i ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (len i) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (δ i) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) :
    (∏ i ∈ s, f i) ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (∑ i ∈ s, len i) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (∑ i ∈ s, δ i) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact xMemSubmodule_17 T v 0 _ 0 _ 1 (by simp) (by simp) (submoduleMembership_175 T v)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact mulMemSubmodule_45 T v (δ i) (∑ i ∈ s, δ i) (len i) (∑ i ∈ s, len i) _ _ (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem detMemSubmodule (v : ℕ) (N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (h : ∀ c a, N c a ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) : N.det ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  have hp := prodMemSubmodule_11 T v (Fin (T.t + 1)) Finset.univ (fun i => N (σ i) i) (fun _ => δ) (fun _ => 1)
    (fun i _ => h (σ i) i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, nsmul_eq_mul] at hp
  rw [Units.smul_def]
  exact zsmul_mem hp _

theorem adjugateMemSubmodule (v : ℕ) (N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (h : ∀ c a, N c a ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) (a c : Fin (T.t + 1)) :
    N.adjugate a c ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Submodule.sum_mem _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  set i0 := σ.symm c with hi0Impl
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have h1 : (N.updateRow c (Pi.single a 1)) (σ i0) i0 ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 0 ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
    have hs : σ i0 = c := by simp [hi0Impl]
    rw [hs, Matrix.updateRow_self]
    by_cases ha : i0 = a
    · subst ha; simpa using submoduleMembership_175 T v
    · rw [Pi.single_eq_of_ne ha]; exact zero_mem _
  have hp := prodMemSubmodule_11 T v (Fin (T.t + 1)) (Finset.univ.erase i0)
    (fun i => (N.updateRow c (Pi.single a 1)) (σ i) i) (fun _ => δ) (fun _ => 1) (fun i hi => by
      have hNeInProof : σ i ≠ c := by
        intro hc; apply (Finset.mem_erase.1 hi).1; rw [hi0Impl, ← hc]; simp
      simp only [Matrix.updateRow_ne hNeInProof]; exact h (σ i) i)
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul] at hp
  have := mulMemSubmodule_45 T v 0 _ 0 _ _ _ h1 hp
  simpa using this

theorem xMemSubmodule_15 (v : ℕ) (m m' : ℤ) (k k' : ℕ) (x : Ω) (hx : x ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) (hm : m = m')
    (hk : k = k') : x ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ k' ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m' ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  subst hm hk; exact hx

theorem powMemSubmodule_18 (u v : ℕ) (j0Impl : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, j0Impl * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : j0Impl ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) (a : Fin (T.t + 1)) (k : ℕ) (y : Ω) (m : ℤ) (l : ℕ)
    (hy : j0Impl ^ (2 * k) * y ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ l ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = m ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) :
    j0Impl ^ (2 * k + 2) * T.D u a y ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l + (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1)) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  have key : j0Impl ^ (2 * k + 2) * T.D u a y = j0Impl * (j0Impl * T.D u a (j0Impl ^ (2 * k) * y)) -
      ((2 * k : ℕ) : Ω) * ((j0Impl ^ (2 * k) * y) * (j0Impl * T.D u a j0Impl)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    rcases k with _ | k
    · simp; ring
    · simp only [smul_eq_mul, nsmul_eq_mul]
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
  rw [key, hrel a, hrel a]
  apply sub_mem
  · refine T.xMemSubmodule_15 v (((T.t + 1 : ℕ) * δ) + ((T.t : ℕ) * δ + (m - 1))) _ ((T.t + 1) + (T.t + (l + 1))) _ _ ?_ ?_ ?_
    · apply T.mulMemSubmodule_45 v _ _ _ _ _ _ hj0
      apply Submodule.sum_mem
      intro c _
      exact T.mulMemSubmodule_45 v _ _ _ _ _ _ (hA a c) (T.submoduleMembership_192 v c _ _ _ hy)
    · push_cast; ring
    · ring
  · have h1 : j0Impl ^ (2 * k) * y * ∑ c, A a c * T.D v c j0Impl ∈
        Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l + (T.t + (T.t + 1 + 1))) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (m + ((T.t : ℕ) * δ + ((T.t + 1 : ℕ) * δ - 1))) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
      apply T.mulMemSubmodule_45 v _ _ _ _ _ _ hy
      apply Submodule.sum_mem
      intro c _
      exact T.mulMemSubmodule_45 v _ _ _ _ _ _ (hA a c) (T.submoduleMembership_192 v c _ _ _ hj0)
    have h2 := nsmul_mem h1 (2 * k)
    rw [nsmul_eq_mul] at h2
    refine T.xMemSubmodule_15 v _ _ _ _ _ h2 ?_ ?_
    · push_cast; ring
    · ring

theorem powMemSubmodule_26 (u v : ℕ) (j0Impl : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, j0Impl * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : j0Impl ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) (f : Ω) (e : ℤ) (hI : T.Int v f) (hH : T.IsIntegralAdjoinCondition_2 v f e) (l : List (Fin (T.t + 1))) :
    j0Impl ^ (2 * l.length) * aevalEqPolynomial (T.D u) l f ∈
      Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (l.length * (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (e + (l.length : ℤ) * (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1)) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  induction l with
  | nil =>
    have h := T.submoduleMembership_129 v [] f e hI hH
    have e1 : j0Impl ^ (2 * ([] : List (Fin (T.t + 1))).length) * aevalEqPolynomial (T.D u) [] f = aevalEqPolynomial (T.D v) [] f := by
      simp [aevalEqPolynomial]
    rw [e1]
    refine T.xMemSubmodule_15 v _ _ _ _ _ h ?_ ?_
    · simp
    · simp
  | cons a l ih =>
    have h := T.powMemSubmodule_18 u v j0Impl A δ hrel hj0 hA a l.length _ _ _ ih
    have e1 : j0Impl ^ (2 * (a :: l).length) * aevalEqPolynomial (T.D u) (a :: l) f =
        j0Impl ^ (2 * l.length + 2) * T.D u a (aevalEqPolynomial (T.D u) l f) := by
      rw [List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring]; rfl
    rw [e1]
    refine T.xMemSubmodule_15 v _ _ _ _ _ h ?_ ?_
    · rw [List.length_cons]; push_cast; ring
    · rw [List.length_cons]; ring

theorem sumMemSubmodule_10 (u v : ℕ) (j0Impl : Ω) (A : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω) (δ : ℤ)
    (hrel : ∀ a x, j0Impl * T.D u a x = ∑ c, A a c * T.D v c x)
    (hj0 : j0Impl ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (T.t + 1) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t + 1 : ℕ) * δ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod})
    (hA : ∀ a c, A a c ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ T.t ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((T.t : ℕ) * δ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}) (Dg : ℤ) (hI : ∀ f, T.Int u f → T.Int v f)
    (hH : ∀ f e, T.IsIntegralAdjoinCondition_2 u f e → T.IsIntegralAdjoinCondition_2 v f (Dg * e)) (Ls : List (List (Fin (T.t + 1)) × Ω × ℤ))
    (hL : ∀ p ∈ Ls, T.Int u p.2.1 ∧ T.IsIntegralAdjoinCondition_2 u p.2.1 p.2.2) :
    j0Impl ^ (2 * (Ls.map fun p => p.1.length).sum) * (Ls.map fun p => aevalEqPolynomial (T.D u) p.1 p.2.1).prod ∈
      Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ ((Ls.map fun p => p.1.length).sum * (2 * T.t + 2)) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (Dg * (Ls.map fun p => p.2.2 - (p.1.length : ℤ)).sum + ((Ls.map fun p => p.1.length).sum : ℤ) * (Dg + (((2 * T.t + 1 : ℕ) : ℤ) * δ - 1))) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
  induction Ls with
  | nil =>
    have h := T.submoduleMembership_175 v
    have e1 : j0Impl ^ (2 * (([] : List (List (Fin (T.t + 1)) × Ω × ℤ)).map fun p => p.1.length).sum) *
        (([] : List (List (Fin (T.t + 1)) × Ω × ℤ)).map fun p => aevalEqPolynomial (T.D u) p.1 p.2.1).prod = 1 := by simp
    rw [e1]
    refine T.xMemSubmodule_15 v _ _ _ _ _ h ?_ ?_
    · simp
    · simp
  | cons p Ls ih =>
    have h1 := T.powMemSubmodule_26 u v j0Impl A δ hrel hj0 hA p.2.1 (Dg * p.2.2) (hI _ (hL p (by simp)).1)
      (hH _ _ (hL p (by simp)).2) p.1
    have h2 := ih (fun q hq => hL q (by simp [hq]))
    have h3 := T.mulMemSubmodule_45 v _ _ _ _ _ _ h1 h2
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [show j0Impl ^ (2 * (p.1.length + (Ls.map fun p => p.1.length).sum)) *
        (aevalEqPolynomial (T.D u) p.1 p.2.1 * (Ls.map fun p => aevalEqPolynomial (T.D u) p.1 p.2.1).prod) =
        (j0Impl ^ (2 * p.1.length) * aevalEqPolynomial (T.D u) p.1 p.2.1) *
        (j0Impl ^ (2 * (Ls.map fun p => p.1.length).sum) * (Ls.map fun p => aevalEqPolynomial (T.D u) p.1 p.2.1).prod) by
      rw [mul_add, pow_add]; ring]
    refine T.xMemSubmodule_15 v _ _ _ _ _ h3 ?_ ?_
    · push_cast; ring
    · ring

theorem submoduleMemSpanRangeIffExistsFun_3 (u : ℕ) (a : Fin (T.t + 1)) : T.Int u (T.s u a) ∧ T.IsIntegralAdjoinCondition_2 u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1 (T.inlDualMem u a)
  have hP : (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_C_mul_X (c i) i)
  have h := T.aevalInProof_36 (u := u) hP
  have e1 : aeval (T.w u) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R) = T.s u a := by
    rw [← hc]; simp [Algebra.smul_def]
  rw [e1] at h
  exact ⟨h.2, by exact_mod_cast h.1⟩

theorem addNePow (b : ℕ) : ∃ C, ∀ u, ∃ j ∈ T.polynomialMvPolynomial_6 (u + b), j ≠ 0 ∧ ∀ n, ∀ g ∈ T.A u n, j ^ n * g ∈ T.A (u + b) (C * n) := by
  refine ⟨((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2), fun u => ?_⟩
  set v := u + b with hvImpl
  let N : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω := fun c a => T.D v c (T.s u a)
  let M : Matrix (Fin (T.t + 1)) (Fin (T.t + 1)) Ω := fun a c => T.D u a (T.s v c)
  have hMN : M * N = 1 := by
    ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, N]
    rw [← T.sumIdentity_529 u v a (T.s u a')]
    exact T.dual u a a'
  have hdetImpl : N.det ≠ 0 := by
    have h := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact right_ne_zero_of_mul_eq_one h
  have hadj : N.adjugate = N.det • M := by
    have h1 : N * M = 1 := mul_eq_one_comm.mp hMN
    calc N.adjugate = N.adjugate * (N * M) := by rw [h1, Matrix.mul_one]
      _ = (N.adjugate * N) * M := by rw [Matrix.mul_assoc]
      _ = N.det • M := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hrel : ∀ a x, N.det * T.D u a x = ∑ c, N.adjugate a c * T.D v c x := by
    intro a x
    rw [T.sumIdentity_529 u v a x, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hadj, Matrix.smul_apply, smul_eq_mul]
    simp only [M]; ring
  set δ : ℤ := (S.d : ℤ) ^ b - 1 with hδ
  have hHup : ∀ f e, T.IsIntegralAdjoinCondition_2 u f e → T.IsIntegralAdjoinCondition_2 v f ((S.d : ℤ) ^ b * e) := by
    intro f e hf
    have h := T.transcendentalNeZero_2 hf b
    push_cast at h
    exact h
  have hN : ∀ c a, N c a ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 1 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = δ ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
    intro c a
    obtain ⟨hI, hH⟩ := T.submoduleMemSpanRangeIffExistsFun_3 u a
    have h := T.submoduleMembership_129 v [c] (T.s u a) _ ((T.isIntegralIffPolynomial u v _).1 hI) (hHup _ _ hH)
    refine T.xMemSubmodule_15 v _ _ _ _ _ h ?_ ?_
    · simp [hδ]
    · simp
  have hj0 := T.detMemSubmodule v N δ hN
  have hA := T.adjugateMemSubmodule v N δ hN
  have hs0 : T.s v 0 ≠ 0 := (T.valuationEqOne_4 v).1.ne_zero 0
  have hsB : T.s v 0 ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ 0 ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = 1 ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod} := by
    have h := T.submoduleMembership_129 v [] (T.s v 0) 1 (T.submoduleMemSpanRangeIffExistsFun_3 v 0).1 (T.submoduleMemSpanRangeIffExistsFun_3 v 0).2
    exact T.xMemSubmodule_15 v _ _ _ _ _ h (by simp) (by simp)
  refine ⟨N.det ^ 2 * T.s v 0 ^ (4 * (T.t + 1)), ?_, ?_, ?_⟩
  · have hE : ∀ c a, N c a ∈ T.polynomialMvPolynomial_6 v := fun c a =>
      T.rangeAdjoinMem v c _ (T.leInductionLeRflLe_2 (Nat.le_add_right u b) (T.submoduleSpanMem u a))
    have hD : N.det ∈ T.polynomialMvPolynomial_6 v := by
      rw [Matrix.det_apply]
      refine sum_mem (fun σ _ => ?_)
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem (fun i _ => hE _ _)) _
    exact mul_mem (pow_mem hD _) (pow_mem (T.submoduleSpanMem v 0) _)
  · exact mul_ne_zero (pow_ne_zero _ hdetImpl) (pow_ne_zero _ hs0)
  · intro n g hg
    show _ ∈ Submodule.span AlgebraicClosureCarrier {x : Ω | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ), (∀ p ∈ L, T.Int v p.2.1 ∧ T.IsIntegralAdjoinCondition_2 v p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ (((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n) ∧ (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = ((((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n : ℕ) : ℤ) ∧ x = (L.map fun p => aevalEqPolynomial (T.D v) p.1 p.2.1).prod}
    change g ∈ Submodule.span AlgebraicClosureCarrier _ at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨L, hL, hlen, hdegImpl, rfl⟩ := hx
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hlen
      have h1 := T.sumMemSubmodule_10 u v N.det N.adjugate δ hrel hj0 hA ((S.d : ℤ) ^ b)
        (fun f hf => (T.isIntegralIffPolynomial u v f).1 hf) hHup L hL
      have h2 := T.powMemSubmodule_22 v _ _ N.det (2 * r) hj0
      have h3 := T.powMemSubmodule_22 v _ _ (T.s v 0) (4 * (T.t + 1) * n) hsB
      have h4 := T.mulMemSubmodule_45 v _ _ _ _ _ _ (T.mulMemSubmodule_45 v _ _ _ _ _ _ h2 h3) h1
      have e1 : (N.det ^ 2 * T.s v 0 ^ (4 * (T.t + 1))) ^ n * (L.map fun p => aevalEqPolynomial (T.D u) p.1 p.2.1).prod =
          N.det ^ (2 * r) * T.s v 0 ^ (4 * (T.t + 1) * n) *
          (N.det ^ (2 * (L.map fun p => p.1.length).sum) * (L.map fun p => aevalEqPolynomial (T.D u) p.1 p.2.1).prod) := by
        rw [hr]; ring
      rw [e1]
      have hle : 2 * (T.t + 1) * n ≤ ((2 * T.t + 3) * S.d ^ b + 2 * T.t + 2) * n := by
        apply Nat.mul_le_mul_right
        generalize (2 * T.t + 3) * S.d ^ b = X
        omega
      refine T.submoduleBound_79 v _ (2 * (T.t + 1) * n) _ hle (T.xMemSubmodule_15 v _ _ _ _ _ h4 ?_ ?_)
      · clear h1 h2 h3 h4 hj0 hA hN hsB hrel hHup hL e1
        have hKc : (List.map (fun p => ((p.1.length : ℕ) : ℤ)) L).sum = (((List.map (fun p => p.1.length) L).sum : ℕ) : ℤ) := by
          rw [Nat.cast_list_sum, List.map_map]; rfl
        rw [hdegImpl, hKc]
        generalize (List.map (fun p => p.1.length) L).sum = K at hr ⊢
        subst hr; rw [hδ]; push_cast; ring
      · rw [hr]; ring
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
theorem adjoinIdentity_29 (u : ℕ) : (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))).map (T.polynomialMvPolynomial_6 u).val =
    Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl

theorem adjoinRange_21 (u : ℕ) (x : T.polynomialMvPolynomial_6 u) (hx : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) x) :
    T.Int u x := by
  let e := ((Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))).equivMapOfInjective (T.polynomialMvPolynomial_6 u).val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ (T.adjoinIdentity_29 u))
  exact IsIntegral.map_of_comp_eq (e : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)) →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)))
    (T.polynomialMvPolynomial_6 u).val.toRingHom (by ext a; rfl) hx

theorem isIntegralAdjoin_48 (u : ℕ) (x : T.polynomialMvPolynomial_6 u) (hx : T.Int u x) :
    IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) x := by
  let e := ((Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))).equivMapOfInjective (T.polynomialMvPolynomial_6 u).val Subtype.val_injective).trans
    (Subalgebra.equivOfEq _ _ (T.adjoinIdentity_29 u))
  obtain ⟨p, hpmImpl, hp⟩ := hx
  refine ⟨p.map (e.symm : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))),
    hpmImpl.map _, ?_⟩
  apply Subtype.val_injective
  rw [Polynomial.eval₂_map, ZeroMemClass.coe_zero]
  have key := Polynomial.hom_eval₂ p ((algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (T.polynomialMvPolynomial_6 u)).comp
    (e.symm : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))))
    (T.polynomialMvPolynomial_6 u).val.toRingHom x
  have hc : (T.polynomialMvPolynomial_6 u).val.toRingHom.comp ((algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (T.polynomialMvPolynomial_6 u)).comp
      (e.symm : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)))) =
      algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u))) Ω := by
    ext b
    exact congrArg Subtype.val (e.apply_symm_apply b)
  rw [hc] at key
  exact key.trans hp

theorem oneBound_465 (u : ℕ) (v : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u)) (hvImpl : ∀ i, v.WithTopCondition (T.placeValuationIdentity u i) 0) (x : T.polynomialMvPolynomial_6 u)
    (hx : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) x) : v.val x ≤ 1 := by
  have hm : ∀ a : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)),
      algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (T.polynomialMvPolynomial_6 u) a ∈ v.val.integer := by
    intro a
    have ha : (a : T.polynomialMvPolynomial_6 u) ∈ (MvPolynomial.aeval (R := AlgebraicClosureCarrier) (T.placeValuationIdentity u)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    change v.val (a : T.polynomialMvPolynomial_6 u) ≤ 1
    rw [← hP]
    exact v.valuationIff_10.1 (PlaceImpl.WithTopCondition.aeval hvImpl P)
  have h := IsIntegral.map_of_comp_eq ((algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (T.polynomialMvPolynomial_6 u)).codRestrict _ hm)
    (RingHom.id (T.polynomialMvPolynomial_6 u)) (by ext a; rfl) hx
  exact (Valuation.integer.integers v.val).mem_of_integral h

theorem valueNeZero_445 (u : ℕ) : T.s u 0 ≠ 0 := fun h => (T.transcendentalIdentity u).1 (by rw [h]; exact isAlgebraic_zero)

theorem unfoldZpowAdd_3 (u : ℕ) (x y : Ω) (a b : ℤ) (hx : T.IsIntegralAdjoinCondition_2 u x a) (hy : T.IsIntegralAdjoinCondition_2 u y b) :
    T.IsIntegralAdjoinCondition_2 u (x * y) (a + b) := by
  unfold IsIntegralAdjoinCondition_2 at *
  have : x * y / T.s u 0 ^ (a + b) = (x / T.s u 0 ^ a) * (y / T.s u 0 ^ b) := by
    rw [zpow_add₀ (T.valueNeZero_445 u)]; ring
  rw [this]; exact mul_mem hx hy

theorem unfoldSubDiv (u : ℕ) (x y : Ω) (a : ℤ) (hx : T.IsIntegralAdjoinCondition_2 u x a) (hy : T.IsIntegralAdjoinCondition_2 u y a) :
    T.IsIntegralAdjoinCondition_2 u (x - y) a := by
  unfold IsIntegralAdjoinCondition_2 at *
  rw [sub_div]; exact sub_mem hx hy

theorem unfoldZeroDiv (u : ℕ) (a : ℤ) : T.IsIntegralAdjoinCondition_2 u 0 a := by
  unfold IsIntegralAdjoinCondition_2; rw [zero_div]; exact zero_mem _

theorem xMembership_38 (u : ℕ) (x : Ω) (a : ℤ) (hx : T.IsIntegralAdjoinCondition_2 u x a) : x ∈ T.polynomialMvPolynomial_6 u := by
  have : x = x / T.s u 0 ^ a * T.s u 0 ^ a := by
    rw [div_mul_cancel₀ _ (zpow_ne_zero _ (T.valueNeZero_445 u))]
  rw [this]
  exact mul_mem (T.unfoldAdjoinLeIffLe u hx) (zpow_mem (T.submoduleSpanMem u 0) _)

theorem valueEqZero_1434 (u : ℕ) (F : Finset ℤ) (φ : ℤ → Ω) (hφ : ∀ m ∈ F, T.IsIntegralAdjoinCondition_2 u (φ m) m)
    (h0 : ∑ m ∈ F, φ m = 0) (m₀ : ℤ) (hm₀ : m₀ ∈ F) : φ m₀ = 0 := by
  classical
  have hX : T.s u 0 ≠ 0 := T.valueNeZero_445 u
  have hN : ∀ m ∈ F, 0 ≤ m + (F.sup (fun m : ℤ => m.natAbs) : ℕ) := by
    intro m hm
    have : m.natAbs ≤ F.sup (fun m : ℤ => m.natAbs) := Finset.le_sup (f := fun m : ℤ => m.natAbs) hm
    omega
  let b : ℤ → T.Φ u := fun m => if h : φ m / T.s u 0 ^ m ∈ T.Φ u then ⟨_, h⟩ else 0
  have hb : ∀ m ∈ F, ((b m : T.Φ u) : Ω) = φ m / T.s u 0 ^ m := by
    intro m hm
    have h : φ m / T.s u 0 ^ m ∈ T.Φ u := hφ m hm
    simp [b, h]
  let P : Polynomial (T.Φ u) :=
    ∑ m ∈ F, Polynomial.monomial (m + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat (b m)
  have hP : Polynomial.aeval (T.s u 0) P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    have : ∀ m ∈ F, algebraMap (T.Φ u) Ω (b m) * T.s u 0 ^ (m + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat =
        T.s u 0 ^ ((F.sup (fun m : ℤ => m.natAbs) : ℕ) : ℤ) * φ m := by
      intro m hm
      rw [IntermediateField.algebraMap_apply, hb m hm, ← zpow_natCast, Int.toNat_of_nonneg (hN m hm),
        zpow_add₀ hX]
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h0, mul_zero]
  have hP0 : P = 0 := by
    by_contra hNeInProof
    exact (T.transcendentalIdentity u).1 ⟨P, hNeInProof, hP⟩
  have hc := congrArg (fun Q => Polynomial.coeff Q (m₀ + (F.sup (fun m : ℤ => m.natAbs) : ℕ)).toNat) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single m₀] at hc
  · simp only [↓reduceIte] at hc
    have h1 := hb m₀ hm₀
    rw [hc, ZeroMemClass.coe_zero] at h1
    exact (div_eq_zero_iff.1 h1.symm).resolve_right (zpow_ne_zero _ hX)
  · intro m hm hNeInProof
    refine ite_eq_right_iff.2 (fun heq => absurd ?_ hNeInProof)
    have := hN m hm
    have := hN m₀ hm₀
    omega
  · intro h; exact absurd hm₀ h

theorem mulIdentity_981 {v} (hvImpl : T.IsPrimitiveRootCondition u v) {g : T.polynomialMvPolynomial_6 u} {e : ℤ} (hg : T.IsIntegralAdjoinCondition_2 u g e) (h : v.WithTopCondition g 0) : ∃ (s : T.polynomialMvPolynomial_6 u) (e' : ℕ),
    v.val s = 1 ∧ T.Int u s ∧ T.IsIntegralAdjoinCondition_2 u s e' ∧ T.Int u (s * g) := by
  classical
  have := T.finiteDimensionalAdjoin_4 u
  obtain ⟨s, hs1, hsi, hDescFactorial_5⟩ := isIntegralIdentity (T.placeValuationIdentity u) hvImpl.1 h
  obtain ⟨c, hcs, hc⟩ := T.gEqSum s.2 (T.adjoinRange_21 u s hsi)
  obtain ⟨d, hds, hd⟩ := T.gEqSum (s * g).2 (T.adjoinRange_21 u (s * g) hDescFactorial_5)
  have hcmImpl : ∀ n, c n ∈ T.polynomialMvPolynomial_6 u := fun n => T.xMembership_38 u _ _ (hc n).2
  have hcle : ∀ n, v.val ⟨c n, hcmImpl n⟩ ≤ 1 := fun n =>
    T.oneBound_465 u v hvImpl.1.1 _ (T.isIntegralAdjoin_48 u _ (hc n).1)
  obtain ⟨e₀, he₀⟩ : ∃ e₀, v.val ⟨c e₀, hcmImpl e₀⟩ = 1 := by
    by_contra hNeInProof
    simp only [not_exists] at hNeInProof
    have hlt : ∀ n, v.val ⟨c n, hcmImpl n⟩ < 1 := fun n => lt_of_le_of_ne (hcle n) (hNeInProof n)
    have hsum : s = ∑ n ∈ c.support, (⟨c n, hcmImpl n⟩ : T.polynomialMvPolynomial_6 u) := by
      apply Subtype.ext
      rw [hcs, Finsupp.sum]
      simp
    have := v.val.map_sum_lt (one_ne_zero) (fun n _ => hlt n) (s := c.support)
    rw [← hsum, hs1] at this
    exact lt_irrefl _ this
  refine ⟨⟨c e₀, hcmImpl e₀⟩, e₀, he₀, (hc e₀).1, (hc e₀).2, ?_⟩
  change T.Int u (c e₀ * (g : Ω))
  have hne0 : c e₀ ≠ 0 := by
    intro h0
    have : (⟨c e₀, hcmImpl e₀⟩ : T.polynomialMvPolynomial_6 u) = 0 := Subtype.ext h0
    rw [this, map_zero] at he₀
    exact zero_ne_one he₀
  let zeroLocusGt : ℤ → Ω := fun m => if 0 ≤ m - e then c (m - e).toNat else 0
  let totalDegreeEqElim : ℤ → Ω := fun m => if 0 ≤ m then d m.toNat else 0
  let F : Finset ℤ := c.support.image (fun n : ℕ => (n : ℤ) + e) ∪ d.support.image (fun n : ℕ => (n : ℤ))
  have h1 : ∑ n ∈ c.support, c n * (g : Ω) = ∑ m ∈ F, zeroLocusGt m * (g : Ω) := by
    rw [← Finset.sum_subset Finset.subset_union_left, Finset.sum_image (by intro a _ b _ h; simpa using h)]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [zeroLocusGt]
    · intro m _ hm
      simp only [zeroLocusGt]
      split_ifs with hme
      · have : c (m - e).toNat = 0 := by
          by_contra hc0
          apply hm
          exact Finset.mem_image.2 ⟨(m - e).toNat, Finsupp.mem_support_iff.2 hc0, by omega⟩
        rw [this, zero_mul]
      · rw [zero_mul]
  have h2 : ∑ n ∈ d.support, d n = ∑ m ∈ F, totalDegreeEqElim m := by
    rw [← Finset.sum_subset Finset.subset_union_right, Finset.sum_image (by intro a _ b _ h; simpa using h)]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      simp [totalDegreeEqElim]
    · intro m _ hm
      simp only [totalDegreeEqElim]
      split_ifs with hme
      · by_contra hd0Impl
        apply hm
        exact Finset.mem_image.2 ⟨m.toNat, Finsupp.mem_support_iff.2 hd0Impl, by omega⟩
      · rfl
  have hsg : ((s * g : T.polynomialMvPolynomial_6 u) : Ω) = (s : Ω) * g := rfl
  have hzeroImpl : ∑ m ∈ F, (zeroLocusGt m * (g : Ω) - totalDegreeEqElim m) = 0 := by
    rw [Finset.sum_sub_distrib, ← h1, ← h2, ← Finset.sum_mul]
    have e1 : ∑ n ∈ c.support, c n = (s : Ω) := by rw [hcs, Finsupp.sum]
    have e2 : ∑ n ∈ d.support, d n = (s : Ω) * g := by rw [← hsg, hds, Finsupp.sum]
    rw [e1, e2, sub_self]
  have hhom : ∀ m ∈ F, T.IsIntegralAdjoinCondition_2 u (zeroLocusGt m * (g : Ω) - totalDegreeEqElim m) m := by
    intro m _
    apply T.unfoldSubDiv
    · simp only [zeroLocusGt]
      split_ifs with hme
      · have hc' : T.IsIntegralAdjoinCondition_2 u (c (m - e).toNat) (m - e) := by
          have := (hc (m - e).toNat).2
          rwa [Int.toNat_of_nonneg hme] at this
        have := T.unfoldZpowAdd_3 u _ _ _ _ hc' hg
        rwa [sub_add_cancel] at this
      · rw [zero_mul]; exact T.unfoldZeroDiv u m
    · simp only [totalDegreeEqElim]
      split_ifs with hme
      · have := (hd m.toNat).2
        rwa [Int.toNat_of_nonneg hme] at this
      · exact T.unfoldZeroDiv u m
  have hmem : (e₀ : ℤ) + e ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨e₀, Finsupp.mem_support_iff.2 hne0, rfl⟩)
  have key := T.valueEqZero_1434 u F (fun m => zeroLocusGt m * (g : Ω) - totalDegreeEqElim m) hhom hzeroImpl _ hmem
  have hcz : zeroLocusGt ((e₀ : ℤ) + e) = c e₀ := by simp [zeroLocusGt]
  rw [hcz, sub_eq_zero] at key
  rw [key]
  simp only [totalDegreeEqElim]
  split_ifs
  · exact (hd _).1
  · exact isIntegral_zero
theorem polynomialIdentityEqIsLocalRing_5 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) (x : valuationSubringInProof_12 v) :
    polynomialIdentity v (x : K) = IsLocalRing.residue (valuationSubringInProof_12 v) x := by
  simp [polynomialIdentity]

theorem xMembership_47 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {x : K} (h : v.WithTopCondition x 0) :
    x ∈ valuationSubringInProof_12 v := by
  rw [PlaceImpl.valuationIff_10] at h
  exact (Valuation.mem_valuationSubring_iff _ _).2 h

theorem polynomialIdentityIdentity_58 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {x y : K}
    (hx : v.WithTopCondition x 0) (hy : v.WithTopCondition y 0) : polynomialIdentity v (x + y) = polynomialIdentity v x + polynomialIdentity v y := by
  have := polynomialIdentityEqIsLocalRing_5 v (⟨x, xMembership_47 v hx⟩ + ⟨y, xMembership_47 v hy⟩)
  rw [map_add, ← polynomialIdentityEqIsLocalRing_5, ← polynomialIdentityEqIsLocalRing_5] at this
  simpa using this

theorem polynomialIdentityIdentity_76 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {x y : K}
    (hx : v.WithTopCondition x 0) (hy : v.WithTopCondition y 0) : polynomialIdentity v (x * y) = polynomialIdentity v x * polynomialIdentity v y := by
  have := polynomialIdentityEqIsLocalRing_5 v (⟨x, xMembership_47 v hx⟩ * ⟨y, xMembership_47 v hy⟩)
  rw [map_mul, ← polynomialIdentityEqIsLocalRing_5, ← polynomialIdentityEqIsLocalRing_5] at this
  simpa using this

theorem polynomialIdentityIdentity_104 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {x : K}
    (hx : v.WithTopCondition x 0) (n : ℕ) : polynomialIdentity v (x ^ n) = polynomialIdentity v x ^ n := by
  have := polynomialIdentityEqIsLocalRing_5 v (⟨x, xMembership_47 v hx⟩ ^ n)
  rw [map_pow, ← polynomialIdentityEqIsLocalRing_5] at this
  simpa using this

theorem polynomialIdentityIdentity_87 {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) (s : Finset ι)
    (f : ι → K) (h : ∀ i ∈ s, v.WithTopCondition (f i) 0) : polynomialIdentity v (∑ i ∈ s, f i) = ∑ i ∈ s, polynomialIdentity v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomialIdentityEqIsLocalRing_5 v 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, polynomialIdentityIdentity_58 v (h i (by simp))
      (PlaceImpl.WithTopCondition.mprInProof fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem polynomialIdentityIff_10 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {x : K}
    (hx : v.WithTopCondition x 0) : polynomialIdentity v x = 0 ↔ v.WithTopCondition x 1 := by
  rw [← Subtype.coe_mk (p := fun y => y ∈ valuationSubringInProof_12 v) x (xMembership_47 v hx), polynomialIdentityEqIsLocalRing_5,
    IsLocalRing.residue_eq_zero_iff, PlaceImpl.algebraMapIff_3, ValuationSubring.valuation_lt_one_iff]
  have h := (Valuation.isEquiv_valuation_valuationSubring v.val).lt_iff_lt (x := x) (y := 1)
  simp only [map_one] at h
  exact h.symm


theorem polynomialIdentityEqIsLocalRing_3 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {a : K}
    (h : a ∈ valuationSubringInProof_12 v) : polynomialIdentity v a = IsLocalRing.residue (valuationSubringInProof_12 v) ⟨a, h⟩ := by
  simp [polynomialIdentity, h]

theorem polynomialIdentityEqAeval_3 {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) (f : ι → K)
    (hf : ∀ i, f i ∈ valuationSubringInProof_12 v) (P : MvPolynomial ι k) :
    ∃ h : aeval f P ∈ valuationSubringInProof_12 v, polynomialIdentity v (aeval f P) = aeval (fun i => polynomialIdentity v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h0 : aeval f (C a) ∈ valuationSubringInProof_12 v := by rw [aeval_C]; exact algebraMapMembership v a
    refine ⟨h0, ?_⟩
    rw [polynomialIdentityEqIsLocalRing_3 v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h0 : aeval f (p + q) ∈ valuationSubringInProof_12 v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h0, ?_⟩
    rw [polynomialIdentityEqIsLocalRing_3 v h0, map_add (aeval fun i => polynomialIdentity v (f i)), ← e1, ← e2,
      polynomialIdentityEqIsLocalRing_3 v h1, polynomialIdentityEqIsLocalRing_3 v h2, ← map_add]
    congr 1
    exact Subtype.ext (map_add _ _ _)
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h0 : aeval f (p * X i) ∈ valuationSubringInProof_12 v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hf i)
    refine ⟨h0, ?_⟩
    rw [polynomialIdentityEqIsLocalRing_3 v h0, map_mul (aeval fun i => polynomialIdentity v (f i)), aeval_X, ← e1,
      polynomialIdentityEqIsLocalRing_3 v h1, polynomialIdentityEqIsLocalRing_3 v (hf i), ← map_mul]
    congr 1
    exact Subtype.ext (by simp)

theorem oneIdentity_274 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {a : K}
    (h : a ∈ valuationSubringInProof_12 v) (hr : polynomialIdentity v a ≠ 0) : v.val a = 1 := by
  by_contra hNeInProof
  have hlt : v.val a < 1 := lt_of_le_of_ne h hNeInProof
  apply hr
  rw [polynomialIdentityEqIsLocalRing_3 v h, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨w, hw⟩
  have h2 : v.val (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) ≤ 1 := ((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v).2
  have h3 : v.val ((w : valuationSubringInProof_12 v) : K) * v.val (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) = 1 := by
    rw [← map_mul]
    have : ((w : valuationSubringInProof_12 v) : K) * (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) = 1 := by
      exact congrArg (fun x : valuationSubringInProof_12 v => (x : K)) (Units.mul_inv w)
    rw [this, map_one]
  rw [hw] at h3
  have : v.val a * v.val (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) < 1 :=
    (mul_le_mul' le_rfl h2).trans_lt (by rwa [mul_one])
  exact absurd h3 (ne_of_lt this)

theorem algebraicIndependentGtElim_6 {k K ι : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) (f : ι → K)
    (hf : ∀ i, v.WithTopCondition (f i) 0) (hr : AlgebraicIndependent k (fun i => polynomialIdentity v (f i))) {p : K} (hp : v.WithTopCondition p 1)
    (hp0 : p ≠ 0) : AlgebraicIndependent k (fun o : Option ι => o.elim p f) := by
  have hf' : ∀ i, f i ∈ valuationSubringInProof_12 v := fun i => v.valuationIff_10.1 (hf i)
  have hp1 : v.val p < 1 := v.algebraMapIff_3.1 hp
  have hind : AlgebraicIndependent k f := by
    rw [algebraicIndependent_iff]
    intro P hP
    obtain ⟨h, e⟩ := polynomialIdentityEqAeval_3 v f hf' P
    apply (algebraicIndependent_iff.1 hr) P
    rw [← e, hP, polynomialIdentityEqIsLocalRing_3 v (zero_mem _)]
    exact map_zero _
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range f), a ∈ valuationSubringInProof_12 v ∧ (a ≠ 0 → v.val a = 1) := by
    intro a ha
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    change aeval f P ∈ valuationSubringInProof_12 v ∧ (aeval f P ≠ 0 → v.val (aeval f P) = 1)
    obtain ⟨h, e⟩ := polynomialIdentityEqAeval_3 v f hf' P
    refine ⟨h, fun ha0 => oneIdentity_274 v h ?_⟩
    rw [e]
    intro h0
    apply ha0
    rw [(algebraicIndependent_iff.1 hr) P h0, map_zero]
  refine AlgebraicIndependent.option_iff.2 ⟨hind, ?_⟩
  have logHeightLeFinrank : ∀ q : Polynomial (Algebra.adjoin k (Set.range f)), Polynomial.aeval p q ∈ valuationSubringInProof_12 v := by
    intro q
    induction q using Polynomial.induction_on with
    | C a => rw [Polynomial.aeval_C]; exact (hA a a.2).1
    | add q r hq hr => rw [map_add]; exact add_mem hq hr
    | monomial n a _ =>
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact mul_mem (hA a a.2).1 (pow_mem (le_of_lt hp1) _)
  rintro ⟨q, hq0Impl, hq⟩
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
  by_cases hc : q.coeff 0 = 0
  · have hq' : q = Polynomial.X * q.divX := by
      have := Polynomial.X_mul_divX_add q
      rw [hc, map_zero, add_zero] at this
      exact this.symm
    have hd0Impl : q.divX ≠ 0 := by
      intro h; apply hq0Impl; rw [hq', h, mul_zero]
    have hdegImpl : q.natDegree ≠ 0 := by
      intro h0
      apply hq0Impl
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have h1 : Polynomial.aeval p q.divX = 0 := by
      rw [hq', map_mul, Polynomial.aeval_X] at hq
      exact (mul_eq_zero.1 hq).resolve_left hp0
    exact ih _ (by rw [← hn, Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega) q.divX hd0Impl h1 rfl
  · have he : Polynomial.aeval p q = p * Polynomial.aeval p q.divX + algebraMap _ K (q.coeff 0) := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add q]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    have hc1 : v.val (algebraMap (Algebra.adjoin k (Set.range f)) K (q.coeff 0)) = 1 :=
      (hA _ (q.coeff 0).2).2 (by
        intro h0; apply hc; exact Subtype.ext h0)
    have hlt : v.val (p * Polynomial.aeval p q.divX) < v.val (algebraMap _ K (q.coeff 0)) := by
      rw [hc1, map_mul]
      exact (mul_le_mul' le_rfl (logHeightLeFinrank _)).trans_lt (by rwa [mul_one])
    have := Valuation.map_add_eq_of_lt_right v.val hlt
    rw [← he, hq, map_zero, hc1] at this
    exact zero_ne_one this


theorem algebraicIndependentLeCard_3 {k A ι β : Type} [Field k] [Field A] [Algebra k A] [Finite ι] [Finite β] (G : ι → A) (ρ : A)
    (hρ : IsAlgebraic (Algebra.adjoin k (Set.range G)) ρ) (R : β → A)
    (hR : ∀ b, R b ∈ Algebra.adjoin k (insert ρ (Set.range G))) (hind : AlgebraicIndependent k R) :
    ∃ J : Set ι, AlgebraicIndependent k (fun j : J => G j) ∧ Nat.card β ≤ Nat.card J := by
  classical
  let M := AlgebraicIndependent.matroid k A
  obtain ⟨B, hB⟩ := M.exists_isBasis (Set.range G) (by simp [M])
  have hIicFilter : B ⊆ Set.range G := hB.subset
  have hclImpl : ∀ b, R b ∈ M.closure B := by
    intro b
    rw [hB.closure_eq_closure, AlgebraicIndependent.matroid_closure_eq]
    have hle : Algebra.adjoin k (insert ρ (Set.range G)) ≤
        (Subalgebra.algebraicClosure (Algebra.adjoin k (Set.range G)) A).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro x (rfl | ⟨i, rfl⟩)
      · exact (Subalgebra.mem_algebraicClosure _ _).2 hρ
      · exact (Subalgebra.mem_algebraicClosure _ _).2
          (isAlgebraic_algebraMap (⟨G i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range G)))
    exact hle (hR b)
  have hI : M.Indep (Set.range R) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hind.to_subtype_range
  have hbas : M.IsBasis B (M.closure B) := hB.indep.isBasis_closure
  have hcard := hI.cardinalMk_le_isBasis hbas (by rintro _ ⟨b, rfl⟩; exact hclImpl b)
  have hCardinalIdentity : B.Finite := (Set.finite_range G).subset hIicFilter
  have hsecImpl : ∀ b : B, G (hIicFilter b.2).choose = b := fun b => (hIicFilter b.2).choose_spec
  let sec : B → ι := fun b => (hIicFilter b.2).choose
  have hInjectiveEqBy_47 : Function.Injective sec := by
    intro b1Impl b2Impl h
    apply Subtype.ext
    rw [← hsecImpl b1Impl, ← hsecImpl b2Impl]
    exact congrArg G h
  have hmem : ∀ j : Set.range sec, G j ∈ B := by
    rintro ⟨_, b, rfl⟩
    change G (hIicFilter b.2).choose ∈ B
    rw [hsecImpl b]; exact b.2
  let φ : Set.range sec → B := fun j => ⟨G j, hmem j⟩
  have hφ : Function.Injective φ := by
    rintro ⟨_, b1Impl, rfl⟩ ⟨_, b2Impl, rfl⟩ h
    have h' : G (sec b1Impl) = G (sec b2Impl) := congrArg Subtype.val h
    change G (hIicFilter b1Impl.2).choose = G (hIicFilter b2Impl.2).choose at h'
    rw [hsecImpl b1Impl, hsecImpl b2Impl] at h'
    rw [Subtype.ext h']
  have hBi : AlgebraicIndependent k (fun x : B => (x : A)) :=
    (AlgebraicIndependent.matroid_indep_iff).1 hB.indep
  refine ⟨Set.range sec, hBi.comp φ hφ, ?_⟩
  have h1 : Nat.card β = Nat.card (Set.range R) := (Nat.card_range_of_injective hind.injective).symm
  have h2 : Nat.card (Set.range sec) = Nat.card B := Nat.card_range_of_injective hInjectiveEqBy_47
  have hBf : Finite B := hCardinalIdentity.to_subtype
  have h3 : Nat.card (Set.range R) ≤ Nat.card B :=
    Cardinal.toNat_le_toNat hcard (Cardinal.lt_aleph0_of_finite _)
  omega


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdegIdentity_10 {F E : Type} [Field F] [Field E] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (Algebra.adjoin F s) = Algebra.trdeg F (IntermediateField.adjoin F s) := by
  have : Nontrivial (Algebra.adjoin F s) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : FaithfulSMul F (Algebra.adjoin F s) :=
    (faithfulSMul_iff_algebraMap_injective F _).mpr (algebraMap F (Algebra.adjoin F s)).injective
  have h := trdeg_add_eq F (Algebra.adjoin F s) (A := IntermediateField.adjoin F s)
  have h0 : Algebra.trdeg (Algebra.adjoin F s) (IntermediateField.adjoin F s) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at h
  exact h


theorem trdegEqCardinal_2 (T : SubringAppAlgCoeMkData S Ω) (u : ℕ) : Algebra.trdeg AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u) = (T.t : Cardinal) + 1 := by
  have hb := T.valuationEqOne_4 u
  have h1 : AlgebraicIndependent AlgebraicClosureCarrier (T.placeValuationIdentity u) := by
    have : AlgebraicIndependent AlgebraicClosureCarrier ((T.polynomialMvPolynomial_6 u).val ∘ T.placeValuationIdentity u) := hb.1
    exact this.of_comp
  have mvPowerSeriesPderiv : Algebra.trdeg AlgebraicClosureCarrier Ω = (T.t : Cardinal) + 1 := by
    rw [← hb.cardinalMk_eq_trdeg]; simp
  apply le_antisymm
  · rw [← mvPowerSeriesPderiv]; exact trdeg_le_of_injective (T.polynomialMvPolynomial_6 u).val Subtype.val_injective
  · have := h1.cardinalMk_le_trdeg; simpa using this

theorem algebraicIndependentLeCard_2 {v : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u)} (hvImpl : T.IsPrimitiveRootCondition u v) :
    ∃ J : Set (Fin (T.t + 1)), AlgebraicIndependent AlgebraicClosureCarrier (fun b : J => polynomialIdentity v (T.placeValuationIdentity u b)) ∧ T.t ≤ Nat.card J := by
  classical
  set r : Fin (T.t + 1) → MeasureSubgroupEquivCondition v := fun i => polynomialIdentity v (T.placeValuationIdentity u i) with hr
  have hH := hvImpl.1.2
  rw [trdegEqCardinal_2] at hH
  unfold algebraicIndependentEqZero at hH
  have hE : Algebra.trdeg AlgebraicClosureCarrier (Algebra.adjoin AlgebraicClosureCarrier (Set.range r)) = T.t := by
    rw [trdegIdentity_10]
    have hlt : Algebra.trdeg AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range r)) < Cardinal.aleph0 := by
      have hle : Algebra.trdeg AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range r)) ≤
        Algebra.trdeg AlgebraicClosureCarrier (IntermediateField.adjoin AlgebraicClosureCarrier (Set.range r)) + 1 := le_self_add
      refine lt_of_le_of_lt hle ?_
      rw [hH]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := T.t + 1)
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hlt
    rw [hm] at hH ⊢
    norm_cast at hH ⊢
    omega
  let NumberFieldFinrankCondition_4 := Algebra.adjoin AlgebraicClosureCarrier (Set.range r)
  have : Nontrivial NumberFieldFinrankCondition_4 := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have : FaithfulSMul AlgebraicClosureCarrier NumberFieldFinrankCondition_4 :=
    (faithfulSMul_iff_algebraMap_injective AlgebraicClosureCarrier _).mpr (algebraMap AlgebraicClosureCarrier NumberFieldFinrankCondition_4).injective
  let r' : Fin (T.t + 1) → NumberFieldFinrankCondition_4 := fun i => ⟨r i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have htop : Algebra.adjoin AlgebraicClosureCarrier (Set.range r') = ⊤ := by
    have h2 := Algebra.adjoin_adjoin_coe_preimage (R := AlgebraicClosureCarrier) (s := Set.range r)
    convert h2 using 2
    ext x
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier (Set.range r')) NumberFieldFinrankCondition_4 := by
    rw [htop]
    exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subalgebra AlgebraicClosureCarrier NumberFieldFinrankCondition_4))⟩
  obtain ⟨t0, ht0Impl, hB⟩ := exists_isTranscendenceBasis_subset (R := AlgebraicClosureCarrier) (Set.range r')
  have hcard : Cardinal.mk t0 = T.t := by rw [hB.cardinalMk_eq_trdeg, hE]
  have hpre : ∀ x : t0, ∃ i, r' i = x := fun x => ht0Impl x.2
  choose g hg using hpre
  have ginj : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a, ← hg b, h])
  refine ⟨Set.range g, ?_, ?_⟩
  · have hA : AlgebraicIndependent AlgebraicClosureCarrier (fun x : t0 => ((x : NumberFieldFinrankCondition_4) : MeasureSubgroupEquivCondition v)) :=
      hB.1.map' (f := NumberFieldFinrankCondition_4.val) Subtype.val_injective
    have hC := hA.comp (Equiv.ofInjective g ginj).symm (Equiv.injective _)
    convert hC using 1
    funext ⟨b, hb⟩
    obtain ⟨x, rfl⟩ := hb
    simp only [Function.comp]
    have hx : (Equiv.ofInjective g ginj).symm ⟨g x, ⟨x, rfl⟩⟩ = x := Equiv.ofInjective_symm_apply ginj x
    rw [hx, ← hg x]
  · rw [Nat.card_congr (Equiv.ofInjective g ginj).symm]
    show T.t ≤ Cardinal.toNat (Cardinal.mk t0)
    rw [hcard]
    simp

theorem cardBound_301 {v : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u)} (hvImpl : T.IsPrimitiveRootCondition u v) {ι : Type} [Finite ι] (f : ι → T.polynomialMvPolynomial_6 u)
    (hf : ∀ i, (f i : Ω) ∈ T.Φ u) (rEqZero : ∀ i, v.WithTopCondition (f i) 0) (hr : AlgebraicIndependent AlgebraicClosureCarrier (fun i => polynomialIdentity v (f i))) :
    Nat.card ι + 1 ≤ T.t := by
  obtain ⟨_, a, hResIdentity_8, ha⟩ := hvImpl
  have ha0 : a ≠ 0 := by rintro rfl; exact ha v.valuationEqWithZero
  obtain ⟨p, hp, hp0, hDescFactorial_6⟩ : ∃ p : T.polynomialMvPolynomial_6 u, v.WithTopCondition p 1 ∧ p ≠ 0 ∧ (p : Ω) ∈ T.Φ u := by
    by_cases h1 : v.WithTopCondition a 1
    · exact ⟨a, h1, ha0, hResIdentity_8⟩
    · refine ⟨a⁻¹, ?_, inv_ne_zero ha0, ?_⟩
      · rw [v.valuationIff_3 (inv_ne_zero ha0), v.orderIdentity]
        rw [v.valuationIff_3 ha0] at h1
        omega
      · rw [IntermediateField.coe_inv]
        exact inv_mem hResIdentity_8
  have hg := algebraicIndependentGtElim_6 v f rEqZero hr hp hp0
  have hg' := hg.map' (f := (T.polynomialMvPolynomial_6 u).val) Subtype.val_injective
  let g' : Option ι → T.Φ u := fun o => ⟨((o.elim p f : T.polynomialMvPolynomial_6 u) : Ω), by
    cases o with
    | none => exact hDescFactorial_6
    | some i => exact hf i⟩
  have hAlgebraicIndependentEqBy : AlgebraicIndependent AlgebraicClosureCarrier g' := by
    apply AlgebraicIndependent.of_comp (T.Φ u).val
    convert hg' using 1
    funext o
    cases o <;> rfl
  have hc := hAlgebraicIndependentEqBy.cardinalMk_le_trdeg
  rw [T.trdegIdentity_6 u, ← Nat.cast_card, Nat.cast_le] at hc
  haveI := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hc
  exact hc


theorem adjoinIdentity_27 (u : ℕ) : (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))).map (T.polynomialMvPolynomial_6 u).val =
    Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) := by
  rw [AlgHom.map_adjoin, ← Set.range_comp]
  rfl

theorem subalgebraEquivMapOfInjective_2 {x : T.polynomialMvPolynomial_6 u} (h : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) x) : T.Int u x := by
  let e := (Subalgebra.equivMapOfInjective (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (T.polynomialMvPolynomial_6 u).val
    Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ (T.adjoinIdentity_27 u))
  exact IsIntegral.map_of_comp_eq (φ := e.toRingEquiv.toRingHom) (ψ := (T.polynomialMvPolynomial_6 u).val.toRingHom)
    (by ext y; rfl) h

theorem adjoinRange_24 {v : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u)} (hvImpl : RangePolynomialIdentityCondition (T.placeValuationIdentity u) v) {g : T.polynomialMvPolynomial_6 u} (h : T.Int u g) :
    v.WithTopCondition g 0 := by
  classical
  have hAintInProof : ∀ x ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)), v.WithTopCondition x 0 := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hvImpl.1 a
    | algebraMap r => exact v.algebraMapInProof_4 r
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => simpa using hx.mul hy
  let e := (Subalgebra.equivMapOfInjective (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) (T.polynomialMvPolynomial_6 u).val
    Subtype.val_injective).trans (Subalgebra.equivOfEq _ _ (T.adjoinIdentity_27 u))
  letI : Algebra (valuationSubringInProof_12 v) Ω := ((T.polynomialMvPolynomial_6 u).val.toRingHom.comp (algebraMap (valuationSubringInProof_12 v) (T.polynomialMvPolynomial_6 u))).toAlgebra
  let φ : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) →+* valuationSubringInProof_12 v :=
    ((Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))).val.toRingHom.comp e.symm.toRingEquiv.toRingHom).codRestrict
      (valuationSubringInProof_12 v) (fun y => xMembership_47 v (hAintInProof _ (e.symm y).2))
  have h1 : IsIntegral (valuationSubringInProof_12 v) (g : Ω) := by
    refine IsIntegral.map_of_comp_eq (φ := φ) (ψ := RingHom.id Ω) ?_ h
    ext y
    have := congrArg Subtype.val (e.apply_symm_apply y)
    exact this
  let f : T.polynomialMvPolynomial_6 u →ₐ[valuationSubringInProof_12 v] Ω := { (T.polynomialMvPolynomial_6 u).val.toRingHom with commutes' := fun r => rfl }
  have h2 : IsIntegral (valuationSubringInProof_12 v) g := (isIntegral_algHom_iff f Subtype.val_injective).1 h1
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  rw [PlaceImpl.valuationIff_10, ← Valuation.mem_valuationSubring_iff, ← hy]
  exact y.2

theorem submoduleMemSpanRangeIffExistsFun_2 (a) : T.IsIntegralAdjoinCondition_2 u (T.s u a) 1 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicClosureCarrier).1 (T.inlDualMem u a)
  have hP : (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  have := (T.aevalInProof_36 (u := u) hP).1
  have he : aeval (T.w u) (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : S.R) = T.s u a := by
    rw [← hc]; simp [map_sum, Algebra.smul_def]
  rw [he] at this
  exact_mod_cast this

theorem valuationIdentityIdentity_102 {v : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u)} (hvImpl : T.IsPrimitiveRootCondition u v) :
    ∃ (s : T.polynomialMvPolynomial_6 u) (e : ℕ), v.valuationIdentity s = 1 ∧ T.Int u s ∧ T.IsIntegralAdjoinCondition_2 u s e := by
  classical
  haveI := T.finiteDimensionalAdjoin_4 u
  obtain ⟨J, hJImpl, hJt⟩ := T.algebraicIndependentLeCard_2 hvImpl
  have hJne : Nonempty J := by
    have : 0 < Nat.card J := lt_of_lt_of_le T.valuePos_5 hJt
    exact (Nat.card_pos_iff.1 this).1
  obtain ⟨⟨a, haJ⟩⟩ := hJne
  set q := T.placeValuationIdentity u a with rangePolynomial_2
  have hq0Impl : v.WithTopCondition q 0 := hvImpl.1.1 a
  have hqr : polynomialIdentity v q ≠ 0 := hJImpl.ne_zero ⟨a, haJ⟩
  have hq1Impl : v.val q = 1 := oneIdentity_274 v (xMembership_47 v hq0Impl) hqr
  have hIrreducibleIdentity : q ≠ 0 := fun h => by rw [h, map_zero] at hq1Impl; exact zero_ne_one hq1Impl
  have hπ : v.WithTopCondition v.valuationIdentity_2 0 := v.valuationIdentityIff_4.2 (Or.inr (by simp))
  obtain ⟨s, hs1, -, pullInProof_24⟩ := isIntegralIdentity (T.placeValuationIdentity u) hvImpl.1 hπ
  set x : T.polynomialMvPolynomial_6 u := s * v.valuationIdentity_2 with hxdef
  have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hs1; exact zero_ne_one hs1
  have hValuationIdentityIdentity_11 : v.valuationIdentity x = 1 := by
    rw [hxdef, PlaceImpl.orderIdentity_2 _ hs0 v.valuationIdentityNeZero_2, PlaceImpl.valuationIdentityEqOne]; simp [PlaceImpl.valuationIdentity, hs1]
  have hx0 : x ≠ 0 := mul_ne_zero hs0 v.valuationIdentityNeZero_2
  have hxi : T.Int u x := T.subalgebraEquivMapOfInjective_2 pullInProof_24
  obtain ⟨c, hcx, hc⟩ := T.gEqSum x.2 hxi
  have hS0 : T.s u 0 ≠ 0 := (T.valuationEqOne_4 u).1.ne_zero 0
  have hCardEqMul : ∀ e : ℕ, c e / T.s u 0 ^ e ∈ T.Φ u := fun e => by
    have := (hc e).2
    simpa [IsIntegralAdjoinCondition_2, zpow_natCast] using this
  have hcmem : ∀ e, c e ∈ T.polynomialMvPolynomial_6 u := fun e => by
    have h1 : c e = (c e / T.s u 0 ^ e) * T.s u 0 ^ e := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hS0)]
    rw [h1]; exact mul_mem (T.unfoldAdjoinLeIffLe u (hCardEqMul e)) (pow_mem (T.submoduleSpanMem u 0) _)
  let c' : ℕ → T.polynomialMvPolynomial_6 u := fun e => ⟨c e, hcmem e⟩
  have hgeImpl : ∀ e, v.WithTopCondition (c' e) 0 := fun e => T.adjoinRange_24 hvImpl.1 (hc e).1
  by_contra hno
  have hNeInProof : ∀ e, v.valuationIdentity (c' e) ≠ 1 := fun e h => hno ⟨c' e, e, h, (hc e).1, (hc e).2⟩
  have hxsum : x = ∑ e ∈ c.support, c' e := by
    apply Subtype.ext
    rw [hcx, Finsupp.sum]
    change _ = (T.polynomialMvPolynomial_6 u).val _
    rw [map_sum]; rfl
  set subalgebraInProof_4 := c.support.filter (fun e => ¬ v.WithTopCondition (c' e) 1) with subalgebraSupport
  set E1Impl := c.support.filter (fun e => v.WithTopCondition (c' e) 1) with supportFilter_11
  have h2 : v.WithTopCondition (∑ e ∈ E1Impl, c' e) 2 := PlaceImpl.WithTopCondition.mprInProof fun e he => by
    have h1 := (Finset.mem_filter.1 he).2
    rcases v.valuationIdentityIff_4.1 h1 with h0 | h0
    · rw [h0]; exact v.genInProof_2 2
    · exact v.valuationIdentityIff_4.2 (Or.inr (by have := hNeInProof e; omega))
  have hsplit : ∑ e ∈ E1Impl, c' e + ∑ e ∈ subalgebraInProof_4, c' e = x := by
    rw [hxsum]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hx1 : v.WithTopCondition x 1 := v.valuationIdentityIff_4.2 (Or.inr hValuationIdentityIdentity_11.ge)
  have hy : v.WithTopCondition (∑ e ∈ subalgebraInProof_4, c' e) 1 := by
    have : ∑ e ∈ subalgebraInProof_4, c' e = x - ∑ e ∈ E1Impl, c' e := by rw [← hsplit]; ring
    rw [this]; exact hx1.intermediateFieldGt (h2.mono (by norm_num))
  have hE0 : subalgebraInProof_4.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.1 h0, Finset.sum_empty, add_zero] at hsplit
    have h3 := hsplit ▸ h2
    rw [v.valuationIff_3 hx0] at h3; omega
  obtain ⟨e0, he0⟩ := hE0
  have hByIdentity_386 : (q : Ω) / T.s u 0 ∈ T.Φ u := by
    have := T.submoduleMemSpanRangeIffExistsFun_2 (u := u) a
    show T.s u a / T.s u 0 ∈ T.Φ u
    simpa [IsIntegralAdjoinCondition_2] using this
  let d : ℕ → T.polynomialMvPolynomial_6 u := fun e => c' e / q ^ e
  have hFderivIdentity_5 : ∀ e, ((d e : T.polynomialMvPolynomial_6 u) : Ω) ∈ T.Φ u := fun e => by
    have hq' : (q : Ω) ≠ 0 := fun h => hIrreducibleIdentity (Subtype.ext h)
    have h1 : ((d e : T.polynomialMvPolynomial_6 u) : Ω) = (c e / T.s u 0 ^ e) / ((q : Ω) / T.s u 0) ^ e := by
      simp only [d, c', IntermediateField.coe_div, IntermediateField.coe_pow]
      rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero _ hS0)]
    rw [h1]; exact div_mem (hCardEqMul e) (pow_mem hByIdentity_386 e)
  have hAlgebraMapIdentity_130 : ∀ e, v.WithTopCondition (d e) 0 := fun e => by
    have := hgeImpl e
    rw [PlaceImpl.valuationIff_10] at this ⊢
    simpa [d, map_div₀, map_pow, hq1Impl] using this
  have hcd : ∀ e, c' e = d e * q ^ e := fun e => by
    simp only [d]; rw [div_mul_cancel₀ _ (pow_ne_zero _ hIrreducibleIdentity)]
  let cbImpl : Fin (T.t + 1) → T.polynomialMvPolynomial_6 u := fun b => T.placeValuationIdentity u b / q
  have hDescFactorial_4 : ∀ b, ((cbImpl b : T.polynomialMvPolynomial_6 u) : Ω) ∈ T.Φ u := fun b => by
    have hq' : (q : Ω) ≠ 0 := fun h => hIrreducibleIdentity (Subtype.ext h)
    have hb : (T.s u b) / T.s u 0 ∈ T.Φ u := by
      have := T.submoduleMemSpanRangeIffExistsFun_2 (u := u) b
      simpa [IsIntegralAdjoinCondition_2] using this
    have h1 : ((cbImpl b : T.polynomialMvPolynomial_6 u) : Ω) = (T.s u b / T.s u 0) / ((q : Ω) / T.s u 0) := by
      simp only [cbImpl, IntermediateField.coe_div]
      field_simp
      rfl
    rw [h1]; exact div_mem hb hByIdentity_386
  have hDescFactorial_3 : ∀ b, v.WithTopCondition (cbImpl b) 0 := fun b => by
    have := hvImpl.1.1 b
    rw [PlaceImpl.valuationIff_10] at this ⊢
    simpa [cbImpl, map_div₀, hq1Impl] using this
  have hMulIdentity_296 : ∀ b, T.placeValuationIdentity u b = cbImpl b * q := fun b => by
    simp only [cbImpl]; rw [div_mul_cancel₀ _ hIrreducibleIdentity]
  let F : (↥c.support ⊕ Fin (T.t + 1)) → T.polynomialMvPolynomial_6 u := Sum.elim (fun e => d e.1) cbImpl
  let G : (↥c.support ⊕ Fin (T.t + 1)) → MeasureSubgroupEquivCondition v := fun i => polynomialIdentity v (F i)
  have hEvalIdentity_27 : ∀ i, ((F i : T.polynomialMvPolynomial_6 u) : Ω) ∈ T.Φ u := by
    rintro (e | b)
    · exact hFderivIdentity_5 e.1
    · exact hDescFactorial_4 b
  have hAppendIdentity_4 : ∀ i, v.WithTopCondition (F i) 0 := by
    rintro (e | b)
    · exact hAlgebraMapIdentity_130 e.1
    · exact hDescFactorial_3 b
  let adjoinRange_27 : ℕ → Algebra.adjoin AlgebraicClosureCarrier (Set.range G) := fun e =>
    if h : e ∈ c.support then ⟨polynomialIdentity v (d e), Algebra.subset_adjoin ⟨Sum.inl ⟨e, h⟩, rfl⟩⟩ else 0
  let P : Polynomial (Algebra.adjoin AlgebraicClosureCarrier (Set.range G)) := ∑ e ∈ subalgebraInProof_4, Polynomial.monomial e (adjoinRange_27 e)
  have hSupportEqMemFilter_3 : e0 ∈ c.support := (Finset.mem_filter.1 he0).1
  have hP0 : P ≠ 0 := by
    intro hP
    have h1 : P.coeff e0 = adjoinRange_27 e0 := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' subalgebraInProof_4 e0 (fun e => adjoinRange_27 e), if_pos he0]
    rw [hP, Polynomial.coeff_zero] at h1
    have h2 : polynomialIdentity v (d e0) = 0 := by
      rw [show adjoinRange_27 e0 = ⟨polynomialIdentity v (d e0), Algebra.subset_adjoin ⟨Sum.inl ⟨e0, hSupportEqMemFilter_3⟩, rfl⟩⟩ from dif_pos hSupportEqMemFilter_3] at h1
      exact congrArg Subtype.val h1.symm
    rw [polynomialIdentityIff_10 v (hAlgebraMapIdentity_130 e0)] at h2
    have h3 : v.WithTopCondition (c' e0) 1 := by
      rw [hcd e0]; simpa using h2.mul (hq0Impl.pow e0)
    exact (Finset.mem_filter.1 he0).2 h3
  have hPolynomialIdentity_35 : Polynomial.aeval (polynomialIdentity v q) P = 0 := by
    simp only [P, map_sum, Polynomial.aeval_monomial]
    have h1 : ∀ e ∈ subalgebraInProof_4, (algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range G)) (MeasureSubgroupEquivCondition v) (adjoinRange_27 e)) * polynomialIdentity v q ^ e =
        polynomialIdentity v (c' e) := fun e he => by
      have uniformPoints : e ∈ c.support := (Finset.mem_filter.1 he).1
      rw [hcd e, polynomialIdentityIdentity_76 v (hAlgebraMapIdentity_130 e) (hq0Impl.pow e |>.mono (by simp)), polynomialIdentityIdentity_104 v hq0Impl,
        show adjoinRange_27 e = ⟨polynomialIdentity v (d e), Algebra.subset_adjoin ⟨Sum.inl ⟨e, uniformPoints⟩, rfl⟩⟩ from dif_pos uniformPoints]
      rfl
    rw [Finset.sum_congr rfl h1, ← polynomialIdentityIdentity_87 v subalgebraInProof_4 _ (fun e _ => hgeImpl e)]
    exact (polynomialIdentityIff_10 v (PlaceImpl.WithTopCondition.mprInProof fun e _ => hgeImpl e)).2 hy
  have hρ : IsAlgebraic (Algebra.adjoin AlgebraicClosureCarrier (Set.range G)) (polynomialIdentity v q) := ⟨P, hP0, hPolynomialIdentity_35⟩
  have hR : ∀ b : J, polynomialIdentity v (T.placeValuationIdentity u b) ∈ Algebra.adjoin AlgebraicClosureCarrier (insert (polynomialIdentity v q) (Set.range G)) := fun b => by
    rw [hMulIdentity_296 b, polynomialIdentityIdentity_76 v (hDescFactorial_3 b) hq0Impl]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨Sum.inr b.1, rfl⟩))
      (Algebra.subset_adjoin (Set.mem_insert _ _))
  obtain ⟨J', hJ', hcard⟩ := algebraicIndependentLeCard_3 G (polynomialIdentity v q) hρ (fun b : J => polynomialIdentity v (T.placeValuationIdentity u b)) hR hJImpl
  have := T.cardBound_301 hvImpl (fun j : J' => F j) (fun j => hEvalIdentity_27 j) (fun j => hAppendIdentity_4 j) hJ'
  omega

theorem valuationIdentityIdentity_113 {v} (hvImpl : T.IsPrimitiveRootCondition u v) : ∃ (s : T.polynomialMvPolynomial_6 u) (e : ℕ), v.valuationIdentity s = 1 ∧ T.Int u s ∧ T.IsIntegralAdjoinCondition_2 u s e := T.valuationIdentityIdentity_102 hvImpl
theorem polynomialIdentityEqAeval {k K σ' : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) (x : σ' → K)
    (hx : ∀ i, v.WithTopCondition (x i) 0) (P : MvPolynomial σ' k) :
    polynomialIdentity v (aeval x P) = aeval (fun i => polynomialIdentity v (x i)) P := by
  have hred : ∀ a (h : a ∈ valuationSubringInProof_12 v), polynomialIdentity v a = IsLocalRing.residue _ ⟨a, h⟩ := fun a h => by simp only [polynomialIdentity, h, ↓reduceDIte]
  have hmem : ∀ Q : MvPolynomial σ' k, aeval x Q ∈ valuationSubringInProof_12 v := fun Q =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.valuationIff_10.1 (PlaceImpl.WithTopCondition.aeval hx Q))
  have hxm : ∀ i, x i ∈ valuationSubringInProof_12 v := fun i => (Valuation.mem_valuationSubring_iff _ _).2 (v.valuationIff_10.1 (hx i))
  have addIdentity_113 : ∀ a b, a ∈ valuationSubringInProof_12 v → b ∈ valuationSubringInProof_12 v → polynomialIdentity v (a + b) = polynomialIdentity v a + polynomialIdentity v b := by
    intro a b ha hb
    rw [hred _ (add_mem ha hb), hred a ha, hred b hb, ← map_add]
    rfl
  have rangeIdentity_19 : ∀ a b, a ∈ valuationSubringInProof_12 v → b ∈ valuationSubringInProof_12 v → polynomialIdentity v (a * b) = polynomialIdentity v a * polynomialIdentity v b := by
    intro a b ha hb
    rw [hred _ (mul_mem ha hb), hred a ha, hred b hb, ← map_mul]
    rfl
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C, hred _ (algebraMapMembership v c)]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, addIdentity_113 _ _ (hmem p) (hmem q), hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, rangeIdentity_19 _ _ (hmem p) (hxm i), hp]

theorem algebraicIndependentCons {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) (n : ℕ) (z : Fin n → K)
    (hz : ∀ i, v.WithTopCondition (z i) 0) (hr : AlgebraicIndependent k fun i => polynomialIdentity v (z i)) (a : K) (ha : v.valuationIdentity a ≠ 0) :
    AlgebraicIndependent k (Fin.cons a z : Fin (n + 1) → K) := by
  have hred : ∀ b (h : b ∈ valuationSubringInProof_12 v), polynomialIdentity v b = IsLocalRing.residue _ ⟨b, h⟩ := fun b h => by simp only [polynomialIdentity, h, ↓reduceDIte]
  have honeImpl : ∀ b, v.WithTopCondition b 0 → polynomialIdentity v b ≠ 0 → v.val b = 1 := by
    intro b hb hb0Impl
    have hbmImpl : b ∈ valuationSubringInProof_12 v := (Valuation.mem_valuationSubring_iff _ _).2 (v.valuationIff_10.1 hb)
    refine le_antisymm (v.valuationIff_10.1 hb) (not_lt.1 fun hlt => hb0Impl ?_)
    rw [hred b hbmImpl, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨w, hw⟩
    have hmul : (⟨b, hbmImpl⟩ : valuationSubringInProof_12 v) * ((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) = 1 := by rw [← hw]; exact w.mul_inv
    have h1 := congrArg (fun y : valuationSubringInProof_12 v => v.val (y : K)) hmul
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at h1
    have h2 : v.val (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) ≤ 1 :=
      (Valuation.mem_valuationSubring_iff _ _).1 (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v)).2
    have h3 : v.val b * v.val (((w⁻¹ : (valuationSubringInProof_12 v)ˣ) : valuationSubringInProof_12 v) : K) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
    exact absurd h1 (ne_of_lt h3)
  have hzi : AlgebraicIndependent k z := by
    rw [algebraicIndependent_iff] at hr ⊢
    intro P hP
    apply hr P
    rw [← polynomialIdentityEqAeval v z hz P, hP, hred 0 (zero_mem _)]
    exact map_zero _
  have hunit : ∀ q : Algebra.adjoin k (Set.range z), q ≠ 0 → v.val (q : K) = 1 := by
    intro q hq
    obtain ⟨P, hP⟩ : ∃ P, aeval z P = (q : K) := by
      have : (q : K) ∈ (MvPolynomial.aeval (R := k) z).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]; exact q.2
      obtain ⟨P, hP⟩ := this
      exact ⟨P, hP⟩
    have hq' : (q : K) ≠ 0 := fun h => hq (Subtype.ext h)
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP; exact hq' hP.symm
    have hgeImpl : v.WithTopCondition (q : K) 0 := hP ▸ PlaceImpl.WithTopCondition.aeval hz P
    refine honeImpl _ hgeImpl ?_
    rw [← hP, polynomialIdentityEqAeval v z hz P]
    exact fun h0 => hP0 ((algebraicIndependent_iff.1 hr) P h0)
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have htrImpl : Transcendental (Algebra.adjoin k (Set.range z)) a := by
    rw [transcendental_iff]
    intro p hp
    by_contra hp0
    have hNeInProof : p.support.Nonempty := Polynomial.support_nonempty.2 hp0
    set d := v.valuationIdentity a with hd
    let j := if 0 < d then p.support.min' hNeInProof else p.support.max' hNeInProof
    have hj : j ∈ p.support := by
      simp only [j]; split_ifs
      · exact p.support.min'_mem hNeInProof
      · exact p.support.max'_mem hNeInProof
    have htermImpl : ∀ i ∈ p.support, v.val (algebraMap (Algebra.adjoin k (Set.range z)) K (p.coeff i) * a ^ i) =
        WithZero.exp (-((i : ℤ) * d)) := by
      intro i hi
      have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
      have hc1 : v.val ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) = 1 := hunit _ hc
      have hcKImpl : ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) ≠ 0 := fun h => hc (Subtype.ext h)
      rw [map_mul, map_pow, v.aevalEqC ha0, ← hd]
      change v.val ((p.coeff i : Algebra.adjoin k (Set.range z)) : K) * _ = _
      rw [hc1, one_mul, ← WithZero.exp_nsmul]
      congr 1
      simp [nsmul_eq_mul]
    have hsum : Polynomial.aeval a p = ∑ i ∈ p.support, algebraMap (Algebra.adjoin k (Set.range z)) K (p.coeff i) * a ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    have hvalImpl : v.val (Polynomial.aeval a p) = WithZero.exp (-((j : ℤ) * d)) := by
      classical
      rw [hsum, Valuation.map_sum_eq_of_lt _ hj, htermImpl j hj]
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      rw [htermImpl i hi.1, htermImpl j hj, WithZero.exp_lt_exp]
      have hij : i ≠ j := hi.2
      by_cases hd0Impl : 0 < d
      · have hle : j ≤ i := by
          simp only [j, hd0Impl, ↓reduceIte]; exact p.support.min'_le i hi.1
        have hlt : (j : ℤ) < i := by exact_mod_cast lt_of_le_of_ne hle (Ne.symm hij)
        nlinarith
      · have hdn : d < 0 := lt_of_le_of_ne (not_lt.1 hd0Impl) ha
        have hle : i ≤ j := by
          simp only [j, hd0Impl, ↓reduceIte]; exact p.support.le_max' i hi.1
        have hlt : (i : ℤ) < j := by exact_mod_cast lt_of_le_of_ne hle hij
        nlinarith
    rw [hp, map_zero] at hvalImpl
    exact WithZero.exp_ne_zero hvalImpl.symm
  have hopt := (hzi.option_iff_transcendental a).2 htrImpl
  refine (algebraicIndependent_equiv' (finSuccEquiv n) ?_).2 hopt
  funext i
  cases i using Fin.cases <;> simp

theorem polynomialIdentityEqIsLocalRing_13 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {x : K}
    (hx : x ∈ valuationSubringInProof_12 v) : polynomialIdentity v x = IsLocalRing.residue (valuationSubringInProof_12 v) ⟨x, hx⟩ := by
  simp [polynomialIdentity, hx]

theorem polynomialIdentityIff_13 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {x : K}
    (hx : v.val x ≤ 1) : polynomialIdentity v x = 0 ↔ v.val x < 1 := by
  have hx' : x ∈ valuationSubringInProof_12 v := (Valuation.mem_valuationSubring_iff _ _).2 hx
  rw [polynomialIdentityEqIsLocalRing_13 v hx', IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun h1 => h ?_
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, (Valuation.mem_valuationSubring_iff _ _).2 (by rw [map_inv₀, h1, inv_one])⟩,
      Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · intro h hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h2 : v.val (x * (w : K)) = 1 := by
      have := congrArg (fun z : valuationSubringInProof_12 v => v.val (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := w.2
    rw [map_mul] at h2
    have : v.val x * v.val (w : K) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hw1) h
    rw [h2] at this
    exact lt_irrefl _ this

theorem polynomialIdentityIdentity_74 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) {x y : K}
    (hx : v.val x ≤ 1) (hy : v.val y ≤ 1) :
    polynomialIdentity v (x + y) = polynomialIdentity v x + polynomialIdentity v y ∧ polynomialIdentity v (x * y) = polynomialIdentity v x * polynomialIdentity v y := by
  have hx' : x ∈ valuationSubringInProof_12 v := (Valuation.mem_valuationSubring_iff _ _).2 hx
  have hy' : y ∈ valuationSubringInProof_12 v := (Valuation.mem_valuationSubring_iff _ _).2 hy
  refine ⟨?_, ?_⟩
  · rw [polynomialIdentityEqIsLocalRing_13 v (add_mem hx' hy'), polynomialIdentityEqIsLocalRing_13 v hx', polynomialIdentityEqIsLocalRing_13 v hy', ← map_add]
    rfl
  · rw [polynomialIdentityEqIsLocalRing_13 v (mul_mem hx' hy'), polynomialIdentityEqIsLocalRing_13 v hx', polynomialIdentityEqIsLocalRing_13 v hy', ← map_mul]
    rfl

theorem polynomialIdentityIdentity_63 {k K : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) (s : Finset ℕ)
    (g : ℕ → K) (hg : ∀ e ∈ s, v.val (g e) ≤ 1) : polynomialIdentity v (∑ e ∈ s, g e) = ∑ e ∈ s, polynomialIdentity v (g e) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (polynomialIdentityIff_13 v (x := 0) (by simp)).2 (by simp)
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he]
    have hs : v.val (∑ i ∈ s, g i) ≤ 1 := Valuation.map_sum_le _ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [(polynomialIdentityIdentity_74 v (hg e (Finset.mem_insert_self e s)) hs).1,
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem mapDivDivOne {k K ι' : Type} [Field k] [Field K] [Algebra k K] (v : PlaceImpl k K) (p : K → Prop) (n : ℕ)
    (hp : ∀ f : Fin (n + 1) → K, (∀ i, p (f i)) → ¬ AlgebraicIndependent k f) (a : K) (ha : p a) (hao : v.valuationIdentity a ≠ 0)
    (r : ι' → K) (hr : ∀ i, v.WithTopCondition (r i) 0) (htrImpl : (n : Cardinal) ≤ algebraicIndependentEqZero k (Set.range fun i => polynomialIdentity v (r i)))
    (σ : K) (hσ : v.val σ = 1) (hy : ∀ i, p (r i / σ)) (E : Finset ℕ) (hE : E.Nonempty) (ψ : ℕ → K)
    (hψ : ∀ e ∈ E, p (ψ e) ∧ v.val (ψ e) = 1) (hs : v.val (∑ e ∈ E, ψ e * σ ^ e) < 1) : False := by
  classical
  have hyv : ∀ i, v.val (r i / σ) ≤ 1 := fun i => by
    rw [map_div₀, hσ, div_one]; exact v.valuationIff_10.1 (hr i)
  have algebraMapInProof_146 : σ ≠ 0 := by
    intro h
    rw [h, map_zero] at hσ
    exact zero_ne_one hσ
  have hpowImpl : ∀ e : ℕ, v.val (σ ^ e) = 1 := fun e => by rw [map_pow, hσ, one_pow]
  have hPolynomialIdentityIdentity_16 : ∀ e : ℕ, polynomialIdentity v (σ ^ e) = polynomialIdentity v σ ^ e := by
    intro e
    induction e with
    | zero =>
      have h1 := (polynomialIdentityIdentity_74 v (x := 1) (y := 1) (by simp) (by simp)).2
      simp only [mul_one, pow_zero] at h1 ⊢
      have h0 : polynomialIdentity v (1 : K) ≠ 0 := by
        rw [Ne, polynomialIdentityIff_13 v (by simp)]; simp
      exact (mul_eq_left₀ h0).mp h1.symm
    | succ e ih => rw [pow_succ, (polynomialIdentityIdentity_74 v (hpowImpl e).le hσ.le).2, ih, pow_succ]
  set G : Set (MeasureSubgroupEquivCondition v) := Set.range (fun i => polynomialIdentity v (r i / σ)) ∪ (fun e => polynomialIdentity v (ψ e)) '' (E : Set ℕ) with hG
  set ρ := polynomialIdentity v σ with hMaxSqrtEqMax
  have hAevalEqAlgHom : ∀ e ∈ E, polynomialIdentity v (ψ e) ∈ Algebra.adjoin k G := fun e he =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨e, he, rfl⟩)
  have hρ : IsAlgebraic (Algebra.adjoin k G) ρ := by
    obtain ⟨e0, he0⟩ := hE
    let c : ℕ → Algebra.adjoin k G := fun e => if h : e ∈ E then ⟨polynomialIdentity v (ψ e), hAevalEqAlgHom e h⟩ else 0
    refine ⟨∑ e ∈ E, Polynomial.C (c e) * Polynomial.X ^ e, ?_, ?_⟩
    · intro hQ
      have h1 := congrArg (fun q => Polynomial.coeff q e0) hQ
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h1
      simp only [Finset.sum_ite_eq, he0, ↓reduceIte] at h1
      have h2 : polynomialIdentity v (ψ e0) = 0 := by
        have := congrArg Subtype.val h1
        simpa [c, he0] using this
      rw [polynomialIdentityIff_13 v (hψ e0 he0).2.le, (hψ e0 he0).2] at h2
      exact lt_irrefl _ h2
    · have hsum : polynomialIdentity v (∑ e ∈ E, ψ e * σ ^ e) = 0 :=
        (polynomialIdentityIff_13 v hs.le).2 hs
      rw [polynomialIdentityIdentity_63 v E _ (fun e he => by rw [map_mul, (hψ e he).2, hpowImpl, one_mul])] at hsum
      rw [← hsum, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        (polynomialIdentityIdentity_74 v (hψ e he).2.le (hpowImpl e).le).2, hPolynomialIdentityIdentity_16]
      simp [c, he, ρ]
  set intermediateFieldFrame : Set (MeasureSubgroupEquivCondition v) := Set.range fun i => polynomialIdentity v (r i) with rangePolynomialIdentity
  have hR0Impl : ∀ x ∈ intermediateFieldFrame, IsAlgebraic (Algebra.adjoin k G) x := by
    rintro _ ⟨i, rfl⟩
    have hri : polynomialIdentity v (r i) = polynomialIdentity v (r i / σ) * ρ := by
      rw [hMaxSqrtEqMax, ← (polynomialIdentityIdentity_74 v (hyv i) hσ.le).2, div_mul_cancel₀ _ algebraMapInProof_146]
    have hinImpl : polynomialIdentity v (r i) ∈ Algebra.adjoin k (insert ρ G) := by
      rw [hri]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_union_left _ ⟨i, rfl⟩)))
        (Algebra.subset_adjoin (Set.mem_insert _ _))
    have h1 : IsAlgebraic (Algebra.adjoin k (insert ρ G)) (polynomialIdentity v (r i)) :=
      isAlgebraic_algebraMap (⟨_, hinImpl⟩ : Algebra.adjoin k (insert ρ G))
    refine h1.adjoin_of_forall_isAlgebraic ?_
    rintro x ⟨hx, hSubalgebraEqLeTrans⟩
    rcases hx with rfl | hx
    · exact hρ
    · exact absurd hx hSubalgebraEqLeTrans
  have hfR : FaithfulSMul k (MeasureSubgroupEquivCondition v) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (MeasureSubgroupEquivCondition v)).injective
  have hFLNePolynomial : FaithfulSMul k (IntermediateField.adjoin k intermediateFieldFrame) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (IntermediateField.adjoin k intermediateFieldFrame)).injective
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis k (IntermediateField.adjoin k intermediateFieldFrame)
  have hbnImpl : Cardinal.mk (Fin n) ≤ Cardinal.mk b := by
    rw [hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact htrImpl
  obtain ⟨emb⟩ := hbnImpl
  let z : Fin n → MeasureSubgroupEquivCondition v := fun i => ((emb i : b) : IntermediateField.adjoin k intermediateFieldFrame)
  have hAlgebraicIndependentIdentity_29 : AlgebraicIndependent k z :=
    (hb.1.comp emb emb.injective).map' (f := (IntermediateField.adjoin k intermediateFieldFrame).val) (IntermediateField.adjoin k intermediateFieldFrame).val.injective
  have hIsAlgebraicEqBy_32 : ∀ i, IsAlgebraic (Algebra.adjoin k G) (z i) := by
    intro i
    have h1 : IsAlgebraic (IntermediateField.adjoin k intermediateFieldFrame) (z i) :=
      isAlgebraic_algebraMap ((emb i : b) : IntermediateField.adjoin k intermediateFieldFrame)
    rw [IntermediateField.isAlgebraic_adjoin_iff] at h1
    exact h1.adjoin_of_forall_isAlgebraic fun x hx => hR0Impl x hx.1
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k (MeasureSubgroupEquivCondition v)).exists_isBasis G
  rw [AlgebraicIndependent.matroid_isBasis_iff] at hB
  have hB2 : (AlgebraicIndependent.matroid k (MeasureSubgroupEquivCondition v)).IsBasis B (G ∪ Set.range z) := by
    refine AlgebraicIndependent.matroid_isBasis_iff.2 ⟨hB.1, hB.2.1.trans Set.subset_union_left, ?_⟩
    rintro x (hx | ⟨i, rfl⟩)
    · exact hB.2.2 x hx
    · exact (hIsAlgebraicEqBy_32 i).adjoin_of_forall_isAlgebraic fun x hx => hB.2.2 x hx.1
  have hZImpl : (AlgebraicIndependent.matroid k (MeasureSubgroupEquivCondition v)).Indep (Set.range z) :=
    AlgebraicIndependent.matroid_indep_iff.2 hAlgebraicIndependentIdentity_29.to_subtype_range
  have hcard := hZImpl.cardinalMk_le_isBasis hB2 Set.subset_union_right
  rw [Cardinal.mk_range_eq z hAlgebraicIndependentIdentity_29.injective] at hcard
  obtain ⟨matrixMembership_6⟩ := hcard
  have hlift : ∀ g ∈ G, ∃ w, p w ∧ v.WithTopCondition w 0 ∧ polynomialIdentity v w = g := by
    rintro g (⟨i, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨_, hy i, v.valuationIff_10.2 (hyv i), rfl⟩
    · exact ⟨_, (hψ e he).1, v.valuationIff_10.2 (hψ e he).2.le, rfl⟩
  choose w hwp hExpEqLeCeil_2 hliftMatrixMembership using fun i : Fin n => hlift _ (hB.2.1 (matrixMembership_6 i).2)
  have hres : AlgebraicIndependent k fun i => polynomialIdentity v (w i) := by
    have : (fun i => polynomialIdentity v (w i)) = (fun x : B => (x : MeasureSubgroupEquivCondition v)) ∘ matrixMembership_6 := funext fun i => hliftMatrixMembership i
    rw [this]
    exact hB.1.comp matrixMembership_6 matrixMembership_6.injective
  refine hp _ ?_ (algebraicIndependentCons v n w hExpEqLeCeil_2 hres a hao)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using ha
  · simpa using hwp j

theorem gMembership_41 {g : Ω} {e : ℤ} (h : T.IsIntegralAdjoinCondition_2 u g e) : g ∈ T.polynomialMvPolynomial_6 u := by
  have h0 : T.s u 0 ≠ 0 := (T.valuationEqOne_4 u).1.ne_zero 0
  have h1 : g / T.s u 0 ^ e ∈ T.polynomialMvPolynomial_6 u := T.unfoldAdjoinLeIffLe u h
  have h2 : T.s u 0 ^ e ∈ T.polynomialMvPolynomial_6 u := zpow_mem (T.submoduleSpanMem u 0) e
  have h3 : g = g / T.s u 0 ^ e * T.s u 0 ^ e := by
    rw [div_mul_cancel₀]
    exact zpow_ne_zero e h0
  rw [h3]
  exact mul_mem h1 h2

theorem adjoinRange_23 (x : T.polynomialMvPolynomial_6 u) (hx : IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))) x) :
    T.Int u (x : Ω) := by
  have hmapImpl : (Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u))).map (T.polynomialMvPolynomial_6 u).val =
      Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hmem : ∀ y : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)),
      ((y : T.polynomialMvPolynomial_6 u) : Ω) ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) := fun y =>
    hmapImpl ▸ Subalgebra.mem_map.2 ⟨y, y.2, rfl⟩
  let φ : Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.placeValuationIdentity u)) →+* Algebra.adjoin AlgebraicClosureCarrier (Set.range (T.s u)) :=
    { toFun := fun y => ⟨_, hmem y⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (T.polynomialMvPolynomial_6 u).val.toRingHom rfl hx

theorem valueNeZero_590 (a : Fin (T.t + 1)) : T.s u a ≠ 0 := (T.valuationEqOne_4 u).1.ne_zero a

theorem keySubmodule (a : Fin (T.t + 1)) : T.IsIntegralAdjoinCondition_2 u (T.s u a) 1 := by
  have key : ∀ g ∈ Submodule.span AlgebraicClosureCarrier (Set.range (T.w u)), g / T.s u 0 ∈ T.Φ u := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have := (T.aevalInProof_36 (u := u) (isHomogeneous_X AlgebraicClosureCarrier i)).1
      simpa [IsIntegralAdjoinCondition_2] using this
    | zero => simp
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [Algebra.smul_def, mul_div_assoc]
      exact mul_mem (IntermediateField.algebraMap_mem _ c) hx
  have := key _ (T.inlDualMem u a)
  simpa [IsIntegralAdjoinCondition_2] using this

theorem powMembership_65 {g : Ω} {e : ℤ} (h : T.IsIntegralAdjoinCondition_2 u g e) (a : Fin (T.t + 1)) : g / T.s u a ^ e ∈ T.Φ u := by
  have h0 := T.valueNeZero_590 (u := u) 0
  have ha := T.valueNeZero_590 (u := u) a
  have h1 : T.s u a / T.s u 0 ∈ T.Φ u := by simpa [IsIntegralAdjoinCondition_2] using T.keySubmodule (u := u) a
  have : g / T.s u a ^ e = (g / T.s u 0 ^ e) / (T.s u a / T.s u 0) ^ e := by
    rw [div_zpow]
    field_simp
  rw [this]
  exact div_mem h (zpow_mem h1 e)

theorem notAlgebraicIndependent_12 (f : Fin (T.t + 1) → T.polynomialMvPolynomial_6 u) (hf : ∀ i, (f i : Ω) ∈ T.Φ u) :
    ¬ AlgebraicIndependent AlgebraicClosureCarrier f := by
  intro hind
  let g : Fin (T.t + 1) → T.Φ u := fun i => ⟨f i, hf i⟩
  have hg : AlgebraicIndependent AlgebraicClosureCarrier g :=
    AlgebraicIndependent.of_comp (IntermediateField.inclusion (T.unfoldAdjoinLeIffLe u)) (by exact hind)
  have := hg.cardinalMk_le_trdeg
  rw [T.trdegIdentity_6 u, Cardinal.mk_fin] at this
  norm_cast at this
  omega

theorem cardinalLeTrdeg_6 : ((T.t + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u) := by
  have hind : AlgebraicIndependent AlgebraicClosureCarrier (T.placeValuationIdentity u) :=
    AlgebraicIndependent.of_comp (T.polynomialMvPolynomial_6 u).val (by exact (T.valuationEqOne_4 u).1)
  simpa using hind.cardinalMk_le_trdeg

theorem cardinalLeRange {v : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u)} (hvImpl : RangePolynomialIdentityCondition (T.placeValuationIdentity u) v) :
    (T.t : Cardinal) ≤ algebraicIndependentEqZero AlgebraicClosureCarrier (Set.range fun a => polynomialIdentity v (T.placeValuationIdentity u a)) := by
  have h := hvImpl.2
  have h2 := T.cardinalLeTrdeg_6 (u := u)
  rw [← h] at h2
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hlt.trans (Cardinal.natCast_lt_aleph0))
  rw [hm] at hlt h2
  norm_cast at hlt h2
  omega

theorem oneIdentity_332 {v : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u)} (hvImpl : RangePolynomialIdentityCondition (T.placeValuationIdentity u) v) : ∃ a, v.val (T.placeValuationIdentity u a) = 1 := by
  by_contra hno
  push Not at hno
  have hz : ∀ a, polynomialIdentity v (T.placeValuationIdentity u a) = 0 := by
    intro a
    have hle : v.val (T.placeValuationIdentity u a) ≤ 1 := v.valuationIff_10.1 (hvImpl.1 a)
    have hlt : v.val (T.placeValuationIdentity u a) < 1 := lt_of_le_of_ne hle (hno a)
    have hmem : (T.placeValuationIdentity u a) ∈ valuationSubringInProof_12 v := hle
    rw [polynomialIdentity, dif_pos hmem]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v.val)).2 hlt)
  have htrImpl := T.cardinalLeRange hvImpl
  have hbot : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range fun a => polynomialIdentity v (T.placeValuationIdentity u a)) = ⊥ := by
    rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show polynomialIdentity v (T.placeValuationIdentity u a) ∈ ((⊥ : IntermediateField AlgebraicClosureCarrier (MeasureSubgroupEquivCondition v)) : Set (MeasureSubgroupEquivCondition v))
    rw [hz a]
    exact zero_mem _
  have h0 : algebraicIndependentEqZero AlgebraicClosureCarrier (Set.range fun a => polynomialIdentity v (T.placeValuationIdentity u a)) = 0 := by
    unfold algebraicIndependentEqZero
    rw [hbot]
    exact le_antisymm ((trdeg_le_of_injective (IntermediateField.botEquiv AlgebraicClosureCarrier (MeasureSubgroupEquivCondition v)).toAlgHom
      (IntermediateField.botEquiv AlgebraicClosureCarrier (MeasureSubgroupEquivCondition v)).injective).trans_eq trdeg_eq_zero) zero_le
  rw [h0] at htrImpl
  have := T.valuePos_5
  norm_cast at htrImpl
  omega

theorem gMembershipBound {v} (hvImpl : T.IsPrimitiveRootCondition u v) (c : ℕ →₀ Ω) (hc : ∀ e, T.IsIntegralAdjoinCondition_2 u (c e) e) (x : T.polynomialMvPolynomial_6 u)
    (hx : (x : Ω) = c.sum (fun _ y => y)) (e : ℕ) : v.val ⟨c e, T.gMembership_41 (hc e)⟩ ≤ v.val x := by
  classical
  by_contra hlt
  push Not at hlt
  let f : ℕ → T.polynomialMvPolynomial_6 u := fun e => ⟨c e, T.gMembership_41 (hc e)⟩
  have hfe : ∀ e, ((f e : T.polynomialMvPolynomial_6 u) : Ω) = c e := fun e => rfl
  have hxs : x = ∑ e ∈ c.support, f e := by
    apply Subtype.ext
    rw [hx, Finsupp.sum]
    push_cast
    rfl
  change v.val x < v.val (f e) at hlt
  have hSupportEqBy_29 : e ∈ c.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    have : f e = 0 := Subtype.ext (by simp [hfe, h0])
    rw [this, map_zero] at hlt
    exact not_lt_zero hlt
  obtain ⟨e0, he0, hmax⟩ := c.support.exists_max_image (fun e => v.val (f e)) ⟨e, hSupportEqBy_29⟩
  have hxm : v.val x < v.val (f e0) := lt_of_lt_of_le hlt (hmax e hSupportEqBy_29)
  have hm0 : v.val (f e0) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxm)
  obtain ⟨a, ha⟩ := T.oneIdentity_332 hvImpl.1
  have algebraMapInProof_146 : T.placeValuationIdentity u a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha
    exact zero_ne_one ha
  have rEqZero : f e0 ≠ 0 := by
    intro h0
    apply hm0
    rw [h0, map_zero]
  have hLamNonneg_2 : f e0 / T.placeValuationIdentity u a ^ e0 ≠ 0 := div_ne_zero rEqZero (pow_ne_zero _ algebraMapInProof_146)
  have hPowIdentity_648 : v.val (f e0 / T.placeValuationIdentity u a ^ e0) = v.val (f e0) := by
    rw [map_div₀, map_pow, ha, one_pow, div_one]
  obtain ⟨b, hBoundedDegreeIdentity_10, hAddEqBy_10⟩ := hvImpl.2
  refine mapDivDivOne v (fun y : T.polynomialMvPolynomial_6 u => (y : Ω) ∈ T.Φ u) T.t T.notAlgebraicIndependent_12 b hBoundedDegreeIdentity_10 hAddEqBy_10 (T.placeValuationIdentity u)
    hvImpl.1.1 (T.cardinalLeRange hvImpl.1) (T.placeValuationIdentity u a) ha ?_ (c.support.filter fun e' => v.val (f e') = v.val (f e0))
    ⟨e0, Finset.mem_filter.2 ⟨he0, rfl⟩⟩ (fun e' => f e' / (T.placeValuationIdentity u a ^ e' * (f e0 / T.placeValuationIdentity u a ^ e0))) ?_ ?_
  · intro i
    have q := T.powMembership_65 (T.keySubmodule (u := u) i) a
    simpa [placeValuationIdentity] using q
  · intro e' heImpl
    constructor
    · have q1Impl := T.powMembership_65 (hc e') a
      have q2Impl := T.powMembership_65 (hc e0) a
      rw [zpow_natCast] at q1Impl q2Impl
      have : (((f e' / (T.placeValuationIdentity u a ^ e' * (f e0 / T.placeValuationIdentity u a ^ e0))) : T.polynomialMvPolynomial_6 u) : Ω) =
          (c e' / T.s u a ^ e') / (c e0 / T.s u a ^ e0) := by
        simp only [IntermediateField.coe_div, IntermediateField.coe_mul, IntermediateField.coe_pow, hfe, placeValuationIdentity]
        ring
      show _ ∈ T.Φ u
      rw [this]
      exact div_mem q1Impl q2Impl
    · rw [map_div₀, map_mul, map_pow, ha, one_pow, one_mul, hPowIdentity_648, (Finset.mem_filter.1 heImpl).2, div_self hm0]
  · have htermImpl : ∀ e', f e' / (T.placeValuationIdentity u a ^ e' * (f e0 / T.placeValuationIdentity u a ^ e0)) * T.placeValuationIdentity u a ^ e' =
        f e' / (f e0 / T.placeValuationIdentity u a ^ e0) := by
      intro e'
      field_simp
    simp_rw [htermImpl]
    rw [← Finset.sum_div, map_div₀, hPowIdentity_648]
    have hsplit : ∑ e' ∈ c.support.filter (fun e' => v.val (f e') = v.val (f e0)), f e' =
        x - ∑ e' ∈ c.support.filter (fun e' => ¬ v.val (f e') = v.val (f e0)), f e' := by
      rw [hxs, ← Finset.sum_filter_add_sum_filter_not c.support (fun e' => v.val (f e') = v.val (f e0))]
      ring
    have hrestImpl : v.val (∑ e' ∈ c.support.filter (fun e' => ¬ v.val (f e') = v.val (f e0)), f e') < v.val (f e0) :=
      Valuation.map_sum_lt _ hm0 (fun e' heImpl => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 heImpl
        exact lt_of_le_of_ne (hmax e' h1) h2)
    have hlt2 : v.val (∑ e' ∈ c.support.filter (fun e' => v.val (f e') = v.val (f e0)), f e') < v.val (f e0) := by
      rw [hsplit]
      exact Valuation.map_sub_lt _ hxm hrestImpl
    exact (div_lt_one₀ (zero_lt_iff.2 hm0)).2 hlt2

theorem existsHvAdjoinRange {v v'} (hvImpl : T.IsPrimitiveRootCondition u v) (hv' : T.IsPrimitiveRootCondition u v') (h : v ≠ v') : ∃ (s : T.polynomialMvPolynomial_6 u) (e : ℕ), v.val s = 1 ∧
    v'.val s < 1 ∧ T.Int u s ∧ T.IsIntegralAdjoinCondition_2 u s e := by
  have := T.finiteDimensionalAdjoin_4 u
  obtain ⟨x, hxi, hv1, hHv⟩ := isIntegralIdentity_3 (T.placeValuationIdentity u) hvImpl.1 hv'.1 h
  obtain ⟨c, hcx, hc⟩ := T.gEqSum x.2 (T.adjoinRange_23 x hxi)
  have key : ∃ e, 1 ≤ v.val ⟨c e, T.gMembership_41 (hc e).2⟩ := by
    by_contra hNeInProof
    push Not at hNeInProof
    have hsum : (x : T.polynomialMvPolynomial_6 u) = ∑ e ∈ c.support, (⟨c e, T.gMembership_41 (hc e).2⟩ : T.polynomialMvPolynomial_6 u) := by
      apply Subtype.ext
      rw [hcx]
      simp [Finsupp.sum]
    have : v.val x < 1 := by
      rw [hsum]
      exact Valuation.map_sum_lt _ one_ne_zero (fun e _ => hNeInProof e)
    rw [hv1] at this
    exact lt_irrefl _ this
  obtain ⟨e, he⟩ := key
  refine ⟨⟨c e, T.gMembership_41 (hc e).2⟩, e, le_antisymm ?_ he,
    lt_of_le_of_lt (T.gMembershipBound hv' c (fun e => (hc e).2) x hcx e) hHv, (hc e).1, (hc e).2⟩
  rw [← hv1]
  exact T.gMembershipBound hvImpl c (fun e => (hc e).2) x hcx e
theorem pushNotMem_2 (x y : Ω) (hx : x ∈ Submodule.span AlgebraicClosureCarrier (Set.range (T.w u)))
    (hy : y ∈ Submodule.span AlgebraicClosureCarrier (Set.range (T.w u))) (hy0 : y ≠ 0) : x / y ∈ T.Φ u := by
  have hw : ∃ j, T.w u j ≠ 0 := by
    by_contra h
    push Not at h
    apply hy0
    have h' : Set.range (T.w u) ⊆ ((⊥ : Submodule AlgebraicClosureCarrier Ω) : Set Ω) := by
      rintro _ ⟨j, rfl⟩
      simp [h j]
    simpa using Submodule.span_le.2 h' hy
  obtain ⟨j, hj⟩ := hw
  have key : ∀ z ∈ Submodule.span AlgebraicClosureCarrier (Set.range (T.w u)), z / T.w u j ∈ T.Φ u := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact subset_adjoin AlgebraicClosureCarrier _ (Or.inl ⟨i, j, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
    | smul c a _ ha => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ c) ha
  have e : x / y = (x / T.w u j) / (y / T.w u j) := by field_simp
  rw [e]
  exact div_mem (key x hx) (key y hy)

theorem existsPlace_6 {k K L Γ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [LinearOrderedCommGroupWithZero Γ] (φ : K →ₐ[k] L) (v : PlaceImpl k K) (ν : Valuation L Γ)
    (h1 : ∀ c, ν (φ c) ≤ 1 ↔ v.val c ≤ 1) (h2 : ∀ a, ∃ c, ν a = ν (φ c)) :
    ∃ w : PlaceImpl k L, (∀ a b, w.val a ≤ w.val b ↔ ν a ≤ ν b) ∧ ∀ c, w.val (φ c) = v.val c := by
  have hK : ∀ c c', ν (φ c) ≤ ν (φ c') ↔ v.val c ≤ v.val c' := by
    intro c c'
    by_cases hc' : c' = 0
    · subst hc'
      simp
    · have h0 : v.val c' ≠ 0 := by simpa using hc'
      have h0Impl : ν (φ c') ≠ 0 := by simpa using hc'
      rw [← div_le_one₀ (zero_lt_iff.2 h0Impl), ← map_div₀ ν, ← map_div₀ φ, h1, map_div₀,
        div_le_one₀ (zero_lt_iff.2 h0)]
  obtain ⟨ch, hch⟩ : ∃ ch : L → K, ∀ a, ν a = ν (φ (ch a)) :=
    ⟨fun a => (h2 a).choose, fun a => (h2 a).choose_spec⟩
  have hordImpl : ∀ a b, v.val (ch a) ≤ v.val (ch b) ↔ ν a ≤ ν b := by
    intro a b
    rw [hch a, hch b, hK]
  have heq : ∀ a b, ν a = ν b → v.val (ch a) = v.val (ch b) :=
    fun a b h => le_antisymm ((hordImpl a b).2 h.le) ((hordImpl b a).2 h.ge)
  have hφ : ∀ c, v.val (ch (φ c)) = v.val c :=
    fun c => le_antisymm ((hK _ _).1 (hch (φ c)).ge) ((hK _ _).1 (hch (φ c)).le)
  let val : Valuation L (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => v.val (ch a)
      map_zero' := by simpa using hφ 0
      map_one' := by simpa using hφ 1
      map_mul' := fun a b => by
        show v.val (ch (a * b)) = v.val (ch a) * v.val (ch b)
        rw [← map_mul v.val, ← hφ (ch a * ch b)]
        apply heq
        rw [map_mul φ, map_mul ν, map_mul ν, ← hch a, ← hch b]
      map_add_le_max' := fun a b => by
        show v.val (ch (a + b)) ≤ max (v.val (ch a)) (v.val (ch b))
        rcases le_total (ν a) (ν b) with h | h
        · rw [max_eq_right ((hordImpl a b).2 h)]
          exact (hordImpl _ _).2 ((ν.map_add a b).trans (max_eq_right h).le)
        · rw [max_eq_left ((hordImpl b a).2 h)]
          exact (hordImpl _ _).2 ((ν.map_add a b).trans (max_eq_left h).le) }
  refine ⟨⟨val, ?_, ?_⟩, fun a b => hordImpl a b, fun c => hφ c⟩
  · intro n
    obtain ⟨c, rfl⟩ := v.surj n
    exact ⟨φ c, hφ c⟩
  · intro c hc
    show v.val (ch (algebraMap k L c)) = 1
    rw [← φ.commutes c, hφ]
    exact v.const c hc

theorem coneNeInl (v : PlaceImpl AlgebraicClosureCarrier (T.Φ u)) : ∃ w : PlaceImpl AlgebraicClosureCarrier (T.polynomialMvPolynomial_6 u), AlgebraMapIntermediateFieldCondition (inclusion (T.unfoldAdjoinLeIffLe u)) w v 1 ∧
    (∀ a, w.WithTopCondition (T.placeValuationIdentity u a) 0) ∧ ∃ a, w.valuationIdentity (T.placeValuationIdentity u a) = 0 := by
  classical
  obtain ⟨htrImpl, hsup⟩ := T.transcendentalIdentity u
  have hs0 : T.s u 0 ≠ 0 := htrImpl.ne_zero
  have hr : ∀ a, T.s u a / T.s u 0 ∈ T.Φ u :=
    fun a => T.pushNotMem_2 _ _ (T.inlDualMem u a) (T.inlDualMem u 0) hs0
  let r : Fin (T.t + 1) → T.Φ u := fun a => ⟨_, hr a⟩
  have e1 : ∀ a, T.s u a = (r a : Ω) * T.s u 0 := fun a => by
    show T.s u a = T.s u a / T.s u 0 * T.s u 0
    rw [div_mul_cancel₀ _ hs0]
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => v.val (r a)) Finset.univ_nonempty
  have depGt_2 : r b ≠ 0 := by
    intro h
    have h1 := hb 0 (Finset.mem_univ _)
    have hr0 : r 0 = 1 := Subtype.ext (div_self hs0)
    simp [h, hr0] at h1
  have hInsertNone : (r b : Ω) ≠ 0 := fun h => depGt_2 (Subtype.ext h)
  have hsa : ∀ a, T.s u a = algebraMap (T.Φ u) Ω (r a / r b) * T.s u b := by
    intro a
    rw [e1 a, e1 b, map_div₀]
    show _ = (r a : Ω) / (r b : Ω) * ((r b : Ω) * T.s u 0)
    field_simp
  have htbImpl : Transcendental (T.Φ u) (T.s u b) := by
    intro halg
    apply htrImpl
    rw [e1 b] at halg
    exact IsAlgebraic.of_mul (y := algebraMap (T.Φ u) Ω (r b))
      (mem_nonZeroDivisors_of_ne_zero hInsertNone) (isAlgebraic_algebraMap _) halg
  have hind : AlgebraicIndependent (T.Φ u) (fun _ : Unit => T.s u b) :=
    algebraicIndependent_unique_type_iff.2 htbImpl
  obtain ⟨O, hO, hG⟩ := comapEqMvPolynomial (valuationSubringInProof_12 v) (fun _ : Unit => T.s u b) hind
  have hmem : ∀ c : T.Φ u, O.valuation (algebraMap (T.Φ u) Ω c) ≤ 1 ↔ v.val c ≤ 1 := by
    intro c
    rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, hO]
    exact Iff.rfl
  have fMembership : ∀ P : MvPolynomial Unit (T.Φ u), ∃ c : T.Φ u,
      O.valuation (aeval (fun _ : Unit => T.s u b) P) = O.valuation (algebraMap (T.Φ u) Ω c) := by
    intro P
    rcases P.support.eq_empty_or_nonempty with h | h
    · refine ⟨0, ?_⟩
      rw [MvPolynomial.support_eq_empty.1 h]
      simp
    · obtain ⟨α, -, hα⟩ := Finset.exists_mem_eq_sup _ h
        (fun α => O.valuation (algebraMap (T.Φ u) Ω (P.coeff α)))
      exact ⟨P.coeff α, by rw [hG, hα]⟩
  have hx1 : O.valuation (T.s u b) = 1 := by
    have := hG (MvPolynomial.X ())
    rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X] at this
    simpa using this
  have hvalImpl : ∀ a : T.polynomialMvPolynomial_6 u, ∃ c : T.Φ u, O.valuation (a : Ω) = O.valuation (algebraMap (T.Φ u) Ω c) := by
    intro a
    have hF : T.polynomialMvPolynomial_6 u ≤ (adjoin (T.Φ u) (Set.range fun _ : Unit => T.s u b)).restrictScalars AlgebraicClosureCarrier := by
      rw [← hsup]
      refine sup_le (fun z hz => ?_) ?_
      · exact (IntermediateField.mem_restrictScalars AlgebraicClosureCarrier).2
          ((adjoin (T.Φ u) (Set.range fun _ : Unit => T.s u b)).algebraMap_mem ⟨z, hz⟩)
      · rw [adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]
        have e : T.s u 0 = algebraMap (T.Φ u) Ω (r b)⁻¹ * T.s u b := by
          rw [e1 b, map_inv₀, ← mul_assoc]
          show T.s u 0 = ((r b : Ω))⁻¹ * (r b : Ω) * T.s u 0
          rw [inv_mul_cancel₀ hInsertNone, one_mul]
        rw [e]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨(), rfl⟩)
    have ha := hF a.2
    rw [IntermediateField.mem_restrictScalars, mem_adjoin_iff_div,
      Algebra.adjoin_range_eq_range_aeval] at ha
    simp only [AlgHom.mem_range] at ha
    obtain ⟨_, ⟨P, rfl⟩, _, ⟨Q, rfl⟩, hpq⟩ := ha
    obtain ⟨cp, hp⟩ := fMembership P
    obtain ⟨isAdicCompleteIdeal, hq⟩ := fMembership Q
    refine ⟨cp / isAdicCompleteIdeal, ?_⟩
    rw [hpq, map_div₀, hp, hq, map_div₀ (algebraMap (T.Φ u) Ω), map_div₀ O.valuation]
  obtain ⟨w, hw, hPowIdentity_44⟩ := existsPlace_6 (inclusion (T.unfoldAdjoinLeIffLe u)) v
    (O.valuation.comap (algebraMap (T.polynomialMvPolynomial_6 u) Ω)) (fun c => hmem c) (fun a => hvalImpl a)
  refine ⟨w, ⟨Nat.one_pos, fun c => ?_⟩, fun a => ?_, b, ?_⟩
  · simp [PlaceImpl.valuationIdentity, hPowIdentity_44]
  · rw [PlaceImpl.valuationIff_10, ← map_one w.val, hw]
    show O.valuation (T.s u a) ≤ O.valuation 1
    rw [hsa a, map_mul, hx1, mul_one, map_one, hmem, map_div₀,
      div_le_one₀ (zero_lt_iff.2 (by simpa using depGt_2))]
    exact hb a (Finset.mem_univ _)
  · have hν : (O.valuation.comap (algebraMap (T.polynomialMvPolynomial_6 u) Ω)) (T.placeValuationIdentity u b) =
        (O.valuation.comap (algebraMap (T.polynomialMvPolynomial_6 u) Ω)) 1 := by
      show O.valuation (T.s u b) = O.valuation 1
      rw [hx1, map_one]
    have h : w.val (T.placeValuationIdentity u b) = 1 := by
      rw [← map_one w.val]
      exact le_antisymm ((hw _ _).2 hν.le) ((hw _ _).2 hν.ge)
    simp [PlaceImpl.valuationIdentity, h]
theorem aevalIdentity_905 {σ : Type} [Fintype σ] (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (D : Derivation AlgebraicClosureCarrier Ω Ω)
    (y : σ → Ω) (P : MvPolynomial σ AlgebraicClosureCarrier) : D (aeval y P) = ∑ j, aeval y (pderiv j P) * D (y j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add, aeval_X, pderiv_X, add_mul,
      Finset.sum_add_distrib, Pi.single_apply]
    simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc, add_comm]

theorem aevalEqDerivative_3 {σ : Type} [Fintype σ] (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (D : Derivation AlgebraicClosureCarrier Ω Ω)
    (y : σ → Ω) (t : Ω) (q : Polynomial (MvPolynomial σ AlgebraicClosureCarrier)) :
    D ((q.map (aeval y).toRingHom).eval t) = (q.derivative.map (aeval y).toRingHom).eval t * D t +
      ∑ j, (∑ k ∈ Finset.range (q.natDegree + 1), aeval y (pderiv j (q.coeff k)) * t ^ k) * D (y j) := by
  classical
  have hN : (q.map (aeval y).toRingHom).natDegree < q.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
  rw [← Polynomial.derivative_map, Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) _ hN,
    Polynomial.eval_eq_sum_range' hN, map_sum]
  simp only [Derivation.leibniz, Derivation.leibniz_pow, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aevalIdentity_905, smul_eq_mul, nsmul_eq_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring

theorem polynomialEval_15 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (i : S.ι) (χ : Polynomial (MvPolynomial S.ι AlgebraicClosureCarrier))
    (hχ : ∀ j, (bind₁ S.F (χ.coeff j)).IsHomogeneous (χ.natDegree - j)) (k : ℕ) :
    (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[k] χ)).IsHomogeneous (χ.natDegree - k) := by
  classical
  rw [Polynomial.eval₂_eq_sum_range]
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [Polynomial.coeff_iterate_derivative]
  by_cases hj : j + k ≤ χ.natDegree
  · have h1 : (bind₁ S.F ((j + k).descFactorial k • χ.coeff (j + k))).IsHomogeneous (χ.natDegree - (j + k)) := by
      rw [map_nsmul]
      have := (mem_homogeneousSubmodule _ _).mpr (hχ (j + k))
      exact (mem_homogeneousSubmodule _ _).mp (nsmul_mem this _)
    have h2 := h1.mul (isHomogeneous_X_pow i j)
    have h3 : χ.natDegree - (j + k) + j = χ.natDegree - k := by omega
    rw [h3] at h2
    simpa using h2
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [isHomogeneous_zero]

theorem valuationIff_113 (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω)
    (E : IntermediateField AlgebraicClosureCarrier Ω) (v : PlaceImpl AlgebraicClosureCarrier E) (hvImpl : O.comap (algebraMap E Ω) = valuationSubringInProof_12 v) (x y : E) :
    O.valuation (x : Ω) ≤ O.valuation (y : Ω) ↔ v.val x ≤ v.val y := by
  have h1 : (O.valuation.comap (algebraMap E Ω)).IsEquiv v.val := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro z
    have : z ∈ O.comap (algebraMap E Ω) ↔ z ∈ valuationSubringInProof_12 v := by rw [hvImpl]
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    exact this
  exact h1 x y

theorem leAntisymmValuationIffEq (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω)
    (E : IntermediateField AlgebraicClosureCarrier Ω) (v : PlaceImpl AlgebraicClosureCarrier E) (hvImpl : O.comap (algebraMap E Ω) = valuationSubringInProof_12 v) (x y : E)
    (h : O.valuation (x : Ω) = O.valuation (y : Ω)) : v.val x = v.val y :=
  le_antisymm ((valuationIff_113 Ω O E v hvImpl x y).1 h.le) ((valuationIff_113 Ω O E v hvImpl y x).1 h.ge)

theorem comapIdentity_36 (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω) (E E' : IntermediateField AlgebraicClosureCarrier Ω)
    (hle : E ≤ E') (v : PlaceImpl AlgebraicClosureCarrier E) (hvImpl : O.comap (algebraMap E Ω) = valuationSubringInProof_12 v) (h : ValuationCondition_18 O E' E) :
    ∃ v' : PlaceImpl AlgebraicClosureCarrier E', O.comap (algebraMap E' Ω) = valuationSubringInProof_12 v' := by
  have hb : ∀ a : E', ∃ b : E, O.valuation (a : Ω) = O.valuation (b : Ω) := by
    intro a
    obtain ⟨b, hEMembership, hb⟩ := h a a.2
    exact ⟨⟨b, hEMembership⟩, hb⟩
  choose b hb using hb
  have K := valuationIff_113 Ω O E v hvImpl
  have K' := leAntisymmValuationIffEq Ω O E v hvImpl
  let val' : Valuation E' (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => v.val (b a)
      map_zero' := by
        show v.val (b 0) = 0
        rw [K' (b 0) 0 (by rw [← hb]; simp)]; simp
      map_one' := by
        show v.val (b 1) = 1
        rw [K' (b 1) 1 (by rw [← hb]; simp)]; simp
      map_mul' := by
        intro x y
        show v.val (b (x * y)) = v.val (b x) * v.val (b y)
        rw [← map_mul]
        apply K'
        rw [← hb]
        push_cast
        rw [map_mul, map_mul, hb, hb]
      map_add_le_max' := by
        intro x y
        show v.val (b (x + y)) ≤ max (v.val (b x)) (v.val (b y))
        have hxy : O.valuation ((b (x + y) : E) : Ω) ≤ max (O.valuation ((b x : E) : Ω)) (O.valuation ((b y : E) : Ω)) := by
          rw [← hb, ← hb, ← hb]
          push_cast
          exact O.valuation.map_add _ _
        rcases le_total (O.valuation ((b x : E) : Ω)) (O.valuation ((b y : E) : Ω)) with hl | hl
        · rw [max_eq_right hl] at hxy
          exact ((K _ _).1 hxy).trans (le_max_right _ _)
        · rw [max_eq_left hl] at hxy
          exact ((K _ _).1 hxy).trans (le_max_left _ _) }
  refine ⟨⟨val', ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨c, hc⟩ := v.surj z
    refine ⟨⟨c, hle c.2⟩, ?_⟩
    show v.val (b ⟨c, hle c.2⟩) = z
    rw [← hc]
    apply K'
    rw [← hb]
  · intro c hc
    show v.val (b (algebraMap AlgebraicClosureCarrier E' c)) = 1
    rw [K' _ (algebraMap AlgebraicClosureCarrier E c) (by rw [← hb]; rfl)]
    exact v.const c hc
  · ext a
    rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff]
    show O.valuation (a : Ω) ≤ 1 ↔ v.val (b a) ≤ 1
    rw [hb, ← map_one v.val, ← K]
    simp

theorem gMemV_4 (Ω : Type) [Field Ω] (V : ValuationSubring Ω) (g : Ω) (hg : IsIntegral V g) : g ∈ V := by
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hg
  rw [← hx]; exact x.2

theorem isIntegralInProof_124 (Ω : Type) [Field Ω] (R : Type) [CommRing R] [Algebra R Ω] (g : Ω)
    (hg : g ∈ Algebra.adjoin R {g⁻¹}) : IsIntegral R g := by
  by_cases h0 : g = 0
  · rw [h0]; exact isIntegral_zero
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨p, hp⟩ := hg
  let _ : Invertible g⁻¹ := invertibleOfNonzero (inv_ne_zero h0)
  have key := Polynomial.eval₂_reflect_mul_pow (algebraMap R Ω) g⁻¹ p.natDegree p le_rfl
  have hinv : (⅟ g⁻¹ : Ω) = g := by rw [invOf_eq_inv, inv_inv]
  rw [hinv] at key
  refine ⟨Polynomial.X ^ (p.natDegree + 1) - p.reflect p.natDegree, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    calc (p.reflect p.natDegree).degree ≤ ((p.reflect p.natDegree).natDegree : WithBot ℕ) :=
          Polynomial.degree_le_natDegree
      _ < ((p.natDegree + 1 : ℕ) : WithBot ℕ) := by
          have := (Polynomial.natDegree_reflect_le (N := p.natDegree) (p := p))
          exact_mod_cast (by omega)
  · have hp' : Polynomial.eval₂ (algebraMap R Ω) g⁻¹ p = g := by
      simpa [Polynomial.aeval_def] using hp
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, sub_eq_zero]
    have h2 : Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) = g * g ^ p.natDegree := by
      rw [hp'] at key
      calc Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree)
          = Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) * (g⁻¹ ^ p.natDegree * g ^ p.natDegree) := by
            rw [← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one]
        _ = (Polynomial.eval₂ (algebraMap R Ω) g (p.reflect p.natDegree) * g⁻¹ ^ p.natDegree) * g ^ p.natDegree := by
            ring
        _ = g * g ^ p.natDegree := by rw [key]
    rw [h2, pow_succ, mul_comm]

theorem inrMemO (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (y : S.ι → Ω) (hy : S.subringInProof_3 y)
    (O : ValuationSubring Ω) (hO : Over AlgebraicClosureCarrier O) (hinl : ∀ i, y (Sum.inl i) ∈ O) (j : Fin S.M) :
    y (Sum.inr j) ∈ O := by
  obtain ⟨χ, hm, hχ⟩ := S.integral j
  have h0 := hy hχ
  rw [colLeSpan, RingHom.mem_ker] at h0
  let ψ : MvPolynomial (Fin S.n) AlgebraicClosureCarrier →+* O :=
    MvPolynomial.eval₂Hom ((algebraMap AlgebraicClosureCarrier Ω).codRestrict O hO) (fun i => ⟨y (Sum.inl i), hinl i⟩)
  have hcomp : (algebraMap O Ω).comp ψ =
      ((aeval y).toRingHom.comp (rename Sum.inl : MvPolynomial (Fin S.n) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] S.R).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ψ]
      rfl
    · intro i; simp [ψ]
  apply gMemV_4 Ω O
  refine ⟨χ.map ψ, hm.map ψ, ?_⟩
  rw [Polynomial.eval₂_map, hcomp]
  have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] S.R).toRingHom
    (aeval y).toRingHom (X (Sum.inr j))
  have h2 : (aeval (R := AlgebraicClosureCarrier) y).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
  rw [← h2]
  exact h1.symm.trans h0

theorem isIntegralAdjoin_55 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (y : S.ι → Ω) (hy : S.subringInProof_3 y) (j : S.ι) :
    IsIntegral (Algebra.adjoin AlgebraicClosureCarrier (Set.range (S.eNNRealIdentity y))) (y j) := by
  set R := Algebra.adjoin AlgebraicClosureCarrier (Set.range (S.eNNRealIdentity y)) with hR
  by_contra hg
  have g0Impl : y j ≠ 0 := fun h => hg (by rw [h]; exact isIntegral_zero)
  set B := Algebra.adjoin R {(y j)⁻¹} with hB
  have hgB : y j ∉ B := fun h => hg (isIntegralInProof_124 Ω R (y j) h)
  let BsImpl : Subring Ω := B.toSubring
  let gi : BsImpl := ⟨(y j)⁻¹, Algebra.subset_adjoin rfl⟩
  have hnuImpl : ¬ IsUnit gi := by
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    apply hgB
    have hb' : (y j)⁻¹ * (b : Ω) = 1 := congrArg Subtype.val hb
    have : (b : Ω) = y j := by
      field_simp at hb'
      exact hb'
    rw [← this]; exact b.2
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {gi}) (by rwa [Ne, Ideal.span_singleton_eq_top])
  let _ := Ideal.Quotient.field M
  let ξ : BsImpl →+* AlgebraicClosure (BsImpl ⧸ M) := (algebraMap (BsImpl ⧸ M) (AlgebraicClosure (BsImpl ⧸ M))).comp (Ideal.Quotient.mk M)
  obtain ⟨O, hBSubsetO, finiteIndexInProof, hAevalIffEval, hz⟩ := valuationIff_8 BsImpl ξ
  have hValuationEqBy_61 : O.valuation (y j)⁻¹ < 1 := by
    have := (hz ⟨(y j)⁻¹, hBSubsetO gi.2⟩).1 (by
      rw [hAevalIffEval gi]
      show algebraMap _ _ (Ideal.Quotient.mk M gi) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span rfl)), map_zero])
    exact this
  have hAintInProof : ∀ r ∈ R, r ∈ O := fun r hr => hBSubsetO (Subalgebra.algebraMap_mem B (⟨r, hr⟩ : R))
  have hO : Over AlgebraicClosureCarrier O := fun c => hAintInProof _ (Subalgebra.algebraMap_mem R c)
  have happ : ∀ i, S.eNNRealIdentity y i ∈ O := fun i => hAintInProof _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  have valuationWithZero_4 := S.pole Ω y O hO hy
  have hL : max 1 (valueGroupInProof O fun i => aeval y (S.F (Sum.inl i))) = 1 := by
    apply max_eq_left
    apply Finset.sup_le
    intro i _
    exact (O.valuation_le_one_iff _).2 (happ _)
  rw [hL] at valuationWithZero_4
  have hinl : ∀ i, y (Sum.inl i) ∈ O := by
    intro i
    have hmax : max 1 (valueGroupInProof O fun i => y (Sum.inl i)) ≤ 1 := by
      by_contra hc
      push Not at hc
      have h2 := one_lt_pow' hc (k := S.d) (by have := S.two_le; omega)
      rw [← valuationWithZero_4] at h2
      exact lt_irrefl _ h2
    have : O.valuation (y (Sum.inl i)) ≤ 1 :=
      le_trans (Finset.le_sup (f := fun i => O.valuation (y (Sum.inl i))) (Finset.mem_univ i))
        (le_trans (le_max_right _ _) hmax)
    exact (O.valuation_le_one_iff _).1 this
  have hallImpl : ∀ k, y k ∈ O := by
    rintro (i | i)
    · exact hinl i
    · exact inrMemO S Ω y hy O hO hinl i
  have hValuationBound_2 : O.valuation (y j) ≤ 1 := (O.valuation_le_one_iff _).2 (hallImpl j)
  have hmul : O.valuation (y j) * O.valuation (y j)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ g0Impl, map_one]
  have : O.valuation (y j) * O.valuation (y j)⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left' hValuationBound_2) hValuationEqBy_61
  rw [hmul] at this
  exact lt_irrefl _ this


theorem monicMembership_4 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (i : S.ι) : ∃ χ : Polynomial (MvPolynomial S.ι AlgebraicClosureCarrier), χ.Monic ∧
    Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I := by
  have := S.prime
  let y₀ : S.ι → FractionRing (S.R ⧸ S.I) :=
    fun j => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X j))
  have logHeightLeFinrank : ∀ P : S.R, aeval y₀ P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
    intro P
    have : (aeval y₀ : S.R →ₐ[AlgebraicClosureCarrier] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom AlgebraicClosureCarrier (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
          (Ideal.Quotient.mkₐ AlgebraicClosureCarrier S.I) := by
      ext j; simp [y₀]
    rw [this]; rfl
  have hkerImpl : ∀ P : S.R, aeval y₀ P = 0 ↔ P ∈ S.I := by
    intro P
    rw [logHeightLeFinrank, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hon : S.subringInProof_3 y₀ := by
    intro P hP
    exact (hkerImpl P).2 hP
  obtain ⟨p, hpmImpl, hp⟩ := isIntegralAdjoin_55 S (FractionRing (S.R ⧸ S.I)) y₀ hon i
  set f : MvPolynomial S.ι AlgebraicClosureCarrier →+* FractionRing (S.R ⧸ S.I) := (aeval (S.eNNRealIdentity y₀)).toRingHom
  have hl : p.map (algebraMap (Algebra.adjoin AlgebraicClosureCarrier (Set.range (S.eNNRealIdentity y₀))) (FractionRing (S.R ⧸ S.I))) ∈
      Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ((p.coeff n : Algebra.adjoin AlgebraicClosureCarrier (Set.range (S.eNNRealIdentity y₀))) : FractionRing (S.R ⧸ S.I)) ∈
        (aeval (R := AlgebraicClosureCarrier) (S.eNNRealIdentity y₀)).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact (p.coeff n).2
    obtain ⟨P, hP⟩ := h2
    exact ⟨P, by simpa [f] using hP⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hpmImpl.map _)
  refine ⟨q, hqm, (hkerImpl _).1 ?_⟩
  have hcomp : (aeval y₀).toRingHom.comp (bind₁ S.F).toRingHom = f := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f]
    · intro j; simp [f, aeval_bind₁, TwoLeIdealMvPolynomialTrdegData.eNNRealIdentity]
  have := Polynomial.hom_eval₂ q (bind₁ S.F).toRingHom (aeval y₀).toRingHom (X i)
  rw [hcomp] at this
  change (aeval y₀).toRingHom (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) q) = 0
  rw [this, ← Polynomial.eval_map, hq, Polynomial.eval_map]
  simpa [y₀] using hp

theorem homogeneousComponentEqSum_2 {σ β : Type} (s : Finset β) (q : β → MvPolynomial σ AlgebraicClosureCarrier) (e : β → ℕ)
    (hq : ∀ b ∈ s, (q b).IsHomogeneous (e b)) (n : ℕ) :
    homogeneousComponent n (∑ b ∈ s, q b) = ∑ b ∈ s with e b = n, q b := by
  classical
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [homogeneousComponent_of_mem (hq b hb)]
  by_cases h : e b = n
  · simp [h]
  · simp [h, Ne.symm h]

theorem monicMembership_3 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (i : S.ι) (χ : Polynomial (MvPolynomial S.ι AlgebraicClosureCarrier)) (hm : χ.Monic)
    (hI : Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I) : ∃ χ' : Polynomial (MvPolynomial S.ι AlgebraicClosureCarrier), χ'.Monic ∧
    (∀ j, (bind₁ S.F (χ'.coeff j)).IsHomogeneous (χ'.natDegree - j)) ∧
    Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ' ∈ S.I := by
  classical
  set m := χ.natDegree with hMEqAdd
  let c' : ℕ → MvPolynomial S.ι AlgebraicClosureCarrier := fun k => ∑ b ∈ Finset.range ((χ.coeff k).totalDegree + 1) with S.d * b = m - k,
    homogeneousComponent b (χ.coeff k)
  let χ' : Polynomial (MvPolynomial S.ι AlgebraicClosureCarrier) := ∑ k ∈ Finset.range (m + 1), Polynomial.C (c' k) * Polynomial.X ^ k
  have hcoeff : ∀ j, χ'.coeff j = if j ≤ m then c' j else 0 := by
    intro j
    simp only [χ', Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, Nat.lt_succ_iff]
  have hDescFactorial : c' m = 1 := by
    have h1 : χ.coeff m = 1 := hm.coeff_natDegree
    simp only [c', h1]
    simp
    rw [Finset.filter_true_of_mem (by simp)]
    simp
  have hle : χ'.natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 (fun N hN => by rw [hcoeff, if_neg (by omega)])
  have hcmImpl : χ'.coeff m = 1 := by rw [hcoeff, if_pos le_rfl, hDescFactorial]
  have hnatImpl : χ'.natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcmImpl]; exact one_ne_zero)
  refine ⟨χ', Polynomial.monic_of_natDegree_le_of_coeff_eq_one m hle hcmImpl, ?_, ?_⟩
  · intro j
    rw [hnatImpl, hcoeff]
    split_ifs with hj
    · simp only [c', map_sum]
      apply IsHomogeneous.sum
      intro b hb
      rw [Finset.mem_filter] at hb
      rw [← hb.2]
      exact (homogeneousComponent_isHomogeneous b (χ.coeff j)).aeval S.F S.isHomogeneousInProof
    · rw [map_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  · have key : Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ' =
        homogeneousComponent m (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ) := by
      rw [Polynomial.eval₂_eq_sum_range (p := χ)]
      simp only [χ', Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, map_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have injRingHom : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      conv_rhs => rw [← sum_homogeneousComponent (χ.coeff k), map_sum, Finset.sum_mul]
      rw [homogeneousComponentEqSum_2 _ _ (fun b => S.d * b + k)]
      · simp only [c', map_sum, Finset.sum_mul]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext b
        simp only [Finset.mem_filter, Finset.mem_range]
        generalize S.d * b = z
        omega
      · intro b _
        exact ((homogeneousComponent_isHomogeneous b _).aeval S.F S.isHomogeneousInProof).mul (isHomogeneous_X_pow i k)
    rw [key]
    exact S.hom _ hI m

theorem aevalIdentity_859 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (w : S.ι → Ω) (i : S.ι)
    (q : Polynomial (MvPolynomial S.ι AlgebraicClosureCarrier)) : aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) q) =
      (q.map (aeval (S.eNNRealIdentity w)).toRingHom).eval (w i) := by
  simp [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, aeval_bind₁, TwoLeIdealMvPolynomialTrdegData.eNNRealIdentity]
  rfl

theorem natDegreeEqPolynomial_10 (Ω : Type) [Field Ω] [CharZero Ω] (p : Polynomial Ω) (hp : p.Monic) (θ : Ω)
    (h0 : p.eval θ = 0) : ∃ r, 1 ≤ r ∧ r ≤ p.natDegree ∧ (Polynomial.derivative^[r - 1] p).eval θ = 0 ∧
      (Polynomial.derivative^[r] p).eval θ ≠ 0 := by
  classical
  have hn : (Polynomial.derivative^[p.natDegree] p).eval θ ≠ 0 := by
    have hd : Polynomial.derivative^[p.natDegree] p = Polynomial.C ((p.natDegree.factorial : Ω)) := by
      rw [Polynomial.eq_C_of_natDegree_le_zero (p := Polynomial.derivative^[p.natDegree] p)
        (by simpa using Polynomial.natDegree_iterate_derivative p p.natDegree)]
      congr 1
      rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hp.coeff_natDegree,
        nsmul_eq_mul, mul_one]
    rw [hd, Polynomial.eval_C]
    exact_mod_cast Nat.factorial_ne_zero _
  have hex : ∃ k, (Polynomial.derivative^[k] p).eval θ ≠ 0 := ⟨_, hn⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    exact this h0
  refine ⟨Nat.find hex, Nat.one_le_iff_ne_zero.2 hpos, Nat.find_le hn, ?_, Nat.find_spec hex⟩
  have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  simpa using this

theorem polynomialNatDegree_4 (Ω : Type) [Field Ω] [CharZero Ω] (p : Polynomial Ω) (hp : p.Monic) (k : ℕ)
    (hk : k ≤ p.natDegree) :
    (Polynomial.C ((p.natDegree.descFactorial k : Ω)⁻¹) * Polynomial.derivative^[k] p).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (p.natDegree - k)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_iterate_derivative p k)
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hk,
      hp.coeff_natDegree, nsmul_eq_mul, mul_one]
    have : (p.natDegree.descFactorial k : Ω) ≠ 0 := by
      have : p.natDegree.descFactorial k ≠ 0 := by
        rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
      exact_mod_cast this
    exact inv_mul_cancel₀ this

theorem aevalMemO_25 (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω) {σ : Type} (w : σ → Ω)
    (hO : Over AlgebraicClosureCarrier O) (hw : ∀ i, w i ∈ O) (P : MvPolynomial σ AlgebraicClosureCarrier) : aeval w P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hw i)

theorem valuationEqOne_214 (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω) (hO : Over AlgebraicClosureCarrier O) (c : AlgebraicClosureCarrier)
    (hc : c ≠ 0) : O.valuation (algebraMap AlgebraicClosureCarrier Ω c) = 1 := by
  have h1 : O.valuation (algebraMap AlgebraicClosureCarrier Ω c) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c)
  have h2 : O.valuation (algebraMap AlgebraicClosureCarrier Ω c⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hO c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hNeInProof : O.valuation (algebraMap AlgebraicClosureCarrier Ω c) ≠ 0 := by simp [hc]
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = O.valuation (algebraMap AlgebraicClosureCarrier Ω c) * (O.valuation (algebraMap AlgebraicClosureCarrier Ω c))⁻¹ :=
        (mul_inv_cancel₀ hNeInProof).symm
    _ ≤ O.valuation (algebraMap AlgebraicClosureCarrier Ω c) * 1 := mul_le_mul' le_rfl h2
    _ = _ := mul_one _

theorem aevalMemAdjoin_15 (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {σ : Type} (y : σ → Ω) (c : MvPolynomial σ AlgebraicClosureCarrier) :
    aeval y c ∈ adjoin AlgebraicClosureCarrier (Set.range y) := by
  apply IntermediateField.algebra_adjoin_le_adjoin AlgebraicClosureCarrier (Set.range y)
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem valuationCondition_58 (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (A B C : Set Ω) (h₁ : ValuationCondition_18 O A B)
    (h₂ : ValuationCondition_18 O B C) : ValuationCondition_18 O A C := by
  intro a ha
  obtain ⟨b, hb, hab⟩ := h₁ a ha
  obtain ⟨c, hc, hbc⟩ := h₂ b hb
  exact ⟨c, hc, hab.trans hbc⟩

theorem valuationCondition_73 (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (A B C : Set Ω) (h : A ⊆ B)
    (h₂ : ValuationCondition_18 O B C) : ValuationCondition_18 O A C := fun a ha => h₂ a (h ha)

theorem valuationConditionAdjoin (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (O : ValuationSubring Ω) (E : IntermediateField AlgebraicClosureCarrier Ω)
    (v : PlaceImpl AlgebraicClosureCarrier E) (hvImpl : O.comap (algebraMap E Ω) = valuationSubringInProof_12 v) {σ : Type} (w : σ → Ω)
    (hAevalGtElim_2 : ∀ i, ∀ E' : IntermediateField AlgebraicClosureCarrier Ω, E ≤ E' → ∀ v' : PlaceImpl AlgebraicClosureCarrier E',
      O.comap (algebraMap E' Ω) = valuationSubringInProof_12 v' → ValuationCondition_18 O (E' ⊔ AlgebraicClosureCarrier⟮w i⟯ : IntermediateField AlgebraicClosureCarrier Ω) E')
    (s : Finset σ) : ValuationCondition_18 O (E ⊔ adjoin AlgebraicClosureCarrier (w '' (s : Set σ)) : IntermediateField AlgebraicClosureCarrier Ω) E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine valuationCondition_73 Ω O _ E E ?_ (fun a ha => ⟨a, ha, rfl⟩)
    exact sup_le le_rfl (adjoin_le_iff.2 (by simp))
  | insert i s hi ih =>
    obtain ⟨v', hv'⟩ := comapIdentity_36 Ω O E (E ⊔ adjoin AlgebraicClosureCarrier (w '' (s : Set σ))) le_sup_left v hvImpl ih
    have h2 := hAevalGtElim_2 i _ le_sup_left v' hv'
    refine valuationCondition_73 Ω O _ _ E ?_ (valuationCondition_58 Ω O _ _ _ h2 ih)
    refine sup_le (le_sup_left.trans le_sup_left) (adjoin_le_iff.2 ?_)
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hj
    rcases hj with rfl | hj'
    · exact (le_sup_right : AlgebraicClosureCarrier⟮w j⟯ ≤ _) (mem_adjoin_simple_self AlgebraicClosureCarrier (w j))
    · exact (le_sup_left : E ⊔ adjoin AlgebraicClosureCarrier (w '' (s : Set σ)) ≤ _)
        ((le_sup_right : adjoin AlgebraicClosureCarrier (w '' (s : Set σ)) ≤ _) (subset_adjoin AlgebraicClosureCarrier _ ⟨j, hj', rfl⟩))

theorem detIdentityLeValuationCondition_2 (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (χ : S.ι → Polynomial (MvPolynomial S.ι AlgebraicClosureCarrier)) (hmonImpl : ∀ i, (χ i).Monic)
    (hhom : ∀ i j, (bind₁ S.F ((χ i).coeff j)).IsHomogeneous ((χ i).natDegree - j))
    (hI : ∀ i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (χ i) ∈ S.I)
    (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (w : S.ι → Ω) (hw : S.subringInProof_3 w) :
    ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ ∑ i, (χ i).natDegree ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation AlgebraicClosureCarrier Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.eNNRealIdentity w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField AlgebraicClosureCarrier Ω) (v : PlaceImpl AlgebraicClosureCarrier E),
        O.comap (algebraMap E Ω) = valuationSubringInProof_12 v → OverValuationCondition O w P → h ∉ P → S.detIdentity_2 (S.eNNRealIdentity w) ≤ E →
        ValuationCondition_18 O (E ⊔ S.detIdentity_2 w : IntermediateField AlgebraicClosureCarrier Ω) E := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier Ω).injective
  have hb : ∀ c : S.R, aeval w (bind₁ S.F c) = aeval (S.eNNRealIdentity w) c := fun c => by
    rw [aeval_bind₁]; rfl
  have hp0 : ∀ i, ((χ i).map (aeval (S.eNNRealIdentity w)).toRingHom).eval (w i) = 0 := by
    intro i
    rw [← aevalIdentity_859]
    exact RingHom.mem_ker.1 (hw (hI i))
  choose r hr1 hrle hr0 hFinrankNeNe using fun i => natDegreeEqPolynomial_10 Ω _ ((hmonImpl i).map (aeval (S.eNNRealIdentity w)).toRingHom) (w i) (hp0 i)
  have hH : ∀ i, aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i))) =
      (Polynomial.derivative^[r i] ((χ i).map (aeval (S.eNNRealIdentity w)).toRingHom)).eval (w i) := by
    intro i; rw [aevalIdentity_859, Polynomial.iterate_derivative_map]
  refine ⟨∏ i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i)),
    ∑ i, ((χ i).natDegree - r i),
    fun i j => -(∏ l ∈ Finset.univ.erase i, Polynomial.eval₂ (bind₁ S.F).toRingHom (X l) (Polynomial.derivative^[r l] (χ l))) *
      ∑ k ∈ Finset.range ((Polynomial.derivative^[r i - 1] (χ i)).natDegree + 1),
        bind₁ S.F (pderiv j ((Polynomial.derivative^[r i - 1] (χ i)).coeff k)) * X i ^ k, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _
  · exact IsHomogeneous.prod _ _ _ fun i _ => polynomialEval_15 S i (χ i) (hhom i) (r i)
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [hH]; exact hFinrankNeNe i
  · intro D i
    have key := aevalEqDerivative_3 Ω D (S.eNNRealIdentity w) (w i) (Polynomial.derivative^[r i - 1] (χ i))
    have hG0Impl : ((Polynomial.derivative^[r i - 1] (χ i)).map (aeval (S.eNNRealIdentity w)).toRingHom).eval (w i) = 0 := by
      rw [← Polynomial.iterate_derivative_map]; exact hr0 i
    have hd : Polynomial.derivative (Polynomial.derivative^[r i - 1] (χ i)) = Polynomial.derivative^[r i] (χ i) := by
      rw [← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one, Nat.sub_add_cancel (hr1 i)]
    rw [hG0Impl, map_zero, hd, ← aevalIdentity_859] at key
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [map_mul, map_neg, map_prod, map_sum, map_pow, aeval_X, hb]
    simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination (-(∏ l ∈ Finset.univ.erase i, aeval w
      (Polynomial.eval₂ (bind₁ S.F).toRingHom (X l) (Polynomial.derivative^[r l] (χ l))))) * key
  · intro O P E v hvImpl hctr hP hE
    obtain ⟨hO, hwO, hPc⟩ := hctr
    have hmem : ∀ Q : S.R, aeval w Q ∈ O := aevalMemO_25 Ω O w hO hwO
    have hValuationBound : ∀ i, O.valuation (aeval w
        (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) (Polynomial.derivative^[r i] (χ i)))) = 1 := by
      intro i
      have coeffInProof_52 : O.valuation (aeval w (∏ l, Polynomial.eval₂ (bind₁ S.F).toRingHom (X l)
          (Polynomial.derivative^[r l] (χ l)))) = 1 :=
        le_antisymm ((O.valuation_le_one_iff _).2 (hmem _)) (not_lt.1 fun hlt => hP ((hPc _).2 hlt))
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul] at coeffInProof_52
      have h1 := (O.valuation_le_one_iff _).2 (hmem (Polynomial.eval₂ (bind₁ S.F).toRingHom (X i)
        (Polynomial.derivative^[r i] (χ i))))
      have h2 : O.valuation (∏ l ∈ Finset.univ.erase i, aeval w (Polynomial.eval₂ (bind₁ S.F).toRingHom (X l)
          (Polynomial.derivative^[r l] (χ l)))) ≤ 1 := by
        rw [← map_prod]; exact (O.valuation_le_one_iff _).2 (hmem _)
      refine le_antisymm h1 ?_
      calc (1 : O.ValueGroup) = _ := coeffInProof_52.symm
        _ ≤ _ := mul_le_of_le_one_right' h2
    have hAevalGtElim_2 : ∀ i, ∀ E' : IntermediateField AlgebraicClosureCarrier Ω, E ≤ E' → ∀ v' : PlaceImpl AlgebraicClosureCarrier E',
        O.comap (algebraMap E' Ω) = valuationSubringInProof_12 v' → ValuationCondition_18 O (E' ⊔ AlgebraicClosureCarrier⟮w i⟯ : IntermediateField AlgebraicClosureCarrier Ω) E' := by
      intro i E' hIndepIdentity_2 v' hv'
      have hpmImpl : ((χ i).map (aeval (S.eNNRealIdentity w)).toRingHom).Monic := (hmonImpl i).map _
      have hk : r i - 1 ≤ ((χ i).map (aeval (S.eNNRealIdentity w)).toRingHom).natDegree := (Nat.sub_le _ _).trans (hrle i)
      have hnz : ((((χ i).map (aeval (S.eNNRealIdentity w)).toRingHom).natDegree.descFactorial (r i - 1) : ℕ) : AlgebraicClosureCarrier) ≠ 0 := by
        have : ((χ i).map (aeval (S.eNNRealIdentity w)).toRingHom).natDegree.descFactorial (r i - 1) ≠ 0 := by
          rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
        exact_mod_cast this
      have hcast : ((((χ i).map (aeval (S.eNNRealIdentity w)).toRingHom).natDegree.descFactorial (r i - 1) : Ω))⁻¹ =
          algebraMap AlgebraicClosureCarrier Ω ((((χ i).map (aeval (S.eNNRealIdentity w)).toRingHom).natDegree.descFactorial (r i - 1) : AlgebraicClosureCarrier))⁻¹ := by
        simp
      refine valuationConditionIntermediate O E' v' hv' _ (polynomialNatDegree_4 Ω _ hpmImpl _ hk) ?_ ?_ ?_
      · intro n
        rw [Polynomial.coeff_C_mul, Polynomial.iterate_derivative_map, Polynomial.coeff_map]
        constructor
        · refine E'.mul_mem (E'.inv_mem (E'.natCast_mem _)) (hIndepIdentity_2 (hE ?_))
          exact aevalMemAdjoin_15 Ω (S.eNNRealIdentity w) _
        · refine O.mul_mem _ _ ?_ ?_
          · rw [hcast]; exact hO _
          · have := hmem (bind₁ S.F ((Polynomial.derivative^[r i - 1] (χ i)).coeff n))
            rw [hb] at this; exact this
      · rw [Polynomial.eval_mul, Polynomial.eval_C, hr0 i, mul_zero]
      · rw [Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (hr1 i), Polynomial.eval_mul, Polynomial.eval_C, map_mul, ← hH, hValuationBound i, mul_one, hcast]
        exact valuationEqOne_214 Ω O hO _ (inv_ne_zero hnz)
    refine valuationCondition_73 Ω O _ _ E ?_ (valuationConditionAdjoin Ω O E v hvImpl w hAevalGtElim_2 Finset.univ)
    intro a ha
    simpa [TwoLeIdealMvPolynomialTrdegData.detIdentity_2, Set.image_univ] using ha

theorem detIdentityLeValuationCondition (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) : ∃ c₀, ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (w : S.ι → Ω), S.subringInProof_3 w → w ≠ 0 →
    Hom (colLeSpan AlgebraicClosureCarrier w) → ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ c₀ ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation AlgebraicClosureCarrier Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.eNNRealIdentity w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField AlgebraicClosureCarrier Ω) (v : PlaceImpl AlgebraicClosureCarrier E),
        O.comap (algebraMap E Ω) = valuationSubringInProof_12 v → OverValuationCondition O w P → h ∉ P → S.detIdentity_2 (S.eNNRealIdentity w) ≤ E →
        ValuationCondition_18 O (E ⊔ S.detIdentity_2 w : IntermediateField AlgebraicClosureCarrier Ω) E := by
  have hχ : ∀ i : S.ι, ∃ χ : Polynomial (MvPolynomial S.ι AlgebraicClosureCarrier), χ.Monic ∧
      (∀ j, (bind₁ S.F (χ.coeff j)).IsHomogeneous (χ.natDegree - j)) ∧
      Polynomial.eval₂ (bind₁ S.F).toRingHom (X i) χ ∈ S.I := fun i => by
    obtain ⟨χ, hm, hI⟩ := monicMembership_4 S i
    exact monicMembership_3 S i χ hm hI
  choose χ hmonImpl hhom hI using hχ
  exact ⟨∑ i, (χ i).natDegree, fun Ω _ _ w hw _ _ => detIdentityLeValuationCondition_2 S χ hmonImpl hhom hI Ω w hw⟩

theorem intermediateFieldBound (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) : ∃ c₀, ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (w : S.ι → Ω), S.subringInProof_3 w → w ≠ 0 →
    Hom (colLeSpan AlgebraicClosureCarrier w) → ∃ (h : S.R) (e : ℕ) (N : Matrix S.ι S.ι S.R), e ≤ c₀ ∧ h.IsHomogeneous e ∧ aeval w h ≠ 0 ∧
      (∀ (D : Derivation AlgebraicClosureCarrier Ω Ω) (i), aeval w h * D (w i) = ∑ j, aeval w (N i j) * D (S.eNNRealIdentity w j)) ∧
      ∀ (O : ValuationSubring Ω) (P) (E : IntermediateField AlgebraicClosureCarrier Ω) (v : PlaceImpl AlgebraicClosureCarrier E),
        O.comap (algebraMap E Ω) = valuationSubringInProof_12 v → OverValuationCondition O w P → h ∉ P → S.detIdentity_2 (S.eNNRealIdentity w) ≤ E →
        ValuationCondition_18 O (E ⊔ S.detIdentity_2 w : IntermediateField AlgebraicClosureCarrier Ω) E := detIdentityLeValuationCondition S
end SubringAppAlgCoeMkData
end
end ValuationHeightToolkit
