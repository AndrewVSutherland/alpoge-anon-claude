module
public import P.BombieriLangHeights.GeneralTypeModels.BigDivisorial
import P.BombieriLangHeights.GeneralTypeModels.LinearEquivOfBijective

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial Module

private theorem boundedDegree_15 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : EffectiveForm.Bounded g P) : EffectiveForm.Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem algOfSize_8 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : EffectiveForm.AlgOfSize g y x) : EffectiveForm.AlgOfSize g' y x := by
  obtain ⟨H, hH, hB, he⟩ := hx
  exact ⟨H, hH, boundedDegree_15 h hB, he⟩

private theorem effectiveFormQuotOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : EffectiveForm.QuotOfSize g w x) : EffectiveForm.QuotOfSize g' w x := by
  obtain ⟨a, c, ha, hc, hNeInProof, he⟩ := hx
  exact ⟨a, c, boundedDegree_15 h ha, boundedDegree_15 h hc, hNeInProof, he⟩

private theorem boundedDegreeEqAeval {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, EffectiveForm.Bounded g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, le_self_add, ?_⟩
  exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self).le

private theorem gBound_4 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : EffectiveForm.Bounded g P) {d : σ →₀ ℕ} (hd : d ∈ P.support) (i : σ) : d i ≤ g := by
  refine le_trans ?_ ((MvPolynomial.le_totalDegree hd).trans hP.1)
  exact Finsupp.le_degree i d

private theorem coeffLePow_5 {σ : Type} {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : EffectiveForm.Bounded g H) (d : σ →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hd).trans hH.2
  · rw [MvPolynomial.notMem_support_iff.mp hd]
    simp

private theorem mvPolynomialEffectiveForm {σ : Type} [Finite σ] (g : ℕ) :
    {H : MvPolynomial σ ℤ | EffectiveForm.Bounded g H}.Finite := by
  classical
  have := Fintype.ofFinite σ
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  let e : (σ → Fin (g + 1)) → σ →₀ ℕ := fun m => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (e m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | EffectiveForm.Bounded g H},
      ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (e m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast coeffLePow_5 hH (e m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | EffectiveForm.Bounded g H} := by
    intro H hH H' hHImpl h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : e (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [e]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, EffectiveForm.Bounded g P → P.coeff d = 0 := by
        intro P hP
        apply MvPolynomial.notMem_support_iff.mp
        intro hmem
        have := gBound_4 hP hmem i
        omega
      rw [zero H hH, zero H' hHImpl]
  exact Set.Finite.of_finite_image (T.finite_toSet.subset (Set.image_subset_iff.mpr maps)) inj

private theorem coordNeZero_2 {k : Type} [Field k] (V : ProjVariety k) {j : Fin (V.M + 1)}
    (hj : X j ∉ V.ideal) : V.coordImpl j ≠ 0 := by
  rw [ProjVariety.coordImpl, Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact hj

private theorem intermediateFieldEqTop_21 {k : Type} [Field k] (V : ProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin k (Set.range fun i => encodeBound V θ hb (some i)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  set L := IntermediateField.adjoin k (Set.range fun i => encodeBound V θ hb (some i))
  have hS : V.functionFieldInProof ≤ L.map V.functionFieldInProof.val := by
    change IntermediateField.adjoin k {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coordImpl i / V.coordImpl j} ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, hj, rfl⟩
    have h1 : encodeBound V θ hb (some i) ∈ L := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have h2 : encodeBound V θ hb (some j) ∈ L := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    refine ⟨encodeBound V θ hb (some i) / encodeBound V θ hb (some j), L.div_mem h1 h2, ?_⟩
    have hb0Impl := coordNeZero_2 V hb
    have hj0 := coordNeZero_2 V hj
    simp only [map_div₀]
    change (V.coordImpl i / V.coordImpl b) / (V.coordImpl j / V.coordImpl b) = V.coordImpl i / V.coordImpl j
    field_simp
  obtain ⟨z, hz, hzy⟩ := hS y.2
  rwa [show z = y from Subtype.ext hzy] at hz

private theorem isTranscendenceBasisGtEncodeBound {k : Type} [Field k] (V : ProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ} (hn : HasTrdeg k V.functionFieldInProof n) :
    ∃ T : Fin n → Fin (V.M + 1),
      IsTranscendenceBasis k fun l => encodeBound V θ hb (some (T l)) := by
  obtain ⟨s, hs⟩ := hn
  set r : Fin (V.M + 1) → V.functionFieldInProof := fun i => encodeBound V θ hb (some i)
  have hadj := intermediateFieldEqTop_21 V θ hb
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range r)) V.functionFieldInProof :=
    ⟨fun x => by
      have hx : x ∈ IntermediateField.adjoin k (Set.range r) := by
        rw [hadj]; exact IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range r))⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) V.functionFieldInProof :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg
  have : FaithfulSMul k V.functionFieldInProof :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  obtain ⟨u, valueNeZero_14, hu⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  have hcard : Cardinal.mk u = Cardinal.mk (Fin n) := hu.cardinalMk_eq hs
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  have hmem : ∀ l, ∃ i, r i = (e.symm l : V.functionFieldInProof) := fun l => valueNeZero_14 (e.symm l).2
  choose T hT using hmem
  refine ⟨T, ?_⟩
  have heq : (fun l => encodeBound V θ hb (some (T l))) =
      (Subtype.val : u → V.functionFieldInProof) ∘ e.symm :=
    funext fun l => hT l
  rw [heq]
  exact (isTranscendenceBasis_equiv e.symm).mpr hu

private theorem algebraMapMemT {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] {θ : k} (h : IntermediateField.adjoin ℚ {θ} = ⊤)
    (T : Subalgebra ℚ K) (hθ : algebraMap k K θ ∈ T) (a : k) : algebraMap k K a ∈ T := by
  have ha : a ∈ Algebra.adjoin ℚ {θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral θ).isAlgebraic, h]
    exact IntermediateField.mem_top
  have hm : algebraMap k K a ∈ (Algebra.adjoin ℚ {θ}).map (algebraMap k K).toRatAlgHom :=
    ⟨a, ha, rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton] at hm
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hθ) hm

private theorem intermediateFieldEqTop_15 {k : Type} [Field k] [NumberField k] (V : ProjVariety k) {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    IntermediateField.adjoin ℚ (Set.range (encodeBound V θ hb)) = ⊤ := by
  set L := IntermediateField.adjoin ℚ (Set.range (encodeBound V θ hb))
  have hIsIntegralIdentity_4 : algebraMap k V.functionFieldInProof θ ∈ L.toSubalgebra :=
    IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hk : ∀ a : k, algebraMap k V.functionFieldInProof a ∈ L := fun a =>
    algebraMapMemT hθ L.toSubalgebra hIsIntegralIdentity_4 a
  let L' : IntermediateField k V.functionFieldInProof := L.toSubfield.toIntermediateField hk
  have hle : IntermediateField.adjoin k (Set.range fun i => encodeBound V θ hb (some i)) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩ : encodeBound V θ hb (some i) ∈ L)
  rw [intermediateFieldEqTop_21] at hle
  rw [eq_top_iff]
  intro y _
  exact hle (IntermediateField.mem_top (x := y))

private theorem idealIffAeval_2 {k : Type} [Field k] (V : ProjVariety k)
    (Q : MvPolynomial (Fin (V.M + 1)) k) : Q ∈ V.ideal ↔ aeval V.coordImpl Q = 0 := by
  have h : aeval V.coordImpl Q = algebraMap _ V.FracFieldInProof (Ideal.Quotient.mk V.ideal Q) := by
    let φ : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.FracFieldInProof :=
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracFieldInProof).comp
        (Ideal.Quotient.mkₐ k V.ideal)
    have h1 : φ (aeval X Q) = aeval (fun i => φ (X i)) Q := by
      rw [MvPolynomial.comp_aeval_apply]
    rw [aeval_X_left_apply] at h1
    exact h1.symm
  rw [h, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem existsQuotOfSize {K τ : Type} [Field K] [CharZero K] (w : τ → K)
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (y : K) : ∃ g, EffectiveForm.QuotOfSize g w y := by
  let S : IntermediateField ℚ K :=
    { carrier := {y | ∃ a c : MvPolynomial τ ℤ, aeval w c ≠ 0 ∧ aeval w c * y = aeval w a}
      mul_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * a', c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_mul, map_mul, ← hx, ← hz]
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x z ⟨a, c, hc, hx⟩ ⟨a', c', hc', hz⟩
        refine ⟨a * c' + a' * c, c * c', by rw [map_mul]; exact mul_ne_zero hc hc', ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hz]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      algebraMap_mem' := by
        intro q
        have hd : (q.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        refine ⟨C q.num, C (q.den : ℤ), by simp [hd], ?_⟩
        rw [eq_ratCast, Rat.cast_def]
        have hC : aeval w (C (q.den : ℤ)) = (q.den : K) := by simp
        have hN : aeval w (C q.num) = (q.num : K) := by simp
        rw [hC, hN]
        field_simp
      inv_mem' := by
        rintro x ⟨a, c, hc, hx⟩
        by_cases h0 : x = 0
        · exact ⟨0, 1, by simp, by simp [h0]⟩
        · refine ⟨c, a, ?_, ?_⟩
          · rw [← hx]; exact mul_ne_zero hc h0
          · rw [← hx]; field_simp }
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩
      exact ⟨X i, 1, by simp, by simp⟩)
  rw [hw] at hle
  obtain ⟨a, c, hc, hy⟩ := hle (IntermediateField.mem_top (x := y))
  obtain ⟨ga, hga⟩ := boundedDegreeEqAeval a
  obtain ⟨gc, hgcImpl⟩ := boundedDegreeEqAeval c
  exact ⟨ga + gc, a, c, boundedDegree_15 (Nat.le_add_right _ _) hga,
    boundedDegree_15 (Nat.le_add_left _ _) hgcImpl, hc, hy⟩

private theorem existsArithmeticEffectiveForm {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, EffectiveForm.AlgOfSize g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, htrImpl⟩
    exact htrImpl (ht.isAlgebraic.isAlgebraic _)
  have hZImpl : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hZImpl
  push Not at hZImpl
  obtain ⟨H, hH, hH0⟩ := hZImpl
  obtain ⟨g, hg⟩ := boundedDegreeEqAeval H
  exact ⟨g, H, hH0, hg, hH⟩

private theorem letIMvPolynomial_3 (K : Type) [Field K] [CharZero K] {n : ℕ}
    (T : Fin n → K) (hT : IsTranscendenceBasis ℚ T) :
    letI : Algebra (MvPolynomial (Fin n) ℚ) K :=
      (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
    Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  refine ⟨fun x => ?_⟩
  have hS := hT.isAlgebraic
  rw [Algebra.adjoin_range_eq_range_aeval] at hS
  obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
  have hsurj : Function.Surjective (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict :=
    AlgHom.rangeRestrict_surjective _
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => hsurj (p.coeff k))
  refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
  have hcomp : (algebraMap (aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).range K).comp
      ((aeval T : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).rangeRestrict : MvPolynomial (Fin n) ℚ →+* _) =
      algebraMap (MvPolynomial (Fin n) ℚ) K := rfl
  rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
  erw [hq]
  rw [← Polynomial.aeval_def, hpx]

private theorem exists_commuting_dual_derivations (K : Type) [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) : ∃ aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K),
      (Matrix.of fun i j => aevalEqPolynomial j (t i)) = 1 := by
  let _ : Algebra (MvPolynomial (Fin n) ℚ) K :=
    (aeval t : MvPolynomial (Fin n) ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  have hmapImpl : ∀ p, algebraMap (MvPolynomial (Fin n) ℚ) K p = aeval t p := fun _ => rfl
  have _ : IsScalarTower ℚ (MvPolynomial (Fin n) ℚ) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hmapImpl, MvPolynomial.algebraMap_eq, aeval_C]
  have _ : FaithfulSMul (MvPolynomial (Fin n) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ht.1
  have _ : Algebra.IsAlgebraic (MvPolynomial (Fin n) ℚ) K :=
    letIMvPolynomial_3 K t ht
  let _ : Algebra (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : IsScalarTower (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial (Fin n) ℚ) K
  have _ : CharZero (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) ℚ)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.IsAlgebraic.extendScalars
      (IsFractionRing.injective (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)))
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) ℚ))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) ℚ)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial (Fin n) ℚ) K :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) K
  let hbc := KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin n) ℚ) K
  let b := hbc.basis (KaehlerDifferential.mvPolynomialBasis ℚ (Fin n))
  have hPowEqLtTwoPowSelf : ∀ i, KaehlerDifferential.mvPolynomialBasis ℚ (Fin n) i =
      KaehlerDifferential.D ℚ (MvPolynomial (Fin n) ℚ) (X i) := fun i =>
    Basis.apply_eq_iff.2 (KaehlerDifferential.mvPolynomialBasis_repr_D_X ℚ (Fin n) i)
  have hb : ∀ i, b i = KaehlerDifferential.D ℚ K (t i) := by
    intro i
    rw [IsBaseChange.basis_apply, hPowEqLtTwoPowSelf, KaehlerDifferential.map_D, hmapImpl, aeval_X]
  refine ⟨b.dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ K), ?_⟩
  ext i j
  rw [Matrix.of_apply, Basis.map_apply, KaehlerDifferential.linearMapEquivDerivation_apply_apply,
    ← hb, Basis.dualBasis_apply_self, Matrix.one_apply]

private theorem existsBigDivisorial {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] {n m : ℕ} (t : Fin n → K) (ht : IsTranscendenceBasis ℚ t)
    (ω : Fin (n + 1) → PluriForm k K n m) (hω : IndependentRatios k n m ω)
    (hreg : ∀ i (O : ValuationSubring K), IsDivisorial k n O →
      IsRegularOn k n m (O : Set K) (ω i)) :
    ∃ f : Fin (n + 1) → K, BigDivisorial k m t f := by
  obtain ⟨aevalEqPolynomial, hderImpl⟩ := exists_commuting_dual_derivations K t ht
  obtain ⟨ev, hinj, logHeightLeFinrank⟩ := linearEquivOfBijective k K n m aevalEqPolynomial
  have hε : ev (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m) = 1 := by
    rw [logHeightLeFinrank (fun _ => t), hderImpl]
    simp
  refine ⟨fun i => ev (ω i), ?_⟩
  have hScIdentity_4 : (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)) = ω :=
    funext fun i => hinj (by rw [map_smul, hε, smul_eq_mul, mul_one])
  change IndependentRatios k n m (fun i => ev (ω i) •
      (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)) ∧ _
  rw [hScIdentity_4]
  exact ⟨hω, hreg⟩

private theorem evalDistinct_8 {k : Type} [Field k] {M n : ℕ} (b : Fin (M + 1))
    (T : Fin n → Fin (M + 1)) (H : MvPolynomial (Fin n) k) :
    ∃ (Q : MvPolynomial (Fin (M + 1)) k) (D : ℕ), Q.IsHomogeneous D ∧
      ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (M + 1) → L), x b ≠ 0 →
        aeval x Q = x b ^ D * aeval (fun l => x (T l) / x b) H := by
  classical
  refine ⟨∑ a ∈ H.support, C (H.coeff a) * X b ^ (H.totalDegree - a.degree) *
    ∏ l, X (T l) ^ (a l), H.totalDegree, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro a ha
    have hdegImpl : a.degree ≤ H.totalDegree := le_totalDegree ha
    have h1 : (C (H.coeff a) * X b ^ (H.totalDegree - a.degree) :
        MvPolynomial (Fin (M + 1)) k).IsHomogeneous (0 + (H.totalDegree - a.degree)) :=
      (isHomogeneous_C _ _).mul (isHomogeneous_X_pow _ _)
    have h2 : (∏ l, X (T l) ^ (a l) : MvPolynomial (Fin (M + 1)) k).IsHomogeneous
        (∑ l, a l) := IsHomogeneous.prod _ _ _ fun l _ => isHomogeneous_X_pow _ _
    convert h1.mul h2 using 1
    rw [Finsupp.degree_eq_sum] at hdegImpl ⊢
    omega
  · intro L _ _ x hx
    have hH : aeval (fun l => x (T l) / x b) H =
        ∑ a ∈ H.support, aeval (fun l => x (T l) / x b) (monomial a (H.coeff a)) := by
      conv_lhs => rw [H.as_sum]
      rw [map_sum]
    rw [hH]
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, map_prod, aeval_monomial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hdegImpl : a.degree ≤ H.totalDegree := le_totalDegree ha
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rw [Finsupp.degree_eq_sum] at hdegImpl
    have hsplit : x b ^ H.totalDegree = x b ^ (H.totalDegree - ∑ l, a l) * x b ^ (∑ l, a l) := by
      rw [← pow_add, Nat.sub_add_cancel hdegImpl]
    rw [hsplit, Finsupp.degree_eq_sum]
    field_simp

private theorem heightLeFinrank_6 {F : Type} [Field F] [NumberField F] {M : ℕ}
    (x : Fin (M + 1) → F) (i b : Fin (M + 1)) :
    Height.logHeight₁ (x i / x b) ≤ Height.logHeight x := by
  rw [Height.logHeight₁_div_eq_logHeight]
  have h : ![x i, x b] = x ∘ ![i, b] := by
    ext j
    fin_cases j <;> rfl
  rw [h]
  exact Height.logHeight_comp_le _ _

private theorem mvPolynomialToFinset {k : Type} [Field k] [NumberField k] (V : ProjVariety k)
    (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {n : ℕ} (hn : 0 < n)
    (T : Fin n → Fin (V.M + 1)) (hT : AlgebraicIndependent k fun l => encodeBound V θ hb (some (T l)))
    (F : Type) [Field F] [NumberField F] [Algebra k F] (E : ℕ) (C : ℝ)
    (h : ∀ x : Fin (V.M + 1) → F, V.IsPointInProof x → x b ≠ 0 →
      EffectiveForm.Exceptional E (fun l => x (T l) / x b) ∨ Height.logHeight x ≤ C) :
    V.MvPolynomialIsHomogeneousCondition_27 F := by
  classical
  let l₀ : Fin n := ⟨0, hn⟩
  let S : Finset (MvPolynomial (Fin n) ℤ) := (mvPolynomialEffectiveForm E).toFinset.filter (· ≠ 0)
  let U : Finset F := (NumberField.finite_setOfPred_logHeight₁_le F C).toFinset
  have hint : ∀ u : F, IsIntegral k u := fun u =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) u).tower_top
  let p : Polynomial k := ∏ u ∈ U, minpoly k u
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ => minpoly.ne_zero (hint u)
  have hpU : ∀ u ∈ U, Polynomial.aeval u p = 0 := fun u hu => by
    simp only [p, map_prod]
    exact Finset.prod_eq_zero hu (minpoly.aeval k u)
  let DenEqvCondition : MvPolynomial (Fin n) k := Polynomial.aeval (X l₀ : MvPolynomial (Fin n) k) p *
    ∏ H ∈ S, MvPolynomial.map (algebraMap ℤ k) H
  have hLinearMapEqInfEqRight : ∀ (L : Type) [Field L] [Algebra k L] (y : Fin n → L), aeval y DenEqvCondition =
      Polynomial.aeval (y l₀) p * ∏ H ∈ S, aeval y (MvPolynomial.map (algebraMap ℤ k) H) :=
      fun L _ _ y => by
    simp only [DenEqvCondition, map_mul, map_prod]
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  obtain ⟨Q, D, hQ, logHeightLeFinrank⟩ := evalDistinct_8 b T DenEqvCondition
  refine ⟨X b * Q, D + 1, ?_, ?_, ?_⟩
  · have := (isHomogeneous_X k b).mul hQ
    rwa [Nat.add_comm 1 D] at this
  · have hcb : V.coordImpl b ≠ 0 := fun h0 => hb ((idealIffAeval_2 V (X b)).2
      (by rw [aeval_X]; exact h0))
    rw [idealIffAeval_2, map_mul, aeval_X, logHeightLeFinrank V.FracFieldInProof V.coordImpl hcb, hLinearMapEqInfEqRight]
    have hind : AlgebraicIndependent k fun l => V.coordImpl (T l) / V.coordImpl b :=
      hT.map' (f := V.functionFieldInProof.val) Subtype.val_injective
    refine mul_ne_zero hcb (mul_ne_zero (pow_ne_zero _ hcb) (mul_ne_zero ?_ ?_))
    · exact fun h0 => hp0 (transcendental_iff.1 (hind.transcendental l₀) p h0)
    · refine Finset.prod_ne_zero_iff.mpr fun H hH h0 => ?_
      refine (Finset.mem_filter.1 hH).2
        (MvPolynomial.map_injective _ (algebraMap ℤ k).injective_int ?_)
      rw [algebraicIndependent_iff.1 hind _ h0, map_zero]
  · intro x hx
    by_cases hxb : x b = 0
    · simp [hxb]
    rw [map_mul, aeval_X, logHeightLeFinrank F x hxb, hLinearMapEqInfEqRight]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    rcases h x hx hxb with ⟨H, hH0, independentInProof_2, hHe⟩ | hC
    · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := H) ?_ ?_)
      · exact Finset.mem_filter.2 ⟨(mvPolynomialEffectiveForm E).mem_toFinset.2 independentInProof_2, hH0⟩
      · rw [MvPolynomial.aeval_map_algebraMap]
        exact hHe
    · refine mul_eq_zero_of_left (hpU _ ?_) _
      exact (NumberField.finite_setOfPred_logHeight₁_le F C).mem_toFinset.2
        ((heightLeFinrank_6 x (T l₀) b).trans hC)

theorem relevantExistsPrimitiveElement : ArithmeticSchemeSettingCondition_25 := by
  intro G hG k _ _ V n hn hgt F _ _ _
  obtain ⟨argumentInProof, m, ω, hω, hreg⟩ := hgt
  obtain ⟨b, hb⟩ := V.relevant
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  obtain ⟨T, hT⟩ := isTranscendenceBasisGtEncodeBound V θ hb argumentInProof
  have : IsScalarTower ℚ k V.functionFieldInProof :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hLogLePow_16 : IsTranscendenceBasis ℚ fun l => encodeBound V θ hb (some (T l)) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hT
  obtain ⟨f, hf⟩ := existsBigDivisorial _ hLogLePow_16 ω hω hreg
  have hgen := intermediateFieldEqTop_15 V hθ hb
  choose ga hga using fun o => existsArithmeticEffectiveForm _ hLogLePow_16 (encodeBound V θ hb o)
  choose subInProof_11 hgf using fun i => existsQuotOfSize (encodeBound V θ hb) hgen (f i)
  have hAddBound_25 : ∀ o, ga o ≤ ∑ o, ga o := fun o =>
    Finset.single_le_sum (f := ga) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  have hSumIdentity_20 : ∀ i, subInProof_11 i ≤ ∑ i, subInProof_11 i := fun i =>
    Finset.single_le_sum (f := subInProof_11) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set g := V.M + m + ∑ o, ga o + ∑ i, subInProof_11 i with hg
  have key := hG g k θ V b hb n m T f hθ (by omega) hLogLePow_16.1
    (fun o => algOfSize_8 (by have := hAddBound_25 o; omega) (hga o))
    (fun i => effectiveFormQuotOfSize (by have := hSumIdentity_20 i; omega) (hgf i)) hf F
  refine mvPolynomialToFinset V θ hb hn T hT.1 F (G g)
    (G (g + finrank ℚ F) * (1 + Real.log |(NumberField.discr F : ℝ)|) * finrank ℚ F)
    fun x hx hxb => ?_
  rcases key x hx hxb with h | h
  · exact Or.inl h
  · right
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rwa [div_le_iff₀ hd] at h

end Arithmetic.V.SchemeSetting
