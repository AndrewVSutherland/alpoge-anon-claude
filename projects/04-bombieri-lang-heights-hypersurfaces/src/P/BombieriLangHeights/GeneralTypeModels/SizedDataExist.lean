import P.BombieriLangHeights.GeneralTypeModels.BigDivisorial
import P.BombieriLangHeights.GeneralTypeModels.LinearEquivOfBijective

namespace Arithmetic.V.SchemeSetting

open MvPolynomial Module

def SizedDataExist : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProjVariety k) (n : ℕ), IsGeneralType k V.functionFieldInProof n →
    ∃ (θ : k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal) (m : ℕ) (T : Fin n → Fin (V.M + 1))
      (f : Fin (n + 1) → V.functionFieldInProof) (g₀ : ℕ), ∀ g, g₀ ≤ g →
      let w := encodeBound V θ hb
      let t := fun l => w (some (T l))
      IntermediateField.adjoin ℚ {θ} = ⊤ ∧ V.M + m ≤ g ∧ AlgebraicIndependent ℚ t ∧ (∀ o, EffectiveForm.AlgOfSize g t (w o)) ∧
        (∀ i, EffectiveForm.QuotOfSize g w (f i)) ∧ BigDivisorial k m t f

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

theorem sizedDataExist : SizedDataExist := by
  intro k _ _ V n hgt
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
  exact ⟨θ, b, hb, m, T, f, V.M + m + ∑ o, ga o + ∑ i, subInProof_11 i, fun g hg => ⟨hθ, by omega, hLogLePow_16.1,
    fun o => algOfSize_8 (by have := hAddBound_25 o; omega) (hga o),
    fun i => effectiveFormQuotOfSize (by have := hSumIdentity_20 i; omega) (hgf i), hf⟩⟩

end Arithmetic.V.SchemeSetting
