module
public import P.ThetaIntegralModels.GenericSmoothness.AdjoinRootMaximalIdeal
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ}

abbrev GenRootAlgebraMapWeightedData.subalgebraInProof_101 (P : GenRootAlgebraMapWeightedData g M) : Subalgebra ℤ P.adjoinRootMaximalIdeal :=
  Algebra.adjoin ℤ {Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inr P.root))}

private theorem isDomainFaithfulSMulEquiv {A L L' : Type} [CommRing A] [Countable A] [Field L] [Field L']
    [IsAlgClosed L] [IsAlgClosed L'] [iL : Algebra A L] [isAlgClosedFaithfulSMul : Algebra A L'] [fL : FaithfulSMul A L]
    [fL' : FaithfulSMul A L'] (hL : Cardinal.aleph0 < Cardinal.mk L) (hCardinalIdentity_2 : Cardinal.mk L = Cardinal.mk L') :
    Nonempty (L ≃ₐ[A] L') := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A L).isDomain _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A L'
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (Cardinal.mk_le_aleph0 (α := A)) hL
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    (Cardinal.mk_le_aleph0 (α := A)) (hCardinalIdentity_2 ▸ hL)
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (h1.symm.trans (hCardinalIdentity_2.trans h2))
  let E : Algebra.adjoin A (Set.range ((↑) : s → L)) ≃ₐ[A] Algebra.adjoin A (Set.range ((↑) : t → L')) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv A e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L' E.toRingEquiv) fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L' E.toRingEquiv (algebraMap A _ a)
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
  exact h

private theorem isDomainInProof_21 {R B C C' : Type*} [CommRing R] [CommRing B] [CommRing C]
    [CommRing C'] [Algebra R B] [iC : Algebra R C] [fractionRing_15 : Algebra R C'] (e : C ≃ₐ[R] C')
    [IsDomain (C' ⊗[R] B)] : IsDomain (C ⊗[R] B) :=
  (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain _

private theorem mvPolynomialEqAlgebraMap {ι : Type*} (s : Finset ι) (v : ι → FractionRingSubalgebraOpensCarrier g)
    (hvImpl : ∀ i, v i ∈ subfieldInProof_29 g M) :
    ∃ d ∈ subalgebraInProof_38 g M, d ≠ 0 ∧ ∀ i ∈ s, d * v i ∈ subalgebraInProof_38 g M := by
  classical
  have hclImpl : ∀ y ∈ Subring.closure (subalgebraInProof_38 g M : Set (FractionRingSubalgebraOpensCarrier g)), y ∈ subalgebraInProof_38 g M :=
    fun y hy => (Subring.closure_le (t := (subalgebraInProof_38 g M).toSubring)).2 (fun x hx => hx) hy
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, hd0Impl, hds⟩ := ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (hvImpl a)
    by_cases hz0Impl : z = 0
    · refine ⟨d, hd, hd0Impl, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, hz0Impl, div_zero, mul_zero]; exact zero_mem _
      · exact hds i hi
    · refine ⟨d * z, mul_mem hd (hclImpl z hz), mul_ne_zero hd0Impl hz0Impl, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ hz0Impl]; exact mul_mem hd (hclImpl y hy)
      · rw [mul_comm d z, mul_assoc]; exact mul_mem (hclImpl z hz) (hds i hi)

private theorem linearIndependentInProof_51 (logHeightLeNum : SubalgebraOpensLinearIndependent g M) {ι : Type} (v : ι → FractionRingSubalgebraOpensCarrier g)
    (hvImpl : ∀ i, v i ∈ subfieldInProof_29 g M)
    (hli : LinearIndependent (IntermediateField.adjoin ℚ {expInProof_7 M}) v) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨d, -, hd0Impl, hds⟩ := mvPolynomialEqAlgebraMap s v hvImpl
  have hF : ∀ i : s, ∃ F ∈ subalgebraSubalgebraOpens g M, algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) F = d * v i :=
    fun i => Subalgebra.mem_map.1 (hds i i.2)
  choose F monicInProof_34 hFeqImpl using hF
  have hsum : ∀ (t : Finset s) (c : s → ℂ),
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (∑ i ∈ t, c i • F i) = d * ∑ i ∈ t, c i • v i := by
    intro t c
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g), hFeqImpl,
      Algebra.smul_def]
    ring
  have hK : LinearIndependent (IntermediateField.adjoin ℚ {expInProof_7 M}) F := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have h1 := hsum t (fun j => (c j : ℂ))
    rw [show ∑ j ∈ t, (c j : ℂ) • F j = ∑ j ∈ t, c j • F j from rfl, hc, map_zero] at h1
    have h2 : ∑ j ∈ t, c j • (v ∘ Subtype.val) j = 0 :=
      (mul_eq_zero.1 h1.symm).resolve_left hd0Impl
    exact linearIndependent_iff'.1 (hli.comp Subtype.val Subtype.val_injective) t c h2 i hi
  have hC := logHeightLeNum s F monicInProof_34 hK
  rw [linearIndependent_iff'] at hC ⊢
  intro t c hc i hi
  refine hC t c ?_ i hi
  apply IsFractionRing.injective (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)
  rw [hsum, map_zero]
  simp only [Function.comp_apply] at hc
  rw [hc, mul_zero]


private theorem letIInProof_49 {A S H : Type} [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Field H] [Algebra ℂ H] (ψ : A →+* ℂ) (injectiveInProof_268 : Function.Injective ψ) (ev : S →+* H)
    (logHeightLeFinrank : Function.Injective ev) (hψ : ∀ a, algebraMap ℂ H (ψ a) = ev (algebraMap A S a))
    (F : Subfield H) (hF : ∀ x, ev x ∈ F) (K' : IntermediateField ℚ ℂ)
    (hK' : ∀ c ∈ K', ∃ k : FractionRing A, IsFractionRing.lift injectiveInProof_268 k = c)
    (hkeyImpl : ∀ {ι : Type} (v : ι → H), (∀ i, v i ∈ F) → LinearIndependent K' v → LinearIndependent ℂ v) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[A] S) := by
  let := ψ.toAlgebra
  let j := algebraMap ℂ H
  let : Algebra (FractionRing A) ℂ := (IsFractionRing.lift injectiveInProof_268).toAlgebra
  have : IsScalarTower A (FractionRing A) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap injectiveInProof_268 a).symm
  let : Algebra (FractionRing A) H := (j.comp (algebraMap (FractionRing A) ℂ)).toAlgebra
  have : IsScalarTower (FractionRing A) ℂ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra A H := (j.comp ψ).toAlgebra
  have : IsScalarTower A (FractionRing A) H := IsScalarTower.of_algebraMap_eq fun a => by
    change j (ψ a) = j (IsFractionRing.lift injectiveInProof_268 (algebraMap A (FractionRing A) a))
    rw [IsFractionRing.lift_algebraMap]
  let mvPowerSeriesCoeff : S →ₐ[A] H := { ev with commutes' := fun a => (hψ a).symm }
  let β : FractionRing A ⊗[A] S →ₐ[FractionRing A] H :=
    Algebra.TensorProduct.lift (Algebra.ofId (FractionRing A) H) mvPowerSeriesCoeff fun _ _ => Commute.all _ _
  have hβ : ∀ k x, β (k ⊗ₜ x) = j (IsFractionRing.lift injectiveInProof_268 k) * ev x := fun k x =>
    Algebra.TensorProduct.lift_tmul _ _ _ k x
  have homogeneousComponentMemMove : ∀ (c : A) (x : S),
      algebraMap A (FractionRing A) c • ((1 : FractionRing A) ⊗ₜ[A] x) = 1 ⊗ₜ (c • x) := by
    intro c x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hden : ∀ z : FractionRing A ⊗[A] S, ∃ b : A, b ≠ 0 ∧
      ∃ x : S, algebraMap A (FractionRing A) b • z = 1 ⊗ₜ x := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) k
      refine ⟨b, nonZeroDivisors.coe_ne_zero b, a • x, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hab, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add z w hz hw =>
      obtain ⟨b, hb, x, hx⟩ := hz
      obtain ⟨b', hb', x', hx'⟩ := hw
      refine ⟨b * b', mul_ne_zero hb hb', b' • x + b • x', ?_⟩
      have e1 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • z =
          1 ⊗ₜ (b' • x) := by rw [mul_comm, mul_smul, hx, homogeneousComponentMemMove]
      have e2 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • w =
          1 ⊗ₜ (b • x') := by rw [mul_smul, hx', homogeneousComponentMemMove]
      rw [map_mul, smul_add, e1, e2, TensorProduct.tmul_add]
  have hTrueIdentity : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb, x, hx⟩ := hden z
    have h1 : β (1 ⊗ₜ x) = 0 := by rw [← hx, map_smul, hz, smul_zero]
    rw [hβ, map_one, map_one, one_mul, ← map_zero ev] at h1
    rw [logHeightLeFinrank h1, TensorProduct.tmul_zero] at hx
    have hb' : algebraMap A (FractionRing A) b ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hb
    exact (smul_eq_zero.1 hx).resolve_left hb'
  have hByIdentity_28 : ∀ z, β z ∈ F := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      rw [hβ]
      refine mul_mem ?_ (hF x)
      obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      rw [IsFractionRing.lift_mk', map_div₀, hψ, hψ]
      exact div_mem (hF _) (hF _)
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  let b := Module.Basis.ofVectorSpace (FractionRing A) (FractionRing A ⊗[A] S)
  have hLinearIndependentIdentity_6 : LinearIndependent (FractionRing A) fun i => β (b i) :=
    b.linearIndependent.map' β.toLinearMap (LinearMap.ker_eq_bot.2 hTrueIdentity)
  have linearIndependentInProof_54 : LinearIndependent K' fun i => β (b i) := by
    rw [linearIndependent_iff'] at hLinearIndependentIdentity_6 ⊢
    intro t c hc i hi
    choose k hk using fun i => hK' (c i) (c i).2
    have h := hLinearIndependentIdentity_6 t k (by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change j (IsFractionRing.lift injectiveInProof_268 (k i)) * _ = (c i : ℂ) • β (b i)
      rw [Algebra.smul_def, hk])
    have := hk i
    rw [h i hi, map_zero] at this
    exact Subtype.ext this.symm
  have hli := hkeyImpl _ (fun i => hByIdentity_28 (b i)) linearIndependentInProof_54
  let L := AlgHom.liftEquiv (FractionRing A) ℂ (FractionRing A ⊗[A] S) H β
  have hL : Function.Injective L := by
    classical
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hz ⊢
    have hc : c = 0 := by
      apply linearIndependent_iff.1 hli
      rw [Finsupp.linearCombination_apply, ← hz, map_finsuppSum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [AlgHom.liftEquiv_tmul]
    simp [hc]
  have : IsDomain (ℂ ⊗[FractionRing A] (FractionRing A ⊗[A] S)) := Function.Injective.isDomain L hL
  exact (Algebra.TensorProduct.cancelBaseChange A (FractionRing A) (FractionRing A) ℂ S).symm.toMulEquiv.isDomain _

namespace GenRootAlgebraMapWeightedData

variable (P : GenRootAlgebraMapWeightedData g M)

private abbrev idealKerLiftAlg : P.adjoinRootMaximalIdeal →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g :=
  Ideal.kerLiftAlg (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g)

private theorem injectiveInProof_192 : Function.Injective P.idealKerLiftAlg :=
  Ideal.kerLiftAlg_injective _

private theorem idealEqAeval_4 (G : MvPolynomial P.CardCarrier ℤ) :
    P.idealKerLiftAlg (Ideal.Quotient.mk P.idealIdentity_3 G) = aeval P.cardCarrier G :=
  Ideal.kerLiftAlg_mk _ _

private theorem idealQuotientMem (x : P.adjoinRootMaximalIdeal) : P.idealKerLiftAlg x ∈ subfieldInProof_29 g M := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [idealEqAeval_4]
  induction G using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    refine mul_mem hp ?_
    rcases v with a | y
    · exact subalgebraSubsetSubfield g M
        (Subalgebra.mem_map.2 ⟨_, expMembership_3 M a, rfl⟩)
    · exact P.hGenMembership y

instance : P.idealIdentity_3.IsPrime := RingHom.ker_isPrime (aeval P.cardCarrier : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] FractionRingSubalgebraOpensCarrier g)

private def subalgebraInProof_245 : P.subalgebraInProof_101 := ⟨Ideal.Quotient.mk P.idealIdentity_3 (X (Sum.inr P.root)), Algebra.subset_adjoin rfl⟩

private theorem subalgebraEqAlgebraMap_3 : P.idealKerLiftAlg (P.subalgebraInProof_245 : P.adjoinRootMaximalIdeal) = algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M) := by
  rw [subalgebraInProof_245, idealEqAeval_4, aeval_X]
  exact P.generalPosition

private theorem powEqOne_52 : ∃ N : ℕ, 0 < N ∧ expInProof_7 M ^ N = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, by simp [expInProof_7]⟩
  · refine ⟨8 * M ^ 2, by positivity, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)).pow_eq_one
    rw [expInProof_7]
    push_cast at h
    exact h

private theorem isIntegralSubalgebra : IsIntegral ℤ (P.subalgebraInProof_245 : P.adjoinRootMaximalIdeal) := by
  obtain ⟨N, hN, hζ⟩ := powEqOne_52 (M := M)
  have h : (P.subalgebraInProof_245 : P.adjoinRootMaximalIdeal) ^ N = 1 :=
    P.injectiveInProof_192 (by rw [map_pow, subalgebraEqAlgebraMap_3, ← map_pow, hζ, map_one, map_one])
  refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [h]

private theorem isIntegralSubalgebra_3 : Algebra.IsIntegral ℤ P.subalgebraInProof_101 :=
  Algebra.IsIntegral.adjoin fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact P.isIntegralSubalgebra

private theorem injectiveInProof_210 (φ : P.subalgebraInProof_101 →+* ℂ) : Function.Injective φ := by
  have := P.isIntegralSubalgebra_3
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨r, hr, c, hc⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha0)
  apply hr
  have h := congrArg φ hc
  rw [map_mul, ha, zero_mul, eq_intCast, map_intCast] at h
  exact_mod_cast h

private theorem algebraMapIdentity_585 : ∃ ψ : P.subalgebraInProof_101 →+* ℂ,
    ∀ a, algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (ψ a) = P.idealKerLiftAlg (a : P.adjoinRootMaximalIdeal) := by
  let j := algebraMap ℂ (FractionRingSubalgebraOpensCarrier g)
  have hj : Function.Injective j := j.injective
  have hmem : ∀ a : P.subalgebraInProof_101, P.idealKerLiftAlg (a : P.adjoinRootMaximalIdeal) ∈ j.range := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨expInProof_7 M, (P.subalgebraEqAlgebraMap_3).symm⟩
    | algebraMap n => exact ⟨n, by simp⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hj)
  refine ⟨e.symm.toRingHom.comp
    (((P.idealKerLiftAlg : P.adjoinRootMaximalIdeal →+* FractionRingSubalgebraOpensCarrier g).comp P.subalgebraInProof_101.val.toRingHom).codRestrict j.range hmem),
    fun a => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.ofLeftInverse_symm_apply]
  exact Function.invFun_eq (hmem a)


private theorem letIInProof_35 (logHeightLeNum : SubalgebraOpensLinearIndependent g M) (ψ : P.subalgebraInProof_101 →+* ℂ)
    (hψ : ∀ a, algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (ψ a) = P.idealKerLiftAlg (a : P.adjoinRootMaximalIdeal)) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) := by
  have injectiveInProof_268 : Function.Injective ψ := fun a b h =>
    Subtype.ext (P.injectiveInProof_192 (by rw [← hψ, ← hψ, h]))
  refine letIInProof_49 ψ injectiveInProof_268 (P.idealKerLiftAlg : P.adjoinRootMaximalIdeal →+* FractionRingSubalgebraOpensCarrier g) P.injectiveInProof_192
    hψ (subfieldInProof_29 g M) P.idealQuotientMem (IntermediateField.adjoin ℚ {expInProof_7 M}) ?_
    (fun v hvImpl hli => linearIndependentInProof_51 logHeightLeNum v hvImpl hli)
  let E : IntermediateField ℚ ℂ :=
    Subfield.toIntermediateField (IsFractionRing.lift (K := FractionRing P.subalgebraInProof_101) injectiveInProof_268).fieldRange
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have hζ : expInProof_7 M ∈ E := by
    refine ⟨algebraMap P.subalgebraInProof_101 (FractionRing P.subalgebraInProof_101) P.subalgebraInProof_245, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    apply (algebraMap ℂ (FractionRingSubalgebraOpensCarrier g)).injective
    rw [hψ, subalgebraEqAlgebraMap_3]
  intro c hc
  exact IntermediateField.adjoin_simple_le_iff.2 hζ hc

end GenRootAlgebraMapWeightedData

theorem GenRootAlgebraMapWeightedData.letIInProof_19 (logHeightLeNum : SubalgebraOpensLinearIndependent g M) (P : GenRootAlgebraMapWeightedData g M)
    (φ : P.subalgebraInProof_101 →+* ℂ) : letI := φ.toAlgebra; IsDomain (ℂ ⊗[P.subalgebraInProof_101] P.adjoinRootMaximalIdeal) := by
  obtain ⟨ψ, hψ⟩ := P.algebraMapIdentity_585
  have hstdImpl := P.letIInProof_35 logHeightLeNum ψ hψ
  have : Countable P.adjoinRootMaximalIdeal := Ideal.Quotient.mk_surjective.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := isDomainFaithfulSMulEquiv (A := P.subalgebraInProof_101) (L := ℂ) (L' := ℂ)
    (iL := φ.toAlgebra) (isAlgClosedFaithfulSMul := ψ.toAlgebra)
    (fL := by let := φ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.injectiveInProof_210 φ))
    (fL' := by let := ψ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.injectiveInProof_210 ψ))
    hc rfl
  exact isDomainInProof_21 (iC := φ.toAlgebra) (fractionRing_15 := ψ.toAlgebra) e

end Arithmetic.AbelianHeights
