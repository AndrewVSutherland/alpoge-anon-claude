module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Frames
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationSubring

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open NumberField MvPolynomial Module AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm

namespace FlatIntermediateFieldCondition

theorem pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem aevalIdentity_725 {R L σ : Type} [CommSemiring R] [CommSemiring L] [Algebra R L] {f f' : σ → L}
    (h : ∀ i, f i = f' i) (q : MvPolynomial σ R) : aeval f q = aeval f' q := by
  rw [funext h]

theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z (zero_mem _)]
  exact map_zero z.φ

theorem valuationEqOne {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z (one_mem _)]
  exact map_one z.φ

theorem algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy, ← map_mul]
  rfl

theorem addNePadicValRat {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z (add_mem hx hy), pointEq z hx, pointEq z hy, ← map_add]
  rfl

theorem algebraMapEqSum {K F ι : Type} [Field K] [Field F] (z : PointImpl K F) (s : Finset ι) (x : ι → K)
    (hx : ∀ i ∈ s, x i ∈ z.A) : z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, valueEqZero_2 z]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ z.A := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, addNePadicValRat z (hx i (Finset.mem_insert_self i s)) (sum_mem hs),
      ih hs]

theorem mvPolynomialIdentity_3 {K F σ : Type} [Field K] [Field F] (z : PointImpl K F) (x : σ → K) (hx : ∀ i, x i ∈ z.A)
    (μ : MvPolynomial σ ℤ) : aeval x μ ∈ z.A ∧ z.val (aeval x μ) = aeval (fun i => z.val (x i)) μ := by
  let xa : σ → z.A := fun i => ⟨x i, hx i⟩
  have h : aeval x μ = (aeval xa μ : z.A) :=
    (MvPolynomial.comp_aeval_apply (f := xa) (z.A.subtype : z.A →+* K).toIntAlgHom μ).symm
  have hm : aeval x μ ∈ z.A := h ▸ (aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [pointEq z hm]
  have h2 : (⟨aeval x μ, hm⟩ : z.A) = aeval xa μ := Subtype.ext h
  rw [h2]
  refine (MvPolynomial.comp_aeval_apply (f := xa) z.φ.toIntAlgHom μ).trans ?_
  exact aevalIdentity_725 (fun i => (pointEq z (hx i)).symm) μ

theorem polynomialIdentity_168 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x : K} (hx : x ∈ z.A)
    (μ : Polynomial ℤ) : Polynomial.aeval x μ ∈ z.A ∧ z.val (Polynomial.aeval x μ) = Polynomial.aeval (z.val x) μ := by
  let xa : z.A := ⟨x, hx⟩
  have h : Polynomial.aeval x μ = (Polynomial.aeval xa μ : z.A) :=
    Polynomial.aeval_algHom_apply (z.A.subtype : z.A →+* K).toIntAlgHom xa μ
  have hm : Polynomial.aeval x μ ∈ z.A := h ▸ (Polynomial.aeval xa μ).2
  refine ⟨hm, ?_⟩
  rw [pointEq z hm, pointEq z hx]
  have h2 : (⟨Polynomial.aeval x μ, hm⟩ : z.A) = Polynomial.aeval xa μ := Subtype.ext h
  rw [h2]
  exact (Polynomial.aeval_algHom_apply z.φ.toIntAlgHom xa μ).symm

theorem polynomialIdentity_6 {C σ : Type} [Field C] [CharZero C] (K : IntermediateField ℚ C) (v : σ → K) (μ : MvPolynomial σ ℤ) :
    ((aeval v μ : K) : C) = aeval (fun i => (v i : C)) μ :=
  MvPolynomial.comp_aeval_apply (f := v) (K.val : K →+* C).toIntAlgHom μ

theorem aevalIdentity_37 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (x : Fin (r + 1) → L) :
    aeval x (GeneratedCotangent.specialise θ q) =
      aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) x) q := by
  refine (MvPolynomial.comp_aeval_apply
    (f := fun o : Option (Fin (r + 1)) => o.elim (C θ) (X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k))
    (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L).toRingHom.toIntAlgHom q).trans ?_
  refine aevalIdentity_725 (fun o => ?_) q
  cases o with
  | none => exact aeval_C x θ
  | some l => exact aeval_X x l

theorem maxBound_200 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) {q₀ q₁ : κ}
    (hq : q₀ ≠ q₁) : max 1 (f (t q₀)) ^ g * max 1 (f (t q₁)) ^ g ≤ maxInProof_44 f g t := by
  classical
  have h := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun q => max 1 (f (t q)) ^ g)
    (Finset.subset_univ {q₀, q₁}) (fun i _ => by positivity) (fun i _ _ => one_le_pow₀ (le_max_left _ _))
  rwa [Finset.prod_pair hq] at h

theorem valueNonneg_410 {F κ : Type} [Fintype κ] (f : F → ℝ) (g : ℕ) (t : κ → F) : 0 ≤ maxInProof_44 f g t :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem sizeLePow_6 {F σ : Type} [Field F] (f : AbsoluteValue F ℝ) {g : ℕ} (m : σ →₀ ℕ)
    (hm : ∑ i ∈ m.support, m i ≤ g) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, f (x i) ≤ T) :
    f (∏ i ∈ m.support, x i ^ m i) ≤ T ^ g := by
  rw [map_prod]
  calc ∏ i ∈ m.support, f (x i ^ m i) ≤ ∏ i ∈ m.support, T ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => apply_nonneg f _) fun i _ => by
          rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg f _) (hx i) _
    _ = T ^ ∑ i ∈ m.support, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ T ^ g := pow_le_pow_right₀ hT hm

theorem aevalLeSupport_3 {F σ : Type} [Field F] [NumberField F] (v : InfinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : Bounded g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, v (x i) ≤ T) :
    v (aeval x q) ≤ 2 ^ g * T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  calc v (∑ m ∈ q.support, algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i)
        ≤ ∑ m ∈ q.support, v (algebraMap ℤ F (q.coeff m) * ∏ i ∈ m.support, x i ^ m i) :=
          AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ) * T ^ g := Finset.sum_le_sum fun m hm => by
        rw [map_mul]
        refine mul_le_mul (le_of_eq ?_) (sizeLePow_6 v.1 m ((le_totalDegree hm).trans hq.1) x hT hx)
          (apply_nonneg v _) (by positivity)
        rw [eq_intCast, InfinitePlace.map_intCast, Int.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]
    _ = (∑ m ∈ q.support, ((q.coeff m).natAbs : ℝ)) * T ^ g := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 ^ g * T ^ g := mul_le_mul_of_nonneg_right (by exact_mod_cast hq.2) (by positivity)

theorem aevalLeInl {F σ : Type} [Field F] [NumberField F] (w : FinitePlace F) {g : ℕ}
    (q : MvPolynomial σ ℤ) (hq : Bounded g q) (x : σ → F) {T : ℝ} (hT : 1 ≤ T) (hx : ∀ i, w (x i) ≤ T) :
    w (aeval x q) ≤ T ^ g := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine CorollariesLogCotangentCondition.sumLeM w _ _ (by positivity) fun m hm => ?_
  rw [map_mul]
  calc w (algebraMap ℤ F (q.coeff m)) * w (∏ i ∈ m.support, x i ^ m i) ≤ 1 * T ^ g :=
        mul_le_mul (CorollariesLogCotangentCondition.oneBound_25 w isIntegral_algebraMap)
          (sizeLePow_6 w.1 m ((le_totalDegree hm).trans hq.1) x hT hx) (apply_nonneg w _) zero_le_one
    _ = T ^ g := one_mul _

end FlatIntermediateFieldCondition

open FlatIntermediateFieldCondition

variable (S : UltrafilterTendstoTendstoCharZero) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem valuationIdentityMembership {F : Type} [Field F] (z : PointImpl (gen (finsuppMembership θ lam y)) F)
    (hx : ∀ b, imLmEqReLm (finsuppMembership θ lam y) b ∈ z.A) (j : Fin N) (l : Fin (S.r + 1)) : valuationIdentity_4 S θ lam y j l ∈ z.A := by
  by_cases h0 : y (j, l) = 0
  · have h : valuationIdentity_4 S θ lam y j l = 0 := Subtype.ext h0
    rw [h]
    exact zero_mem _
  · have h := hx (Fintype.equivFin _ (some (.inr (j, l)))).succ
    convert h using 1
    apply Subtype.ext
    simp [imLmEqReLm, cardInProof_20, corollariesLogCotangent_2, finsuppMembership, valuationIdentity_4, h0]

theorem boundedDegreeDistinct (g : ℕ) (hS : S.GenCardCondition g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hlam : ∀ i, Exceptional g fun _ : Unit => lam i) {F : Type} [Field F] (z : PointImpl (gen (finsuppMembership θ lam y)) F)
    (hLamMembership_3 : genFinsuppMembership_4 S θ lam y hθ ∈ z.A) (hLamLeA : ∀ ia, genFinsuppMembership_2 S θ lam y ia ∈ z.A)
    (q : Option (Fin p × Fin S.ω.g)) :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded g μ ∧ aeval (fun _ => elimLam_2 S θ lam y hθ z q) μ = 0 := by
  obtain ⟨_, hD, -⟩ := hS
  rcases q with _ | ia
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := hD.2.1
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => genFinsuppMembership_4 S θ lam y hθ) μ = 0 := by
      apply Subtype.val_injective
      rw [polynomialIdentity_6 (gen (finsuppMembership θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (genFinsuppMembership_4 S θ lam y hθ)) μ = 0
    rw [← (mvPolynomialIdentity_3 z _ (fun _ => hLamMembership_3) μ).2, hc, valueEqZero_2]
  · obtain ⟨μ, hμ0, hμg, hμ⟩ := hlam ia
    refine ⟨μ, hμ0, hμg, ?_⟩
    have hc : aeval (fun _ : Unit => genFinsuppMembership_2 S θ lam y ia) μ = 0 := by
      apply Subtype.val_injective
      rw [polynomialIdentity_6 (gen (finsuppMembership θ lam y))]
      have h := MvPolynomial.comp_aeval_apply (f := fun _ : Unit => lam ia) (algebraMap S.E C).toIntAlgHom μ
      rw [hμ, map_zero] at h
      exact h.symm
    show aeval (fun _ => z.val (genFinsuppMembership_2 S θ lam y ia)) μ = 0
    rw [← (mvPolynomialIdentity_3 z _ (fun _ => hLamLeA ia) μ).2, hc, valueEqZero_2]

theorem valuationIdentityNeZero_3 (g : ℕ) (hS : S.GenCardCondition g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (o : Fin N → Fin (S.r + 1)) (hy : ∀ j, S.ω.AevalCondition (o j) (fun l => y (j, l))) {F : Type} [Field F]
    [NumberField F] (z : PointImpl (gen (finsuppMembership θ lam y)) F) (hLamMembership_3 : genFinsuppMembership_4 S θ lam y hθ ∈ z.A)
    (hx : ∀ b, imLmEqReLm (finsuppMembership θ lam y) b ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (valuationIdentity_4 S θ lam y j b) ≠ 0) (l : Fin (S.r + 1)) (hl : l ∈ S.ω.Λ b) :
    z.val (valuationIdentity_4 S θ lam y j l) ≠ 0 := by
  obtain ⟨_, hD, -⟩ := hS
  have hρ := hD.2.2.2.2.2.2.1
  have hxA : ∀ l, valuationIdentity_4 S θ lam y j l ∈ z.A := valuationIdentityMembership S θ lam y z hx j
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb : PowerBasis ℚ S.k := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have oneLeExpExp : Polynomial.aeval (z.val (genFinsuppMembership_4 S θ lam y hθ)) (minpoly ℚ pb.gen) = 0 := by
    change Polynomial.aeval (z.val (genFinsuppMembership_4 S θ lam y hθ)) (minpoly ℚ θ) = 0
    obtain ⟨d, hd, hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ θ)
    have hPolynomialIdentity_60 : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ θ)
    have hQc : Polynomial.aeval (genFinsuppMembership_4 S θ lam y hθ)
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ)) = 0 := by
      apply Subtype.val_injective
      have h1 := Polynomial.aeval_algHom_apply ((gen (finsuppMembership θ lam y)).val : gen (finsuppMembership θ lam y) →+* C).toIntAlgHom
        (genFinsuppMembership_4 S θ lam y hθ) (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      have h2 := Polynomial.aeval_algHom_apply (algebraMap S.k C).toIntAlgHom θ
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))
      rw [hPolynomialIdentity_60, map_zero] at h2
      exact h1.symm.trans h2
    have hQz := (polynomialIdentity_168 z hLamMembership_3
      (IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ θ))).2
    rw [hQc, valueEqZero_2] at hQz
    have h3 := hQz.symm
    rw [← Polynomial.aeval_map_algebraMap ℚ, hQ, ← algebraMap_smul ℚ d (minpoly ℚ θ), map_smul] at h3
    exact (smul_eq_zero.mp h3).resolve_left (by simpa using nonZeroDivisors.ne_zero hd)
  letI : Algebra S.k F := (pb.lift _ oneLeExpExp).toRingHom.toAlgebra
  have hσ : algebraMap S.k F θ = z.val (genFinsuppMembership_4 S θ lam y hθ) := pb.lift_gen _ oneLeExpExp
  have hzeroImpl : ∀ i, aeval (fun l => z.val (valuationIdentity_4 S θ lam y j l)) (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, -, hq⟩ := hρ i
    have hvImpl := mvPolynomialIdentity_3 z (fun o : Option (Fin (S.r + 1)) => o.elim (genFinsuppMembership_4 S θ lam y hθ) (valuationIdentity_4 S θ lam y j))
      (by rintro (_ | l); exacts [hLamMembership_3, hxA l]) q
    have h0 : aeval (fun o : Option (Fin (S.r + 1)) => o.elim (genFinsuppMembership_4 S θ lam y hθ) (valuationIdentity_4 S θ lam y j)) q = 0 := by
      apply Subtype.val_injective
      rw [polynomialIdentity_6 (gen (finsuppMembership θ lam y))]
      have h := (hy j).2.2 i
      rw [← hq, aevalIdentity_37] at h
      refine (aevalIdentity_725 (fun o => ?_) q).trans h
      cases o <;> rfl
    rw [← hq, aevalIdentity_37, hσ]
    refine (aevalIdentity_725 (fun o => ?_) q).trans (hvImpl.2.symm.trans (by rw [h0, valueEqZero_2]))
    cases o <;> rfl
  have hinImpl : Interior S.ω.Λ (fun l => z.val (valuationIdentity_4 S θ lam y j l)) := by
    refine ⟨o j, (hy j).1, ?_⟩
    have h1 : valuationIdentity_4 S θ lam y j (o j) = 1 := Subtype.ext (hy j).2.1
    simp only [h1, valuationEqOne]
    exact one_ne_zero
  exact S.ω.unit F _ hzeroImpl hinImpl b hb l hl

private theorem mvPolynomialEqLam_4 (g : ℕ) (hS : S.GenCardCondition g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    {F : Type} [Field F] (z : PointImpl (gen (finsuppMembership θ lam y)) F)
    (hA : ∀ t ∈ finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial, t ∈ z.A) (hx : ∀ b, imLmEqReLm (finsuppMembership θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (valuationIdentity_4 S θ lam y j b) ≠ 0) (i : Fin p) (l : Fin (S.r + 1)) :
    ∃ qs : Fin S.ω.g → MvPolynomial (Option (Fin (S.r + 1))) ℤ, (∀ a, Bounded g (qs a)) ∧
      z.val (genFinsuppMembership_3 S θ lam y hθ j b i l) = ∑ a, elimLam_2 S θ lam y hθ z (some (i, a)) *
        aeval (fun o : Option (Fin (S.r + 1)) => o.elim (elimLam_2 S θ lam y hθ z none)
          fun m => z.val (valuationIdentity_4 S θ lam y j m) / z.val (valuationIdentity_4 S θ lam y j b)) (qs a) := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have hc : ∀ a, ∃ q, Bounded g q ∧ GeneratedCotangent.specialise θ q = S.ω.c a b l :=
    fun a => hD.2.2.2.2.2.2.2 a b l
  choose qs hqs using hc
  refine ⟨qs, fun a => (hqs a).1, ?_⟩
  have hxA : ∀ m, valuationIdentity_4 S θ lam y j m ∈ z.A := valuationIdentityMembership S θ lam y z hx j
  have locInProof_63 : ∀ m, sizeZMod S θ lam y j b m 0 ∈ z.A := fun m => hA _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (j, b, m, 0))))))))
  have hCNotMemAdjoin : genFinsuppMembership_4 S θ lam y hθ ∈ z.A := hA _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))))
  have hlAImpl : ∀ ia, genFinsuppMembership_2 S θ lam y ia ∈ z.A := fun ia => hA _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ia))))
  have hpb : valuationIdentity_4 S θ lam y j b ≠ 0 := fun h => hb (by rw [h, valueEqZero_2])
  have hMulEqAlgebraMap : ∀ m, sizeZMod S θ lam y j b m 0 = valuationIdentity_4 S θ lam y j m / valuationIdentity_4 S θ lam y j b := fun m => by
    simp [sizeZMod]
  have basisInProof_18 : ∀ m, z.val (sizeZMod S θ lam y j b m 0) =
      z.val (valuationIdentity_4 S θ lam y j m) / z.val (valuationIdentity_4 S θ lam y j b) := by
    intro m
    refine eq_div_of_mul_eq hb ?_
    rw [← algebraMapInProof_2 z (locInProof_63 m) (hxA b), hMulEqAlgebraMap, div_mul_cancel₀ _ hpb]
  let ex : Option (Fin (S.r + 1)) → gen (finsuppMembership θ lam y) :=
    fun o => o.elim (genFinsuppMembership_4 S θ lam y hθ) fun m => sizeZMod S θ lam y j b m 0
  have hMulDistinct_7 : ∀ o, ex o ∈ z.A := by
    rintro (_ | m)
    exacts [hCNotMemAdjoin, locInProof_63 m]
  have hidImpl : genFinsuppMembership_3 S θ lam y hθ j b i l = ∑ a, genFinsuppMembership_2 S θ lam y (i, a) * aeval ex (qs a) := by
    apply Subtype.val_injective
    show ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m) / y (j, b)) (S.ω.c a b l) = _
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, polynomialIdentity_6 (gen (finsuppMembership θ lam y))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← (hqs a).2, aevalIdentity_37]
    refine congrArg₂ (· * ·) rfl (aevalIdentity_725 (fun o => ?_) _)
    cases o with
    | none => rfl
    | some m => simp [ex, sizeZMod, valuationIdentity_4]
  rw [hidImpl, algebraMapEqSum z _ _ fun a _ => mul_mem (hlAImpl _) (mvPolynomialIdentity_3 z ex hMulDistinct_7 _).1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [algebraMapInProof_2 z (hlAImpl _) (mvPolynomialIdentity_3 z ex hMulDistinct_7 _).1, (mvPolynomialIdentity_3 z ex hMulDistinct_7 _).2]
  refine congrArg₂ (· * ·) rfl (aevalIdentity_725 (fun o => ?_) _)
  cases o with
  | none => rfl
  | some m => exact basisInProof_18 m

theorem lamBound_46 (g : ℕ) (hS : S.GenCardCondition g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : PointImpl (gen (finsuppMembership θ lam y)) F)
    (hA : ∀ t ∈ finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial, t ∈ z.A) (hx : ∀ b, imLmEqReLm (finsuppMembership θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (valuationIdentity_4 S θ lam y j b) ≠ 0) (v : InfinitePlace F)
    (logHeightLeNum : ∀ l, v (z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    v (z.val (genFinsuppMembership_3 S θ lam y hθ j b i l)) ≤
      S.ω.g * 2 ^ g * maxInProof_44 (fun x => v x) g (elimLam_2 S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := mvPolynomialEqLam_4 S θ lam y g hS hθ n aevalEqPolynomial z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (v (elimLam_2 S θ lam y hθ z none)) := le_max_left _ _
  refine (AbsoluteValue.sum_le v.1 _ _).trans ((Finset.sum_le_sum
    (g := fun _ => 2 ^ g * maxInProof_44 (fun x => v x) g (elimLam_2 S θ lam y hθ z)) fun a _ => ?_).trans (le_of_eq ?_))
  · rw [map_mul]
    refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
      (aevalLeSupport_3 v (qs a) (hqs a) _ hT ?_) (apply_nonneg v _) (by positivity)).trans ?_
    · rintro (_ | m)
      · exact le_max_right _ _
      · exact (logHeightLeNum m).trans hT
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (maxBound_200 (fun x => v x) g _ (Option.some_ne_none _))
        (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem lamBound_40 (g : ℕ) (hS : S.GenCardCondition g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (n : Fin N → ℕ) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    {F : Type} [Field F] [NumberField F] (z : PointImpl (gen (finsuppMembership θ lam y)) F)
    (hA : ∀ t ∈ finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial, t ∈ z.A) (hx : ∀ b, imLmEqReLm (finsuppMembership θ lam y) b ∈ z.A)
    (j : Fin N) (b : Fin (S.r + 1)) (hb : z.val (valuationIdentity_4 S θ lam y j b) ≠ 0) (w : FinitePlace F)
    (logHeightLeNum : ∀ l, w (z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b)) ≤ 1) (i : Fin p)
    (l : Fin (S.r + 1)) :
    w (z.val (genFinsuppMembership_3 S θ lam y hθ j b i l)) ≤ maxInProof_44 (fun x => w x) g (elimLam_2 S θ lam y hθ z) := by
  obtain ⟨qs, hqs, heq⟩ := mvPolynomialEqLam_4 S θ lam y g hS hθ n aevalEqPolynomial z hA hx j b hb i l
  have hg : g ≠ 0 := by
    obtain ⟨_, hD, -⟩ := hS
    have := hD.2.2.2.1
    omega
  rw [heq]
  have hT : 1 ≤ max 1 (w (elimLam_2 S θ lam y hθ z none)) := le_max_left _ _
  refine CorollariesLogCotangentCondition.sumLeM w _ _ (valueNonneg_410 _ g _) fun a _ => ?_
  rw [map_mul]
  refine (mul_le_mul ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hg))
    (aevalLeInl w (qs a) (hqs a) _ hT ?_) (apply_nonneg w _) (by positivity)).trans
    (maxBound_200 (fun x => w x) g _ (Option.some_ne_none _))
  rintro (_ | m)
  · exact le_max_right _ _
  · exact (logHeightLeNum m).trans hT

end Corollaries.LogCotangent.GPointConditionCondition
