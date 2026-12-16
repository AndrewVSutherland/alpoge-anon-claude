module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.PointSubringCondition
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.RestrictScalarsSpecialises
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.HgenMvPolynomial
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MvPolynomialLawCondition_2
open MvPolynomial TensorProduct

variable (S : UltrafilterTendstoTendstoCharZero) {m n : ℕ} {σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}
  {law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
  {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

section Transfer

private theorem aevalEqAlgebraMap_2 {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem aevalEqZero_17 {q : MvPolynomial (Fin (S.r + 1)) S.E}
    (hq : ∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 (funext h)
  let I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E) :=
    Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : X o * q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    have hAlgebraMapNeMapZero_2 : ∀ i, aeval y (σ i) = 0 := fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [map_mul, hq y hy0 hAlgebraMapNeMapZero_2, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have hkerImpl : I ≤ RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap]
    exact hx i
  have h := hkerImpl hN
  rw [RingHom.mem_ker] at h
  erw [map_pow, map_mul, aeval_X] at h
  exact (mul_eq_zero.mp (pow_eq_zero_iff'.mp h).1).resolve_left ho

private theorem aevalEqSupport_13 {A B : Type} [Fintype A] [Fintype B] {T : Type} [CommRing T] [Algebra S.E T]
    (F : MvPolynomial (A ⊕ B) S.E) (v : A → T) (w : B → T) :
    aeval (Sum.elim v w) F =
      ∑ γ ∈ F.support, (∏ a, v a ^ γ (Sum.inl a)) * (F.coeff γ • ∏ b, w b ^ γ (Sum.inr b)) := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Algebra.smul_def]
  ring

private theorem aevalEqZero_124 {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (hy0 : y ≠ 0)
    (hy : ∀ i, aeval y (σ i) = 0) :
    aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] y l) F = 0 := by
  classical
  let algebraMapAddApply : F.support → L := fun γ => F.coeff γ.1 • ∏ b, y b ^ γ.1 (Sum.inr b)
  let W : Submodule S.E L := Submodule.span S.E (Set.range algebraMapAddApply)
  have hymImpl : ∀ γ, algebraMapAddApply γ ∈ W := fun γ => Submodule.subset_span ⟨γ, rfl⟩
  have : Module.Finite S.E W := Module.Finite.span_of_finite S.E (Set.finite_range _)
  let rootsInProof_2 := Module.finBasis S.E W
  let lam : F.support → Fin (Module.finrank S.E W) → S.E := fun γ u => rootsInProof_2.repr ⟨algebraMapAddApply γ, hymImpl γ⟩ u
  have hrep : ∀ γ, algebraMapAddApply γ = ∑ u, lam γ u • (rootsInProof_2 u : L) := fun γ => by
    have := congrArg Subtype.val (rootsInProof_2.sum_repr ⟨algebraMapAddApply γ, hymImpl γ⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  let H : Fin (Module.finrank S.E W) → MvPolynomial (Fin (S.r + 1)) S.E := fun u =>
    ∑ γ : F.support, C (lam γ u) * ∏ a, X a ^ γ.1 (Sum.inl a)
  have hH : ∀ u, aeval x (H u) = 0 := by
    intro u
    refine aevalEqZero_17 S ?_ hx0 hx
    intro a ha0 ha
    have hFa : aeval (Sum.elim (fun l => algebraMap S.E L (a l)) y) F = 0 := by
      have hq : ∀ b : Fin (S.r + 1) → S.E, b ≠ 0 → (∀ i, aeval b (σ i) = 0) →
          aeval b (aeval (Sum.elim (fun l => C (a l)) X) F) = 0 := by
        intro b hb0Impl hb
        rw [← AlgHom.comp_apply, comp_aeval]
        have hfunImpl : (fun s => aeval b (Sum.elim (fun l => C (a l)) X s)) = Sum.elim a b := by
          funext s
          cases s <;> simp
        rw [hfunImpl]
        exact hF a b ha0 hb0Impl ha hb
      have := aevalEqZero_17 S hq hy0 hy
      rw [← AlgHom.comp_apply, comp_aeval] at this
      have hfunImpl : (fun s => aeval y (Sum.elim (fun l => C (a l)) X s)) =
          Sum.elim (fun l => algebraMap S.E L (a l)) y := by
        funext s
        cases s <;> simp
      rw [hfunImpl] at this
      exact this
    rw [aevalEqSupport_13] at hFa
    have hsum : (∑ γ : F.support, (∏ l, a l ^ γ.1 (Sum.inl l)) • (⟨algebraMapAddApply γ, hymImpl γ⟩ : W)) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hFa, ← Finset.sum_coe_sort F.support]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Submodule.coe_smul, Algebra.smul_def, map_prod, map_pow, algebraMapAddApply]
    have := congrArg (fun w => rootsInProof_2.repr w u) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]
    simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, lam]
    exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [aevalEqSupport_13, ← Finset.sum_coe_sort F.support]
  have htermImpl : ∀ γ : F.support, (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) *
      (F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b)) =
      ∑ u, (lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (rootsInProof_2 u : L) := by
    intro γ
    have h1 : (∏ a, (x a ⊗ₜ[S.E] (1 : L)) ^ γ.1 (Sum.inl a)) =
        (∏ a, x a ^ γ.1 (Sum.inl a)) ⊗ₜ[S.E] (1 : L) := by
      have := map_prod (Algebra.TensorProduct.includeLeft : L →ₐ[S.E] L ⊗[S.E] L)
        (fun a => x a ^ γ.1 (Sum.inl a)) Finset.univ
      simp only [Algebra.TensorProduct.includeLeft_apply, map_pow] at this
      exact this.symm
    have h2 : F.coeff γ • ∏ b, ((1 : L) ⊗ₜ[S.E] y b) ^ γ.1 (Sum.inr b) = (1 : L) ⊗ₜ[S.E] algebraMapAddApply γ := by
      have := map_prod (Algebra.TensorProduct.includeRight : L →ₐ[S.E] L ⊗[S.E] L)
        (fun b => y b ^ γ.1 (Sum.inr b)) Finset.univ
      simp only [Algebra.TensorProduct.includeRight_apply, map_pow] at this
      rw [← this, ← tmul_smul]
    rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hrep, tmul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tmul_smul, smul_tmul']
  simp only [htermImpl]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← sum_tmul]
  have := hH u
  simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_X] at this
  have h0 : ∑ γ : F.support, lam γ u • ∏ a, x a ^ γ.1 (Sum.inl a) = 0 := by
    rw [← this]
    exact Finset.sum_congr rfl fun γ _ => by rw [Algebra.smul_def]
  rw [h0, zero_tmul]

private theorem tensorProductEqAeval_2 {K2 : Type} [Field K2] [Algebra S.E K2] (i i' : L →ₐ[S.E] K2) {A B : Type}
    (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.productMap i i'
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim (fun l => i (v l)) fun l => i' (w l)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.productMap i i'
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) =
      Sum.elim (fun l => i (v l)) fun l => i' (w l) := by
    funext s
    cases s <;> simp
  rw [h]

private theorem tensorProductEqAeval {A B : Type} (v : A → L) (w : B → L) (p : MvPolynomial (A ⊕ B) S.E) :
    Algebra.TensorProduct.lmul' S.E
        (aeval (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] w l) p) =
      aeval (Sum.elim v w) p := by
  rw [← AlgHom.comp_apply, comp_aeval]
  have h : (fun s => Algebra.TensorProduct.lmul' S.E
      (Sum.elim (fun l => v l ⊗ₜ[S.E] (1 : L)) (fun l => (1 : L) ⊗ₜ[S.E] w l) s)) = Sum.elim v w := by
    funext s
    cases s <;> simp
  rw [h]

theorem aevalEqZero_69 (hσ : Homogeneous σ) (hZImpl : AevalPointCondition S σ) {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0)
    (hx : ∀ i, aeval x (σ i) = 0) (i : S.ι) : aeval x (S.ρ i) = 0 := by
  have := aevalEqZero_17 S (q := map (algebraMap S.k S.E) (S.ρ i)) (fun y hy0 hy => by
    obtain ⟨P, hP⟩ := hZImpl y hy0 hy
    rw [aeval_map_algebraMap]
    exact LogForms.Point.SrcCompatAevalIffTgtData.aevalIffEval S.homogeneous hP i) hx0 hx
  rwa [aeval_map_algebraMap] at this

end Transfer

section Laws

private theorem algebraMapEqMatrixDependent (D : Derivation S.E L L) :
    ∃ (K2 : Type) (_ : Field K2) (_ : Algebra S.k K2) (_ : Algebra S.E K2) (_ : IsScalarTower S.k S.E K2)
      (i i' : L →ₐ[S.E] K2) (D' : Derivation S.E K2 K2), Function.Injective (Algebra.TensorProduct.productMap i i') ∧
        (∀ a, D' (i a) = i (D a)) ∧ ∀ c, D' (i' c) = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K2, _, _, _, _, i, i', hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E L L
  obtain ⟨D', h1, h2⟩ := PointGeneratesCondition.algebraicClosureEqIdeal i i' hi D 0
  exact ⟨K2, inferInstance, inferInstance, inferInstance, inferInstance, i, i', D', hi, h1, fun c => by
    rw [h2, Derivation.zero_apply, map_zero]⟩

private def aevalWittVector_2 (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L) (D : L → L) :
    L :=
  ∑ m, aeval x (wittVector_3 (pderiv (Sum.inl m) p)) * D (x m)

private theorem lamEqAeval_6 (lam : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (o i : Fin (S.r + 1)) (x : Fin (S.r + 1) → L) (D : L → L) :
    aevalMvPolynomial_3 lam o i x D =
      aeval x (wittVector_3 (lam o)) * aevalWittVector_2 S (lam i) x D - aeval x (wittVector_3 (lam i)) * aevalWittVector_2 S (lam o) x D := by
  simp only [aevalMvPolynomial_3, mvPolynomialInProof_319, aevalWittVector_2, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem aevalIdentity_878 (p q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) (x : Fin (S.r + 1) → L)
    (D : L → L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) (map (algebraMap S.k S.E) p * map (algebraMap S.k S.E) q)) *
        D (x m) = aeval x (wittVector_3 p) * aevalWittVector_2 S q x D + aeval x (wittVector_3 q) * aevalWittVector_2 S p x D := by
  simp only [Derivation.leibniz, pderiv_map, smul_eq_mul, map_add, map_mul, aeval_map_algebraMap, aevalWittVector_2,
    ← aevalIdentity_128, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => by ring

private theorem aevalEqAlgebraMap_60 (hσ : Homogeneous σ) (hZImpl : AevalPointCondition S σ) (hL : PointSubringCondition S σ law)
    {e : Fin (S.r + 1) → S.E} {finiteIndexInProof_14 : Fin (S.r + 1)} (he : (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e) (he₀ : e finiteIndexInProof_14 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (j : Fin n) (l : Fin (S.r + 1)) :
    aeval x (wittVector_3 (law j l)) = algebraMap S.E L (e l) * aeval x (wittVector_3 (law j finiteIndexInProof_14)) := by
  have := aevalEqZero_17 S (q := map (algebraMap S.k S.E) (wittVector_3 (law j l)) -
    C (e l) * map (algebraMap S.k S.E) (wittVector_3 (law j finiteIndexInProof_14))) ?_ hx0 hx
  · rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero] at this
    exact this
  · intro y hy0 hy
    obtain ⟨P, hP⟩ := hZImpl y hy0 hy
    have subringInProof_502 : P.subringInProof_3 σ := (LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval hσ hP).2 hy
    obtain ⟨-, hs⟩ := hL P P y y subringInProof_502 subringInProof_502 hP hP
    rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, aevalIdentity_128, aevalIdentity_128,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hz : ∀ l', aeval (Sum.elim y y) (law j l') = 0
    · rw [hz l, hz finiteIndexInProof_14, mul_zero, sub_zero]
    · push Not at hz
      obtain ⟨l1, hl1Impl⟩ := hz
      have h0 := hs j l1 hl1Impl
      rw [sub_self] at h0
      obtain ⟨u, -, hu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange he h0
      have h1 := congrFun hu l
      have h2 := congrFun hu finiteIndexInProof_14
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2, he₀]
      ring

private theorem aevalEqZero_183 {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E}
    (hF : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) F = 0)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) :
    ∑ m, aeval (Sum.elim x x) (pderiv (Sum.inl m) F) * D (x m) = 0 := by
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, hD2Impl⟩ := algebraMapEqMatrixDependent S D
  have hT := aevalEqZero_124 S hF hx0 hx hx0 hx
  have hK : aeval (Sum.elim (fun l => i (x l)) fun l => i' (x l)) F = 0 := by
    rw [← tensorProductEqAeval_2 S i i', hT, map_zero]
  have algebraMapInProof_152 := congrArg D' hK
  rw [FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18, map_zero, Fintype.sum_sum_type] at algebraMapInProof_152
  simp only [Sum.elim_inl, Sum.elim_inr, hD1, hD2Impl, smul_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero] at algebraMapInProof_152
  let tt : L ⊗[S.E] L := ∑ m, aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
    (pderiv (Sum.inl m) F) * (D (x m) ⊗ₜ[S.E] (1 : L))
  have httImpl : Algebra.TensorProduct.productMap i i' tt = 0 := by
    simp only [tt, map_sum, map_mul, tensorProductEqAeval_2, Algebra.TensorProduct.productMap_apply_tmul, map_one,
      mul_one]
    exact algebraMapInProof_152
  have h0 : tt = 0 := hi (httImpl.trans (map_zero _).symm)
  have := congrArg (Algebra.TensorProduct.lmul' S.E) h0
  simp only [tt, map_sum, map_mul, tensorProductEqAeval, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, map_zero] at this
  exact this

end Laws

theorem aevalEqAlgebraMap_30 (hΛ : ∀ b, S.ω.Λ b = ∅) (hσ : Homogeneous σ) (hZImpl : AevalPointCondition S σ) (hL : PointSubringCondition S σ law)
    {e : Fin (S.r + 1) → S.E} {finiteIndexInProof_14 : Fin (S.r + 1)} (he : (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e) (he₀ : e finiteIndexInProof_14 = 1)
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (hxo : x o = 1) (hx : ∀ i, aeval x (σ i) = 0)
    (D : Derivation S.E L L) (j : Fin n) (a : Fin S.ω.g) :
    aeval x (wittVector_3 (law j finiteIndexInProof_14)) ^ 2 * S.ω.value a o x D =
      ∑ i, algebraMap S.E L (aeval e (S.ω.c a finiteIndexInProof_14 i)) * aevalMvPolynomial_3 (law j) finiteIndexInProof_14 i x D := by
  classical
  have hx0 : x ≠ 0 := fun h => by simp [h] at hxo
  set g := aeval x (wittVector_3 (law j finiteIndexInProof_14)) with finitePlaceLog_9
  have hlam : ∀ l, aeval x (wittVector_3 (law j l)) = algebraMap S.E L (e l) * g := fun l =>
    aevalEqAlgebraMap_60 S hσ hZImpl hL he he₀ hx0 hx j l
  have hqv : ∀ l, aevalMvPolynomial_3 (law j) finiteIndexInProof_14 l x D =
      g * (aevalWittVector_2 S (law j l) x D - algebraMap S.E L (e l) * aevalWittVector_2 S (law j finiteIndexInProof_14) x D) := fun l => by
    rw [lamEqAeval_6, hlam l, ← finitePlaceLog_9]
    ring
  by_cases hg : g = 0
  · simp only [hqv, hg]
    simp
  obtain ⟨K2, _, _, _, _, i, i', D', hi, hD1, hD2Impl⟩ := algebraMapEqMatrixDependent S D
  obtain ⟨Z, powerSeries_62⟩ : ∃ Z : Fin (S.r + 1) → L ⊗[S.E] L, Z = fun l =>
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (map (algebraMap S.k S.E) (law j l)) := ⟨_, rfl⟩
  obtain ⟨v, gramSchmidtNormedInProof_2⟩ : ∃ v : Fin (S.r + 1) → K2, v = fun l => i (x l) := ⟨_, rfl⟩
  obtain ⟨v', hLmul_5⟩ : ∃ v' : Fin (S.r + 1) → K2, v' = fun l => i' (x l) := ⟨_, rfl⟩
  obtain ⟨z, algebraMapInProof_189⟩ : ∃ z : Fin (S.r + 1) → K2, z = fun l => Algebra.TensorProduct.productMap i i' (Z l) :=
    ⟨_, rfl⟩
  have hz : ∀ l, z l = aeval (Sum.elim v v') (law j l) := fun l => by
    rw [algebraMapInProof_189, powerSeries_62, gramSchmidtNormedInProof_2, hLmul_5]
    show Algebra.TensorProduct.productMap i i' (aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L))
      fun l => (1 : L) ⊗ₜ[S.E] x l) (map (algebraMap S.k S.E) (law j l))) = _
    rw [tensorProductEqAeval_2 S i i' x x, aeval_map_algebraMap]
  have shiftInProof_7 : ∀ l, aeval v (S.ρ l) = 0 := fun l => by
    have := congrArg (i.restrictScalars S.k) (aevalEqZero_69 S hσ hZImpl hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [gramSchmidtNormedInProof_2]
    exact this
  have hAevalIdentity_153 : ∀ l, aeval v' (S.ρ l) = 0 := fun l => by
    have := congrArg (i'.restrictScalars S.k) (aevalEqZero_69 S hσ hZImpl hx0 hx l)
    rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
    rw [hLmul_5]
    exact this
  have hvo : v o = 1 := by simp [gramSchmidtNormedInProof_2, hxo]
  have hLmul_3 : v' o = 1 := by simp [hLmul_5, hxo]
  obtain ⟨Pt, hEvalGtElim⟩ := LogForms.Point.existsPoint S.homogeneous shiftInProof_7 ⟨o, hΛ o, by rw [hvo]; exact one_ne_zero⟩
  obtain ⟨intermediateFieldInProof_8, elimInProof_170⟩ := LogForms.Point.existsPoint S.homogeneous hAevalIdentity_153 ⟨o, hΛ o, by rw [hLmul_3]; exact one_ne_zero⟩
  have hzo : z finiteIndexInProof_14 ≠ 0 := by
    intro h0
    apply hg
    have h1 : Z finiteIndexInProof_14 = 0 := hi ((congrFun algebraMapInProof_189 finiteIndexInProof_14).symm.trans h0 |>.trans (map_zero _).symm)
    have := congrArg (Algebra.TensorProduct.lmul' S.E) h1
    rw [powerSeries_62, map_zero] at this
    beta_reduce at this
    rw [tensorProductEqAeval, aeval_map_algebraMap] at this
    rw [finitePlaceLog_9, aevalIdentity_128]
    exact this
  obtain ⟨j', l', hjl⟩ := S.G.complete K2 Pt intermediateFieldInProof_8 v v' hEvalGtElim elimInProof_170
  let w : Fin (S.r + 1) → K2 := fun l => aeval (Sum.elim v v') (S.G.law j' l)
  have hw : ((S.G.group K2).sub Pt intermediateFieldInProof_8).SrcCompatAevalIffTgtData w := S.G.sound K2 Pt intermediateFieldInProof_8 v v' hEvalGtElim elimInProof_170 j' l' hjl
  have hminImpl : ∀ a b, z a * w b = z b * w a := by
    intro a b
    let N : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
      map (algebraMap S.k S.E) (law j a) * map (algebraMap S.k S.E) (S.G.law j' b) -
        map (algebraMap S.k S.E) (law j b) * map (algebraMap S.k S.E) (S.G.law j' a)
    have hN : ∀ a0 b0Impl : Fin (S.r + 1) → S.E, a0 ≠ 0 → b0Impl ≠ 0 → (∀ i, aeval a0 (σ i) = 0) →
        (∀ i, aeval b0Impl (σ i) = 0) → aeval (Sum.elim a0 b0Impl) N = 0 := by
      intro a0 b0Impl ha0 hb0Impl ha hb
      obtain ⟨P, hP⟩ := hZImpl a0 ha0 ha
      obtain ⟨Q, hQ⟩ := hZImpl b0Impl hb0Impl hb
      obtain ⟨-, hs⟩ := hL P Q a0 b0Impl ((LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval hσ hP).2 ha)
        ((LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval hσ hQ).2 hb) hP hQ
      simp only [N, map_sub, map_mul, aeval_map_algebraMap]
      by_cases hz1Impl : ∀ l, aeval (Sum.elim a0 b0Impl) (law j l) = 0
      · rw [hz1Impl a, hz1Impl b]
        ring
      by_cases hz2 : ∀ l, aeval (Sum.elim a0 b0Impl) (S.G.law j' l) = 0
      · rw [hz2 a, hz2 b]
        ring
      push Not at hz1Impl hz2
      obtain ⟨l1, hl1Impl⟩ := hz1Impl
      obtain ⟨l2Impl, hl2Impl⟩ := hz2
      obtain ⟨u, -, hu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange (hs j l1 hl1Impl) (S.G.sound S.E P Q a0 b0Impl hP hQ j' l2Impl hl2Impl)
      have h1 := congrFun hu a
      have h2 := congrFun hu b
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      ring
    have hT := aevalEqZero_124 S hN hx0 hx hx0 hx
    have hK := congrArg (Algebra.TensorProduct.productMap i i') hT
    rw [tensorProductEqAeval_2, map_zero] at hK
    simp only [N, map_sub, map_mul, aeval_map_algebraMap] at hK
    rw [hz a, hz b]
    rw [← gramSchmidtNormedInProof_2, ← hLmul_5] at hK
    exact sub_eq_zero.mp hK
  have hwo : w finiteIndexInProof_14 ≠ 0 := by
    intro h0
    apply hw.lamNeZero
    funext b
    have := hminImpl finiteIndexInProof_14 b
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hzo
  let torsionPoints_4 : Fin (S.r + 1) → K2 := fun l => z l / z finiteIndexInProof_14
  have hTorsionPointsIdentity_2 : torsionPoints_4 = (w finiteIndexInProof_14)⁻¹ • w := funext fun l => by
    simp only [torsionPoints_4, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_iff hzo]
    have := hminImpl finiteIndexInProof_14 l
    field_simp
    linear_combination -this
  have houseInProof_9 : ((S.G.group K2).sub Pt intermediateFieldInProof_8).SrcCompatAevalIffTgtData torsionPoints_4 := by
    rw [hTorsionPointsIdentity_2]
    exact hw.smul (inv_ne_zero hwo)
  have hTorsionPointsEqDivSelf : S.ω.AevalCondition finiteIndexInProof_14 torsionPoints_4 := ⟨hΛ finiteIndexInProof_14, div_self hzo, LogForms.Point.SrcCompatAevalIffTgtData.aevalIffEval S.homogeneous houseInProof_9⟩
  have hElimInrEqZMod : S.ω.AevalCondition o v := ⟨hΛ o, hvo, shiftInProof_7⟩
  have hAevalConditionIdentity_7 : S.ω.AevalCondition o v' := ⟨hΛ o, hLmul_3, hAevalIdentity_153⟩
  let D2 : Derivation S.k K2 K2 := D'.restrictScalars S.k
  have hform := (LogForms.GroupLaw.natDegreeIdentity S.G S.homogeneous a D2).map_sub Pt intermediateFieldInProof_8
  rw [LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a D2 hEvalGtElim hElimInrEqZMod,
    LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a D2 elimInProof_170 hAevalConditionIdentity_7] at hform
  erw [LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a D2 houseInProof_9 hTorsionPointsEqDivSelf] at hform
  have hValueIdentity_13 : S.ω.value a o v' D2 = 0 := by
    unfold LogForms.value
    refine Finset.sum_eq_zero fun l _ => ?_
    show aeval v' (S.ω.c a o l) * D' (v' l) = 0
    simp only [hLmul_5, hD2Impl, mul_zero]
  have hcomm : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval v q = i (aeval x q) := fun q => by
    have := (AlgHom.comp_apply (i.restrictScalars S.k) (aeval x) q).symm
    rw [comp_aeval] at this
    rw [gramSchmidtNormedInProof_2]
    exact this.symm
  have hValueIdentity_8 : S.ω.value a o v D2 = i (S.ω.value a o x D) := by
    unfold LogForms.value
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show aeval v (S.ω.c a o l) * D' (v l) = _
    rw [hcomm, map_mul]
    congr 1
    simp only [gramSchmidtNormedInProof_2, hD1]
  rw [hValueIdentity_13, sub_zero, hValueIdentity_8] at hform
  set ζ := z finiteIndexInProof_14 with hζ
  have hTorsionPointsIdentity_3 : torsionPoints_4 = ζ⁻¹ • z := funext fun l => by
    simp only [torsionPoints_4, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, hζ]
  have hE2Impl : ζ ^ (S.ω.M + 2) * i (S.ω.value a o x D) =
      ∑ l, aeval z (S.ω.c a finiteIndexInProof_14 l) * (ζ * D' (z l) - z l * D' ζ) := by
    rw [← hform]
    unfold LogForms.value
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show ζ ^ (S.ω.M + 2) * (aeval torsionPoints_4 (S.ω.c a finiteIndexInProof_14 l) * D' (torsionPoints_4 l)) = _
    have hA : aeval torsionPoints_4 (S.ω.c a finiteIndexInProof_14 l) = (ζ⁻¹) ^ S.ω.M * aeval z (S.ω.c a finiteIndexInProof_14 l) := by
      rw [hTorsionPointsIdentity_3, aevalEqAlgebraMap_2 (S.ω.homogeneous a finiteIndexInProof_14 l)]
    have hC : torsionPoints_4 l * ζ = z l := div_mul_cancel₀ (z l) hzo
    have hB : ζ * D' (torsionPoints_4 l) = D' (z l) - torsionPoints_4 l * D' ζ := by
      have h := D'.leibniz (torsionPoints_4 l) ζ
      rw [hC, smul_eq_mul, smul_eq_mul] at h
      rw [h]
      ring
    have hP : ζ ^ (S.ω.M + 2) * (ζ⁻¹) ^ S.ω.M = ζ ^ 2 := by
      rw [pow_add, mul_comm (ζ ^ S.ω.M), mul_assoc, ← mul_pow, mul_inv_cancel₀ hzo, one_pow, mul_one]
    linear_combination (ζ ^ (S.ω.M + 2) * D' (torsionPoints_4 l)) * hA + (aeval z (S.ω.c a finiteIndexInProof_14 l) * D' (torsionPoints_4 l)) * hP +
      (aeval z (S.ω.c a finiteIndexInProof_14 l) * ζ) * hB - (aeval z (S.ω.c a finiteIndexInProof_14 l) * D' ζ) * hC
  rw [hζ] at hE2Impl
  obtain ⟨MvPolynomialSubgroupCondition_6, hLmul_6⟩ : ∃ MvPolynomialSubgroupCondition_6 : Fin (S.r + 1) → L ⊗[S.E] L, MvPolynomialSubgroupCondition_6 = fun l => ∑ m,
      aeval (Sum.elim (fun l => x l ⊗ₜ[S.E] (1 : L)) fun l => (1 : L) ⊗ₜ[S.E] x l)
        (pderiv (Sum.inl m) (map (algebraMap S.k S.E) (law j l))) * (D (x m) ⊗ₜ[S.E] (1 : L)) := ⟨_, rfl⟩
  have extInProof_22 : ∀ l, Algebra.TensorProduct.productMap i i' (MvPolynomialSubgroupCondition_6 l) = D' (z l) := fun l => by
    rw [hz l, (aeval_map_algebraMap S.E _ _).symm, FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18, Fintype.sum_sum_type, hLmul_6]
    simp only [Sum.elim_inl, Sum.elim_inr, gramSchmidtNormedInProof_2, hLmul_5, hD1, hD2Impl, smul_zero, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, map_sum, map_mul, tensorProductEqAeval_2,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  have hTensorProductIdentity : ∀ l, Algebra.TensorProduct.productMap i i' (Z l) = z l := fun l => by rw [algebraMapInProof_189]
  have hClosureMembership : ∀ l, Algebra.TensorProduct.productMap i i' (aeval Z (map (algebraMap S.k S.E) (S.ω.c a finiteIndexInProof_14 l))) =
      aeval z (S.ω.c a finiteIndexInProof_14 l) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap, algebraMapInProof_189]
  have hvalImpl : Algebra.TensorProduct.productMap i i' (S.ω.value a o x D ⊗ₜ[S.E] (1 : L)) =
      i (S.ω.value a o x D) := by
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  obtain ⟨submoduleZMod_30, tendstoFilter_6⟩ : ∃ submoduleZMod_30 : L ⊗[S.E] L, submoduleZMod_30 = Z finiteIndexInProof_14 ^ (S.ω.M + 2) * (S.ω.value a o x D ⊗ₜ[S.E] (1 : L)) -
      ∑ l, aeval Z (map (algebraMap S.k S.E) (S.ω.c a finiteIndexInProof_14 l)) * (Z finiteIndexInProof_14 * MvPolynomialSubgroupCondition_6 l - Z l * MvPolynomialSubgroupCondition_6 finiteIndexInProof_14) := ⟨_, rfl⟩
  have hT0Impl : submoduleZMod_30 = 0 := by
    apply hi
    rw [map_zero, tendstoFilter_6, map_sub, map_mul, map_pow, map_sum, hvalImpl, hTensorProductIdentity]
    simp only [map_mul, map_sub, hClosureMembership, extInProof_22, hTensorProductIdentity]
    linear_combination hE2Impl
  have hTensorProductEqAlgebraMap : ∀ l, Algebra.TensorProduct.lmul' S.E (Z l) = algebraMap S.E L (e l) * g := fun l => by
    rw [powerSeries_62]
    beta_reduce
    rw [tensorProductEqAeval, aeval_map_algebraMap, ← aevalIdentity_128, hlam l]
  have hTensorProductEqLaw : ∀ l, Algebra.TensorProduct.lmul' S.E (MvPolynomialSubgroupCondition_6 l) = aevalWittVector_2 S (law j l) x D := fun l => by
    rw [hLmul_6]
    beta_reduce
    rw [map_sum]
    unfold aevalWittVector_2
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, tensorProductEqAeval, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, pderiv_map, aeval_map_algebraMap,
      aevalIdentity_128]
  have hcx : ∀ l, Algebra.TensorProduct.lmul' S.E (aeval Z (map (algebraMap S.k S.E) (S.ω.c a finiteIndexInProof_14 l))) =
      g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a finiteIndexInProof_14 l)) := fun l => by
    rw [← AlgHom.comp_apply, comp_aeval, aeval_map_algebraMap]
    simp only [hTensorProductEqAlgebraMap]
    rw [show (fun l => algebraMap S.E L (e l) * g) = g • (algebraMap S.E L ∘ e) from
      funext fun l => by simp [mul_comm], aevalEqAlgebraMap_2 (S.ω.homogeneous a finiteIndexInProof_14 l),
      aeval_algebraMap_apply L e]
  have hL1Impl : Algebra.TensorProduct.lmul' S.E submoduleZMod_30 = g ^ (S.ω.M + 2) * S.ω.value a o x D -
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a finiteIndexInProof_14 l))) *
        (g * aevalWittVector_2 S (law j l) x D - (algebraMap S.E L (e l) * g) * aevalWittVector_2 S (law j finiteIndexInProof_14) x D) := by
    rw [tendstoFilter_6, map_sub, map_mul, map_pow, map_sum, hTensorProductEqAlgebraMap, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, he₀,
      map_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hcx, map_sub, map_mul, map_mul, hTensorProductEqAlgebraMap, hTensorProductEqAlgebraMap, hTensorProductEqLaw, hTensorProductEqLaw, he₀, map_one, one_mul]
  have hfin := hL1Impl.symm.trans ((congrArg (Algebra.TensorProduct.lmul' S.E) hT0Impl).trans (map_zero _))
  simp only [hqv]
  apply mul_left_cancel₀ (pow_ne_zero S.ω.M hg)
  rw [Finset.mul_sum]
  have hsum : ∑ l, g ^ S.ω.M * (algebraMap S.E L (aeval e (S.ω.c a finiteIndexInProof_14 l)) *
      (g * (aevalWittVector_2 S (law j l) x D - algebraMap S.E L (e l) * aevalWittVector_2 S (law j finiteIndexInProof_14) x D))) =
      ∑ l, (g ^ S.ω.M * algebraMap S.E L (aeval e (S.ω.c a finiteIndexInProof_14 l))) *
        (g * aevalWittVector_2 S (law j l) x D - (algebraMap S.E L (e l) * g) * aevalWittVector_2 S (law j finiteIndexInProof_14) x D) :=
    Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  linear_combination hfin

theorem aevalIdentity_270 (hσ : Homogeneous σ) (hZImpl : AevalPointCondition S σ) (hL : PointSubringCondition S σ law)
    {e : Fin (S.r + 1) → S.E} {finiteIndexInProof_14 : Fin (S.r + 1)} (he : (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e) (he₀ : e finiteIndexInProof_14 = 1)
    {x : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hx : ∀ i, aeval x (σ i) = 0) (D : Derivation S.E L L) (j j' : Fin n)
    (i : Fin (S.r + 1)) :
    aeval x (wittVector_3 (law j' finiteIndexInProof_14)) ^ 2 * aevalMvPolynomial_3 (law j) finiteIndexInProof_14 i x D =
      aeval x (wittVector_3 (law j finiteIndexInProof_14)) ^ 2 * aevalMvPolynomial_3 (law j') finiteIndexInProof_14 i x D := by
  let M : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) (law j i) * map (algebraMap S.k S.E) (law j' finiteIndexInProof_14) -
      map (algebraMap S.k S.E) (law j' i) * map (algebraMap S.k S.E) (law j finiteIndexInProof_14)
  have hM : ∀ a b : Fin (S.r + 1) → S.E, a ≠ 0 → b ≠ 0 → (∀ i, aeval a (σ i) = 0) → (∀ i, aeval b (σ i) = 0) →
      aeval (Sum.elim a b) M = 0 := by
    intro a b ha0 hb0Impl ha hb
    obtain ⟨P, hP⟩ := hZImpl a ha0 ha
    obtain ⟨Q, hQ⟩ := hZImpl b hb0Impl hb
    obtain ⟨-, hs⟩ := hL P Q a b ((LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval hσ hP).2 ha) ((LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval hσ hQ).2 hb)
      hP hQ
    simp only [M, map_sub, map_mul, aeval_map_algebraMap]
    by_cases hz : ∀ l, aeval (Sum.elim a b) (law j l) = 0
    · rw [hz i, hz finiteIndexInProof_14]
      ring
    by_cases hz' : ∀ l, aeval (Sum.elim a b) (law j' l) = 0
    · rw [hz' i, hz' finiteIndexInProof_14]
      ring
    push Not at hz hz'
    obtain ⟨l1, hl1Impl⟩ := hz
    obtain ⟨l2Impl, hl2Impl⟩ := hz'
    obtain ⟨u, -, hu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange (hs j l1 hl1Impl) (hs j' l2Impl hl2Impl)
    have h1 := congrFun hu i
    have h2 := congrFun hu finiteIndexInProof_14
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2]
    ring
  have hd := aevalEqZero_183 S hM hx0 hx D
  simp only [M, map_sub, Finset.sum_sub_distrib, sub_mul] at hd
  rw [aevalIdentity_878, aevalIdentity_878] at hd
  rw [lamEqAeval_6, lamEqAeval_6, aevalEqAlgebraMap_60 S hσ hZImpl hL he he₀ hx0 hx j i,
    aevalEqAlgebraMap_60 S hσ hZImpl hL he he₀ hx0 hx j' i]
  rw [aevalEqAlgebraMap_60 S hσ hZImpl hL he he₀ hx0 hx j i, aevalEqAlgebraMap_60 S hσ hZImpl hL he he₀ hx0 hx j' i] at hd
  linear_combination (aeval x (wittVector_3 (law j finiteIndexInProof_14)) * aeval x (wittVector_3 (law j' finiteIndexInProof_14))) * hd

end Corollaries.LogCotangent.MvPolynomialLawCondition_2
