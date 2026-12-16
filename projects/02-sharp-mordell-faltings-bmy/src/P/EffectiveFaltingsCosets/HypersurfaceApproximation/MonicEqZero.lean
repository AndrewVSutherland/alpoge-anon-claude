module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.Irred
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.MvPolynomialDistinct
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CorollariesLogCotangentCondition_16
open MvPolynomial Arithmetic.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem algebraMapMembership_20 {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) (f : Fin n → K)
    (c : Fin g → k) (h : ∀ a, ∑ j, f j * algebraMap k K (e j a) = algebraMap k K (c a)) (j : Fin n) :
    f j ∈ (algebraMap k K).range := by
  have hK : LinearIndependent K (fun j => algebraMap k K ∘ e j) := linearIndependent_algebraMap_comp_iff.mpr he
  have hc : c ∈ Submodule.span k (Set.range e) := by
    by_contra hc
    have h2 := (linearIndependent_algebraMap_comp_iff (S := K)).mpr (linearIndependent_option'.mpr ⟨he, hc⟩)
    have h3 := Fintype.linearIndependent_iff.mp h2 (fun o => Option.casesOn' o (-1) f) ?_ none
    · simp at h3
    · funext a
      simp [Fintype.sum_option, h]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hc
  have h4 := Fintype.linearIndependent_iff.mp hK (fun i => f i - algebraMap k K (d i)) ?_ j
  · exact ⟨d j, (sub_eq_zero.mp h4).symm⟩
  · funext a
    have hca : c a = ∑ i, d i * e i a := by rw [← hd]; simp
    simp [sub_mul, Finset.sum_sub_distrib, h, hca, map_sum]

private theorem finset_sum_derivation_apply {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem valueEqRepr (Φ : ω.DerivDerivationVolumeMinorData o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.integrableEqExp, LogForms.value, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem reprMemAlgebraMap (Φ : ω.DerivDerivationVolumeMinorData o ξ) (D : Derivation k K K)
    (hD : ∀ a, ω.value a o ξ D ∈ (algebraMap k K).range) (j : Fin Φ.n) :
    Φ.D.repr D j ∈ (algebraMap k K).range := by
  choose c hc using hD
  exact algebraMapMembership_20 Φ.independent _ c (fun a => by rw [hc a, valueEqRepr Φ D a]) j

private theorem nonunitsMembership_2 (O : ValuationSubring K) (hk : ∀ c, algebraMap k K c ∈ O) (c : k) {x : K}
    (hx : x ∈ O.nonunits) : c • x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [Algebra.smul_def, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (hk c))) hx

private theorem nilConsEq_13 (Φ : ω.DerivDerivationVolumeMinorData o ξ) (u : List (Fin Φ.n)) (j : Fin Φ.n) (x : K) :
    foldrToLinearMap Φ (u ++ [j]) x = foldrToLinearMap Φ u (Φ.D j x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, foldrEq_2, foldrEq_2, ih]

private theorem foldrMemNonunits (Φ : ω.DerivDerivationVolumeMinorData o ξ) (O : ValuationSubring K)
    (hk : ∀ c, algebraMap k K c ∈ O) {x : K} (hx : ∀ u, foldrToLinearMap Φ u x ∈ O.nonunits) (w : List (Derivation k K K))
    (hw : ∀ D ∈ w, ∀ a, ω.value a o ξ D ∈ (algebraMap k K).range) (u : List (Fin Φ.n)) :
    foldrToLinearMap Φ u (w.foldr (fun D f => D f) x) ∈ O.nonunits := by
  induction w generalizing u with
  | nil => exact hx u
  | cons D w ih =>
    have ih' := ih fun D' hD' => hw D' (List.mem_cons_of_mem _ hD')
    choose d hd using reprMemAlgebraMap Φ D (hw D (by simp))
    have hDy : ∀ y, D y = ∑ j, d j • Φ.D j y := fun y => by
      conv_lhs => rw [← Φ.D.sum_repr D]
      simp only [finset_sum_derivation_apply, Derivation.smul_apply, ← hd, Algebra.smul_def, smul_eq_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [List.foldr_cons, hDy, map_sum]
    exact sum_mem fun j _ => by
      rw [map_smul, ← nilConsEq_13]
      exact nonunitsMembership_2 O hk _ (ih' _)

private def fieldEqRange (Φ : ω.DerivDerivationVolumeMinorData o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (b : Fin (r + 1)) : Fin (r + 1) ⊕ (ι' × List (Fin Φ.n)) → K :=
  Sum.elim (fun l => ξ l / ξ b) fun p => foldrToLinearMap Φ p.2 (irredInProof_2 ξ σ b p.1)

private theorem aevalEqOne (Φ : ω.DerivDerivationVolumeMinorData o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.ValuationSubringAlgebraMapCondition_8 o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (T : Finset (ι' × List (Fin Φ.n))) (c : ι' × List (Fin Φ.n) → K),
      (∀ p, c p ∈ Algebra.adjoin k (Set.range (fieldEqRange Φ σ b))) ∧
      ∑ p ∈ T, c p * fieldEqRange Φ σ b (Sum.inr p) = 1 := by
  set S := Algebra.adjoin k (Set.range (fieldEqRange Φ σ b))
  have hmem : ∀ v, fieldEqRange Φ σ b v ∈ S := fun v => Algebra.subset_adjoin ⟨v, rfl⟩
  let y : ι' × List (Fin Φ.n) → S.toSubring := fun p => ⟨_, hmem (Sum.inr p)⟩
  have h1 : (1 : S.toSubring) ∈ Ideal.span (Set.range y) := by
    by_contra h
    obtain ⟨B, hAB, hsub⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.span (Set.range y))
      fun h' => h (by rw [h']; exact Submodule.mem_top)
    have hk : ∀ c, algebraMap k K c ∈ B := fun c => hAB (S.algebraMap_mem c)
    obtain ⟨i, w, hw, hvImpl⟩ := hσ B b hk hb fun l => hAB (hmem (Sum.inl l))
    have h2 := foldrMemNonunits Φ B hk (x := irredInProof_2 ξ σ b i)
      (fun u => hsub ⟨y (i, u), Ideal.subset_span ⟨(i, u), rfl⟩, rfl⟩) w hw []
    rw [gIdentity_24, ValuationSubring.mem_nonunits_iff] at h2
    exact not_le.mpr h2 hvImpl
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.support, fun p => c p, fun p => (c p).2, ?_⟩
  have := congrArg Subtype.val hc
  simpa [Finsupp.sum, y] using this

private theorem sumIdentity_736 {F : Type} [Field F] (z : PointImpl K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∑ i ∈ s, g i ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  refine ⟨sum_mem h, ?_⟩
  rw [← Finset.sum_coe_sort s g, PairForm.PosMatrixSubData.algebraMapEqSum z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.sum_coe_sort s fun i => z.val (g i)

private theorem prodIdentity_97 {F : Type} [Field F] (z : PointImpl K F) {α : Type} (s : Finset α) (g : α → K)
    (h : ∀ i ∈ s, g i ∈ z.A) : ∏ i ∈ s, g i ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  refine ⟨prod_mem h, ?_⟩
  rw [← Finset.prod_coe_sort s g, PairForm.PosMatrixSubData.prodIdentity_4 z Finset.univ (fun i : s => g i) fun i => h i i.2]
  exact Finset.prod_coe_sort s fun i => z.val (g i)

private theorem aevalBound {σ' : Type} (gen : σ' → K) (P : MvPolynomial σ' k) {F : Type} [Field F]
    (z : PointImpl K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A) (hgen : ∀ v ∈ P.vars, gen v ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hcs : ∀ m ∈ P.support, w (z.val (algebraMap k K (P.coeff m))) ≤ μ)
    (h1 : ∀ v ∈ P.vars, w (z.val (gen v)) ≤ 1) :
    aeval gen P ∈ z.A ∧ w (z.val (aeval gen P)) ≤ P.support.card * μ ∧
      (IsNonarchimedean w → w (z.val (aeval gen P)) ≤ μ) := by
  classical
  have hvar : ∀ m ∈ P.support, ∀ v ∈ m.support, v ∈ P.vars := fun m hm v hvImpl => (mem_vars v).mpr ⟨m, hm, hvImpl⟩
  set t : (σ' →₀ ℕ) → K := fun m => algebraMap k K (P.coeff m) * ∏ v ∈ m.support, gen v ^ m v with adicAbvAddLeMax_2
  have hP : aeval gen P = ∑ m ∈ P.support, t m := by simp only [aeval_def, eval₂_eq, t]
  have ht : ∀ m ∈ P.support, t m ∈ z.A ∧ w (z.val (t m)) ≤ μ := by
    intro m hm
    obtain ⟨hpmImpl, hpvImpl⟩ := prodIdentity_97 z m.support (fun v => gen v ^ m v)
      fun v hvImpl => pow_mem (hgen v (hvar m hm v hvImpl)) _
    refine ⟨mul_mem (hk _) hpmImpl, ?_⟩
    rw [adicAbvAddLeMax_2, PairForm.PosMatrixSubData.algebraMapInProof_2 z (hk _) hpmImpl, hpvImpl, map_mul, map_prod]
    refine (mul_le_mul (hcs m hm) (Finset.prod_le_one₀ (fun _ _ => w.nonneg _) fun v hvImpl => ?_)
      (Finset.prod_nonneg fun _ _ => w.nonneg _) hμ).trans (mul_one μ).le
    rw [PairForm.PosMatrixSubData.valuationEqUnder z (hgen v (hvar m hm v hvImpl)), map_pow]
    exact pow_le_one₀ (w.nonneg _) (h1 v (hvar m hm v hvImpl))
  obtain ⟨hsmImpl, hsvImpl⟩ := sumIdentity_736 z P.support t fun m hm => (ht m hm).1
  rw [hP]
  refine ⟨hsmImpl, ?_, fun hna => ?_⟩
  · rw [hsvImpl]
    calc _ ≤ ∑ m ∈ P.support, w (z.val (t m)) := w.sum_le _ _
      _ ≤ ∑ _m ∈ P.support, μ := Finset.sum_le_sum fun m hm => (ht m hm).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rw [hsvImpl]
    rcases P.support.eq_empty_or_nonempty with he | hNeInProof
    · rw [he, Finset.sum_empty, map_zero]
      exact hμ
    · obtain ⟨m, hm, hle⟩ := hna.finset_image_add_of_nonempty (fun m => z.val (t m)) hNeInProof
      exact hle.trans (ht m hm).2

theorem monicEqZero (Φ : ω.DerivDerivationVolumeMinorData o ξ) {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    (hσ : ω.ValuationSubringAlgebraMapCondition_8 o ξ σ) (b : Fin (r + 1)) (hb : ξ b ≠ 0) :
    ∃ (Y : Finset (ι' × List (Fin Φ.n))) (𝒢 : Finset K) (cs : Finset k) (M : ℕ),
      ∀ (F : Type) [Field F] (z : Arithmetic.V.PointImpl K F), (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) →
      ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ cs, w (z.val (algebraMap k K c)) ≤ μ) →
      (∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∃ y ∈ Y, 1 ≤ M * μ * w (z.val (foldrToLinearMap Φ y.2 (irredInProof_2 ξ σ b y.1))) ∧
        (IsNonarchimedean w → 1 ≤ μ * w (z.val (foldrToLinearMap Φ y.2 (irredInProof_2 ξ σ b y.1)))) := by
  classical
  obtain ⟨T, c, hcSImpl, hc1⟩ := aevalEqOne Φ σ hσ b hb
  set gen := fieldEqRange Φ σ b
  have hP : ∀ p, ∃ P : MvPolynomial (Fin (r + 1) ⊕ (ι' × List (Fin Φ.n))) k, aeval gen P = c p := fun p => by
    have := hcSImpl p
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hP
  refine ⟨T ∪ T.biUnion fun p => (P p).vars.toRight,
    T.image (fun p => gen (Sum.inr p)) ∪ T.biUnion (fun p => (P p).vars.image gen),
    T.biUnion (fun p => (P p).support.image (P p).coeff), 1 + ∑ p ∈ T, (P p).support.card, ?_⟩
  intro F _ z h𝒢 hk w μ hμ hcs hξ
  have hM : (1 : ℝ) ≤ ((1 + ∑ p ∈ T, (P p).support.card : ℕ) : ℝ) := by
    push_cast
    linarith [(Finset.sum_nonneg fun p _ => Nat.cast_nonneg (P p).support.card :
      (0 : ℝ) ≤ ∑ p ∈ T, ((P p).support.card : ℝ))]
  have hgA : ∀ p ∈ T, ∀ v ∈ (P p).vars, gen v ∈ z.A := fun p hp v hvImpl =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hvImpl⟩))
  have hyA : ∀ p ∈ T, gen (Sum.inr p) ∈ z.A := fun p hp =>
    h𝒢 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  by_cases hbig : ∃ p ∈ T, ∃ q ∈ (P p).vars.toRight, 1 ≤ w (z.val (gen (Sum.inr q)))
  · obtain ⟨p, hp, q, hq, h1⟩ := hbig
    refine ⟨q, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩), ?_, fun _ => ?_⟩
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) (one_le_mul_of_one_le_of_one_le hM hμ))
    · exact h1.trans (le_mul_of_one_le_left (w.nonneg _) hμ)
  push_neg at hbig
  have hVarsEqBy : ∀ p ∈ T, ∀ v ∈ (P p).vars, w (z.val (gen v)) ≤ 1 := by
    intro p hp v hvImpl
    cases v with
    | inl l => exact hξ l
    | inr q => exact (hbig p hp q (Finset.mem_toRight.mpr hvImpl)).le
  have hbound : ∀ p ∈ T, c p ∈ z.A ∧ w (z.val (c p)) ≤ (P p).support.card * μ ∧
      (IsNonarchimedean w → w (z.val (c p)) ≤ μ) := fun p hp => by
    rw [← hP p]
    exact aevalBound gen (P p) z hk (hgA p hp) w (by linarith)
      (fun m hm => hcs _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ hm⟩)) (hVarsEqBy p hp)
  have hsum := sumIdentity_736 z T (fun p => c p * gen (Sum.inr p)) fun p hp => mul_mem (hbound p hp).1 (hyA p hp)
  rw [hc1, PairForm.PosMatrixSubData.valuationEqOne] at hsum
  have htermImpl : ∀ p ∈ T, z.val (c p * gen (Sum.inr p)) = z.val (c p) * z.val (gen (Sum.inr p)) := fun p hp =>
    PairForm.PosMatrixSubData.algebraMapInProof_2 z (hbound p hp).1 (hyA p hp)
  have hT : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by simp [h] at hc1
  obtain ⟨q, hLogLePow_13, hIsMaximalIdentity⟩ := T.exists_max_image (fun p => w (z.val (gen (Sum.inr p)))) hT
  have honeImpl : (1 : ℝ) = w (∑ p ∈ T, z.val (c p * gen (Sum.inr p))) := by rw [← hsum.2, map_one]
  refine ⟨q, Finset.mem_union_left _ hLogLePow_13, ?_, fun hna => ?_⟩
  · have h1 : (1 : ℝ) ≤ (∑ p ∈ T, ((P p).support.card : ℝ)) * μ * w (z.val (gen (Sum.inr q))) := by
      rw [Finset.sum_mul, Finset.sum_mul, honeImpl]
      refine (w.sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [htermImpl p hp, map_mul]
      exact mul_le_mul (hbound p hp).2.1 (hIsMaximalIdentity p hp) (w.nonneg _) (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (w.nonneg _))
    push_cast
    linarith
  · obtain ⟨p, hp, hle⟩ := hna.finset_image_add_of_nonempty (fun p => z.val (c p * gen (Sum.inr p))) hT
    rw [honeImpl]
    refine hle.trans ?_
    rw [htermImpl p hp, map_mul]
    exact mul_le_mul ((hbound p hp).2.2 hna) (hIsMaximalIdentity p hp) (w.nonneg _) (by linarith)

end CorollariesLogCotangentCondition_16
end Corollaries.LogCotangent
