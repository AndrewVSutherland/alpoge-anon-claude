module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition6

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial Finset

variable {d : ℕ}

private def mvPolynomialEval_39 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) : Finset ℂ :=
  (F.map (MvPolynomial.eval s)).roots.toFinset

private def arithmeticAbelianHeights_322 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (v : (Fin d → ℂ) × ℂ → ℂ)
    (k : ℕ) (s : Fin d → ℂ) : ℂ :=
  ∑ r ∈ mvPolynomialEval_39 F s, v (s, r) * r ^ k

private theorem mvPolynomialIff_30 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (s : Fin d → ℂ) (y : ℂ) : y ∈ mvPolynomialEval_39 F s ↔ mvPolynomialInProof_21 F s y = 0 := by
  rw [mvPolynomialEval_39, Multiset.mem_toFinset, Polynomial.mem_roots (hF.map _).ne_zero]
  rfl

private theorem natDegreeIdentity_36 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) :
    #(mvPolynomialEval_39 F s) = F.natDegree := by
  rw [mvPolynomialEval_39, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    IsAlgClosed.card_roots_eq_natDegree, hF.natDegree_map]

private theorem mvPolynomialEqProd_5 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) (y : ℂ) :
    mvPolynomialInProof_21 F s y = ∏ r ∈ mvPolynomialEval_39 F s, (y - r) := by
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hF.map
    (MvPolynomial.eval s)) IsAlgClosed.card_roots_eq_natDegree
  rw [mvPolynomialInProof_21, ← hp, Polynomial.eval_multiset_prod, Multiset.map_map, mvPolynomialEval_39,
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (Polynomial.nodup_roots hs).dedup]
  simp

private theorem normStrictBound_10 {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    {s : Fin d → ℂ} (hs : (F.map (MvPolynomial.eval s)).Separable) {y : ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ‖mvPolynomialInProof_21 F s y‖ < ε ^ F.natDegree) :
    ∃ r ∈ mvPolynomialEval_39 F s, ‖y - r‖ < ε := by
  by_contra hNeInProof
  simp only [not_exists, not_and, not_lt] at hNeInProof
  refine h.not_ge ?_
  rw [mvPolynomialEqProd_5 hF hs, norm_prod, ← natDegreeIdentity_36 hF hs, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hε) hNeInProof

private theorem rangeIdentity_67 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : mvPolynomialInProof_21 F s y =
      ∑ j ∈ range (F.natDegree + 1), MvPolynomial.eval s (F.coeff j) * y ^ j := by
  rw [mvPolynomialInProof_21, Polynomial.eval_eq_sum_range'
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem continuousInProof_4 (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => mvPolynomialInProof_21 F p.1 p.2 := by
  simp_rw [rangeIdentity_67]
  exact continuous_finsetSum _ fun j _ =>
    ((MvPolynomial.continuous_eval (p := F.coeff j)).comp continuous_fst).mul
      (continuous_snd.pow j)

private theorem evalDistinct_38 {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {v : (Fin d → ℂ) × ℂ → ℂ}
    (hvImpl : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ mvPolynomialInProof_21 F p.1 p.2 = 0})
    (k : ℕ) : ContinuousOn (arithmeticAbelianHeights_322 F v k) {s : Fin d → ℂ | eval s D ≠ 0} := by
  have hU : IsOpen {s : Fin d → ℂ | eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval (p := D)) continuous_const
  refine hU.continuousOn_iff.2 fun s₀ hs₀ => ?_
  set C := {p : (Fin d → ℂ) × ℂ | eval p.1 D ≠ 0 ∧ mvPolynomialInProof_21 F p.1 p.2 = 0} with hC
  set g : (Fin d → ℂ) × ℂ → ℂ := fun p => v p * p.2 ^ k with finitePlaceLog_9
  have hg : ContinuousOn g C := hvImpl.mul (continuous_snd.pow k).continuousOn
  set n := F.natDegree with hn
  set R₀ := mvPolynomialEval_39 F s₀ with hR₀
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have existsCongr : 0 < η / (n + 1) := by positivity
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ p ∈ C,
      dist p (s₀, a) < ε → dist (g p) (g (s₀, a)) < η / (n + 1) := by
    refine (Filter.eventually_all_finset R₀).2 fun a ha => ?_
    have matrixIdentity_56 : (s₀, a) ∈ C := ⟨hs₀, (mvPolynomialIff_30 hF s₀ a).1 ha⟩
    obtain ⟨δ, hδ, hMulBound_32⟩ := Metric.continuousWithinAt_iff.1 (hg _ matrixIdentity_56) _ existsCongr
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hδ)] with ε hε p hp hpd
    exact hMulBound_32 hp (hpd.trans hε)
  have h3 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ R₀, ∀ b ∈ R₀,
      a ≠ b → 2 * ε < ‖a - b‖ := by
    refine (Filter.eventually_all_finset R₀).2 fun a _ => ?_
    refine (Filter.eventually_all_finset R₀).2 fun b _ => ?_
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall fun _ h => absurd hab h
    · have hpos : 0 < ‖a - b‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hab))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε _
      linarith
  obtain ⟨ε, hε0, hSingleEqBy, hAndInProof_3⟩ := (h1.and (h2.and h3)).exists
  have valuationAlgebraMap_5 : ∀ a ∈ R₀, ∀ᶠ s in nhds s₀, ‖mvPolynomialInProof_21 F s a‖ < ε ^ n := by
    intro a ha
    have hcont : Continuous fun s => mvPolynomialInProof_21 F s a :=
      (continuousInProof_4 F).comp (continuous_id.prodMk continuous_const)
    have h0 : ‖mvPolynomialInProof_21 F s₀ a‖ < ε ^ n := by
      rw [(mvPolynomialIff_30 hF s₀ a).1 ha, norm_zero]
      exact pow_pos hε0 n
    exact (hcont.norm.tendsto s₀).eventually (eventually_lt_nhds h0)
  filter_upwards [hU.mem_nhds hs₀, Metric.ball_mem_nhds s₀ hε0,
    (Filter.eventually_all_finset R₀).2 valuationAlgebraMap_5] with s hs hsbImpl hsn
  have hCross_2 := hsep s hs
  have hCross := hsep s₀ hs₀
  choose! τ hSubgroupIdentity_9 crossInProof using fun a (ha : a ∈ R₀) =>
    normStrictBound_10 hF hCross_2 hε0.le (hsn a ha)
  have hinj : ∀ a ∈ R₀, ∀ b ∈ R₀, τ a = τ b → a = b := by
    intro a ha b hb hab
    by_contra hNeInProof
    have hlt := hAndInProof_3 a ha b hb hNeInProof
    have : ‖a - b‖ < 2 * ε := by
      calc ‖a - b‖ = ‖(a - τ a) - (b - τ b)‖ := by rw [hab]; congr 1; ring
        _ ≤ ‖a - τ a‖ + ‖b - τ b‖ := norm_sub_le _ _
        _ < 2 * ε := by linarith [crossInProof a ha, crossInProof b hb]
    linarith
  have himage : R₀.image τ = mvPolynomialEval_39 F s := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      exact hSubgroupIdentity_9 a ha
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h),
        natDegreeIdentity_36 hF hCross_2, hR₀, natDegreeIdentity_36 hF hCross]
  have hsum : arithmeticAbelianHeights_322 F v k s = ∑ a ∈ R₀, g (s, τ a) := by
    rw [arithmeticAbelianHeights_322, ← himage, Finset.sum_image hinj]
  have hInfinitePlaceEqLog : arithmeticAbelianHeights_322 F v k s₀ = ∑ a ∈ R₀, g (s₀, a) := rfl
  have htermImpl : ∀ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ ≤ η / (n + 1) := by
    intro a ha
    rw [← dist_eq_norm]
    have hmemC : (s, τ a) ∈ C := ⟨hs, (mvPolynomialIff_30 hF s (τ a)).1 (hSubgroupIdentity_9 a ha)⟩
    refine (hSingleEqBy a ha (s, τ a) hmemC ?_).le
    rw [Prod.dist_eq]
    refine max_lt (Metric.mem_ball.1 hsbImpl) ?_
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    exact crossInProof a ha
  rw [dist_eq_norm, hsum, hInfinitePlaceEqLog, ← Finset.sum_sub_distrib]
  calc ‖∑ a ∈ R₀, (g (s, τ a) - g (s₀, a))‖ ≤ ∑ a ∈ R₀, ‖g (s, τ a) - g (s₀, a)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ R₀, η / (n + 1) := Finset.sum_le_sum htermImpl
    _ = n * (η / (n + 1)) := by
        rw [Finset.sum_const, hR₀, natDegreeIdentity_36 hF hCross, nsmul_eq_mul]
    _ < η := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

private def mvPolynomialEval_37 (D : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ →+* ({s : Fin d → ℂ // eval s D ≠ 0} → ℂ) :=
  RingHom.pi fun s => MvPolynomial.eval s.1

private theorem evalEqMvPolynomial_8 {D : MvPolynomial (Fin d) ℂ}
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) (x : {s : Fin d → ℂ // eval s D ≠ 0} → ℂ)
    (s : {s : Fin d → ℂ // eval s D ≠ 0}) :
    P.eval₂ (mvPolynomialEval_37 D) x s = (P.map (MvPolynomial.eval s.1)).eval (x s) := by
  rw [Polynomial.eval_map]
  change Pi.evalRingHom (fun _ => ℂ) s (P.eval₂ (mvPolynomialEval_37 D) x) = _
  rw [Polynomial.hom_eval₂]
  have h : (Pi.evalRingHom (fun _ => ℂ) s).comp (mvPolynomialEval_37 D) = MvPolynomial.eval s.1 :=
    RingHom.ext fun _ => rfl
  rw [h]
  rfl

private theorem evalNeMvPolynomial {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic)
    (hsep : ∀ s : Fin d → ℂ, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    {Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ))} {v : (Fin d → ℂ) × ℂ → ℂ}
    (hQ : Q.Monic)
    (oneLeExpExp : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 D ≠ 0 → mvPolynomialInProof_21 F p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0)
    (k : ℕ) : ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧
      ∀ s : Fin d → ℂ, eval s D ≠ 0 →
        (P.map (MvPolynomial.eval s)).eval (arithmeticAbelianHeights_322 F v k s) = 0 := by
  let U := {s : Fin d → ℂ // eval s D ≠ 0}
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (U → ℂ) := (mvPolynomialEval_37 D).toAlgebra
  have halg : algebraMap (MvPolynomial (Fin d) ℂ) (U → ℂ) = mvPolynomialEval_37 D := rfl
  let σ : ∀ s : U, Fin F.natDegree ≃ mvPolynomialEval_39 F s.1 := fun s =>
    (Finset.equivFinOfCardEq (natDegreeIdentity_36 hF (hsep s.1 s.2))).symm
  let Y : Fin F.natDegree → U → ℂ := fun i s => (σ s i : ℂ)
  let W : Fin F.natDegree → U → ℂ := fun i s => v (s.1, Y i s)
  have hMvPolynomialIdentity_120 : ∀ i s, mvPolynomialInProof_21 F s.1 (Y i s) = 0 := fun i s =>
    (mvPolynomialIff_30 hF _ _).1 (σ s i).2
  have hY : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Y i) := fun i =>
    ⟨F, hF, funext fun s => by
      rw [halg, evalEqMvPolynomial_8]
      exact hMvPolynomialIdentity_120 i s⟩
  have hW : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (W i) := by
    intro i
    let S := integralClosure (MvPolynomial (Fin d) ℂ) (U → ℂ)
    let φ : Polynomial (MvPolynomial (Fin d) ℂ) →+* S :=
      (Polynomial.aeval (⟨Y i, (mem_integralClosure_iff _ _).2 (hY i)⟩ : S)).toRingHom
    refine isIntegral_trans (A := S) _ ⟨Q.map φ, hQ.map φ, funext fun s => ?_⟩
    rw [Polynomial.eval₂_map]
    change Pi.evalRingHom (fun _ => ℂ) s (Q.eval₂ ((algebraMap S (U → ℂ)).comp φ) (W i)) = 0
    rw [Polynomial.hom_eval₂]
    have hφ : (Pi.evalRingHom (fun _ : U => ℂ) s).comp ((algebraMap S (U → ℂ)).comp φ) =
        Polynomial.eval₂RingHom (MvPolynomial.eval s.1) (Y i s) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          Polynomial.aeval_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rfl
      · simp [φ]
    rw [hφ]
    have h := oneLeExpExp (s.1, Y i s) s.2 (hMvPolynomialIdentity_120 i s)
    rwa [Polynomial.eval_map] at h
  have hE : (fun s : U => arithmeticAbelianHeights_322 F v k s.1) = ∑ i, W i * Y i ^ k := by
    funext s
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
    rw [arithmeticAbelianHeights_322, ← Finset.sum_coe_sort (mvPolynomialEval_39 F s.1)]
    exact ((σ s).sum_comp (fun r : mvPolynomialEval_39 F s.1 => v (s.1, r) * (r : ℂ) ^ k)).symm
  have hIsIntegralEqBy_13 : IsIntegral (MvPolynomial (Fin d) ℂ) (fun s : U => arithmeticAbelianHeights_322 F v k s.1) := by
    rw [hE, ← mem_integralClosure_iff]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _
      ((mem_integralClosure_iff _ _).2 (hW i))
      (Subalgebra.pow_mem _ ((mem_integralClosure_iff _ _).2 (hY i)) k)
  obtain ⟨P, hSubringGtMvPolynomial, hP⟩ := hIsIntegralEqBy_13
  refine ⟨P, hSubringGtMvPolynomial, fun s hs => ?_⟩
  have h := congrFun hP ⟨s, hs⟩
  rw [halg, evalEqMvPolynomial_8] at h
  exact h

private theorem logDistinct {F : Polynomial (MvPolynomial (Fin d) ℂ)} (hF : F.Monic)
    (hirr : Irreducible F) :
    ∃ (H K : Polynomial (MvPolynomial (Fin d) ℂ)) (B : MvPolynomial (Fin d) ℂ), B ≠ 0 ∧
      H * Polynomial.derivative F + K * F = Polynomial.C B := by
  let L := FractionRing (MvPolynomial (Fin d) ℂ)
  have hIrreducibleIdentity_5 : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) ℂ) L)) :=
    (hF.irreducible_iff_irreducible_map_fraction_map).1 hirr
  obtain ⟨a, b, hab⟩ := hIrreducibleIdentity_5.separable
  obtain ⟨α, hα, ha⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a
  obtain ⟨β, hβ, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b
  refine ⟨Polynomial.C α *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) b,
    Polynomial.C β *
      IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin d) ℂ)) a, α * β,
    mul_ne_zero (nonZeroDivisors.ne_zero hα) (nonZeroDivisors.ne_zero hβ), ?_⟩
  apply Polynomial.map_injective (algebraMap (MvPolynomial (Fin d) ℂ) L)
    (IsFractionRing.injective (MvPolynomial (Fin d) ℂ) L)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at ha hb
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb,
    ← Polynomial.derivative_map, map_mul]
  linear_combination (Polynomial.C (algebraMap _ L α) * Polynomial.C (algebraMap _ L β)) * hab

private def polynomialMvPolynomial_36 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ j ∈ range (F.natDegree + 1),
    if k < j then Polynomial.C (F.coeff j) * Polynomial.X ^ (j - 1 - k) else 0

private theorem mvPolynomialIdentity_118 (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : mvPolynomialInProof_21 (P * R) s y = mvPolynomialInProof_21 P s y * mvPolynomialInProof_21 R s y := by
  simp [mvPolynomialInProof_21]

private theorem mvPolynomialIdentity_416 (P R : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : mvPolynomialInProof_21 (P + R) s y = mvPolynomialInProof_21 P s y + mvPolynomialInProof_21 R s y := by
  simp [mvPolynomialInProof_21]

private theorem mvPolynomialEqEval_11 (c : MvPolynomial (Fin d) ℂ) (s : Fin d → ℂ) (y : ℂ) :
    mvPolynomialInProof_21 (Polynomial.C c) s y = eval s c := by
  simp [mvPolynomialInProof_21]

private theorem mvPolynomialIdentity_506 (t : Finset ℕ) (P : ℕ → Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : mvPolynomialInProof_21 (∑ k ∈ t, P k) s y = ∑ k ∈ t, mvPolynomialInProof_21 (P k) s y := by
  simp only [mvPolynomialInProof_21, Polynomial.eval_map, Polynomial.eval₂_finsetSum]

private theorem mvPolynomialEqRange_8 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ)
    (s : Fin d → ℂ) (y : ℂ) : mvPolynomialInProof_21 (polynomialMvPolynomial_36 F k) s y =
      ∑ j ∈ range (F.natDegree + 1),
        if k < j then eval s (F.coeff j) * y ^ (j - 1 - k) else 0 := by
  rw [polynomialMvPolynomial_36, mvPolynomialIdentity_506]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mvPolynomialIdentity_118, mvPolynomialEqEval_11]
    simp [mvPolynomialInProof_21]
  · simp [mvPolynomialInProof_21]

private theorem rangeEqMvPolynomial_2 {F : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hF : F.Monic) {s : Fin d → ℂ} (v : (Fin d → ℂ) × ℂ → ℂ) {y : ℂ}
    (hy : y ∈ mvPolynomialEval_39 F s) :
    ∑ k ∈ range F.natDegree, arithmeticAbelianHeights_322 F v k s * mvPolynomialInProof_21 (polynomialMvPolynomial_36 F k) s y =
      v (s, y) * mvPolynomialInProof_21 (Polynomial.derivative F) s y := by
  set n := F.natDegree
  let cross : ℂ → ℂ := fun r => ∑ j ∈ range (n + 1),
    eval s (F.coeff j) * ∑ i ∈ range j, r ^ i * y ^ (j - 1 - i)
  have hPowIdentity_9 : ∀ r, ∑ k ∈ range n, r ^ k * mvPolynomialInProof_21 (polynomialMvPolynomial_36 F k) s y = cross r := by
    intro r
    simp_rw [mvPolynomialEqRange_8, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hRangeIdentity_5 : (range n).filter (· < j) = range j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, hRangeIdentity_5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmul : ∀ r, cross r * (r - y) = mvPolynomialInProof_21 F s r - mvPolynomialInProof_21 F s y := by
    intro r
    rw [rangeIdentity_67, rangeIdentity_67, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Commute.geom_sum₂_mul (Commute.all r y), mul_sub]
  have hself : cross y = mvPolynomialInProof_21 (Polynomial.derivative F) s y := by
    rw [mvPolynomialInProof_21, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) (n + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [geom_sum₂_self, Polynomial.coeff_map]
    ring
  have hzeroImpl : ∀ r ∈ mvPolynomialEval_39 F s, r ≠ y → cross r = 0 := by
    intro r hr hNeInProof
    have h := hmul r
    rw [(mvPolynomialIff_30 hF s r).1 hr, (mvPolynomialIff_30 hF s y).1 hy, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hNeInProof)
  calc ∑ k ∈ range n, arithmeticAbelianHeights_322 F v k s * mvPolynomialInProof_21 (polynomialMvPolynomial_36 F k) s y
      = ∑ r ∈ mvPolynomialEval_39 F s, v (s, r) *
          ∑ k ∈ range n, r ^ k * mvPolynomialInProof_21 (polynomialMvPolynomial_36 F k) s y := by
        simp_rw [arithmeticAbelianHeights_322, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ r ∈ mvPolynomialEval_39 F s, v (s, r) * cross r := by simp_rw [hPowIdentity_9]
    _ = v (s, y) * cross y := Finset.sum_eq_single_of_mem y hy fun r hr hNeInProof => by
        rw [hzeroImpl r hr hNeInProof, mul_zero]
    _ = v (s, y) * mvPolynomialInProof_21 (Polynomial.derivative F) s y := by rw [hself]

theorem hbaseLogDistinct : ArithmeticAbelianHeightsCondition_412 := by
  intro hbase d F D hF hirr hD hsep Q v hQ oneLeExpExp hvImpl
  obtain ⟨H, K, B, hB, hHK⟩ := logDistinct hF hirr
  have hc : ∀ k, ∃ c : MvPolynomial (Fin d) ℂ,
      ∀ s : Fin d → ℂ, eval s D ≠ 0 → arithmeticAbelianHeights_322 F v k s = eval s c := by
    intro k
    obtain ⟨P, hP, hRangeIdentity_14⟩ := evalNeMvPolynomial hF hsep hQ oneLeExpExp k
    exact hbase d D P (arithmeticAbelianHeights_322 F v k) hD hP hRangeIdentity_14 (evalDistinct_38 hF hsep hvImpl k)
  choose c hc using hc
  refine ⟨B, H * ∑ k ∈ range F.natDegree, Polynomial.C (c k) * polynomialMvPolynomial_36 F k, hB, ?_⟩
  rintro ⟨s, y⟩ hs hy
  dsimp only at hs hy ⊢
  have key := rangeEqMvPolynomial_2 hF v ((mvPolynomialIff_30 hF s y).2 hy)
  have h1 := congrArg (fun P => mvPolynomialInProof_21 P s y) hHK
  simp only [mvPolynomialIdentity_416, mvPolynomialIdentity_118, mvPolynomialEqEval_11, hy, mul_zero, add_zero] at h1
  rw [← h1, mvPolynomialIdentity_118, mvPolynomialIdentity_506, mul_assoc, mul_comm (mvPolynomialInProof_21 _ s y) (v (s, y)), ← key]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mvPolynomialIdentity_118, mvPolynomialEqEval_11, hc k s hs]

end Arithmetic.AbelianHeights
