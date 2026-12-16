module
public import P.EffectiveHeightBounds.LinearRecurrences.NumberFieldPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open Complex

private lemma isCompactInProof_5 (n : ℕ) : IsCompact {x : Fin n → ℂ | ArithmeticRothCondition_2 x} := by
  have h : {x : Fin n → ℂ | ArithmeticRothCondition_2 x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [ArithmeticRothCondition_2, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere _ _

private lemma powGt_84 {n : ℕ} (k : Fin n) (p : ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => x k ^ p) {x | ArithmeticRothCondition_2 x} :=
  (continuous_apply k).continuousOn.zpow₀ p fun x hx => Or.inl fun h => by
    have h1 : ‖x k‖ = 1 := hx k
    rw [h, norm_zero] at h1
    exact zero_ne_one h1

private lemma continuousOnInProof_17 {n : ℕ} (b : Fin n → ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => arithmeticRoth_11 x b) {x | ArithmeticRothCondition_2 x} := by
  unfold arithmeticRoth_11
  exact continuousOn_finsetProd _ fun k _ => powGt_84 k (b k)

private lemma continuousOnGtAdd {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (D : ℕ)
    (t : ℝ) :
    ContinuousOn (fun x => (arithmeticRoth_16 c e x).re + t * arithmeticRoth_43 D x) {x | ArithmeticRothCondition_2 x} := by
  unfold arithmeticRoth_16 arithmeticRoth_43
  refine ContinuousOn.add (continuous_re.comp_continuousOn ?_) (continuousOn_const.mul ?_)
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (continuousOnInProof_17 _)
  · exact continuousOn_finsetSum _ fun k _ => continuous_re.comp_continuousOn
      ((powGt_84 k _).add (powGt_84 k _))

private def cexpInProof_21 {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) : Fin n → ℂ :=
  fun k => x k * cexp (θ * ((δ k : ℂ) * I))

private lemma cexpInProof_22 {n : ℕ} {x : Fin n → ℂ} (hx : ArithmeticRothCondition_2 x) (δ : Fin n → ℤ)
    (θ : ℝ) : ArithmeticRothCondition_2 (cexpInProof_21 x δ θ) := by
  intro k
  have h : (θ : ℂ) * ((δ k : ℂ) * I) = ((θ * δ k : ℝ) : ℂ) * I := by push_cast; ring
  change ‖x k * cexp (θ * ((δ k : ℂ) * I))‖ = 1
  rw [norm_mul, hx k, h, norm_exp_ofReal_mul_I, one_mul]

private lemma cexpEqX {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) : cexpInProof_21 x δ 0 = x := by
  funext k
  simp [cexpInProof_21]

private lemma cexpIdentity_43 {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) (k : Fin n)
    (p : ℤ) : cexpInProof_21 x δ θ k ^ p = x k ^ p * cexp (θ * (((p * δ k : ℤ) : ℂ) * I)) := by
  change (x k * cexp (θ * ((δ k : ℂ) * I))) ^ p = _
  rw [mul_zpow, ← exp_int_mul]
  congr 2
  push_cast
  ring

private lemma cexpIdentity_45 {n : ℕ} (x : Fin n → ℂ) (δ b : Fin n → ℤ) (θ : ℝ) :
    arithmeticRoth_11 (cexpInProof_21 x δ θ) b =
      arithmeticRoth_11 x b * cexp (θ * (((∑ k, b k * δ k : ℤ) : ℂ) * I)) := by
  simp only [arithmeticRoth_11, cexpIdentity_43, Finset.prod_mul_distrib, ← exp_sum]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

private lemma hasDerivAtGtCexp {ι : Type*} (S : Finset ι) (a r : ι → ℂ) :
    HasDerivAt (fun θ : ℝ => ∑ i ∈ S, a i * cexp (θ * (r i * I)))
      (∑ i ∈ S, a i * (r i * I)) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * (r i * I)) (1 * (r i * I)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const _
  simpa using h1.cexp.const_mul (a i)

private lemma cexpIdentity_38 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    arithmeticRoth_16 c e (cexpInProof_21 x δ θ) = ∑ i, c i * arithmeticRoth_11 x (e i) *
      cexp (θ * (((∑ k, e i k * δ k : ℤ) : ℂ) * I)) := by
  simp only [arithmeticRoth_16, cexpIdentity_45, mul_assoc]

private lemma cexpIdentity_35 {s : ℕ} (D : ℕ) (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    arithmeticRoth_43 D (cexpInProof_21 x δ θ) =
      (∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
        ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I))).re := by
  simp only [arithmeticRoth_43, cexpIdentity_43, ← Finset.sum_add_distrib, re_sum]

private lemma powEqStarRingEnd {z : ℂ} (hz : ‖z‖ = 1) (D : ℕ) :
    z ^ (-(D : ℤ)) = (starRingEnd ℂ) (z ^ (D : ℤ)) := by
  have h : normSq (z ^ (D : ℤ)) = 1 := by
    rw [normSq_eq_norm_sq, norm_zpow, hz, one_zpow, one_pow]
  rw [zpow_neg, inv_def, h, inv_one, ofReal_one, mul_one]

private lemma starRingEndEqMul (S w : ℂ) (D : ℕ) {t : ℝ} (ht : 0 < t) (hD : D ≠ 0)
    (h1 : (I * S).im = 0) (h2 : (I * S + t * (I * D * (w - (starRingEnd ℂ) w))).re = 0) :
    w - (starRingEnd ℂ) w = -(1 / (t * D)) * S := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  simp at h1 h2
  apply Complex.ext
  · simp [h1]
  · simp [h1]
    field_simp
    linarith

theorem isCompactExistsIsMinOn : ArithmeticRothCondition_32 := by
  intro s m c e hRealEqTrue D t ht
  have hNeInProof : ({x | ArithmeticRothCondition_2 x} : Set (Fin s → ℂ)).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  obtain ⟨x, hxTImpl, hminImpl⟩ :=
    (isCompactInProof_5 s).exists_isMinOn hNeInProof (continuousOnGtAdd c e D t)
  refine ⟨x, hxTImpl, fun y hy => hminImpl hy, fun j => ?_⟩
  set S := ∑ i, (e i j : ℂ) * c i * arithmeticRoth_11 x (e i) with hS
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp
  set δ : Fin s → ℤ := Pi.single j 1 with hδ
  have hsum : ∀ b : Fin s → ℤ, ∑ k, b k * δ k = b j := by
    intro b
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
  set F : ℝ → ℂ := fun θ => arithmeticRoth_16 c e (cexpInProof_21 x δ θ) with hF
  have finiteDimensionalInProof_43 : HasDerivAt F (I * S) 0 := by
    have h := hasDerivAtGtCexp Finset.univ (fun i => c i * arithmeticRoth_11 x (e i))
      (fun i => ((∑ k, e i k * δ k : ℤ) : ℂ))
    simp only [hsum] at h
    convert h using 1
    · funext θ
      simp only [hF, cexpIdentity_38, hsum]
    · rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  set P : ℝ → ℂ := fun θ =>
    ∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
      ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I)) with hP
  have hNatDegreeLeN : HasDerivAt P (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ)))) 0 := by
    have h := (hasDerivAtGtCexp Finset.univ (fun k => x k ^ (D : ℤ))
      (fun k => (((D : ℤ) * δ k : ℤ) : ℂ))).add
      (hasDerivAtGtCexp Finset.univ (fun k => x k ^ (-(D : ℤ)))
      (fun k => ((-(D : ℤ) * δ k : ℤ) : ℂ)))
    convert h using 1
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk],
      Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
    ring
  have hG : HasDerivAt (fun θ => (F θ + t * P θ).re)
      ((I * S + t * (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ))))).re) 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (finiteDimensionalInProof_43.add (hNatDegreeLeN.const_mul (t : ℂ)))
  have hloc : IsLocalMin (fun θ => (F θ + t * P θ).re) 0 := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have key : ∀ θ' : ℝ, (F θ' + t * P θ').re =
        (arithmeticRoth_16 c e (cexpInProof_21 x δ θ')).re + t * arithmeticRoth_43 D (cexpInProof_21 x δ θ') := by
      intro θ'
      simp only [hF, hP, cexpIdentity_35, add_re, re_ofReal_mul]
    change (F 0 + t * P 0).re ≤ (F θ + t * P θ).re
    rw [key, key, cexpEqX]
    exact hminImpl (cexpInProof_22 hxTImpl δ θ)
  have h2 := hloc.hasDerivAt_eq_zero hG
  have h1 : (I * S).im = 0 := by
    have hc : HasDerivAt (fun θ => (F θ).im) (I * S).im 0 :=
      imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) finiteDimensionalInProof_43
    have hz : (fun θ => (F θ).im) = fun _ => (0 : ℝ) := by
      funext θ
      exact hRealEqTrue _ (cexpInProof_22 hxTImpl δ θ)
    rw [hz] at hc
    exact hc.unique (hasDerivAt_const _ _)
  rw [powEqStarRingEnd (hxTImpl j)] at h2 ⊢
  exact starRingEndEqMul S _ D ht hD.ne' h1 h2

end Arithmetic.Roth.Subspace
