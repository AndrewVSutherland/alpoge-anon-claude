module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition2

public section

namespace Arithmetic.Variants.ModularFormHeights

open UpperHalfPlane ModularForm EisensteinSeries ModularFormClass MvPolynomial Filter Function
  CongruenceSubgroup
open scoped MatrixGroups Manifold

namespace ModularFormGammaCondition_2

private noncomputable def domainGtNull (N : ℕ) : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | Periodic (f ∘ ofComplex) N ∧ MDiff f ∧ IsBoundedAtImInfty f}
  mul_mem' := fun {_ _} hf hg => ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, hf.2.2.mul hg.2.2⟩
  add_mem' := fun {_ _} hf hg => ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩
  algebraMap_mem' c := ⟨fun _ => rfl, mdifferentiable_const, atImInfty.const_boundedAtFilter c⟩

private lemma analyticAtCuspFunction_4 {N : ℕ} (hN : 1 ≤ N) {f : ℍ → ℂ} (hf : f ∈ domainGtNull N) :
    AnalyticAt ℂ (cuspFunction N f) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (by exact_mod_cast hN) hf.1 hf.2.1 hf.2.2

private noncomputable def powerSeries_37 (N : ℕ) (hN : 1 ≤ N) : domainGtNull N →ₐ[ℂ] PowerSeries ℂ where
  toFun f := qExpansion N f
  map_one' := qExpansion_one _
  map_mul' f g := qExpansion_mul (analyticAtCuspFunction_4 hN f.2) (analyticAtCuspFunction_4 hN g.2)
  map_zero' := qExpansion_zero _
  map_add' f g := qExpansion_add (analyticAtCuspFunction_4 hN f.2) (analyticAtCuspFunction_4 hN g.2)
  commutes' c := by
    have h : ((algebraMap ℂ (domainGtNull N) c : domainGtNull N) : ℍ → ℂ) = c • (1 : ℍ → ℂ) := by
      ext; simp
    rw [h, qExpansion_smul (analyticAtCuspFunction_4 hN (domainGtNull N).one_mem), qExpansion_one,
      Algebra.algebraMap_eq_smul_one]

private lemma polynomialIdentity_6 {N : ℕ} {J : Type} (G : J → domainGtNull N) (R : MvPolynomial J ℂ) :
    ((aeval G R : domainGtNull N) : ℍ → ℂ) = aeval (fun j => (G j : ℍ → ℂ)) R :=
  comp_aeval_apply G (domainGtNull N).val R

private lemma qExpansionAeval {N : ℕ} (hN : 1 ≤ N) {J : Type} (G : J → domainGtNull N)
    (R : MvPolynomial J ℂ) :
    qExpansion N ((aeval G R : domainGtNull N) : ℍ → ℂ) = aeval (fun j => qExpansion N (G j : ℍ → ℂ)) R :=
  comp_aeval_apply G (powerSeries_37 N hN) R

private lemma mvPolynomialIdentity_18 {J : Type} (σ : ℂ →+* ℂ) (a : J → PowerSeries ℂ) (R : MvPolynomial J ℂ) :
    PowerSeries.map σ (aeval a R) = aeval (fun j => PowerSeries.map σ (a j)) (R.map σ) := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma renameEqZero_7 {N : ℕ} (hN : 1 ≤ N) {J : Type} (G : J → domainGtNull N)
    (σ : ℂ →+* ℂ) (f : J → J)
    (hG : ∀ j, qExpansion N (G (f j) : ℍ → ℂ) = PowerSeries.map σ (qExpansion N (G j : ℍ → ℂ)))
    (R : MvPolynomial J ℂ) (hR : aeval (fun j => (G j : ℍ → ℂ)) R = 0) :
    aeval (fun j => (G j : ℍ → ℂ)) (rename f (R.map σ)) = 0 := by
  have hF : qExpansion N ((aeval G (rename f (R.map σ)) : domainGtNull N) : ℍ → ℂ) = 0 := by
    rw [qExpansionAeval hN, aeval_rename]
    simp only [comp_def, hG]
    rw [← mvPolynomialIdentity_18, ← qExpansionAeval hN, polynomialIdentity_6, hR, qExpansion_zero, map_zero]
  rw [← polynomialIdentity_6]
  have hmem := (aeval G (rename f (R.map σ))).2
  exact (UpperHalfPlane.qExpansion_eq_zero_iff (by exact_mod_cast hN) hmem.1 hmem.2.1 hmem.2.2).1 hF

private lemma slashInvariantFormClassPeriodicMem (N : ℕ) {w : ℤ} (f : ModularForm 𝒮ℒ w) : (f : ℍ → ℂ) ∈ domainGtNull N :=
  ⟨by simpa using (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL).nat_mul N, holo f,
    bdd_at_infty f⟩

private lemma gammaMembership_2 (N : ℕ) :
    (N : ℝ) ∈ (Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp [AddSubgroup.mem_zmultiples]

private lemma isCuspOnePointMem {N : ℕ} (hN : 1 ≤ N) {w : ℤ} (f : ModularForm (Gamma N) w) :
    (f : ℍ → ℂ) ∈ domainGtNull N := by
  have : Fact (IsCusp OnePoint.infty (Gamma N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨(Gamma N : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods (by exact_mod_cast hN)
      (gammaMembership_2 N)⟩
  exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f (gammaMembership_2 N), holo f, bdd_at_infty f⟩

private lemma qExpansionIdentity_7 {N : ℕ} (hN : 1 ≤ N) {w : ℤ} (f : ModularForm 𝒮ℒ w)
    (m : ℕ) : (qExpansion N f).coeff m = if N ∣ m then (qExpansion 1 f).coeff (m / N) else 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem := slashInvariantFormClassPeriodicMem N f
  refine (UpperHalfPlane.qExpansion_coeff_unique (f := f) (c := fun m => if N ∣ m then (qExpansion 1 f).coeff (m / N) else 0)
    hN' (analyticAtCuspFunction_4 hN hmem) (fun τ => ?_) m).symm
  have hq : Periodic.qParam N (τ : ℂ) ^ N = Periodic.qParam 1 (τ : ℂ) := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have inlInr : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast
    field_simp
  have h1 := ModularForm.hasSum_qExpansion (f := f) one_pos one_mem_strictPeriods_SL τ
  rw [← (show Injective (fun n : ℕ => N * n) from fun a b h => Nat.eq_of_mul_eq_mul_left hN h).hasSum_iff]
  · convert h1 using 1
    ext n
    simp [Nat.mul_div_cancel_left n (show 0 < N by omega), pow_mul, hq]
  · intro m hm
    have : ¬ N ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [this]

private lemma qExpansionEqR {k : ℕ} (hk : 3 ≤ k) (castHomIdentity : Even k) (m : ℕ) :
    ∃ r : ℚ, (qExpansion 1 (E hk)).coeff m = r := by
  rw [E_qExpansion_coeff hk castHomIdentity m]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨-(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m), by push_cast; ring⟩

private lemma powerSeriesEqQExpansion_2 {N : ℕ} (hN : 1 ≤ N) (σ : ℂ →+* ℂ) {k : ℕ} (hk : 3 ≤ k) (castHomIdentity : Even k) :
    PowerSeries.map σ (qExpansion N (E hk)) = qExpansion N (E hk) := by
  ext m
  rw [PowerSeries.coeff_map, qExpansionIdentity_7 hN]
  split_ifs
  · obtain ⟨r, hr⟩ := qExpansionEqR hk castHomIdentity (m / N)
    rw [hr, map_ratCast]
  · exact map_zero σ

private lemma aevalIdentity_579 {J : Type} (w : J → ℕ) (G : J → ℍ → ℂ) (S : MvPolynomial J ℂ) (τ : ℍ)
    (μ : ℂ) : aeval (fun j (x : ℍ × ℂ) => x.2 ^ w j * G j x.1) S (τ, μ) =
      aeval G (aeval (fun j => C (μ ^ w j) * X j) S) τ := by
  induction S using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma aevalEqRename_4 {J : Type} (w : J → ℕ) (f : J → J) (hf : ∀ j, w (f j) = w j)
    (σ : ℂ ≃+* ℂ) (μ : ℂ) (S : MvPolynomial J ℂ) :
    aeval (fun j => C (μ ^ w j) * X j) (rename f (S.map (σ : ℂ →+* ℂ))) =
      rename f ((aeval (fun j => C (σ.symm μ ^ w j) * X j) S).map (σ : ℂ →+* ℂ)) := by
  induction S using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.map_C, rename_C, aeval_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul]
    rw [hp]
    congr 1
    simp only [map_mul, map_pow, MvPolynomial.map_X, rename_X, aeval_X, MvPolynomial.map_C, rename_C,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, hf]

end ModularFormGammaCondition_2

open ModularFormGammaCondition_2 in
theorem elimWit : ModularFormGammaCondition_2 := by
  intro N ι _ k g σ u hN hk hσ P hP
  let w : ι ⊕ Fin 2 → ℕ := Sum.elim k ![4, 6]
  let G : ι ⊕ Fin 2 → domainGtNull N := Sum.elim (fun i => ⟨g i, isCuspOnePointMem hN (g i)⟩)
    ![⟨E₄, slashInvariantFormClassPeriodicMem N E₄⟩, ⟨E₆, slashInvariantFormClassPeriodicMem N E₆⟩]
  have hgen : elimModularForm k (fun i => g i) = fun j x => x.2 ^ w j * (G j : ℍ → ℂ) x.1 := by
    funext j x
    rcases j with i | t
    · rfl
    · fin_cases t <;> rfl
  have hw : ∀ j, w (Sum.map u id j) = w j := by
    rintro (i | t) <;> simp [w, hk]
  have hG : ∀ j, qExpansion N (G (Sum.map u id j) : ℍ → ℂ) =
      PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion N (G j : ℍ → ℂ)) := by
    rintro (i | t)
    · ext m
      simp [G, hσ]
    · fin_cases t
      · exact (powerSeriesEqQExpansion_2 hN _ (by norm_num) (by decide)).symm
      · exact (powerSeriesEqQExpansion_2 hN _ (by norm_num) (by decide)).symm
  rw [hgen] at hP ⊢
  funext ⟨τ, μ⟩
  rw [aevalIdentity_579, aevalEqRename_4 w _ hw]
  have hR : aeval (fun j => (G j : ℍ → ℂ)) (aeval (fun j => C (σ.symm μ ^ w j) * X j) P) = 0 := by
    funext τ'
    rw [← aevalIdentity_579, hP]
    rfl
  rw [renameEqZero_7 hN G _ _ hG _ hR]
  rfl

end Arithmetic.Variants.ModularFormHeights
