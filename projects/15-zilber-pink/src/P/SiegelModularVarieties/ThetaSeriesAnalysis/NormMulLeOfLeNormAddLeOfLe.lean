import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymFromBlocks

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.E
open SiegelModularVarieties Matrix Complex Filter Topology SiegelOptimalBounds.P
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g : ℕ} {v : submoduleInProof_9 g} {w w' : ℝ} {f f' : submoduleInProof_9 g → ℂ}

def TotalDegreeValuationSubringCondition (v : submoduleInProof_9 g) (w : ℝ) (f : submoduleInProof_9 g → ℂ) : Prop := AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w * minAnalyticAt v Δ

theorem valueNonneg_196 (v Δ : submoduleInProof_9 g) : 0 ≤ minAnalyticAt v Δ := Finset.sum_nonneg fun _ _ => by positivity

theorem nonnegativeBound_6 (g : ℕ) : 65536 ≤ nonnegativeInProof g ∧ 4 ^ g ≤ nonnegativeInProof g ∧ 2 * g ≤ nonnegativeInProof g ∧ nonnegativeInProof g ^ 16 ≤ iteratedTower 2 (g + 8) := by
  have a : 4 ^ g ≤ nonnegativeInProof g := (pow_mul 2 2 g).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  refine ⟨Nat.pow_le_pow_right (n := 2) (i := 4 ^ 2) two_pos (Nat.pow_le_pow_left (Nat.le_add_left 4 g) 2), a,
    (Nat.lt_two_pow_self.le.trans (pow_mul 2 2 g).le).trans a, (pow_mul 2 _ 16).ge.trans (Nat.pow_le_pow_right two_pos ?_)⟩
  show _ ≤ 2 ^ (g + 8)
  clear a
  induction g with
  | zero => norm_num
  | succ g ih => rw [show g + 1 + 8 = g + 8 + 1 by ring, pow_succ 2]; nlinarith [g.zero_le, sq_nonneg g]

theorem nonnegativeBound_4 (g : ℕ) : (65536 : ℝ) ≤ nonnegativeInProof g ∧ (2 * g : ℝ) ≤ nonnegativeInProof g :=
  ⟨by exact_mod_cast (nonnegativeBound_6 g).1, by exact_mod_cast (nonnegativeBound_6 g).2.2.1⟩

theorem matrixPos_11 (hvImpl : v ∈ mvPowerSeries g) (i : Fin g) : 0 < matrixInProof_43 v i i :=
  pos_of_mul_pos_left ((one_pos.trans (hvImpl.1 i)).trans_eq (mul_comm _ _)) (Nat.cast_nonneg _)

theorem minIdentity_3 (i j : Fin g) : ∃ p : matrixInProof_34 g, (∀ u : submoduleInProof_9 g, sym u i j = u p ∧ sym u j i = u p) ∧
    ∀ y : Fin g → ℝ, min (y p.1.1) (y p.1.2) = min (y i) (y j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨⟨(i, j), h.le⟩, fun u => ⟨dif_pos h.le, dif_neg h.not_ge⟩, fun _ => rfl⟩
  · exact ⟨⟨(i, i), le_rfl⟩, fun u => ⟨dif_pos le_rfl, dif_pos le_rfl⟩, fun _ => rfl⟩
  · exact ⟨⟨(j, i), h.le⟩, fun u => ⟨dif_neg h.not_ge, dif_pos h.le⟩, fun _ => min_comm _ _⟩

theorem symIdentity_16 (u : submoduleInProof_9 g) (i j : Fin g) : sym u i j = sym u j i :=
  (minIdentity_3 i j).elim fun _ h => (h.1 u).1.trans (h.1 u).2.symm

theorem symLeMin (hvImpl : v ∈ mvPowerSeries g) (Δ : submoduleInProof_9 g) (i j : Fin g) : ‖sym Δ i j‖ ≤ min (matrixInProof_43 v i i) (matrixInProof_43 v j j) ^ 2 * minAnalyticAt v Δ := by
  obtain ⟨p, h, h'⟩ := minIdentity_3 i j
  rw [(h Δ).1, ← h' fun i => matrixInProof_43 v i i, ← div_le_iff₀' (pow_pos (lt_min (matrixPos_11 hvImpl _) (matrixPos_11 hvImpl _)) 2)]
  exact Finset.single_le_sum (f := fun p : matrixInProof_34 g => ‖Δ p‖ / min (matrixInProof_43 v p.1.1 p.1.1) (matrixInProof_43 v p.1.2 p.1.2) ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ p)

namespace TotalDegreeValuationSubringCondition
theorem valueNonneg_3 (h : TotalDegreeValuationSubringCondition v w f) : 0 ≤ w := (norm_nonneg _).trans h.2.1
theorem const (z : ℂ) : TotalDegreeValuationSubringCondition v ‖z‖ fun _ => z :=
  ⟨analyticAt_const, le_rfl, fun Δ => by simpa using mul_nonneg (norm_nonneg z) (valueNonneg_196 v Δ)⟩
theorem mono (h : TotalDegreeValuationSubringCondition v w f) (e : w ≤ w') : TotalDegreeValuationSubringCondition v w' f :=
  ⟨h.1, h.2.1.trans e, fun Δ => (h.2.2 Δ).trans (mul_le_mul_of_nonneg_right e (valueNonneg_196 v Δ))⟩
theorem congr (h : TotalDegreeValuationSubringCondition v w f) (e : f =ᶠ[𝓝 v] f') : TotalDegreeValuationSubringCondition v w f' :=
  ⟨h.1.congr e, e.eq_of_nhds ▸ h.2.1, e.fderiv_eq (𝕜 := ℂ) ▸ h.2.2⟩
theorem add (h : TotalDegreeValuationSubringCondition v w f) (h' : TotalDegreeValuationSubringCondition v w' f') : TotalDegreeValuationSubringCondition v (w + w') fun u => f u + f' u :=
  ⟨h.1.add h'.1, norm_add_le_of_le h.2.1 h'.2.1, fun Δ => by
    rw [fderiv_fun_add h.1.differentiableAt h'.1.differentiableAt, add_mul]
    exact norm_add_le_of_le (h.2.2 Δ) (h'.2.2 Δ)⟩
theorem mul (h : TotalDegreeValuationSubringCondition v w f) (h' : TotalDegreeValuationSubringCondition v w' f') : TotalDegreeValuationSubringCondition v (2 * (w * w')) fun u => f u * f' u :=
  ⟨h.1.mul h'.1, (norm_mul_le_of_le h.2.1 h'.2.1).trans (by linarith [mul_nonneg h.valueNonneg_3 h'.valueNonneg_3]), fun Δ => by
    rw [fderiv_fun_mul h.1.differentiableAt h'.1.differentiableAt]
    exact (norm_add_le_of_le (norm_mul_le_of_le h.2.1 (h'.2.2 Δ)) (norm_mul_le_of_le h'.2.1 (h.2.2 Δ))).trans_eq (by ring)⟩
theorem comp (h : TotalDegreeValuationSubringCondition v w f) {φ : ℂ → ℂ} {d : ℂ} (a : AnalyticAt ℂ φ (f v)) (hd : HasDerivAt φ d (f v)) (b : ‖φ (f v)‖ ≤ w')
    (c : ‖d‖ * w ≤ w') : TotalDegreeValuationSubringCondition v w' fun u => φ (f u) :=
  ⟨a.comp h.1, b, fun Δ => by
    rw [HasFDerivAt.fderiv (f := fun u => φ (f u)) (hd.comp_hasFDerivAt v h.1.differentiableAt.hasFDerivAt)]
    exact (norm_mul_le_of_le le_rfl (h.2.2 Δ)).trans ((mul_assoc _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right c (valueNonneg_196 v Δ)))⟩
theorem coeffMemW (h : TotalDegreeValuationSubringCondition v w f) (z : ℂ) : TotalDegreeValuationSubringCondition v (‖z‖ * w) fun u => z * f u :=
  h.comp (φ := fun t => z * t) (by fun_prop) (hasDerivAt_const_mul z) (norm_mul_le_of_le le_rfl h.2.1) le_rfl
theorem intermediateFieldGt (h : TotalDegreeValuationSubringCondition v w f) (h' : TotalDegreeValuationSubringCondition v w' f') : TotalDegreeValuationSubringCondition v (w + w') fun u => f u - f' u := by
  simpa [sub_eq_add_neg] using h.add (h'.coeffMemW (-1))
theorem mprInProof {ι : Type} (s : Finset ι) {F : ι → submoduleInProof_9 g → ℂ} (h : ∀ i, TotalDegreeValuationSubringCondition v w (F i)) :
    TotalDegreeValuationSubringCondition v (s.card * w) fun u => ∑ i ∈ s, F i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (v := v) 0
  | insert a s ha ih => simpa [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_mul, add_comm] using (h a).add ih
theorem mulMemOfReal (h : TotalDegreeValuationSubringCondition v w f) (e : w ≤ 1 / 2) : 1 + f v ≠ 0 ∧ ‖(1 + f v)⁻¹‖ ≤ 2 := by
  have : 1 / 2 ≤ ‖1 + f v‖ := by
    have := norm_sub_le (1 + f v) (f v)
    rw [add_sub_cancel_right, norm_one] at this
    linarith [h.2.1]
  exact ⟨norm_pos_iff.1 (by linarith), by rw [norm_inv]; exact inv_le_of_inv_le₀ two_pos (by linarith)⟩
theorem fderivIdentity (h : TotalDegreeValuationSubringCondition v w f) (e : w ≤ 1 / 2) : TotalDegreeValuationSubringCondition v 2 fun u => (1 + f u)⁻¹ :=
  h.comp (φ := fun t => (1 + t)⁻¹) ((analyticAt_const.add analyticAt_id).inv (h.mulMemOfReal e).1)
    ((hasDerivAt_inv (h.mulMemOfReal e).1).comp_const_add 1 _) (h.mulMemOfReal e).2 (by
      rw [norm_neg, ← inv_pow, norm_pow]
      nlinarith [(h.mulMemOfReal e).2, pow_le_pow_left₀ (norm_nonneg _) (h.mulMemOfReal e).2 2, h.valueNonneg_3])
theorem valuationBound_8 (h : TotalDegreeValuationSubringCondition v w f) (e : w ≤ 1 / 2) : TotalDegreeValuationSubringCondition v (2 * w) fun u => log (1 + f u) :=
  have s := mem_slitPlane_of_norm_lt_one (z := f v) (by linarith [h.2.1])
  h.comp (φ := fun t => Complex.log (1 + t)) ((analyticAt_const.add analyticAt_id).clog s)
    ((hasDerivAt_log s).comp_const_add 1 _) ((norm_log_one_add_half_le_self (h.2.1.trans e)).trans
      (by linarith [h.2.1, h.valueNonneg_3])) (mul_le_mul_of_nonneg_right (h.mulMemOfReal e).2 h.valueNonneg_3)
end TotalDegreeValuationSubringCondition

theorem nonnegativeGtSym (hvImpl : v ∈ mvPowerSeries g) (i j : Fin g) : TotalDegreeValuationSubringCondition v (3 * nonnegativeInProof g ^ 2 * matrixInProof_43 v j j ^ 2) fun u => sym u i j := by
  obtain ⟨p, h, -⟩ := minIdentity_3 i j
  have e : (fun u : submoduleInProof_9 g => sym u i j) = ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p := funext fun u => (h u).1
  have a := hvImpl.1 j
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ v, (norm_le_abs_re_add_abs_im _).trans ?_, fun Δ => ?_⟩
  · have b := hvImpl.2.1 j i
    have c := hvImpl.2.2.2 p
    rw [matrixInProof_43, symIdentity_16] at b
    rw [← (h v).1] at c
    nlinarith
  · rw [e, ContinuousLinearMap.fderiv]
    refine ((congrArg norm (h Δ).1).ge.trans (symLeMin hvImpl Δ i j)).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀
      (lt_min (matrixPos_11 hvImpl _) (matrixPos_11 hvImpl _)).le (min_le_right _ _) 2).trans ?_) (valueNonneg_196 v Δ))
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith [(nonnegativeBound_4 g).1])

theorem monomialLeCard {D : Pt g} (hD : ∀ i j, ‖D i j‖ ≤ 1 / nonnegativeInProof g) {x e : Fin g → ℂ} {t : ℝ} (h : ∀ j, x j = e j - ∑ k, x k * D k j)
    (he : ∀ j, ‖e j‖ ≤ t) (j : Fin g) : ‖x j‖ ≤ 2 * t := by
  have : Nonempty (Fin g) := ⟨j⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun j => ‖x j‖
  have a := (congrArg norm (h m)).le.trans (norm_sub_le_of_le (he m)
    (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (hm k) (hD k m)))
  have b : g * (1 / nonnegativeInProof g : ℝ) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by linarith [(nonnegativeBound_4 g).1])]; linarith [(nonnegativeBound_4 g).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a
  nlinarith [hm j, norm_nonneg (x m)]

theorem analyticOnNhdGtDet {A : submoduleInProof_9 g → Pt g} (h : ∀ i j, AnalyticAt ℂ (fun u => A u i j) v) : AnalyticAt ℂ (fun u => (A u).det) v := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem detNeAdd {D : submoduleInProof_9 g → Pt g} (h : ∀ i j, TotalDegreeValuationSubringCondition v (1 / nonnegativeInProof g) fun u => D u i j) :
    (1 + D v).det ≠ 0 ∧ ∀ i j, TotalDegreeValuationSubringCondition v 2 fun u => (1 + D u)⁻¹ i j := by
  have hD := fun i j => (h i j).2.1
  have d0 : (1 + D v).det ≠ 0 := fun e => by
    obtain ⟨x, x0, hx⟩ := exists_vecMul_eq_zero_iff.2 e
    rw [vecMul_add, vecMul_one] at hx
    exact x0 (funext fun j => norm_le_zero_iff.1 ((monomialLeCard hD (e := 0) (t := 0)
      (fun j => eq_sub_of_add_eq (congrFun hx j)) (by simp) j).trans_eq (mul_zero 2)))
  have a1 : ∀ i j, AnalyticAt ℂ (fun u => (1 + D u) i j) v := fun i j => analyticAt_const.add (h i j).1
  have a2 : ∀ i j, AnalyticAt ℂ (fun u => (1 + D u)⁻¹ i j) v := fun i j => by
    have e : ∀ A : Pt g, A.det⁻¹ * (A.updateRow j (Pi.single i 1)).det = A⁻¹ i j := fun A => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]; rfl
    refine (((analyticOnNhdGtDet a1).inv d0).mul (analyticOnNhdGtDet (A := fun u => (1 + D u).updateRow j (Pi.single i 1)) fun a b => ?_)).congr
      (Eventually.of_forall fun u => e _)
    by_cases h : a = j
    · exact (analyticAt_const (v := (Pi.single i 1 : Fin g → ℂ) b)).congr
        (Eventually.of_forall fun u => (updateRow_apply.trans (if_pos h)).symm)
    · exact (a1 a b).congr (Eventually.of_forall fun u => (updateRow_apply.trans (if_neg h)).symm)
  have e : ∀ i j, (fun u => (1 + D u)⁻¹ i j) =ᶠ[𝓝 v] fun u => (1 : Pt g) i j - ∑ k, (1 + D u)⁻¹ i k * D u k j := fun i j =>
    ((analyticOnNhdGtDet a1).continuousAt.eventually_ne d0).mono fun u hu => by
      have := nonsing_inv_mul _ hu.isUnit
      rw [Matrix.mul_add, Matrix.mul_one] at this
      exact eq_sub_of_add_eq (congrFun (congrFun this i) j)
  have b : ∀ i j, ‖(1 + D v)⁻¹ i j‖ ≤ 2 := fun i j => (monomialLeCard hD (t := 1) (fun j => (e i j).eq_of_nhds)
    (fun j => by rw [one_apply]; split_ifs <;> simp) j).trans_eq (mul_one 2)
  refine ⟨d0, fun i j => ⟨a2 i j, b i j, fun Δ => monomialLeCard hD (x := fun j => fderiv ℂ (fun u => (1 + D u)⁻¹ i j) v Δ)
    (e := fun j => -∑ k, (1 + D v)⁻¹ i k * fderiv ℂ (fun u => D u k j) v Δ) (fun j => ?_) (fun j => ?_) j⟩⟩
  · rw [(((HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (a2 i k).differentiableAt.hasFDerivAt.fun_mul
      (h k j).1.differentiableAt.hasFDerivAt).const_sub _).congr_of_eventuallyEq (e i j)).fderiv]
    simp [Finset.sum_add_distrib, mul_comm, sub_eq_add_neg, add_comm]
  · rw [norm_neg]
    refine (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (b i k) ((h k j).2.2 Δ)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_one_div]
    exact mul_le_of_le_one_left (valueNonneg_196 v Δ) (div_le_one_of_le₀ (by linarith [(nonnegativeBound_4 g).2]) (Nat.cast_nonneg _))

theorem constMono (schemeSetting : ExpSymExpCondition) : TM := fun g _ _ _ _ => ⟨fun z _ _ => TotalDegreeValuationSubringCondition.const z, fun i j _ hvImpl => nonnegativeGtSym hvImpl i j,
  fun h => ⟨fun e v hvImpl => TotalDegreeValuationSubringCondition.mono (h v hvImpl) (e v hvImpl), fun e v hvImpl => TotalDegreeValuationSubringCondition.congr (h v hvImpl)
    (e.eventuallyEq_of_mem ((schemeSetting g).2.2.2.2.1.mem_nhds hvImpl)), fun h' => ⟨fun v hvImpl => TotalDegreeValuationSubringCondition.add (h v hvImpl) (h' v hvImpl),
      fun v hvImpl => TotalDegreeValuationSubringCondition.mul (h v hvImpl) (h' v hvImpl)⟩, fun e => ⟨fun v hvImpl => TotalDegreeValuationSubringCondition.fderivIdentity (h v hvImpl) (e v hvImpl),
        fun v hvImpl => TotalDegreeValuationSubringCondition.valuationBound_8 (h v hvImpl) (e v hvImpl)⟩⟩,
  fun _ h => ⟨fun v hvImpl => (detNeAdd fun i j => h i j v hvImpl).1, fun i j v hvImpl => (detNeAdd fun i j => h i j v hvImpl).2 i j⟩⟩

end SiegelOptimalBounds.E
