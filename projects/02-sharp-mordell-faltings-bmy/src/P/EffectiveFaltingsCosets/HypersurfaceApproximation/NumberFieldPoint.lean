module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DiscrHt
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.PderivMembership
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.Integer
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.LogLeFinrank2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CorollariesLogCotangentCondition_21
open NumberField Module MvPolynomial Arithmetic.V TrdegEqMkFinTheory

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {K : Type} [Field K] [Algebra k K]

def numberFieldPoint (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ∀ (F : Type) [Field F] [NumberField F], PointImpl K F → ℝ → Prop :=
  fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
    t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

private theorem logNonneg_80 {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hc : 1 ≤ c) :
    0 ≤ -Real.log x + Real.log c := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · linarith [Real.log_le_log h hxc]

private theorem logBound_484 {ν ν' c : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (h : ν' ≤ c * ν) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log ν' + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at h hνν' ⊢
    have : ν' = 0 := le_antisymm (by simpa using h) hνν'
    rw [this, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · have hTransLeIdentity_8 : 0 < ν' := hpos.trans_le hνν'
    have := Real.log_le_log hTransLeIdentity_8 h
    rw [Real.log_mul (by linarith) hpos.ne'] at this
    linarith

private theorem logBound_521 {ν logBound_716 logBound_715 c : ℝ} (hν : 0 ≤ ν) (hf : ν ≤ logBound_716) (hg : ν ≤ logBound_715)
    (hfg : logBound_716 * logBound_715 ≤ c * ν) (hfc : logBound_716 ≤ c) (hgcImpl : logBound_715 ≤ c) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log logBound_716 + -Real.log logBound_715 + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at hf hg hfg ⊢
    have h0Impl : logBound_716 * logBound_715 = 0 := le_antisymm (by simpa using hfg) (mul_nonneg hf hg)
    rw [Real.log_zero]
    rcases mul_eq_zero.1 h0Impl with h | h
    · rw [h, Real.log_zero]
      linarith [logNonneg_80 hg hgcImpl hc]
    · rw [h, Real.log_zero]
      linarith [logNonneg_80 hf hfc hc]
  · have h1 := Real.log_le_log (mul_pos (hpos.trans_le hf) (hpos.trans_le hg)) hfg
    rw [Real.log_mul (hpos.trans_le hf).ne' (hpos.trans_le hg).ne', Real.log_mul (by linarith) hpos.ne'] at h1
    linarith

private theorem maxIdentity_30 {ι' : Type} [Finite ι'] (h : Option ι' → ℝ) (h0 : ∀ o, 0 ≤ h o) :
    ⨆ o, h o = max (h none) (⨆ i, h (some i)) := by
  apply le_antisymm
  · refine ciSup_le fun o => ?_
    cases o with
    | none => exact le_max_left _ _
    | some i => exact (le_ciSup (f := fun i => h (some i)) (Set.finite_range _).bddAbove i).trans (le_max_right _ _)
  · exact max_le (le_ciSup (Set.finite_range h).bddAbove none)
      (Real.iSup_le (fun i => le_ciSup (Set.finite_range h).bddAbove (some i)) (Real.iSup_nonneg fun o => h0 o))

theorem numberFieldPos_4 [NumberField k] (S : Finset (MvPolynomial (Fin (r + 1)) k)) :
    ∃ R : ℕ, 0 < R ∧ ∀ (F : Type) [Field F] [NumberField F] (χ : k →+* F) (w : FinitePlace F),
      ∀ p ∈ S, ∀ m, w ((R : F) * χ (p.coeff m)) ≤ 1 := by
  classical
  obtain ⟨R, hR, h⟩ := numberFieldPos_3 (S.biUnion fun p => p.support.image p.coeff)
  refine ⟨R, hR, fun F _ _ χ w p hp m => ?_⟩
  by_cases hm : m ∈ p.support
  · exact h F χ w _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero, map_zero]
    exact zero_le_one

private theorem aevalBound_13 {F : Type} [Field F] [NumberField F] {z : PointImpl K F}
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A) (w : FinitePlace F)
    (R : ℕ) {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k)
    (ha : ∀ i m, w ((R : F) * integerInProof_4 z hk ((a i).coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) := by
  rw [← map_mul, Finset.mul_sum]
  refine CorollariesLogCotangentCondition.sumLeM w _ _ (Real.iSup_nonneg fun i => apply_nonneg w _) fun i _ => ?_
  rw [← mul_assoc, map_mul, map_mul]
  have h1 := aevalLeOne_5 hk hy w R (a i) (ha i) hw
  have h2 : w (z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) :=
    le_ciSup (f := fun i => w (z.val (aeval y (τ i)))) (Set.finite_range _).bddAbove i
  calc w (R : F) * w (z.val (aeval y (a i))) * w (z.val (aeval y (τ i)))
      ≤ 1 * w (z.val (aeval y (τ i))) := mul_le_mul_of_nonneg_right h1 (apply_nonneg w _)
    _ ≤ _ := by rw [one_mul]; exact h2

private theorem aevalEqMax {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (y : Fin (r + 1) → K)
    (w : FinitePlace F) {ι' : Type} [Finite ι'] (f : MvPolynomial (Fin (r + 1)) k)
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ⨆ q : Option ι', w (z.val (aeval y (q.elim f τ))) =
      max (w (z.val (aeval y f))) (⨆ i, w (z.val (aeval y (τ i)))) :=
  maxIdentity_30 (fun q => w (z.val (aeval y (q.elim f τ)))) fun _ => apply_nonneg w _

private theorem maxLeMul_11 {A B n c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n) (hasCompactSupportInProof_5 : A ≤ c)
    (hBc : B ≤ c) (hnc : n ≤ c) (hAB : A * B ≤ c * n) : max A n * max B n ≤ c * n := by
  rcases le_total A n with h | h <;> rcases le_total B n with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    nlinarith
  · rw [max_eq_right h, max_eq_left h']
    nlinarith
  · rw [max_eq_left h, max_eq_right h']
    nlinarith
  · rw [max_eq_left h, max_eq_left h']
    exact hAB

private theorem mulIdentity_1400 (D₁ D₂ : Derivation k K K) {A B : K} (hB : B ≠ 0) :
    D₁ A * D₂ B - D₂ A * D₁ B = B * (D₁ (A / B) * D₂ B - D₂ (A / B) * D₁ B) := by
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem subLeMax {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x y : F) :
    w (x - y) ≤ max (w x) (w y) := by
  rw [sub_eq_add_neg]
  exact (FinitePlace.add_le w x (-y)).trans (by rw [map_neg_eq_map])

private theorem addEqOne_7 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {U : F} (hU : w U < 1) :
    w (1 + U) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w 1 U).trans (by rw [map_one]; exact max_le le_rfl hU.le)
  · have h := FinitePlace.add_le w (1 + U) (-U)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hU)

private theorem logBound_493 {ν m a G c : ℝ} (hν : 0 ≤ ν) (ha0 : 0 ≤ a) (hG : 0 ≤ G)
    (ha : a ≤ c * ν) (hm : m ≤ a * (G * c)) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log (max m ν) + Real.log (max 1 G) + 2 * Real.log c := by
  have hc0 : 0 ≤ c := by linarith
  have hC : 1 ≤ c ^ 2 * max 1 G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (le_max_left _ _)
  have h := logBound_484 hν (le_max_right m ν) (c := c ^ 2 * max 1 G) ?_ hC
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  · refine max_le ?_ (by nlinarith)
    calc m ≤ a * (G * c) := hm
      _ ≤ (c * ν) * (max 1 G * c) :=
        mul_le_mul ha (mul_le_mul_of_nonneg_right (le_max_right 1 G) hc0) (by positivity) (by positivity)
      _ = c ^ 2 * max 1 G * ν := by ring

private theorem selEqLog {F B : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → Unit → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (selImpl : FinitePlace F → Option B) (hInrIdentity : ∀ w ∉ T, selImpl w = none) (rankOneInProof : ∀ w ∈ T, ∀ i, w (u (selImpl w) i) = 1) :
    infinitePlaceMult j u (fun _ => none) selImpl = ∑ w ∈ T, Real.log (w (j (selImpl w))) := by
  classical
  unfold infinitePlaceMult
  have h1 : ∑ v : InfinitePlace F, v.mult * Real.log (v (j none)) = 0 := by simp [hj]
  rw [h1, zero_add, finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have : ¬ ∃ i, w (u (selImpl w) i) ≠ 1 := by
      push_neg
      exact rankOneInProof w hw
    rw [if_neg this, sub_zero]
  · intro w hw
    by_contra hwTImpl
    apply hw
    simp [hInrIdentity w hwTImpl, hj, hu]

theorem ofFiniteMvPolynomial [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (hτ : Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = ⊤) :
    ω.MatrixDerivationCondition ξ (numberFieldPoint ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := mvPolynomialEqAeval_19 τ
    (show (1 : MvPolynomial (Fin (r + 1)) k) ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) from hτ ▸ Submodule.mem_top)
  obtain ⟨R, hR, houseCoeff⟩ := numberFieldPos_4 (r := r) (Finset.univ.image a)
  refine LogForms.MatrixDerivationCondition.lamInProof_2 0 (Finset.univ.image fun l => ξ l / ξ b) fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hOverBound : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (w (R : F)) := by
    intro w hw
    have hR0Impl : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have h1 := aevalBound_13 hk hy w R a τ
      (fun i m => houseCoeff F (integerInProof_4 z hk) w (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) m) (hT w hw)
    rw [← aevalIdentity_283 hk hy, ← ha, map_one, valuationEqOne, map_one, mul_one] at h1
    linarith [Real.log_le_log hR0Impl h1]
  have hsum := logLeFinrank_5 R hR T
  have hL := LogForms.oneLeLog_2 F
  have hLogLePow_15 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  rw [ht]
  calc ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))
      ≤ ∑ w ∈ T, -Real.log (w (R : F)) := Finset.sum_le_sum hOverBound
    _ ≤ finrank ℚ F * Real.log R := hsum
    _ ≤ 0 * ω.heightOneSpectrumValuation_2 (fun l => z.val (ξ l)) + d * Real.log R * (1 + Real.log |(discr F : ℝ)|) := by
      rw [hd, zero_mul, zero_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hLogLePow_15]

theorem ofFiniteUniv [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (f g : MvPolynomial (Fin (r + 1)) k)
    (hfg : f * g ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hf : ω.MatrixDerivationCondition ξ (numberFieldPoint ξ b fun q : Option ι' => q.elim f τ))
    (hg : ω.MatrixDerivationCondition ξ (numberFieldPoint ξ b fun q : Option ι' => q.elim g τ)) :
    ω.MatrixDerivationCondition ξ (numberFieldPoint ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := mvPolynomialEqAeval_19 τ hfg
  obtain ⟨R, hR, houseCoeff⟩ := numberFieldPos_4 (r := r) (Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g})
  refine (hf.add hg).mono (Finset.univ.image fun l => ξ l / ξ b) 0 fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ))))) +
      ∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))),
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨T, hT, rfl⟩, le_rfl⟩, ?_⟩
  have hOverBound : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ)))) +
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))) +
      -Real.log (w (R : F)) := by
    intro w hw
    have hR0Impl : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ hR0Impl).2 (oneBound_13 w R)
    have hle : ∀ p ∈ Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' hR0Impl]
      exact aevalLeOne_5 hk hy w R p (houseCoeff F (integerInProof_4 z hk) w p hp) (hT w hw)
    have realInProof_32 : 0 ≤ ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) :=
      Real.iSup_nonneg fun i => apply_nonneg w _
    have hEvalEqAlgebraMap : ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) ≤ (w (R : F))⁻¹ :=
      Real.iSup_le (fun i => hle _ (by simp)) (inv_nonneg.2 hR0Impl.le)
    have hfg' : w (z.val (aeval (fun l => ξ l / ξ b) f)) * w (z.val (aeval (fun l => ξ l / ξ b) g)) ≤
        (w (R : F))⁻¹ * ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) := by
      have h1 := aevalBound_13 hk hy w R a τ
        (fun i m => houseCoeff F (integerInProof_4 z hk) w (a i) (by simp) m) (hT w hw)
      rw [← aevalIdentity_283 hk hy, ← ha, map_mul, algebraMapInProof_2 z (aevalMemAdjoin hk hy f) (aevalMemAdjoin hk hy g), map_mul] at h1
      rw [inv_mul_eq_div, le_div_iff₀' hR0Impl]
      exact h1
    rw [aevalEqMax z _ w f τ, aevalEqMax z _ w g τ]
    have := logBound_521 realInProof_32 (le_max_right _ _) (le_max_right _ _)
      (maxLeMul_11 (apply_nonneg w _) (apply_nonneg w _) realInProof_32 (hle f (by simp)) (hle g (by simp)) hEvalEqAlgebraMap hfg')
      (max_le (hle f (by simp)) hEvalEqAlgebraMap) (max_le (hle g (by simp)) hEvalEqAlgebraMap) hc
    rwa [Real.log_inv] at this
  have hsum := logLeFinrank_5 R hR T
  have hL := LogForms.oneLeLog_2 F
  have hLogLePow_15 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 := Finset.sum_le_sum hOverBound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  rw [ht, hd] at *
  nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hLogLePow_15]

theorem ofFiniteHchain [NumberField k] (hρ : Homogeneous ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.DerivDerivationVolumeMinorData o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (hValueNeZero_22 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (hderivLift : AlgebraicNumbersPlaceCondition) {ι' : Type}
    [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {s₁ s₂ : MvPolynomial (Fin (r + 1)) k}
    (h₁ : s₁ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (h₂ : s₂ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (i j : Fin Φ.n)
    (hM : (∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂) ∉ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hs : ω.MatrixDerivationCondition ξ (numberFieldPoint ξ b fun q : Option ι' => q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)) :
    ω.MatrixDerivationCondition ξ (numberFieldPoint ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  have hchain : ∀ (c : Fin Φ.n) (s : MvPolynomial (Fin (r + 1)) k),
      aeval (fun l => ξ l / ξ b) (∑ l, d c l * pderiv l s) = Φ.D c (aeval (fun l => ξ l / ξ b) s) := by
    intro c s
    rw [FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18 (Φ.D c) (fun l => ξ l / ξ b) s, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = _ • Φ.D c (ξ l / ξ b)
    rw [hd c l, map_mul, smul_eq_mul, mul_comm]
  have hkerImpl : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) := le_sup_right
  have hMulVecEqZero : aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = Φ.D i (aeval (fun l => ξ l / ξ b) s₁) * Φ.D j (aeval (fun l => ξ l / ξ b) s₂) -
      Φ.D j (aeval (fun l => ξ l / ξ b) s₁) * Φ.D i (aeval (fun l => ξ l / ξ b) s₂) := by
    simp only [map_sub, map_mul, hchain]
  have hValueNeZero_31 : aeval (fun l => ξ l / ξ b) s₁ ≠ 0 := fun h0 => hM (hkerImpl (by rw [RingHom.mem_ker, hMulVecEqZero, h0]; simp))
  have hCenterNeTop : aeval (fun l => ξ l / ξ b) s₂ ≠ 0 := fun h0 => hM (hkerImpl (by rw [RingHom.mem_ker, hMulVecEqZero, h0]; simp))
  obtain ⟨fn, hfnImpl⟩ : ∃ fn : Fin 2 × Fin 2 × Fin 2 → K, ∀ e p c, fn (e, p, c) = (if p = 0 then 0 else 1) +
      (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) :=
    ⟨fun β => (if β.2.1 = 0 then 0 else 1) +
      (if β.1 = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁), fun _ _ _ => rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin 2 × Fin 2 × Fin 2 → Fin Φ.n, ∀ e p c, idx (e, p, c) = if c = 0 then i else j :=
    ⟨fun β => if β.2.2 = 0 then i else j, fun _ _ _ => rfl⟩
  have hHderivLiftIdentity := hderivLift k r ι ρ hρ ω K o ξ Φ {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} (fun β => fn β.1) (fun β => idx β.1) (fun β => β.2)
  obtain ⟨a₁, ha₁⟩ := mvPolynomialEqAeval_19 τ h₁
  obtain ⟨a₂, ha₂⟩ := mvPolynomialEqAeval_19 τ h₂
  obtain ⟨R, hR, houseCoeff⟩ := numberFieldPos_4 (r := r) (Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪
    Finset.univ.image τ ∪ {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂,
      ∑ l, d j l * pderiv l s₂})
  refine (hs.add hHderivLiftIdentity).mono (Finset.univ.image (fun l => ξ l / ξ b) ∪ (Finset.univ.image fn ∪
    (Finset.univ.image (fun β => Φ.D (idx β) (fn β)) ∪ Finset.univ.image (fun β => Φ.D (idx β) (fn β) / fn β)))) 0
    fun ddImpl => ⟨2 * ddImpl * Real.log R, fun F _ _ hdd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (by simp)
  have hIdxInProof_3 : ∀ β, fn β ∈ z.A := fun β => hz _ (by simp)
  have hDA : ∀ β, Φ.D (idx β) (fn β) ∈ z.A := fun β => hz _ (by simp)
  have hIdxIdentity_2 : ∀ β, Φ.D (idx β) (fn β) / fn β ∈ z.A := fun β => hz _ (by simp)
  obtain ⟨jjImpl, hjj⟩ : ∃ jjImpl : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → F,
      jjImpl = fun β => β.elim 1 fun β => z.val (Φ.D (idx β.1) (fn β.1) / fn β.1) := ⟨_, rfl⟩
  obtain ⟨mvPolynomialEqDet, hIdealGtElim⟩ : ∃ mvPolynomialEqDet : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → Unit → F,
      mvPolynomialEqDet = fun β _ => β.elim 1 fun β => z.val (fn β.1) := ⟨_, rfl⟩
  have hOverBound : ∀ w ∈ T, ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (mvPolynomialEqDet β i') = 1) ∧
      -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) ≤
        -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) + Real.log (w (jjImpl β)) +
          2 * -Real.log (w (R : F)) := by
    intro w hw
    have hR0Impl : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ hR0Impl).2 (oneBound_13 w R)
    have hLogLePow_15 : 0 ≤ -Real.log (w (R : F)) := by
      linarith [Real.log_nonpos hR0Impl.le (oneBound_13 w R)]
    have hle : ∀ p ∈ Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪ Finset.univ.image τ ∪
        {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂, ∑ l, d j l * pderiv l s₂},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' hR0Impl]
      exact aevalLeOne_5 hk hy w R p (houseCoeff F (integerInProof_4 z hk) w p hp) (hT w hw)
    have realInProof_32 : 0 ≤ ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := Real.iSup_nonneg fun q => apply_nonneg w _
    have zMod_271 : ∀ (s : MvPolynomial (Fin (r + 1)) k) (a : ι' → MvPolynomial (Fin (r + 1)) k),
        aeval (fun l => ξ l / ξ b) s = aeval (fun l => ξ l / ξ b) (∑ q, a q * τ q) →
        (∀ q m, w ((R : F) * integerInProof_4 z hk ((a q).coeff m)) ≤ 1) →
        w (z.val (aeval (fun l => ξ l / ξ b) s)) ≤ (w (R : F))⁻¹ * ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := by
      intro s a hasImpl ham
      have h1 := aevalBound_13 hk hy w R a τ ham (hT w hw)
      rw [← aevalIdentity_283 hk hy, ← hasImpl] at h1
      rw [inv_mul_eq_div, le_div_iff₀' hR0Impl]
      exact h1
    have hs₁ := zMod_271 s₁ a₁ ha₁ fun q m => houseCoeff F (integerInProof_4 z hk) w (a₁ q) (by simp) m
    have hs₂ := zMod_271 s₂ a₂ ha₂ fun q m => houseCoeff F (integerInProof_4 z hk) w (a₂ q) (by simp) m
    rw [aevalEqMax z _ w _ τ]
    generalize (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) = ν at realInProof_32 hs₁ hs₂ ⊢
    have hMvPolynomial_13 : ∀ (e : Fin 2) (spanToList sD : MvPolynomial (Fin (r + 1)) k) (c₁ c₂ : Fin Φ.n),
        (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) =
          aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD →
        aeval (fun l => ξ l / ξ b) sD ≠ 0 → (c₁ = i ∧ c₂ = j ∨ c₁ = j ∧ c₂ = i) →
        aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = aeval (fun l => ξ l / ξ b) sD * (Φ.D c₁ (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD) * Φ.D c₂ (aeval (fun l => ξ l / ξ b) sD) -
          Φ.D c₂ (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD) * Φ.D c₁ (aeval (fun l => ξ l / ξ b) sD)) →
        w (z.val (aeval (fun l => ξ l / ξ b) spanToList)) ≤ w (z.val (aeval (fun l => ξ l / ξ b) sD)) →
        w (z.val (aeval (fun l => ξ l / ξ b) sD)) ≤ (w (R : F))⁻¹ * ν →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l sD))) ≤ (w (R : F))⁻¹ →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l sD))) ≤ (w (R : F))⁻¹ →
        ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (mvPolynomialEqDet β i') = 1) ∧
          -Real.log ν ≤ -Real.log (max (w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))))) ν) + Real.log (w (jjImpl β)) +
            2 * -Real.log (w (R : F)) := by
      intro e spanToList sD c₁ c₂ hbase hD hMaxEqLeMaxRight_4 separableInProof_20 aMemB hbaseInProof_5 he₁ he₂
      have hAevalEqBy_9 : aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD ∈ z.A := by
        have := hIdxInProof_3 (e, 0, 0)
        rwa [hfnImpl, if_pos rfl, zero_add, hbase] at this
      have hAevalIdentity_125 : ∀ c : Fin 2, Φ.D (if c = 0 then i else j) (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD) ∈ z.A := fun c => by
        have := hDA (e, 0, c)
        rwa [hfnImpl, hidx, if_pos rfl, zero_add, hbase] at this
      have hAevalEqBy_12 : ∀ c, (c = i ∨ c = j) → Φ.D c (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD) ∈ z.A := by
        rintro c (rfl | rfl)
        · simpa using hAevalIdentity_125 0
        · simpa using hAevalIdentity_125 1
      have hc₁ : c₁ = i ∨ c₁ = j := by rcases hMaxEqLeMaxRight_4 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      have hc₂ : c₂ = i ∨ c₂ = j := by rcases hMaxEqLeMaxRight_4 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
      have hzMImpl : z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))) = z.val (aeval (fun l => ξ l / ξ b) sD) *
          (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l sD)) -
            z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l sD))) := by
        rw [separableInProof_20, ← hchain c₂ sD, ← hchain c₁ sD,
          algebraMapInProof_2 z (aevalMemAdjoin hk hy _) (z.A.sub_mem (z.A.mul_mem (hAevalEqBy_12 c₁ hc₁) (aevalMemAdjoin hk hy _))
            (z.A.mul_mem (hAevalEqBy_12 c₂ hc₂) (aevalMemAdjoin hk hy _))),
          valuationBound_11 z (z.A.mul_mem (hAevalEqBy_12 c₁ hc₁) (aevalMemAdjoin hk hy _)) (z.A.mul_mem (hAevalEqBy_12 c₂ hc₂) (aevalMemAdjoin hk hy _)),
          algebraMapInProof_2 z (hAevalEqBy_12 c₁ hc₁) (aevalMemAdjoin hk hy _), algebraMapInProof_2 z (hAevalEqBy_12 c₂ hc₂) (aevalMemAdjoin hk hy _)]
      have hG0Impl : 0 ≤ max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD))))
          (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)))) := le_max_of_le_left (apply_nonneg w _)
      have hmle : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) sD)) *
          (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)))) * (w (R : F))⁻¹) := by
        have key : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) sD)) *
            (max (w (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD))))
              (w (z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)))) * (w (R : F))⁻¹) := by
          rw [hzMImpl, map_mul]
          refine mul_le_mul_of_nonneg_left ((subLeMax w _ _).trans (max_le ?_ ?_)) (apply_nonneg w _)
          · rw [map_mul]
            exact mul_le_mul (le_max_left _ _) he₂ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
          · rw [map_mul]
            exact mul_le_mul (le_max_right _ _) he₁ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
        rcases hMaxEqLeMaxRight_4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key
        · rwa [max_comm] at key
      by_cases hD0 : w (z.val (aeval (fun l => ξ l / ξ b) sD)) = 0
      · refine ⟨none, fun _ => by simp [hIdealGtElim], ?_⟩
        have hm0 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) = 0 :=
          le_antisymm (by simpa [hD0] using hmle) (apply_nonneg w _)
        rw [hm0, max_eq_right realInProof_32, hjj]
        simp only [Option.elim_none, map_one, Real.log_one]
        linarith
      have hNNRealIdentity : 0 < w (z.val (aeval (fun l => ξ l / ξ b) sD)) := lt_of_le_of_ne (apply_nonneg w _) (Ne.symm hD0)
      have hUle : w (z.val (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)) ≤ 1 := by
        have hmul : z.val (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD) * z.val (aeval (fun l => ξ l / ξ b) sD) = z.val (aeval (fun l => ξ l / ξ b) spanToList) := by
          rw [← algebraMapInProof_2 z hAevalEqBy_9 (aevalMemAdjoin hk hy _), div_mul_cancel₀ _ hD]
        have h2 := congrArg w hmul
        rw [map_mul] at h2
        nlinarith
      obtain ⟨β, rankOneInProof, differentiableOnEqExp⟩ : ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (mvPolynomialEqDet β i') = 1) ∧
          Real.log (w (jjImpl β)) = Real.log (max 1 (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)))))) := by
        by_cases hG : max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)))) ≤ 1
        · refine ⟨none, fun _ => by simp [hIdealGtElim], ?_⟩
          rw [hjj, max_eq_left hG]
          simp
        push_neg at hG
        obtain ⟨cs, hcs⟩ : ∃ cs : Fin 2, w (z.val (Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD))) =
            max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)))) (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)))) := by
          rcases le_total (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)))) with h | h
          · exact ⟨1, by simp [max_eq_right h]⟩
          · exact ⟨0, by simp [max_eq_left h]⟩
        obtain ⟨psImpl, hps⟩ : ∃ psImpl : Fin 2, psImpl = if w (z.val (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)) = 1 then 0 else 1 :=
          ⟨_, rfl⟩
        have hAevalIdentity_172 : fn (e, psImpl, cs) = (if psImpl = 0 then 0 else 1) + aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD := by
          rw [hfnImpl, hbase]
        have hIdxIdentity_3 : Φ.D (idx (e, psImpl, cs)) (fn (e, psImpl, cs)) =
            Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD) := by
          rw [hAevalIdentity_172, hidx, map_add]
          split_ifs <;> simp
        have hDne : Φ.D (idx (e, psImpl, cs)) (fn (e, psImpl, cs)) ≠ 0 := by
          intro h0
          rw [hIdxIdentity_3] at h0
          rw [h0, valueEqZero_2, map_zero] at hcs
          linarith
        have hw1 : w (z.val (fn (e, psImpl, cs))) = 1 := by
          rw [hAevalIdentity_172]
          by_cases extInProof : w (z.val (aeval (fun l => ξ l / ξ b) spanToList / aeval (fun l => ξ l / ξ b) sD)) = 1
          · rw [hps, if_pos extInProof, if_pos rfl, zero_add]
            exact extInProof
          · rw [hps, if_neg extInProof, if_neg (by decide), addNePadicValRat z z.A.one_mem hAevalEqBy_9, valuationEqOne]
            exact addEqOne_7 w (lt_of_le_of_ne hUle extInProof)
        refine ⟨some ⟨(e, psImpl, cs), hDne⟩, fun _ => by simpa [hIdealGtElim] using hw1, ?_⟩
        have hMapZeroDistinct_9 : fn (e, psImpl, cs) ≠ 0 := fun h => hDne (by rw [h, map_zero])
        have hIdxIdentity : z.val (Φ.D (idx (e, psImpl, cs)) (fn (e, psImpl, cs)) / fn (e, psImpl, cs)) * z.val (fn (e, psImpl, cs)) =
            z.val (Φ.D (idx (e, psImpl, cs)) (fn (e, psImpl, cs))) := by
          rw [← algebraMapInProof_2 z (hIdxIdentity_2 _) (hIdxInProof_3 _), div_mul_cancel₀ _ hMapZeroDistinct_9]
        have h2 := congrArg w hIdxIdentity
        rw [map_mul, hw1, mul_one] at h2
        rw [hjj, max_eq_right hG.le]
        simp only [Option.elim_some]
        rw [h2, hIdxIdentity_3, hcs]
      have h := logBound_493 realInProof_32 (apply_nonneg w _) hG0Impl hbaseInProof_5 hmle hc
      rw [Real.log_inv, ← differentiableOnEqExp] at h
      exact ⟨β, rankOneInProof, h⟩
    rcases le_total (w (z.val (aeval (fun l => ξ l / ξ b) s₁))) (w (z.val (aeval (fun l => ξ l / ξ b) s₂))) with aMemB | aMemB
    · exact hMvPolynomial_13 0 s₁ s₂ i j (by simp) hCenterNeTop (Or.inl ⟨rfl, rfl⟩)
        (hMulVecEqZero.trans (mulIdentity_1400 (Φ.D i) (Φ.D j) hCenterNeTop)) aMemB hs₂ (hle _ (by simp)) (hle _ (by simp))
    · refine hMvPolynomial_13 1 s₂ s₁ j i (by simp) hValueNeZero_31 (Or.inr ⟨rfl, rfl⟩) ?_ aMemB hs₁ (hle _ (by simp)) (hle _ (by simp))
      rw [hMulVecEqZero, ← mulIdentity_1400 (Φ.D j) (Φ.D i) hValueNeZero_31]
      ring
  choose selImpl hInrIdentity using hOverBound
  obtain ⟨hSubmoduleIdentityCard, hSubmoduleIdentityCard_2⟩ : ∃ hSubmoduleIdentityCard : FinitePlace F → Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, hSubmoduleIdentityCard = fun w => if h : w ∈ T then selImpl w h else none :=
    ⟨_, rfl⟩
  have hsum := selEqLog jjImpl mvPolynomialEqDet (by rw [hjj]; rfl) (fun _ => by rw [hIdealGtElim]; rfl) T hSubmoduleIdentityCard
    (fun w hw => by simp only [hSubmoduleIdentityCard_2, dif_neg hw]) (fun w hw i' => by simp only [hSubmoduleIdentityCard_2, dif_pos hw]; exact (hInrIdentity w hw).1 i')
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      infinitePlaceMult jjImpl mvPolynomialEqDet (fun _ => none) hSubmoduleIdentityCard,
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, hSubmoduleIdentityCard, by rw [hjj, hIdealGtElim]⟩, le_rfl⟩, ?_⟩
  have hR' := logLeFinrank_5 R hR T
  have hL := LogForms.oneLeLog_2 F
  have hLogLePow_15 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 : t ≤ (∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      (∑ w ∈ T, Real.log (w (jjImpl (hSubmoduleIdentityCard w)))) + 2 * ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [ht]
    calc ∑ w ∈ T, -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))))
        ≤ ∑ w ∈ T, (-Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) +
            Real.log (w (jjImpl (hSubmoduleIdentityCard w))) + 2 * -Real.log (w (R : F))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have := (hInrIdentity w hw).2
          simp only [hSubmoduleIdentityCard_2, dif_pos hw]
          exact this
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  rw [hdd] at hR'
  nlinarith [mul_nonneg (Nat.cast_nonneg ddImpl : (0 : ℝ) ≤ ddImpl) hLogLePow_15]

theorem trdegBound_13 [NumberField k] (hρ : Homogeneous ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.DerivDerivationVolumeMinorData o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (hValueNeZero_22 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (hderivLift : AlgebraicNumbersPlaceCondition)
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) :
    ∀ (ι' : Type) [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k),
      Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J →
      (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), MvPolynomialAevalCondition_3 k (fun l => ξ l / ξ b) x →
        (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
      ω.MatrixDerivationCondition ξ (numberFieldPoint ξ b τ) := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro ι' _ τ hJImpl hH
  have fIdentity : ∀ f : MvPolynomial (Fin (r + 1)) k,
      Ideal.span (Set.range fun q : Option ι' => q.elim f τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J ⊔ Ideal.span {f} := fun f => by
    have hr : Set.range (fun q : Option ι' => q.elim f τ) = insert f (Set.range τ) := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        cases q with
        | none => exact Set.mem_insert _ _
        | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    rw [hr, Ideal.span_insert, ← hJImpl, sup_assoc]
    exact sup_comm _ _
  have hHImpl : ∀ f : MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
      MvPolynomialAevalCondition_3 k (fun l => ξ l / ξ b) x → (∀ q : Option ι', aeval x (q.elim f τ) = 0) →
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n :=
    fun f L _ _ x hx h0 => hH L x hx fun i => h0 (some i)
  have hlt : ∀ f, f ∉ J → J < J ⊔ Ideal.span {f} := fun f hf =>
    lt_of_le_of_ne le_sup_left fun h => hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  by_cases htop : J = ⊤
  · exact ofFiniteMvPolynomial ξ b τ (hJImpl.trans htop)
  by_cases hprime : J.IsPrime
  · have hkerImpl : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ J := hJImpl ▸ le_sup_right
    have htrImpl := hH (FractionRingCarrier_2 J) (baseChangeToAffine J)
      (fun q hq => (aevalIff_26 J q).2 (hkerImpl (RingHom.mem_ker.2 hq)))
      fun i => (aevalIff_26 J _).2 (hJImpl ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨s₁, h₁, s₂, h₂, i, j, hM⟩ := pderivMembership_2 hρ Φ hb hValueNeZero_22 hd J hkerImpl htrImpl
    exact ofFiniteHchain hρ Φ hb hValueNeZero_22 hd hderivLift τ (hJImpl ▸ h₁) (hJImpl ▸ h₂) i j (hJImpl ▸ hM)
      (ih _ (hlt _ hM) (Option ι') _ (fIdentity _) (hHImpl _))
  · obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ J ∧ f ∉ J ∧ g ∉ J := by
      by_contra hcon
      push_neg at hcon
      exact hprime ⟨htop, fun {f g} h => or_iff_not_imp_left.2 (hcon f g h)⟩
    exact ofFiniteUniv ξ b τ f g (hJImpl ▸ hfg) (ih _ (hlt f hf) (Option ι') _ (fIdentity f) (hHImpl f))
      (ih _ (hlt g hg) (Option ι') _ (fIdentity g) (hHImpl g))

end CorollariesLogCotangentCondition_21

theorem hderivLiftTrdegBound : CorollariesLogCotangentCondition_21 := by
  intro hderivLift k _ _ r ι ρ hρ ω K _ _ o ξ Φ _ b hb hValueNeZero_22 ι' _ τ hτ
  obtain ⟨d, hd⟩ := TrdegEqMkFinTheory.derivationEqAlgebraMap Φ hb
  exact CorollariesLogCotangentCondition_21.trdegBound_13 hρ Φ hb hValueNeZero_22 hd hderivLift _ ι' τ rfl fun L _ _ x hx h0 => hτ L x hx h0

end Corollaries.LogCotangent
