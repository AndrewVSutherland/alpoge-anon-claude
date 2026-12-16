module

public import P.GaussianGeometryEstimates.Ultralimits.ZeroSmulLast

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.MeasureRealNonnegMeasureRealMonoTheory
open UltrafilterFilterAtTopUniformOnData Function

variable {R : UltrafilterFilterAtTopUniformOnData} {σ : Type}

theorem finInfNonneg (𝔭 : valuationSubringInProof) (i : ℕ) : 0 ≤ 𝔭.finInf i := by
  cases 𝔭 <;> simp [valuationSubringInProof.finInf]
theorem belowInProof_2 {Y : submoduleProjectiveVarieties} {N N' : ℕ → ℝ} (h : R.BelowInProof Y N) (u : uniformOnInProof)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.BelowInProof (u • Y) N' := by
  unfold UltrafilterFilterAtTopUniformOnData.BelowInProof at h ⊢
  refine h.mono' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hu] with i hi
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_setOf_eq, mulIdentity_127, Int.cast_mul, abs_mul] at hω ⊢
  nlinarith [abs_nonneg (u i : ℝ)]
def mvPolynomialDvdAeval [DecidableEq σ] (α γ : σ) (u : uniformOnInProof) (Z : σ → submoduleProjectiveVarieties) : σ → submoduleProjectiveVarieties :=
  update Z α (Z α + u • Z γ)

section ValuationFilterCondition
variable [DecidableEq σ] {α β γ : σ}

theorem zIdentity_43 (hNeInProof : α ≠ γ) (u : uniformOnInProof) (Z : σ → submoduleProjectiveVarieties) :
    mvPolynomialDvdAeval α γ u (mvPolynomialDvdAeval α γ (-u) Z) = Z := by
  simp [mvPolynomialDvdAeval, hNeInProof.symm]
theorem mulIdentity_710 (hαβ : α ≠ β) (hNeInProof_8 : β ≠ γ) (hαγ : α ≠ γ) (u v : uniformOnInProof)
    (Z : σ → submoduleProjectiveVarieties) :
    mvPolynomialDvdAeval α β (-u) (mvPolynomialDvdAeval β γ (-v) (mvPolynomialDvdAeval α β u (mvPolynomialDvdAeval β γ v Z))) = mvPolynomialDvdAeval α γ (u * v) Z := by
  funext δ i ω
  simp only [mvPolynomialDvdAeval, update_apply, hαβ, hNeInProof_8, hαγ, hαβ.symm, hNeInProof_8.symm, hαγ.symm, if_false]
  split_ifs <;> subst_vars <;> simp <;> ring
variable [Fintype σ]

theorem updateInProof {Z : σ → submoduleProjectiveVarieties} {s} (h : R.LocMeasureCondition_2 Z s) (hNeInProof : α ≠ γ) {u : uniformOnInProof}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.LocMeasureCondition_2 (mvPolynomialDvdAeval α γ u Z) s := by
  refine (updateGt_3 h α (fun i v => u i * v γ) (fun i x y e => by
    simp only [e γ hNeInProof.symm]) ⟨1, belowInProof_2 (h.addGtLog γ).finitePlaceEqFinrank u ?_⟩).1
  filter_upwards [hu, R.tendstoFilter.eventually_gt_atTop 0] with i hi hj
  rw [one_mul, le_div_iff₀ hj]
  linarith
variable (W : ConeActMulActionDepthData R) (𝔭 : valuationSubringInProof) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def DifferentiableOnIccCondition (α γ : σ) (u : uniformOnInProof) : Prop := ∀ Z : σ → submoduleProjectiveVarieties, R.LocMeasureCondition_2 Z s →
  R.LocMeasureCondition_2 (mvPolynomialDvdAeval α γ u Z) s ∧ W.ν 𝔭 (W.K (mvPolynomialDvdAeval α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem DifferentiableOnIccCondition.dualInProof_20 (hαβ : α ≠ β) (hNeInProof_8 : β ≠ γ) (hαγ : α ≠ γ) {u v : uniformOnInProof}
    (hu : DifferentiableOnIccCondition W 𝔭 s a α β u) (hu' : DifferentiableOnIccCondition W 𝔭 s a α β (-u)) (hvImpl : DifferentiableOnIccCondition W 𝔭 s a β γ v)
    (hv' : DifferentiableOnIccCondition W 𝔭 s a β γ (-v)) :
    DifferentiableOnIccCondition W 𝔭 s a α γ (u * v) := by
  intro Z hZImpl
  obtain ⟨h1, e1⟩ := hvImpl Z hZImpl
  obtain ⟨h2, e2⟩ := hu _ h1
  obtain ⟨h3, e3Impl⟩ := hv' _ h2
  obtain ⟨h4, e4⟩ := hu' _ h3
  rw [← mulIdentity_710 hαβ hNeInProof_8 hαγ u v Z]
  exact ⟨h4, e4.trans (e3Impl.trans (e2.trans e1))⟩
theorem finInf_3 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (hNeInProof : α ≠ γ) (hE : W.MatrixTranslateIsSymmPhaseCases 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.finInf i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)) :
    DifferentiableOnIccCondition W 𝔭 s a α γ 𝔭.finInf ∧ DifferentiableOnIccCondition W 𝔭 s a α γ (-𝔭.finInf) := by
  have hc : ∀ {Z : σ → submoduleProjectiveVarieties}, R.LocMeasureCondition_2 Z s → ∀ u : uniformOnInProof, (u = 𝔭.finInf ∨ u = -𝔭.finInf) →
      R.LocMeasureCondition_2 (mvPolynomialDvdAeval α γ u Z) s := fun hZImpl u hu' => updateInProof hZImpl hNeInProof (by
    filter_upwards [hu] with i hi
    rcases hu' with rfl | rfl <;> simpa [abs_of_nonneg, finInfNonneg] using hi)
  have key : ∀ Z, R.LocMeasureCondition_2 Z s → W.ν 𝔭 (W.K (mvPolynomialDvdAeval α γ 𝔭.finInf Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z hZImpl => hE Z s α γ a hNeInProof hZImpl rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z hZImpl => ⟨hc hZImpl _ (.inl rfl), key Z hZImpl⟩, fun Z hZImpl => ⟨hc hZImpl _ (.inr rfl), ?_⟩⟩
  have := key _ (hc hZImpl _ (.inr rfl))
  rwa [zIdentity_43 hNeInProof, eq_comm] at this
theorem finInf_2 {𝔖 r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    DifferentiableOnIccCondition W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧
      DifferentiableOnIccCondition W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have st : ∀ k < r, DifferentiableOnIccCondition W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧
      DifferentiableOnIccCondition W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := fun k hk => by
    refine finInf_3 hs (he _ _ (by omega) hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).1)
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).2)
    · rw [ha k hk.le, ha (k + 1) hk, show r - k = r - (k + 1) + 1 by omega]
      exact subMembershipAddLeAdd _ _
  induction k with
  | zero => simpa using st 0 hk
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := st (k + 1) hk
    have d1 := he 0 (k + 1) (by omega) (by omega)
    have d2 := he (k + 1) (k + 2) (by omega) hk
    have d3 := he 0 (k + 2) (by omega) hk
    rw [pow_succ, ← neg_mul]
    exact ⟨h1.dualInProof_20 d1 d2 d3 h2 h3 h4, h2.dualInProof_20 d1 d2 d3 (by rwa [neg_neg]) h3 h4⟩
end ValuationFilterCondition

theorem finInfLeExp {W : ConeActMulActionDepthData R} {𝔭 : valuationSubringInProof} {𝔖 r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) (k : ℕ)
    (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, R.tendstoFilter.eventually_ge_atTop 1]
      with i h1 h2 h3
    have hm : (0 : ℝ) ≤ 𝔭.finInf i := by exact_mod_cast finInfNonneg 𝔭 i
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm k)).trans h1
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (mul_nonneg hm (Real.exp_pos (z (k + 1) i)).le)]
end ArithmeticProofFramework.Ultralimits.MeasureRealNonnegMeasureRealMonoTheory
