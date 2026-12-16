module

public import P.GaussianGeometryMethod.UltralimitSequences.CleanFin

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.ILeSqrtOfSqLeTheory
open UltrafilterFilterAtTopUniformOnData ConeActMulActionDepthData ProbabilityTheoryMeasurableIdTheory

variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {σ : Type} [Fintype σ]

theorem powLeCard_7 {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    {b : ℝ} (ht : ∀ α, (t α : ℝ) ≤ b) :
    idealEqLog (W.K Z (elimInProof_19 o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.z2Impl) := by
  classical
  rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, matrixEqMin W h, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨z, hz⟩ := h.1 α
  have s : ∑ j : Fin R.n, ∑ j' : Fin R.n, (elimInProof_19 o t (α, j) : ℝ) * elimInProof_19 o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = (t α : ℝ) ^ 2 * ((o α + 1) * W.κ) := by
    simp [elimInProof_19, elimInProof_7, Finset.sum_ite_eq', apply_ite, pow_two, mul_assoc]
  rw [s, ← powIdentity_73 W hz]
  refine (pow_le_pow_left₀ dist_nonneg (mulBoundInProof_40 W hz _) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (valueNonneg_79 W)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (t α).2 (ht α) 2) (valueNonneg_79 W)

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → submoduleProjectiveVarieties}

theorem distLePow_34 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg : W.ValuationCondition 𝔖 P)
    (hz : ∀ α, TowerConstantsImpl R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : R.LocMeasureCondition_2 A z) {α : σ}
    {X : submoduleProjectiveVarieties} (h' : R.LocMeasureCondition_2 (Function.update A α X) z)
    (hc : R.RealZMODCondition (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (hValueNonneg : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.z2Impl ≤ δ ^ 2)
    (hN : idealEqLog (W.K A (elimInProof_19 o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (elimInProof_19 o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (elimInProof_19 o fun α => k α))) ^ 2 ≤
      8 * δ * N + 4 * δ ^ 2 := by
  have hX := h'.addGtLog α
  rw [Function.update_self] at hX
  have hd := (distLePow_19 W (o α) hP hg (hz α) (h.addGtLog α) hX (k α) hc).trans hδ
  have := distLePow_8 W (finInProof_4 hP) hg.1 (fun β => zMembership_3 (hz β)) α h h'
    (elimInProof_19 o fun α => k α) (t := k α) (fun _ => rfl)
    ((pow_le_pow_iff_left₀ dist_nonneg hValueNonneg two_ne_zero).1 hd)
  nlinarith

theorem distLeCard_30 {𝔭 : valuationSubringInProof} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have key (s : Finset σ) :
      dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ]
      linarith [dist_triangle (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a))
        (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)), step s α hα]
  simpa using key Finset.univ

theorem distLeCard_21 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) (hg : W.ValuationCondition 𝔖 P)
    (hz : ∀ α, TowerConstantsImpl R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ)
    (h : ∀ s : Finset σ, R.LocMeasureCondition_2 (s.piecewise C A) z)
    (hc : ∀ α, R.RealZMODCondition (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b)
    (hValueNonneg : 0 ≤ δ) (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.z2Impl ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.z2Impl)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (elimInProof_19 o fun α => k α)))
      (W.ν (.fin P) (W.K C (elimInProof_19 o fun α => k α))) ≤ Fintype.card σ * e := by
  refine distLeCard_30 W _ fun s α hα => ?_
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  have hc' : R.RealZMODCondition (fun i => P i ^ k α) (s.piecewise C A α) (C α) := by
    rw [Finset.piecewise_eq_of_notMem _ _ _ hα]; exact hc α
  have hN := (le_abs_self _).trans (Real.abs_le_sqrt
    (powLeCard_7 W (FamImpl.famInProof_2 (h s)) o (t := fun α => k α) hk))
  refine (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1
    ((distLePow_34 W hP hg hz o k (h s) h' hc' hValueNonneg ?_ hN).trans he)
  nlinarith [mul_le_mul_of_nonneg_right (hk α) (mul_nonneg R.n.cast_nonneg (valueNonneg_79 W))]

theorem powBoundInProof_263 (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧
      8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set A := |c| + |c'| + 1
  set T := (8 * M * √A + 4 * A) / η ^ 2 + 1
  refine eventually_atTop.2 ⟨⌈T ^ 2⌉₊, fun r hr => ?_⟩
  have hA : 0 ≤ A := by positivity
  have hr' : T ≤ √(r : ℝ) := Real.le_sqrt_of_sq_le (Nat.ceil_le.1 hr)
  have hu : 1 ≤ √(r : ℝ) := (le_add_of_nonneg_left (by positivity)).trans hr'
  have hs := Real.sq_sqrt r.cast_nonneg
  set u := √(r : ℝ)
  have h5 : √A ^ 2 * u ^ 2 = A * r := by rw [Real.sq_sqrt hA, hs]
  refine ⟨√A * u, by positivity, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) r.cast_nonneg, le_abs_self c',
      le_mul_of_one_le_right (abs_nonneg c') (show (1 : ℝ) ≤ r by nlinarith)]
  have : 8 * M * √A + 4 * A ≤ η ^ 2 * u := by
    have := mul_le_mul_of_nonneg_left hr' (sq_nonneg η)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this; nlinarith
  rw [← hs]
  nlinarith [mul_le_mul_of_nonneg_right this (pow_nonneg (zero_le_one.trans hu) 3),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (show 2 ≤ 3 by norm_num)) hA]

end ArithmeticProofFramework.Ultralimits.ILeSqrtOfSqLeTheory
