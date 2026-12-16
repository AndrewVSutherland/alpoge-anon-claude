import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.ZetaEmb

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.ModelPointCounting.HDetHBoundTheory

noncomputable section

open Filter Topology UnlikelyIntersections.F UnlikelyIntersections.ModelPointCounting

theorem oneLeM : ∀ᶠ m in filterInProof_5, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem xMembership_33 {α : Type} {T : ℕ → ℝ} (hT : UnlikelyIntersections.GL.submoduleInProof_26 T) {S : ArgCarrier α} (hB : ContainsSpecialLinearImpl T S)
    {P : ℕ → α → Prop} (hP : subringInProof_3 S P) : ∃ m x, x ∈ S m ∧ P m x := by
  obtain ⟨η, -, hb⟩ := hB
  obtain ⟨m, hm1, hm2Impl⟩ := (hb.and hP).exists
  have h0 : 0 < T m ^ η := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hT.2 m)) _
  have hc : 0 < (S m).card := by exact_mod_cast h0.trans_le hm1
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
  exact ⟨m, x, hx, hm2Impl x hx⟩

theorem mvPolynomialLeOne_32 {σ : Type} (v : σ) (z : ℂ) :
    (MvPolynomial.X v * MvPolynomial.C z : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

theorem mvPolynomialLeOne_41 {σ : Type} (v : σ) :
    (MvPolynomial.X v : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  rw [MvPolynomial.totalDegree_X]

theorem maxSynthPendingDepthInProof_13 : UnlikelyIntersections.ModelPointCounting.MvPolynomialTotalDegreeCondition_40 := by
  intro n k c c' pr a ζ l
  rcases l with e | l
  · simp only [mvPolynomialInProof_154, Sum.elim_inl]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mvPolynomialLeOne_32 _ _) (mvPolynomialLeOne_41 _))
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mvPolynomialLeOne_32 _ _) (mvPolynomialLeOne_41 _))
  · simp only [mvPolynomialInProof_154, Sum.elim_inr]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (mvPolynomialLeOne_41 _))
    rw [MvPolynomial.totalDegree_C]
    exact zero_le_one

theorem maxSynthPendingDepthInProof_11 : UnlikelyIntersections.ModelPointCounting.SubgroupMvPolynomialCondition_9 := by
  intro n k c c' pr subgroupInProof_8 a d ζ h l
  obtain ⟨-, -, pairInProof_27, hlinImpl⟩ := h
  rcases l with e | l
  · obtain ⟨-, hm, -⟩ := pairInProof_27 e
    simp only [inlInProof_2] at hm
    simp only [mvPolynomialInProof_154, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    linear_combination hm
  · simp only [mvPolynomialInProof_154, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    linear_combination hlinImpl l

theorem maxSynthPendingDepthInProof_7 : UnlikelyIntersections.ModelPointCounting.SubgroupMvPolynomialCondition_4 := by
  intro n k c c' pr subgroupInProof_8 T a d d' ζ ζ' h h' hr
  obtain ⟨⟨hG, hIm, -, -⟩, -, hn, hreImpl, himImpl⟩ := h
  obtain ⟨⟨-, -, hp', -⟩, hd', -, -, -⟩ := h'
  refine ⟨⟨hG, hIm, fun e => ⟨(hp' e).1, ?_, (hp' e).2.2⟩, fun l => ?_⟩, hd', hn, hreImpl, himImpl⟩
  · have h1 := hr (Sum.inl e)
    simp only [mvPolynomialInProof_154, Sum.elim_inl, map_sub, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at h1
    simp only [inlInProof_2]
    linear_combination h1
  · have h1 := hr (Sum.inr l)
    simp only [mvPolynomialInProof_154, Sum.elim_inr, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at h1
    linear_combination h1

theorem subgroupInProof_111 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ)} {T T' : ℝ} (hT : T ≤ T') {a : Fin c' → Fin k → ℤ}
    {d : ZetaCarrier_3 c c' → ℤ} {ζ : ZetaCarrier n k → ℂ} (h : SubgroupMatrixCondition pr subgroupInProof_8 T a d ζ) : SubgroupMatrixCondition pr subgroupInProof_8 T' a d ζ :=
  ⟨h.1, fun e => (h.2.1 e).trans hT, fun v => (h.2.2.1 v).trans hT, h.2.2.2.1, h.2.2.2.2⟩

def finSumFinEquivInProof_3 {n k : ℕ} (z : ZetaCarrier n k → ℂ) : Fin (n + k) → ℂ := fun i => z (finSumFinEquiv.symm i)

theorem zIdentity_95 {n k : ℕ} (z : ZetaCarrier n k → ℂ) : finSumFinEquivInProof (finSumFinEquivInProof_3 z) = z := by
  funext v
  simp [finSumFinEquivInProof, finSumFinEquivInProof_3]

theorem xEqY_37 {n k : ℕ} {x y : Fin (n + k) → ℂ} (h : finSumFinEquivInProof x = finSumFinEquivInProof y) : x = y := by
  funext i
  have h1 := congrFun h (finSumFinEquiv.symm i)
  simpa [finSumFinEquivInProof] using h1

theorem subgroupInProof_89 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ} {m : ℕ}
    {p : Fin (n + k) → ℂ} (h : AnalyticAtMvPolynomialCondition (zilberPinkHeightsIffToL pr subgroupInProof_8 T a) m p) : AnalyticAtSubgroupCondition pr subgroupInProof_8 (a m) (finSumFinEquivInProof p) := by
  obtain ⟨d, ζ, hd, hζ, h0, hNeInProof, hR, hH⟩ := h
  refine ⟨d, fun s => finSumFinEquivInProof (ζ s), hd, ?_, ?_, ?_, hR, hH⟩
  · rw [analyticAt_pi_iff]
    intro v
    have hp : AnalyticAt ℂ (fun x : Fin (n + k) → ℂ => x (finSumFinEquiv v)) (ζ 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
        (finSumFinEquiv v)).analyticAt _
    exact hp.comp hζ
  · show finSumFinEquivInProof (ζ 0) = finSumFinEquivInProof p
    rw [h0]
  · intro logHeightLeFinrank
    apply hNeInProof
    filter_upwards [logHeightLeFinrank] with s hs
    exact xEqY_37 hs

theorem maxSynthPendingDepthInProof_5 : UnlikelyIntersections.ModelPointCounting.SubgroupMvPolynomialCondition_7 := by
  intro H n k c c' pr subgroupInProof_8 ε hε
  classical
  by_contra hNeInProof
  have key : ∀ c0 : ℝ, ∃ T : ℝ, 1 ≤ T ∧ ∃ (a : Fin c' → Fin k → ℤ) (subringMvPolynomial : Finset (ZetaCarrier n k → ℂ)),
      (∀ ζ ∈ subringMvPolynomial, ∃ d : ZetaCarrier_3 c c' → ℤ, SubgroupMatrixCondition pr subgroupInProof_8 T a d ζ) ∧ c0 * T ^ ε < (subringMvPolynomial.card : ℝ) ∧
      ∀ p ∈ subringMvPolynomial, ¬ AnalyticAtSubgroupCondition pr subgroupInProof_8 a p := by
    intro c0
    by_contra h'
    apply hNeInProof
    refine ⟨c0, fun T hT a subringMvPolynomial hAddIdentity_10 hc => ?_⟩
    by_contra h''
    exact h' ⟨T, hT, a, subringMvPolynomial, hAddIdentity_10, hc, fun p hp hA => h'' ⟨p, hp, hA⟩⟩
  choose T coefficientNormInProof a subringMvPolynomial hAddIdentity_10 hc hA using fun m : ℕ => key (m : ℝ)
  choose G hG using hAddIdentity_10
  let T' : ℕ → ℝ := fun m => max (T m) m
  let S : SequenceOfBlowups_2 (n + k) 0 := fun m => (subringMvPolynomial m).image (fun z => (finSumFinEquivInProof_3 z, (0 : Fin 0 → ℂ)))
  let g : ℕ → X (n + k) 0 → ZetaCarrier_3 c c' → ℤ :=
    fun m x => if h : finSumFinEquivInProof x.1 ∈ subringMvPolynomial m then G m (finSumFinEquivInProof x.1) h else 0
  refine H n k c c' pr subgroupInProof_8 T' a S g ?_ ?_ ?_
  · refine ⟨?_, fun m => le_trans (coefficientNormInProof m) (le_max_left _ _)⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ)) filterInProof_5 atTop :=
      tendsto_natCast_atTop_atTop.mono_left
        (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    exact tendsto_atTop_mono (fun m => le_max_right _ _) h1
  · refine Filter.Eventually.of_forall fun m x hx => ?_
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    have hx1 : finSumFinEquivInProof x.1 ∈ subringMvPolynomial m := by
      rw [← hzx, zIdentity_95]
      exact hz
    have hg : g m x = G m (finSumFinEquivInProof x.1) hx1 := dif_pos hx1
    refine ⟨?_, ?_⟩
    · show SubgroupMatrixCondition pr subgroupInProof_8 (T' m) (a m) (g m x) (finSumFinEquivInProof x.1)
      rw [hg]
      exact subgroupInProof_111 (le_max_left _ _) (hG m _ hx1)
    · intro subgroupSubgroupEquiv_5
      exact hA m _ hx1 (subgroupInProof_89 subgroupSubgroupEquiv_5)
  · refine ⟨min ε 1, lt_min hε one_pos, ?_⟩
    filter_upwards [oneLeM] with m hm
    have hcard : (S m).card = (subringMvPolynomial m).card := by
      refine Finset.card_image_of_injective _ (fun z w hzw => ?_)
      have h1 := congrArg (fun x : X (n + k) 0 => finSumFinEquivInProof x.1) hzw
      simpa [zIdentity_95] using h1
    rw [hcard]
    have hc' := hc m
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hTe : 1 ≤ T m ^ ε := Real.one_le_rpow (coefficientNormInProof m) hε.le
    rcases le_total (T m) (m : ℝ) with h | h
    · have e : T' m = m := max_eq_right h
      rw [e]
      calc (m : ℝ) ^ min ε 1 ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)
        _ = m := Real.rpow_one _
        _ ≤ m * T m ^ ε := le_mul_of_one_le_right (by linarith) hTe
        _ ≤ _ := hc'.le
    · have e : T' m = T m := max_eq_left h
      rw [e]
      calc T m ^ min ε 1 ≤ T m ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (coefficientNormInProof m) (min_le_left _ _)
        _ ≤ m * T m ^ ε := le_mul_of_one_le_left (by linarith) hm1
        _ ≤ _ := hc'.le

theorem logLePow_72 (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have existsCongr : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

def submoduleInProof_636 {N : ℕ} (T : ℕ → ℝ) (m : ℕ) (x : X N 0) (j : Fin N) : Fin 3 :=
  if submoduleInProof_23 T m < (x.1 j).im then 0 else if (x.1 j).im < -submoduleInProof_23 T m then 1 else 2

theorem submoduleNonneg_3 (T : ℕ → ℝ) (m : ℕ) : 0 ≤ submoduleInProof_23 T m := by
  unfold submoduleInProof_23
  positivity

theorem maxSynthPendingDepthInProof_6 : UnlikelyIntersections.ModelPointCounting.SubgroupMvPolynomialCondition_10 := by
  intro hP n k c c' pr subgroupInProof_8 T a S g hT squarefreeCondition_2 containsSpecialLinearLog hMax
  classical
  let F : (Fin (n + k) → Fin 3) → SequenceOfBlowups_2 (n + k) 0 :=
    fun P m => (S m).filter (fun x => submoduleInProof_636 T m x = P)
  obtain ⟨P, S', hs, hb, hsF⟩ := hP (X (n + k) 0) T hT.1 S (Fin (n + k) → Fin 3) F containsSpecialLinearLog
    (Filter.Eventually.of_forall fun m x hx => ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
  have hpat : ∀ m, ∀ x ∈ S' m, submoduleInProof_636 T m x = P := fun m x hx =>
    (Finset.mem_filter.mp (hsF m hx)).2
  let σ : Fin (n + k) → ℝ := fun j => if P j = 1 then -1 else 1
  refine ⟨S', σ, hs, hb, ?_, ?_, ?_⟩
  · intro j
    by_cases h : P j = 1
    · right
      simp [σ, h]
    · left
      simp [σ, h]
  · intro i
    show (if P (Fin.castAdd k i) = 1 then (-1 : ℝ) else 1) = 1
    rw [if_neg]
    intro hPi
    obtain ⟨m, x, hx, castAddInProof_7⟩ := xMembership_33 hT hb (subringInProof_58 squarefreeCondition_2 hs)
    have hIm : 1 / 2 ≤ (x.1 (Fin.castAdd k i)).im := by
      have h1 := castAddInProof_7.1.2.2.2.2 i
      simpa [finSumFinEquivInProof] using h1
    have hp1 : submoduleInProof_636 T m x (Fin.castAdd k i) = 1 := by rw [hpat m x hx]; exact hPi
    unfold submoduleInProof_636 at hp1
    have hL := submoduleNonneg_3 T m
    split_ifs at hp1 with h1 h2
    · exact absurd hp1 (by decide)
    · linarith
    · exact absurd hp1 (by decide)
  · intro j hj
    have hcaseImpl : P j = 2 → False := by
      intro h2
      apply hj
      rw [← hMax S' hs hb]
      show _ ∈ UnlikelyIntersections.GL.filterInProof_23 T S'
      intro η hη
      refine ⟨4 / η ^ 2, Filter.Eventually.of_forall fun m' => ⟨0, fun y hy => ?_⟩⟩
      have hsum : ∑ i, (((Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) i : ℚ) : ℝ) * (y.1 i).im =
          (y.1 j).im := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb'
          simp [Pi.single_eq_of_ne hb']
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      have hy2 : submoduleInProof_636 T m' y j = 2 := by rw [hpat m' y hy]; exact h2
      unfold submoduleInProof_636 at hy2
      have hb2 : |(y.1 j).im| ≤ submoduleInProof_23 T m' := by
        split_ifs at hy2 with h1 h2'
        · exact absurd hy2 (by decide)
        · exact absurd hy2 (by decide)
        · rw [abs_le]
          constructor <;> linarith
      rw [hsum, sub_zero]
      exact hb2.trans (logLePow_72 η hη (T m') (hT.2 m'))
    refine Filter.Eventually.of_forall fun m x hx => ?_
    have hpj : submoduleInProof_636 T m x j = P j := congrFun (hpat m x hx) j
    unfold submoduleInProof_636 at hpj
    split_ifs at hpj with h1 h2
    · have hσ : σ j = 1 := by simp [σ, ← hpj]
      show submoduleInProof_23 T m < σ j * (x.1 j).im
      rw [hσ, one_mul]
      exact h1
    · have hσ : σ j = -1 := by simp [σ, ← hpj]
      show submoduleInProof_23 T m < σ j * (x.1 j).im
      rw [hσ]
      linarith
    · exact (hcaseImpl hpj.symm).elim

section IsAlgebraicSubfieldCondition

variable {N ℓ : ℕ} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 N ℓ}

theorem subalgebraInProof_126 {f g : ℕ → X N ℓ → ℂ} (h : ArgCondition_3 T S f) (e : f = g) : ArgCondition_3 T S g := e ▸ h

theorem subalgebraGt_8 (lamInProof_79 : TendstoFilterCondition_7) (hT : Tendsto T filterInProof_5 atTop) : ArgCondition_3 T S (fun _ _ => (1 : ℂ)) :=
  (lamInProof_79 N ℓ T hT S).1

theorem subalgebraGt_5 (lamInProof_79 : TendstoFilterCondition_7) (hT : Tendsto T filterInProof_5 atTop) (i : Fin N) :
    ArgCondition_3 T S (fun _ x => x.1 i) :=
  (lamInProof_79 N ℓ T hT S).2 i

theorem mulGt_37 (lamInProof_88 : TendstoFilterCondition_6) (hT : Tendsto T filterInProof_5 atTop) (a : ℕ → ℂ) {f : ℕ → X N ℓ → ℂ}
    (hf : ArgCondition_3 T S f) : ArgCondition_3 T S (fun m x => a m * f m x) := lamInProof_88 N ℓ T hT S a f hf

theorem subalgebraMulGtGt (lamInProof_88 : TendstoFilterCondition_6) (lamInProof_79 : TendstoFilterCondition_7) (hT : Tendsto T filterInProof_5 atTop) (a : ℕ → ℂ) :
    ArgCondition_3 T S (fun m _ => a m) :=
  subalgebraInProof_126 (mulGt_37 lamInProof_88 hT a (subalgebraGt_8 lamInProof_79 hT)) (by funext m x; simp)

theorem addGt_82 (h1a : TendstoFilterCondition_3) (hT : Tendsto T filterInProof_5 atTop) {f g : ℕ → X N ℓ → ℂ} (hf : ArgCondition_3 T S f)
    (hg : ArgCondition_3 T S g) : ArgCondition_3 T S (fun m x => f m x + g m x) := h1a N ℓ T hT S f g hf hg

theorem mulGt_100 (h1b : TendstoFilterCondition_4) (hT : Tendsto T filterInProof_5 atTop) {f g : ℕ → X N ℓ → ℂ} (hf : ArgCondition_3 T S f)
    (hg : ArgCondition_3 T S g) : ArgCondition_3 T S (fun m x => f m x * g m x) := h1b N ℓ T hT S f g hf hg

theorem subGt_42 (h1a : TendstoFilterCondition_3) (lamInProof_88 : TendstoFilterCondition_6) (hT : Tendsto T filterInProof_5 atTop) {f g : ℕ → X N ℓ → ℂ}
    (hf : ArgCondition_3 T S f) (hg : ArgCondition_3 T S g) : ArgCondition_3 T S (fun m x => f m x - g m x) :=
  subalgebraInProof_126 (addGt_82 h1a hT hf (mulGt_37 lamInProof_88 hT (fun _ => -1) hg)) (by funext m x; ring)

theorem sumGt_47 (h1a : TendstoFilterCondition_3) (lamInProof_88 : TendstoFilterCondition_6) (lamInProof_79 : TendstoFilterCondition_7) (hT : Tendsto T filterInProof_5 atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, ArgCondition_3 T S (f i)) :
    ArgCondition_3 T S (fun m x => ∑ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact subalgebraInProof_126 (subalgebraMulGtGt lamInProof_88 lamInProof_79 hT (fun _ => 0)) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact subalgebraInProof_126 (addGt_82 h1a hT h1 h2) (by funext m x; rw [Finset.sum_insert ha])

theorem prodGt_59 (h1b : TendstoFilterCondition_4) (lamInProof_79 : TendstoFilterCondition_7) (hT : Tendsto T filterInProof_5 atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, ArgCondition_3 T S (f i)) :
    ArgCondition_3 T S (fun m x => ∏ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact subalgebraInProof_126 (subalgebraGt_8 lamInProof_79 hT) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact subalgebraInProof_126 (mulGt_100 h1b hT h1 h2) (by funext m x; rw [Finset.prod_insert ha])

theorem powGt_86 (h1b : TendstoFilterCondition_4) (lamInProof_79 : TendstoFilterCondition_7) (hT : Tendsto T filterInProof_5 atTop) {f : ℕ → X N ℓ → ℂ}
    (hf : ArgCondition_3 T S f) (k : ℕ) : ArgCondition_3 T S (fun m x => f m x ^ k) := by
  induction k with
  | zero => exact subalgebraInProof_126 (subalgebraGt_8 lamInProof_79 hT) (by funext m x; simp)
  | succ k ih => exact subalgebraInProof_126 (mulGt_100 h1b hT ih hf) (by funext m x; ring)

theorem mvPolynomialGt_26 (h1a : TendstoFilterCondition_3) (h1b : TendstoFilterCondition_4) (lamInProof_88 : TendstoFilterCondition_6) (lamInProof_79 : TendstoFilterCondition_7)
    (hT : Tendsto T filterInProof_5 atTop) {K : Type} [Fintype K] (a : K → ℕ → X N ℓ → ℂ)
    (ha : ∀ k, ArgCondition_3 T S (a k)) (Q : ℕ → MvPolynomial K ℂ) (δ : ℕ)
    (hQ : ∀ m, (Q m).totalDegree ≤ δ) :
    ArgCondition_3 T S (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) := by
  classical
  let A : Finset (K →₀ ℕ) := Finset.univ.image
    (fun α : K → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm (fun k => (α k : ℕ)))
  have hsub : ∀ m, (Q m).support ⊆ A := by
    intro m d hd
    have h1 := MvPolynomial.le_totalDegree hd
    have hk : ∀ k, d k ≤ δ := by
      intro k
      by_cases hk : k ∈ d.support
      · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ δ := h1.trans (hQ m)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hk k)⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp
  have e : (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) =
      fun m x => ∑ d ∈ A, (Q m).coeff d * ∏ k, a k m x ^ d k := by
    funext m x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (hsub m) ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [e]
  refine sumGt_47 h1a lamInProof_88 lamInProof_79 hT A _ fun d _ => ?_
  exact mulGt_37 lamInProof_88 hT (fun m => (Q m).coeff d)
    (prodGt_59 h1b lamInProof_79 hT Finset.univ _ fun k _ => powGt_86 h1b lamInProof_79 hT (ha k) (d k))

theorem mulGt_122 (hT : ∀ m, 0 < T m) (A : ℕ → ℂ) (hA : ∀ m, A m ≠ 0)
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) : ArgCondition_3 T S (fun m x => A m * eeImpl (L x.1)) := by
  let π : IdealIndRenameBindData ℓ := {
    r := 0
    p := 0
    lam := fun _ => 0
    c := fun _ => 0
    κ := fun j => Fin.elim0 j
    algebraMapDistinct_2 := fun _ j => Fin.elim0 j
    tendstoGtLam_3 := tendsto_const_nhds }
  refine ⟨π, fun w => eeImpl (L w.2.2), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h0 : ‖π.isUnitIffEval m x.2‖ = 0 := by
      rw [norm_eq_zero]
      funext j
      exact Fin.elim0 j
    show ‖π.isUnitIffEval m x.2‖ ≤ T m ^ (-C)
    rw [h0]
    exact Real.rpow_nonneg (hT m).le _
  · have han : AnalyticAt ℂ (fun w : π.W N => eeImpl (L w.2.2)) 0 := by
      show AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) 0
      have hL : AnalyticAt ℂ (fun w : (Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) => L w.2.2) 0 :=
        ((LinearMap.toContinuousLinearMap L).comp
          ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
            (ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) ((Fin 0 → ℂ) × (Fin N → ℂ))))).analyticAt 0
      exact (analyticAt_const.mul hL).cexp'
    refine ⟨han, A, hA, Filter.Eventually.of_forall fun m x _ => ?_⟩
    exact Filter.Eventually.of_forall fun y => rfl

end IsAlgebraicSubfieldCondition

def upperHalfPlaneCuspFunction_2 : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : UpperHalfPlane → ℂ)

def upperHalfPlaneCuspFunction : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : UpperHalfPlane → ℂ)

theorem analyticOnNhdMetric_4 : AnalyticOnNhd ℂ upperHalfPlaneCuspFunction_2 (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem analyticOnNhdMetric_3 : AnalyticOnNhd ℂ upperHalfPlaneCuspFunction (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro q hq
  exact (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (by simpa using hq)).differentiableWithinAt

theorem periodicIdentity_21 (w : ℂ) : Function.Periodic.qParam 1 w = eeImpl w := by
  simp [Function.Periodic.qParam, eeImpl]

theorem modularFormIdentity_11 (τ : UpperHalfPlane) : upperHalfPlaneCuspFunction_2 (eeImpl τ) = ModularForm.E₄ τ := by
  rw [← periodicIdentity_21]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ one_mem_strictPeriods_SL
    one_ne_zero

theorem modularFormIdentity_22 (τ : UpperHalfPlane) : upperHalfPlaneCuspFunction (eeImpl τ) = ModularForm.discriminant τ := by
  rw [← periodicIdentity_21]
  exact SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
    one_ne_zero

theorem normEqExp_11 (w : ℂ) : ‖eeImpl w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  rw [eeImpl, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem normBoundInProof_219 (w : ℂ) (hw : 1 / 2 ≤ w.im) : ‖eeImpl w‖ ≤ 1 / 2 := by
  rw [normEqExp_11]
  have hp := Real.pi_gt_three
  have h1 : -(2 * Real.pi * w.im) ≤ -1 := by nlinarith
  have h2 : Real.exp (-(2 * Real.pi * w.im)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr h1
  have h3 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-1) := Real.exp_pos _
  nlinarith

theorem addEqMul_82 (a b : ℂ) : eeImpl (a + b) = eeImpl a * eeImpl b := by
  unfold eeImpl
  rw [mul_add, Complex.exp_add]

theorem valueNeZero_497 (w : ℂ) : eeImpl w ≠ 0 := Complex.exp_ne_zero _

section zetaInProof_13

variable {n s' ℓ : ℕ} (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
  (κ' : Fin n → Fin ℓ → ℚ)

theorem sumIdentity_838
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (j l : Fin n) :
    ∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l = if l = j then 1 else 0 := by
  have := congrFun (hdec j) l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, Pi.single_apply]

theorem sumIdentity_286
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (z : Fin n → ℂ) (j : Fin n) :
    ∑ i, (κ j i : ℂ) * ∑ l, (μ i l : ℂ) * z l + ∑ i, (κ' j i : ℂ) * ∑ l, (μ' i l : ℂ) * z l =
      z j := by
  have h1 : ∀ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) =
      if l = j then 1 else 0 := by
    intro l
    rw [sumIdentity_838 μ μ' κ κ' hdec j l]
    split_ifs <;> simp
  have h2 : z j = ∑ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) * z l := by
    simp_rw [h1]
    simp
  rw [h2]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem vEqSum_2
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (v : Fin n → ℚ) :
    v = ∑ k, (∑ j, v j * κ j k) • μ k + ∑ k, (∑ j, v j * κ' j k) • μ' k := by
  funext l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  have h : v l = ∑ j, v j * (∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l) := by
    simp_rw [sumIdentity_838 μ μ' κ κ' hdec]
    simp
  rw [h]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

theorem sumIdentity_850 (Λ : Submodule ℚ (Fin n → ℚ))
    (hli : LinearIndependent ℚ μ) (hspImpl : Submodule.span ℚ (Set.range μ) = Λ)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (hcomp : ∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) (i : Fin ℓ) :
    (∀ k, ∑ j, μ' i j * κ j k = 0) ∧ (∀ k, ∑ j, μ' i j * κ' j k = if k = i then 1 else 0) := by
  classical
  have hvImpl := vEqSum_2 μ μ' κ κ' hdec (μ' i)
  set A : Fin s' → ℚ := fun k => ∑ j, μ' i j * κ j k with hA
  set B : Fin ℓ → ℚ := fun k => ∑ j, μ' i j * κ' j k with hB
  have hmem : (∑ k, (B k - if k = i then 1 else 0) • μ' k) ∈ Λ := by
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := hvImpl
    have e : (∑ k, (B k - if k = i then 1 else 0) • μ' k) = -(∑ k, A k • μ k) := by
      have e2 : (∑ k, (if k = i then (1 : ℚ) else 0) • μ' k) = μ' i := by
        simp [ite_smul]
      simp only [sub_smul, Finset.sum_sub_distrib, e2]
      rw [hv']
      abel
    rw [e, ← hspImpl]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  have hB0 := hcomp _ hmem
  have topInProof_63 : ∀ k, B k = if k = i then 1 else 0 := by
    intro k
    have := congrFun hB0 k
    simp only [Pi.zero_apply] at this
    linarith
  refine ⟨?_, topInProof_63⟩
  have hA0Impl : ∑ k, A k • μ k = 0 := by
    have e2 : (∑ k, B k • μ' k) = μ' i := by
      simp_rw [topInProof_63]
      simp [ite_smul]
    have hv' : μ' i = ∑ k, A k • μ k + ∑ k, B k • μ' k := hvImpl
    rw [e2] at hv'
    have h3 : ∑ k, A k • μ k + μ' i = 0 + μ' i := by
      rw [zero_add]
      exact hv'.symm
    exact add_right_cancel h3
  exact fun k => (Fintype.linearIndependent_iff.mp hli) A hA0Impl k

end zetaInProof_13

theorem totalDegreeBound_46 {K : Type} {F : MvPolynomial K ℂ} {d : K →₀ ℕ} (hd : d ∈ F.support)
    (k : K) : d k ≤ F.totalDegree := by
  have h1 := MvPolynomial.le_totalDegree hd
  by_cases hk : k ∈ d.support
  · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
      _ = d.sum (fun _ e => e) := rfl
      _ ≤ F.totalDegree := h1
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem sumIdentity_474 {n r : ℕ} (a : Fin n → ℚ) (b : Fin n → Fin r → ℚ) (v : Fin r → ℂ) :
    ∑ j, ((a j : ℚ) : ℂ) * ∑ k, ((b j k : ℚ) : ℂ) * v k =
      ∑ k, ((∑ j, a j * b j k : ℚ) : ℂ) * v k := by
  simp only [Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem normIdentity_93 (q : ℚ) : ‖((q : ℚ) : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem sumBound_215 {r : ℕ} (a : Fin r → ℚ) (v : Fin r → ℂ) :
    ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by
  calc ‖∑ i, ((a i : ℚ) : ℂ) * v i‖ ≤ ∑ i, ‖((a i : ℚ) : ℂ) * v i‖ := norm_sum_le _ _
    _ = ∑ i, |((a i : ℚ) : ℝ)| * ‖v i‖ := by simp only [norm_mul, normIdentity_93]
    _ ≤ ∑ i, |((a i : ℚ) : ℝ)| * ‖v‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _)
    _ = (∑ i, |((a i : ℚ) : ℝ)|) * ‖v‖ := by rw [Finset.sum_mul]

theorem sumBound_238 {n r : ℕ} (a : Fin n → Fin r → ℚ) (j : Fin n) :
    ∑ l, |((a j l : ℚ) : ℝ)| ≤ ∑ j', ∑ l', |((a j' l' : ℚ) : ℝ)| :=
  Finset.single_le_sum (f := fun j' => ∑ l', |((a j' l' : ℚ) : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

abbrev ZetaCarrierCarrier (c c' s' ℓ : ℕ) : Type := ZetaCarrier_3 c c' ⊕ Fin s' ⊕ Fin ℓ

def inlInr_113 {n k c c' s' ℓ : ℕ} (T : ℕ → ℝ) (g : ℕ → X (n + k) 0 → ZetaCarrier_3 c c' → ℤ)
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ) :
    ZetaCarrierCarrier c c' s' ℓ → ℕ → X (n + k) 0 → ℂ
  | Sum.inl e, m, x => ((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j
  | Sum.inr (Sum.inr l), m, x => (∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j) / ((T m : ℝ) : ℂ)

abbrev SubgroupCarrier_2 {n k : ℕ} (c c' : ℕ) (subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ)) : Type :=
  ZetaCarrier_3 c c' ⊕ {F // F ∈ subgroupInProof_8} ⊕ Fin c ⊕ Fin c'

structure subalgebraInProof_5 (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → ZetaCarrier_3 c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : ZetaCarrier_3 c c' → ℕ → MvPolynomial (ZetaCarrier_3 c c') ℂ

namespace subalgebraInProof_5

variable {n k c c' : ℕ} (cd : subalgebraInProof_5 n k c c')

def PrimrecPredEncCondition : ℕ := Fintype.card (ZetaCarrierCarrier c c' cd.s' cd.ℓ)

def mvPolynomialBound_2 : ZetaCarrierCarrier c c' cd.s' cd.ℓ ≃ Fin cd.PrimrecPredEncCondition := Fintype.equivFin _

def primrecGtUnpair_2 : ZetaCarrierCarrier c c' cd.s' cd.ℓ → ℕ → X (n + k) 0 → ℂ := inlInr_113 cd.T cd.g cd.μ cd.μ'

def algebraMapIdentity_3 (y : X cd.PrimrecPredEncCondition cd.ℓ) (p : ZetaCarrierCarrier c c' cd.s' cd.ℓ) : ℂ := y.1 (cd.mvPolynomialBound_2 p)

def subalgebraInProof_256 (m : ℕ) (x : X (n + k) 0) (p : ZetaCarrierCarrier c c' cd.s' cd.ℓ) : ℂ :=
  cd.primrecGtUnpair_2 p m x - cd.primrecGtUnpair_2 p m (cd.x0 m)

def subalgebraInProof_29 (x : X (n + k) 0) : Fin cd.ℓ → ℂ := fun l => ∑ j, ((cd.μ' l j : ℚ) : ℂ) * x.1 j

def supIdentity (m : ℕ) (x : X (n + k) 0) : X cd.PrimrecPredEncCondition cd.ℓ :=
  (fun q => cd.subalgebraInProof_256 m x (cd.mvPolynomialBound_2.symm q), cd.subalgebraInProof_29 x)

def g0Impl (m : ℕ) (e : ZetaCarrier_3 c c') : ℤ := cd.g m (cd.x0 m) e

def inlInProof_38 (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (e : ZetaCarrier_3 c c') : ℂ :=
  ((cd.g0Impl m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * cd.algebraMapIdentity_3 y (Sum.inl e)

def evalEqZero_11 (m : ℕ) : Fin (n + k) → ℂ := (cd.x0 m).1

def succPos (m : ℕ) (i : Fin cd.s') : ℂ := ∑ j, ((cd.μ i j : ℚ) : ℂ) * cd.evalEqZero_11 m j

def subalgebraInProof_4 (m : ℕ) : Fin cd.ℓ → ℂ := cd.subalgebraInProof_29 (cd.x0 m)

def succPos_2 (m : ℕ) (j : Fin (n + k)) : ℂ := ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.succPos m i

def toFunInr_2 (j : Fin (n + k)) : (Fin cd.PrimrecPredEncCondition → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ i, ((cd.κ j i : ℚ) : ℂ) * t (cd.mvPolynomialBound_2 (Sum.inr (Sum.inl i)))
  map_add' t t' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def isHomogeneousDvdCastRingHom (j : Fin (n + k)) : X cd.PrimrecPredEncCondition cd.ℓ →ₗ[ℂ] ℂ where
  toFun y := cd.toFunInr_2 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) : Fin (n + k) → ℂ := fun j => cd.succPos_2 m j + cd.isHomogeneousDvdCastRingHom j y

def lowOnePoint : X cd.PrimrecPredEncCondition cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ) := LinearMap.pi fun j => cd.isHomogeneousDvdCastRingHom j

def succPosInr (m : ℕ) (t : Fin cd.PrimrecPredEncCondition → ℂ) (j : Fin (n + k)) : ℂ :=
  cd.succPos_2 m j + cd.toFunInr_2 j t + ∑ i, ((cd.κ' j i : ℚ) : ℂ) *
    (cd.subalgebraInProof_4 m i + ((cd.T m : ℝ) : ℂ) * t (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr i))))

def hlinImpl (m : ℕ) : X cd.PrimrecPredEncCondition cd.ℓ →ₗ[ℂ] (Fin cd.ℓ → ℂ) where
  toFun y := fun l => y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr l)))
  map_add' y y' := by
    funext l
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a y := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def castIdentity (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (i : Fin n) : ℂ := eeImpl (cd.zeta m y (Fin.castAdd k i))

def natAddZeta (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (j : Fin k) : ℂ :=
  eeImpl (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j))

def cardEqAlgebraMap (D : ℕ) (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) : ZetaCarrier n k → ℕ → ℂ
  | Sum.inl i, e => (upperHalfPlaneCuspFunction_2 (cd.castIdentity m y i) ^ 3) ^ e * upperHalfPlaneCuspFunction (cd.castIdentity m y i) ^ (D - e)
  | Sum.inr j, e => cd.natAddZeta m y j ^ (if cd.sq (Fin.natAdd n j) = 1 then e else D - e)

def finInf (D : ℕ) (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) : ZetaCarrier n k → ℂ
  | Sum.inl i => upperHalfPlaneCuspFunction (cd.castIdentity m y i) ^ D
  | Sum.inr j => if cd.sq (Fin.natAdd n j) = 1 then 1 else cd.natAddZeta m y j ^ D

def supportCoeff_29 (F : MvPolynomial (ZetaCarrier n k) ℂ) (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) : ℂ :=
  ∑ d ∈ F.support, F.coeff d * ∏ v, cd.cardEqAlgebraMap F.totalDegree m y v (d v)

def subgroupInProof_16 : SubgroupCarrier_2 c c' cd.subgroupInProof_8 → ℕ → X cd.PrimrecPredEncCondition cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.inlInProof_38 m y) (cd.Pm e m)
  | Sum.inr (Sum.inl F), m, y => cd.supportCoeff_29 F.1 m y
  | Sum.inr (Sum.inr (Sum.inl e)), m, y =>
      cd.inlInProof_38 m y (Sum.inl (e, 0, 0)) * cd.succPosInr m y.1 (Fin.castAdd k (cd.pr e).1) +
        cd.inlInProof_38 m y (Sum.inl (e, 0, 1)) - cd.succPosInr m y.1 (Fin.castAdd k (cd.pr e).2) *
          (cd.inlInProof_38 m y (Sum.inl (e, 1, 0)) * cd.succPosInr m y.1 (Fin.castAdd k (cd.pr e).1) +
            cd.inlInProof_38 m y (Sum.inl (e, 1, 1)))
  | Sum.inr (Sum.inr (Sum.inr l)), m, y =>
      ∑ j, ((cd.a m l j : ℤ) : ℂ) * cd.succPosInr m y.1 (Fin.natAdd n j) - cd.inlInProof_38 m y (Sum.inr l)

def frameInProof : ModelEmbZetaZetaData (zilberPinkHeightsIffToL cd.pr cd.subgroupInProof_8 cd.T cd.a) where
  PrimrecPredEncCondition := cd.PrimrecPredEncCondition
  ℓ := cd.ℓ
  naturalInProof_11 := cd.ℓ
  sumLeMul := Fintype.card (SubgroupCarrier_2 c c' cd.subgroupInProof_8)
  emb := cd.supIdentity
  galInProof_2 := cd.inlInProof_38
  zeta := cd.zeta
  f := fun q => cd.subgroupInProof_16 ((Fintype.equivFin (SubgroupCarrier_2 c c' cd.subgroupInProof_8)).symm q)
  h := cd.hlinImpl
  eg := fun e => cd.mvPolynomialBound_2 (Sum.inl e)
  g0Impl := cd.g0Impl
  submoduleInProof_31 := cd.μ'

theorem supIdentityIdentity_33 (m : ℕ) (x : X (n + k) 0) (p : ZetaCarrierCarrier c c' cd.s' cd.ℓ) :
    cd.algebraMapIdentity_3 (cd.supIdentity m x) p = cd.subalgebraInProof_256 m x p := by
  simp [algebraMapIdentity_3, supIdentity]

theorem valueNeZero_629 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
  have := hT m
  exact_mod_cast (show cd.T m ≠ 0 by linarith)

theorem inlEqMatrix (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.inlInProof_38 m (cd.supIdentity m x) = matrixInProof_81 (cd.g m x) := by
  funext e
  have hT0Impl := cd.valueNeZero_629 hT m
  simp only [inlInProof_38, supIdentityIdentity_33, subalgebraInProof_256, primrecGtUnpair_2, inlInr_113, g0Impl, matrixInProof_81]
  field_simp
  ring

theorem succPosEqSum (m : ℕ) (x : X (n + k) 0) (i : Fin cd.s') :
    cd.succPos m i + cd.algebraMapIdentity_3 (cd.supIdentity m x) (Sum.inr (Sum.inl i)) = ∑ l, ((cd.μ i l : ℚ) : ℂ) * x.1 l := by
  rw [supIdentityIdentity_33]
  simp only [subalgebraInProof_256, primrecGtUnpair_2, inlInr_113, succPos, evalEqZero_11]
  ring

theorem supIdentityIdentity_31 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) (l : Fin cd.ℓ) :
    cd.subalgebraInProof_4 m l + ((cd.T m : ℝ) : ℂ) * cd.algebraMapIdentity_3 (cd.supIdentity m x) (Sum.inr (Sum.inr l)) = cd.subalgebraInProof_29 x l := by
  have hT0Impl := cd.valueNeZero_629 hT m
  rw [supIdentityIdentity_33]
  simp only [subalgebraInProof_256, primrecGtUnpair_2, inlInr_113, subalgebraInProof_4, subalgebraInProof_29]
  field_simp
  ring

theorem inrIdentity_61 (j : Fin (n + k)) (y : X cd.PrimrecPredEncCondition cd.ℓ) :
    cd.isHomogeneousDvdCastRingHom j y = ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.algebraMapIdentity_3 y (Sum.inr (Sum.inl i)) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl

theorem zetaEqSuccPos (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = cd.succPos_2 m j + cd.toFunInr_2 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  simp only [zeta, isHomogeneousDvdCastRingHom, LinearMap.coe_mk, AddHom.coe_mk, add_assoc]

theorem zetaEqSuccPos_2 (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = ∑ i, ((cd.κ j i : ℚ) : ℂ) * (cd.succPos m i + cd.algebraMapIdentity_3 y (Sum.inr (Sum.inl i))) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta, inrIdentity_61, succPos_2]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem zetaEqSuccPos_3 (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) : cd.zeta m y = cd.succPos_2 m + cd.lowOnePoint y := by
  funext j
  simp [zeta, lowOnePoint]

theorem zetaIdentity_6
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (x : X (n + k) 0) : cd.zeta m (cd.supIdentity m x) = x.1 := by
  funext j
  rw [zetaEqSuccPos_2]
  simp_rw [cd.succPosEqSum m x]
  exact sumIdentity_286 cd.μ cd.μ' cd.κ cd.κ' hdec x.1 j

theorem supIdentityIdentity_13 (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.hlinImpl m (cd.supIdentity m x) = cd.subalgebraInProof_4 m := by
  funext l
  have h1 := cd.supIdentityIdentity_31 hT m x l
  simp only [algebraMapIdentity_3] at h1
  show cd.subalgebraInProof_29 x l - ((cd.T m : ℝ) : ℂ) * (cd.supIdentity m x).1 (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr l))) = cd.subalgebraInProof_4 m l
  linear_combination -h1

theorem zetaIdentity_5 (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (hh : cd.hlinImpl m y = cd.subalgebraInProof_4 m) :
    cd.succPosInr m y.1 = cd.zeta m y := by
  funext j
  have e : ∀ i, y.2 i = cd.subalgebraInProof_4 m i + ((cd.T m : ℝ) : ℂ) * y.1 (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr i))) := by
    intro i
    have h1 := congrFun hh i
    change y.2 i - ((cd.T m : ℝ) : ℂ) * y.1 (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr i))) = cd.subalgebraInProof_4 m i at h1
    linear_combination h1
  rw [zetaEqSuccPos]
  simp only [succPosInr, e]

theorem inlEqCastAdd_3 (x : Fin (n + k) → ℂ) (i : Fin n) : finSumFinEquivInProof x (Sum.inl i) = x (Fin.castAdd k i) := by
  simp [finSumFinEquivInProof]

theorem inrEqNatAdd_2 (x : Fin (n + k) → ℂ) (j : Fin k) : finSumFinEquivInProof x (Sum.inr j) = x (Fin.natAdd n j) := by
  simp [finSumFinEquivInProof]

theorem supportCoeffEqMvPolynomial (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (F : MvPolynomial (ZetaCarrier n k) ℂ)
    (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im) :
    cd.supportCoeff_29 F m y = MvPolynomial.eval (detNeAlgebraMap (finSumFinEquivInProof (cd.zeta m y))) F *
      ∏ v, cd.finInf F.totalDegree m y v := by
  rw [supportCoeff_29, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have hle := totalDegreeBound_46 hd v
  rcases v with i | j
  · simp only [cardEqAlgebraMap, finInf, detNeAlgebraMap, Sum.elim_inl, inlEqCastAdd_3, castIdentity]
    have e1 : upperHalfPlaneCuspFunction_2 (eeImpl (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      modularFormIdentity_11 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have e2 : upperHalfPlaneCuspFunction (eeImpl (cd.zeta m y (Fin.castAdd k i))) =
        ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ :=
      modularFormIdentity_22 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    have hNeInProof := ModularForm.discriminant_ne_zero ⟨cd.zeta m y (Fin.castAdd k i), h i⟩
    rw [e1, e2, UnlikelyIntersections.upperHalfPlaneOfComplex, dif_pos (h i), JInvariantUnlikelyIntersections.discriminantInProof]
    generalize ModularForm.E₄ ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = e at *
    generalize ModularForm.discriminant ⟨cd.zeta m y (Fin.castAdd k i), h i⟩ = dl at *
    have hp : dl ^ F.totalDegree = dl ^ d (Sum.inl i) * dl ^ (F.totalDegree - d (Sum.inl i)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [hp, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hNeInProof)]
  · simp only [cardEqAlgebraMap, finInf, detNeAlgebraMap, Sum.elim_inr, inrEqNatAdd_2, natAddZeta]
    rcases hsq (Fin.natAdd n j) with h1 | h1
    · rw [if_pos h1, if_pos h1, h1]
      simp
    · have hn : cd.sq (Fin.natAdd n j) ≠ 1 := by rw [h1]; norm_num
      rw [if_neg hn, if_neg hn, h1]
      have hinv : eeImpl (cd.zeta m y (Fin.natAdd n j)) *
          eeImpl (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = 1 := by
        rw [← addEqMul_82]
        push_cast
        rw [show cd.zeta m y (Fin.natAdd n j) + -1 * cd.zeta m y (Fin.natAdd n j) = 0 by ring]
        simp [eeImpl]
      generalize eeImpl (cd.zeta m y (Fin.natAdd n j)) = A at *
      generalize eeImpl (((-1 : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)) = B at *
      have hp : B ^ F.totalDegree = B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hp, show A ^ d (Sum.inr j) * (B ^ (F.totalDegree - d (Sum.inr j)) * B ^ d (Sum.inr j)) =
        (A * B) ^ d (Sum.inr j) * B ^ (F.totalDegree - d (Sum.inr j)) by ring, hinv, one_pow,
        one_mul]

theorem finInfNeZero (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (h : ∀ i, 0 < (cd.zeta m y (Fin.castAdd k i)).im)
    (D : ℕ) (v : ZetaCarrier n k) : cd.finInf D m y v ≠ 0 := by
  rcases v with i | j
  · simp only [finInf, castIdentity]
    rw [modularFormIdentity_22 ⟨cd.zeta m y (Fin.castAdd k i), h i⟩]
    exact pow_ne_zero _ (ModularForm.discriminant_ne_zero _)
  · simp only [finInf]
    split_ifs
    · exact one_ne_zero
    · exact pow_ne_zero _ (valueNeZero_497 _)

end subalgebraInProof_5

namespace subalgebraInProof_5

variable {n k c c' : ℕ} (cd : subalgebraInProof_5 n k c c')

def SubgroupMvPolynomialCondition_14 (m : ℕ) (x : X (n + k) 0) : Prop :=
  SubgroupMatrixCondition cd.pr cd.subgroupInProof_8 (cd.T m) (cd.a m) (cd.g m x) (finSumFinEquivInProof x.1) ∧
    ∀ e, MvPolynomial.eval (matrixInProof_81 (cd.g m x)) (cd.Pm e m) = 0

def Pt (S' : SequenceOfBlowups_2 (n + k) 0) (m : ℕ) : Prop :=
  cd.x0 m ∈ S' m ∧ ∀ x ∈ S' m, cd.SubgroupMvPolynomialCondition_14 m x

theorem frameIff_3 {S' : SequenceOfBlowups_2 (n + k) 0} {m : ℕ} {y : X cd.PrimrecPredEncCondition cd.ℓ} :
    y ∈ cd.frameInProof.toRingHomInProof S' m ↔ ∃ x ∈ S' m, cd.supIdentity m x = y := by
  simp only [ModelEmbZetaZetaData.toRingHomInProof, frameInProof]
  exact Finset.mem_image

theorem subringFrame_2 {S' : SequenceOfBlowups_2 (n + k) 0} {P : ℕ → X cd.PrimrecPredEncCondition cd.ℓ → Prop}
    (h : subringInProof_3 S' (fun m x => P m (cd.supIdentity m x))) : subringInProof_3 (cd.frameInProof.toRingHomInProof S') P :=
  h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := cd.frameIff_3.1 hy
    exact hm x hx

theorem supIdentityIdentity_25 (hT : ∀ m, 1 ≤ cd.T m)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i) (m : ℕ) (x : X (n + k) 0) :
    cd.succPosInr m (cd.supIdentity m x).1 = x.1 := by
  rw [cd.zetaIdentity_5 m _ (cd.supIdentityIdentity_13 hT m x), cd.zetaIdentity_6 hdec]

theorem subringIdentity_40 (hT : ∀ m, 1 ≤ cd.T m)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : SequenceOfBlowups_2 (n + k) 0)
    (hptImpl : ∀ᶠ m in filterInProof_5, cd.Pt S' m) (G : SubgroupCarrier_2 c c' cd.subgroupInProof_8) :
    subringInProof_3 S' (fun m x => cd.subgroupInProof_16 G m (cd.supIdentity m x) = 0) := by
  filter_upwards [hptImpl] with m hm x hx
  obtain ⟨hZImpl, hP⟩ := hm.2 x hx
  obtain ⟨⟨hMvPolynomialEqZero, hIm, pairInProof_27, hlinImpl⟩, -, -, -, -⟩ := hZImpl
  rcases G with e | F | e | l
  · simp only [subgroupInProof_16]
    rw [cd.inlEqMatrix hT]
    exact hP e
  · simp only [subgroupInProof_16]
    have himImpl : ∀ i, 0 < (cd.zeta m (cd.supIdentity m x) (Fin.castAdd k i)).im := by
      intro i
      rw [cd.zetaIdentity_6 hdec]
      have := hIm i
      rwa [inlEqCastAdd_3] at this
    rw [cd.supportCoeffEqMvPolynomial hsq F.1 m _ himImpl, cd.zetaIdentity_6 hdec, hMvPolynomialEqZero F.1 F.2, zero_mul]
  · simp only [subgroupInProof_16]
    rw [cd.supIdentityIdentity_25 hT hdec, cd.inlEqMatrix hT]
    have hM := (pairInProof_27 e).2.1
    simp only [inlInProof_2, inlEqCastAdd_3] at hM
    linear_combination hM
  · simp only [subgroupInProof_16]
    rw [cd.supIdentityIdentity_25 hT hdec, cd.inlEqMatrix hT]
    have hL := hlinImpl l
    simp only [inrEqNatAdd_2] at hL
    linear_combination hL

theorem zetaEqSuccPos_4 (m : ℕ) (y : X cd.PrimrecPredEncCondition cd.ℓ) (j : Fin (n + k)) :
    ((cd.sq j : ℚ) : ℂ) * cd.zeta m y j = ((cd.sq j : ℚ) : ℂ) * cd.succPos_2 m j +
      (((cd.sq j : ℚ) : ℂ) • cd.toFunInr_2 j) y.1 + ∑ i, ((cd.sq j * cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zetaEqSuccPos, LinearMap.smul_apply, smul_eq_mul]
  simp only [Rat.cast_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sSubgroup (h1a : TendstoFilterCondition_3) (h1b : TendstoFilterCondition_4) (lamInProof_88 : TendstoFilterCondition_6) (lamInProof_79 : TendstoFilterCondition_7) (hTT : UnlikelyIntersections.GL.submoduleInProof_26 cd.T)
    (hq : UnlikelyIntersections.GL.SubmoduleSequenceOfBlowupsCondition) (S'' : SequenceOfBlowups_2 cd.PrimrecPredEncCondition cd.ℓ) (hbase : Base cd.T S'')
    (castAddInProof_9 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in filterInProof_5, ‖eeImpl (cd.succPos_2 m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      subringInProof_3 S'' (fun m y => submoduleInProof_23 cd.T m < (cd.succPos_2 m (Fin.castAdd k i) + cd.toFunInr_2 (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im))
    (natAddInProof_7 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      subringInProof_3 S'' (fun m y => submoduleInProof_23 cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im))
    (δ : ℕ) (hdegImpl : ∀ e m, (cd.Pm e m).totalDegree ≤ δ) (G : SubgroupCarrier_2 c c' cd.subgroupInProof_8) :
    ArgCondition_3 cd.T S'' (cd.subgroupInProof_16 G) := by
  have hT := hTT.1
  have hPowEqPolynomial : ∀ m, 0 < cd.T m := fun m => lt_of_lt_of_le one_pos (hTT.2 m)
  have tMembership : ∀ p, ArgCondition_3 cd.T S'' (fun _ y => cd.algebraMapIdentity_3 y p) := fun p => subalgebraGt_5 lamInProof_79 hT (cd.mvPolynomialBound_2 p)
  have aG : ∀ e, ArgCondition_3 cd.T S'' (fun m y => cd.inlInProof_38 m y e) := fun e =>
    addGt_82 h1a hT (subalgebraMulGtGt lamInProof_88 lamInProof_79 hT _) (mulGt_37 lamInProof_88 hT _ (tMembership _))
  have reprInProof : ∀ j, ArgCondition_3 cd.T S'' (fun _ y => cd.toFunInr_2 j y.1) := fun j =>
    subalgebraInProof_126 (sumGt_47 h1a lamInProof_88 lamInProof_79 hT Finset.univ
      (fun i _ y => ((cd.κ j i : ℚ) : ℂ) * cd.algebraMapIdentity_3 y (Sum.inr (Sum.inl i)))
      fun i _ => mulGt_37 lamInProof_88 hT (fun _ => ((cd.κ j i : ℚ) : ℂ)) (tMembership _)) (by funext m y; rfl)
  have posOfNeZero : ∀ j, ArgCondition_3 cd.T S'' (fun m y => cd.succPosInr m y.1 j) := by
    intro j
    refine subalgebraInProof_126 (addGt_82 h1a hT (addGt_82 h1a hT (subalgebraMulGtGt lamInProof_88 lamInProof_79 hT
      (fun m => cd.succPos_2 m j)) (reprInProof j)) (sumGt_47 h1a lamInProof_88 lamInProof_79 hT Finset.univ
        (fun i m y => ((cd.κ' j i : ℚ) : ℂ) * (cd.subalgebraInProof_4 m i + ((cd.T m : ℝ) : ℂ) *
          cd.algebraMapIdentity_3 y (Sum.inr (Sum.inr i))))
        fun i _ => mulGt_37 lamInProof_88 hT (fun _ => ((cd.κ' j i : ℚ) : ℂ))
          (addGt_82 h1a hT (subalgebraMulGtGt lamInProof_88 lamInProof_79 hT (fun m => cd.subalgebraInProof_4 m i))
            (mulGt_37 lamInProof_88 hT (fun m => ((cd.T m : ℝ) : ℂ)) (tMembership _))))) ?_
    funext m y
    rfl
  have aE : ∀ (φ : ℂ → ℂ), AnalyticOnNhd ℂ φ (Metric.ball 0 1) → ∀ i,
      ArgCondition_3 cd.T S'' (fun m y => φ (cd.castIdentity m y i)) := by
    intro φ hφ i
    refine subalgebraInProof_126 (hq cd.PrimrecPredEncCondition cd.ℓ cd.T hTT S'' hbase (fun m => cd.succPos_2 m (Fin.castAdd k i))
      (cd.toFunInr_2 (Fin.castAdd k i)) (cd.κ' (Fin.castAdd k i)) φ hφ (castAddInProof_9 i)) ?_
    funext m y
    rw [castIdentity, zetaEqSuccPos]
  have rangeInclusionDep : ∀ j, ArgCondition_3 cd.T S'' (fun m y => cd.natAddZeta m y j) := by
    intro j
    rcases natAddInProof_7 j with h0 | h1
    · refine subalgebraInProof_126 (mulGt_122 hPowEqPolynomial (fun m => eeImpl (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) *
        cd.succPos_2 m (Fin.natAdd n j))) (fun m => valueNeZero_497 _)
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.toFunInr_2 (Fin.natAdd n j))) ?_
      funext m y
      rw [natAddZeta, cd.zetaEqSuccPos_4, ← addEqMul_82]
      congr 1
      simp [h0]
    · have hcondImpl : subringInProof_3 S'' (fun m y => submoduleInProof_23 cd.T m <
          ((fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.succPos_2 m (Fin.natAdd n j)) m +
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.toFunInr_2 (Fin.natAdd n j)) y.1 +
            ∑ i, (((fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) i : ℚ) : ℂ) *
              y.2 i).im) := by
        refine h1.mono fun m hm y hy => ?_
        have h2 : submoduleInProof_23 cd.T m <
            (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im := hm y hy
        rw [cd.zetaEqSuccPos_4] at h2
        exact h2
      refine subalgebraInProof_126 (hq cd.PrimrecPredEncCondition cd.ℓ cd.T hTT S'' hbase
        (fun m => ((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.succPos_2 m (Fin.natAdd n j))
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) • cd.toFunInr_2 (Fin.natAdd n j))
        (fun i => cd.sq (Fin.natAdd n j) * cd.κ' (Fin.natAdd n j) i) id analyticOnNhd_id
        (Or.inr hcondImpl)) ?_
      funext m y
      rw [natAddZeta, cd.zetaEqSuccPos_4]
      rfl
  rcases G with e | F | e | l
  · exact subalgebraInProof_126 (mvPolynomialGt_26 h1a h1b lamInProof_88 lamInProof_79 hT (fun e' m y => cd.inlInProof_38 m y e') aG
      (fun m => cd.Pm e m) δ (fun m => hdegImpl e m)) (by funext m y; rfl)
  · refine sumGt_47 h1a lamInProof_88 lamInProof_79 hT _ _ fun d _ => mulGt_37 lamInProof_88 hT _ ?_
    refine prodGt_59 h1b lamInProof_79 hT _ _ fun v _ => ?_
    rcases v with i | j
    · exact subalgebraInProof_126 (mulGt_100 h1b hT (powGt_86 h1b lamInProof_79 hT
        (powGt_86 h1b lamInProof_79 hT (aE upperHalfPlaneCuspFunction_2 analyticOnNhdMetric_4 i) 3) _) (powGt_86 h1b lamInProof_79 hT (aE upperHalfPlaneCuspFunction analyticOnNhdMetric_3 i) _))
        (by funext m y; rfl)
    · exact subalgebraInProof_126 (powGt_86 h1b lamInProof_79 hT (rangeInclusionDep j) _) (by funext m y; rfl)
  · exact subalgebraInProof_126 (subGt_42 h1a lamInProof_88 hT (addGt_82 h1a hT
      (mulGt_100 h1b hT (aG _) (posOfNeZero _)) (aG _))
      (mulGt_100 h1b hT (posOfNeZero _) (addGt_82 h1a hT (mulGt_100 h1b hT (aG _) (posOfNeZero _)) (aG _))))
      (by funext m y; rfl)
  · exact subalgebraInProof_126 (subGt_42 h1a lamInProof_88 hT (sumGt_47 h1a lamInProof_88 lamInProof_79 hT Finset.univ _
      fun j _ => mulGt_37 lamInProof_88 hT (fun m => ((cd.a m l j : ℤ) : ℂ)) (posOfNeZero _)) (aG _))
      (by funext m y; rfl)

end subalgebraInProof_5

namespace subalgebraInProof_5

variable {n k c c' : ℕ} (cd : subalgebraInProof_5 n k c c')

def subalgebraInProof_15 : ℝ := ∑ j, ∑ i, |((cd.κ j i : ℚ) : ℝ)|

def subalgebraInProof_189 : ℝ := ∑ j, ∑ i, |((cd.κ' j i : ℚ) : ℝ)|

theorem valueNonneg_438 : 0 ≤ cd.subalgebraInProof_15 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem valueNonneg_296 : 0 ≤ cd.subalgebraInProof_189 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem normBoundInProof_247 (j : Fin (n + k)) (t : Fin cd.PrimrecPredEncCondition → ℂ) : ‖cd.toFunInr_2 j t‖ ≤ cd.subalgebraInProof_15 * ‖t‖ := by
  have h1 : ‖cd.toFunInr_2 j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) *
      ‖fun i => t (cd.mvPolynomialBound_2 (Sum.inr (Sum.inl i)))‖ := sumBound_215 (cd.κ j) _
  have h2 : ‖fun i => t (cd.mvPolynomialBound_2 (Sum.inr (Sum.inl i)))‖ ≤ ‖t‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun i => norm_le_pi_norm t _
  calc ‖cd.toFunInr_2 j t‖ ≤ (∑ i, |((cd.κ j i : ℚ) : ℝ)|) * ‖t‖ :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ ≤ cd.subalgebraInProof_15 * ‖t‖ := mul_le_mul_of_nonneg_right (sumBound_238 cd.κ j) (norm_nonneg _)

theorem normBoundInProof_159 (j : Fin (n + k)) (y : X cd.PrimrecPredEncCondition cd.ℓ) : ‖cd.isHomogeneousDvdCastRingHom j y‖ ≤ (cd.subalgebraInProof_15 + cd.subalgebraInProof_189) * ‖y‖ := by
  have e : cd.isHomogeneousDvdCastRingHom j y = cd.toFunInr_2 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl
  have h1 := cd.normBoundInProof_247 j y.1
  have h2 : ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ ≤ cd.subalgebraInProof_189 * ‖y.2‖ :=
    (sumBound_215 (cd.κ' j) y.2).trans
      (mul_le_mul_of_nonneg_right (sumBound_238 cd.κ' j) (norm_nonneg _))
  have h3 := norm_fst_le y
  have h4 := norm_snd_le y
  rw [e]
  calc ‖cd.toFunInr_2 j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖
      ≤ ‖cd.toFunInr_2 j y.1‖ + ‖∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i‖ := norm_add_le _ _
    _ ≤ cd.subalgebraInProof_15 * ‖y.1‖ + cd.subalgebraInProof_189 * ‖y.2‖ := add_le_add h1 h2
    _ ≤ cd.subalgebraInProof_15 * ‖y‖ + cd.subalgebraInProof_189 * ‖y‖ := add_le_add (mul_le_mul_of_nonneg_left h3 cd.valueNonneg_438)
        (mul_le_mul_of_nonneg_left h4 cd.valueNonneg_296)
    _ = (cd.subalgebraInProof_15 + cd.subalgebraInProof_189) * ‖y‖ := by ring

theorem normBoundInProof_226 (y : X cd.PrimrecPredEncCondition cd.ℓ) : ‖cd.lowOnePoint y‖ ≤ (cd.subalgebraInProof_15 + cd.subalgebraInProof_189) * ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (add_nonneg cd.valueNonneg_438 cd.valueNonneg_296)
    (norm_nonneg _))).2 fun j => cd.normBoundInProof_159 j y

theorem zetaLeNorm (tendstoFilter_6 : Tendsto cd.T filterInProof_5 atTop) :
    ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ (naturalInProof_46 : Fin (n + k) → ℂ) (laurentSeries : X cd.PrimrecPredEncCondition cd.ℓ →ₗ[ℂ] (Fin (n + k) → ℂ)),
      (∀ x, cd.zeta m x = naturalInProof_46 + laurentSeries x) ∧ ∀ x, ‖laurentSeries x‖ ≤ cd.T m ^ C * ‖x‖ := by
  refine ⟨1, ?_⟩
  filter_upwards [tendstoFilter_6.eventually_ge_atTop (cd.subalgebraInProof_15 + cd.subalgebraInProof_189)] with m hm
  refine ⟨cd.succPos_2 m, cd.lowOnePoint, fun x => cd.zetaEqSuccPos_3 m x, fun x => ?_⟩
  rw [Real.rpow_one]
  exact (cd.normBoundInProof_226 x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

theorem injOnSupIdentity
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (A : Set (X (n + k) 0)) : Set.InjOn (cd.supIdentity m) A := by
  intro x _ x' _ h
  have h1 : x.1 = x'.1 := by rw [← cd.zetaIdentity_6 hdec m x, ← cd.zetaIdentity_6 hdec m x', h]
  exact Prod.ext h1 (Subsingleton.elim _ _)

theorem zetaIdentity_7 (Λ : Submodule ℚ (Fin (n + k) → ℚ)) (hli : LinearIndependent ℚ cd.μ)
    (hspImpl : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0) (m : ℕ)
    (y : X cd.PrimrecPredEncCondition cd.ℓ) : y.2 = fun i => ∑ j, ((cd.μ' i j : ℚ) : ℂ) * cd.zeta m y j := by
  funext i
  simp_rw [zetaEqSuccPos_2]
  rw [show (∑ j, ((cd.μ' i j : ℚ) : ℂ) * (∑ k, ((cd.κ j k : ℚ) : ℂ) *
      (cd.succPos m k + cd.algebraMapIdentity_3 y (Sum.inr (Sum.inl k))) + ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k)) =
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ j k : ℚ) : ℂ) *
        (cd.succPos m k + cd.algebraMapIdentity_3 y (Sum.inr (Sum.inl k))) +
      ∑ j, ((cd.μ' i j : ℚ) : ℂ) * ∑ k, ((cd.κ' j k : ℚ) : ℂ) * y.2 k from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _]
  rw [sumIdentity_474 (fun j => cd.μ' i j) cd.κ (fun k => cd.succPos m k + cd.algebraMapIdentity_3 y (Sum.inr (Sum.inl k))),
    sumIdentity_474 (fun j => cd.μ' i j) cd.κ' y.2]
  obtain ⟨hA, hB⟩ := sumIdentity_850 cd.μ cd.μ' cd.κ cd.κ' Λ hli hspImpl hdec hcomp i
  simp only [hA, hB]
  simp only [Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem continuousGtZeta (m : ℕ) (j : Fin (n + k)) :
    Continuous fun y : X cd.PrimrecPredEncCondition cd.ℓ => cd.zeta m y j := by
  have : (fun y : X cd.PrimrecPredEncCondition cd.ℓ => cd.zeta m y j) = fun y => cd.succPos_2 m j + cd.isHomogeneousDvdCastRingHom j y := rfl
  rw [this]
  exact continuous_const.add (cd.isHomogeneousDvdCastRingHom j).continuous_of_finiteDimensional

theorem continuousGtInl (m : ℕ) (e : ZetaCarrier_3 c c') :
    Continuous fun y : X cd.PrimrecPredEncCondition cd.ℓ => cd.inlInProof_38 m y e := by
  have : (fun y : X cd.PrimrecPredEncCondition cd.ℓ => cd.inlInProof_38 m y e) =
      fun y => ((cd.g0Impl m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * y.1 (cd.mvPolynomialBound_2 (Sum.inl e)) := rfl
  rw [this]
  fun_prop

theorem frameIdentity_13 (hT : ∀ m, 1 ≤ cd.T m) (S' : SequenceOfBlowups_2 (n + k) 0) :
    ∀ᶠ m in filterInProof_5, ∀ x ∈ cd.frameInProof.toRingHomInProof S' m, ∀ x' ∈ cd.frameInProof.toRingHomInProof S' m, cd.frameInProof.h m x = cd.frameInProof.h m x' := by
  refine Filter.Eventually.of_forall fun m y hy y' hy' => ?_
  obtain ⟨x, -, rfl⟩ := cd.frameIff_3.1 hy
  obtain ⟨x', -, rfl⟩ := cd.frameIff_3.1 hy'
  show cd.hlinImpl m (cd.supIdentity m x) = cd.hlinImpl m (cd.supIdentity m x')
  rw [cd.supIdentityIdentity_13 hT, cd.supIdentityIdentity_13 hT]

theorem filterLeNorm (hT : ∀ m, 1 ≤ cd.T m) : ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∀ x x' : X cd.PrimrecPredEncCondition cd.ℓ,
    ‖x.2 - x'.2‖ ≤ cd.T m ^ C * (‖x.1 - x'.1‖ + ‖cd.hlinImpl m x - cd.hlinImpl m x'‖) := by
  refine ⟨1, Filter.Eventually.of_forall fun m y y' => ?_⟩
  have coefficientNormInProof := hT m
  rw [Real.rpow_one]
  set w := y - y' with hw
  have hw1 : y.1 - y'.1 = w.1 := rfl
  have hw2Impl : y.2 - y'.2 = w.2 := rfl
  have derivationInProof_133 : cd.hlinImpl m y - cd.hlinImpl m y' = cd.hlinImpl m w := by rw [hw, map_sub]
  rw [hw1, hw2Impl, derivationInProof_133]
  have hLogBound_39 : ‖((cd.T m : ℝ) : ℂ)‖ = cd.T m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hk : ∀ l, ‖w.2 l‖ ≤ ‖cd.hlinImpl m w‖ + cd.T m * ‖w.1‖ := by
    intro l
    have e1 : cd.hlinImpl m w l = w.2 l - ((cd.T m : ℝ) : ℂ) * w.1 (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr l))) := rfl
    have e : w.2 l = cd.hlinImpl m w l + ((cd.T m : ℝ) : ℂ) * w.1 (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr l))) := by
      rw [e1]
      ring
    rw [e]
    calc _ ≤ ‖cd.hlinImpl m w l‖ + ‖((cd.T m : ℝ) : ℂ) * w.1 (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr l)))‖ :=
          norm_add_le _ _
      _ ≤ ‖cd.hlinImpl m w‖ + cd.T m * ‖w.1‖ := by
        rw [norm_mul, hLogBound_39]
        exact add_le_add (norm_le_pi_norm _ l)
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by linarith))
  have hvImpl : ‖w.2‖ ≤ ‖cd.hlinImpl m w‖ + cd.T m * ‖w.1‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _)))).2 hk
  have ha := norm_nonneg (cd.hlinImpl m w)
  have hb := norm_nonneg w.1
  nlinarith [mul_le_mul_of_nonneg_right coefficientNormInProof ha]

theorem subgroupEqZero {m : ℕ} {y : X cd.PrimrecPredEncCondition cd.ℓ} (hf : ∀ i, cd.frameInProof.f i m y = 0) (G : SubgroupCarrier_2 c c' cd.subgroupInProof_8) :
    cd.subgroupInProof_16 G m y = 0 := by
  have := hf (Fintype.equivFin (SubgroupCarrier_2 c c' cd.subgroupInProof_8) G)
  simpa [frameInProof] using this

end subalgebraInProof_5

namespace subalgebraInProof_5

variable {n k c c' : ℕ} (cd : subalgebraInProof_5 n k c c')

theorem frameIdentity_11 (hT : ∀ m, 1 ≤ cd.T m)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1) (S' : SequenceOfBlowups_2 (n + k) 0)
    (hptImpl : ∀ᶠ m in filterInProof_5, cd.Pt S' m) :
    ∀ᶠ m in filterInProof_5, ∀ x₀ ∈ cd.frameInProof.toRingHomInProof S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.frameInProof.f i m x = 0) →
      cd.frameInProof.h m x = cd.frameInProof.h m x₀ →
        (zilberPinkHeightsIffToL cd.pr cd.subgroupInProof_8 cd.T cd.a).subalgebraInProof_9 m (cd.frameInProof.galInProof_2 m x) (cd.frameInProof.zeta m x) := by
  filter_upwards [hptImpl] with m hm y₀ hy₀
  obtain ⟨x, hx, rfl⟩ := cd.frameIff_3.1 hy₀
  obtain ⟨hZImpl, -⟩ := hm.2 x hx
  obtain ⟨⟨-, hIm, pairInProof_27, -⟩, -, -, -, -⟩ := hZImpl
  have hz0Impl := cd.zetaIdentity_6 hdec m x
  have hg0 := cd.inlEqMatrix hT m x
  have hZetaEqBy : ∀ᶠ y in 𝓝 (cd.supIdentity m x), ∀ i : Fin n, 0 < (cd.zeta m y (Fin.castAdd k i)).im := by
    refine Filter.eventually_all.2 fun i => ?_
    have h0 : 0 < (cd.zeta m (cd.supIdentity m x) (Fin.castAdd k i)).im := by
      rw [hz0Impl]
      have := hIm i
      rwa [inlEqCastAdd_3] at this
    exact ((Complex.continuous_im.comp (cd.continuousGtZeta m _)).tendsto _).eventually
      (lt_mem_nhds h0)
  have h_det : ∀ᶠ y in 𝓝 (cd.supIdentity m x), ∀ e : Fin c,
      cd.inlInProof_38 m y (Sum.inl (e, 0, 0)) * cd.inlInProof_38 m y (Sum.inl (e, 1, 1)) -
        cd.inlInProof_38 m y (Sum.inl (e, 0, 1)) * cd.inlInProof_38 m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    have hc : Continuous fun y => cd.inlInProof_38 m y (Sum.inl (e, 0, 0)) * cd.inlInProof_38 m y (Sum.inl (e, 1, 1)) -
        cd.inlInProof_38 m y (Sum.inl (e, 0, 1)) * cd.inlInProof_38 m y (Sum.inl (e, 1, 0)) :=
      ((cd.continuousGtInl m _).mul (cd.continuousGtInl m _)).sub
        ((cd.continuousGtInl m _).mul (cd.continuousGtInl m _))
    have h0 : cd.inlInProof_38 m (cd.supIdentity m x) (Sum.inl (e, 0, 0)) * cd.inlInProof_38 m (cd.supIdentity m x) (Sum.inl (e, 1, 1)) -
        cd.inlInProof_38 m (cd.supIdentity m x) (Sum.inl (e, 0, 1)) * cd.inlInProof_38 m (cd.supIdentity m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
      rw [hg0]
      exact (pairInProof_27 e).1
    exact hc.continuousAt.eventually_ne h0
  have hSupIdentity_9 : ∀ᶠ y in 𝓝 (cd.supIdentity m x), ∀ e : Fin c, (cd.pr e).1 = (cd.pr e).2 →
      cd.inlInProof_38 m y (Sum.inl (e, 1, 0)) ≠ 0 := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : (cd.pr e).1 = (cd.pr e).2
    · have h0 : cd.inlInProof_38 m (cd.supIdentity m x) (Sum.inl (e, 1, 0)) ≠ 0 := by
        rw [hg0]
        exact (pairInProof_27 e).2.2 he
      exact ((cd.continuousGtInl m _).continuousAt.eventually_ne h0).mono fun y hy _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h he
  filter_upwards [hZetaEqBy, h_det, hSupIdentity_9] with y himImpl hdetImpl hcmImpl hf hh
  have hfG := cd.subgroupEqZero hf
  change cd.hlinImpl m y = cd.hlinImpl m (cd.supIdentity m x) at hh
  have hzf : cd.succPosInr m y.1 = cd.zeta m y := cd.zetaIdentity_5 m y (hh.trans (cd.supIdentityIdentity_13 hT m x))
  show SubgroupMvPolynomialCondition_12 cd.pr cd.subgroupInProof_8 (cd.a m) (cd.inlInProof_38 m y) (finSumFinEquivInProof (cd.zeta m y))
  refine ⟨fun F hF => ?_, fun i => ?_, fun e => ⟨hdetImpl e, ?_, hcmImpl e⟩, fun l => ?_⟩
  · have h1 := hfG (Sum.inr (Sum.inl ⟨F, hF⟩))
    simp only [subgroupInProof_16] at h1
    rw [cd.supportCoeffEqMvPolynomial hsq F m y himImpl] at h1
    exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mpr fun v _ =>
      cd.finInfNeZero m y himImpl _ v)
  · rw [inlEqCastAdd_3]
    exact himImpl i
  · have h2 := hfG (Sum.inr (Sum.inr (Sum.inl e)))
    simp only [subgroupInProof_16] at h2
    rw [hzf] at h2
    simp only [inlInProof_2, inlEqCastAdd_3]
    linear_combination h2
  · have h3 := hfG (Sum.inr (Sum.inr (Sum.inr l)))
    simp only [subgroupInProof_16] at h3
    rw [hzf] at h3
    simp only [inrEqNatAdd_2]
    linear_combination h3

theorem xIdentity_230 (hT : ∀ m, 1 ≤ cd.T m) (Λ : Submodule ℚ (Fin (n + k) → ℚ))
    (hli : LinearIndependent ℚ cd.μ) (hspImpl : Submodule.span ℚ (Set.range cd.μ) = Λ)
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (hcomp : ∀ x : Fin cd.ℓ → ℚ, (∑ i, x i • cd.μ' i) ∈ Λ → x = 0)
    (hinj : ∀ u : Fin cd.s' → ℂ, Function.Injective fun finrankInProof_29 : (Fin cd.s' → ℂ) × (Fin cd.ℓ → ℂ) =>
        fun j => ∑ i, ((cd.κ j i : ℚ) : ℂ) * (u i + finrankInProof_29.1 i) + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * finrankInProof_29.2 i)
    (S' : SequenceOfBlowups_2 (n + k) 0) :
    ∀ᶠ m in filterInProof_5, ∀ x₀ ∈ cd.frameInProof.toRingHomInProof S' m, ∀ᶠ x in 𝓝 x₀, (∀ i, cd.frameInProof.f i m x = 0) →
      cd.frameInProof.h m x = cd.frameInProof.h m x₀ → cd.frameInProof.galInProof_2 m x = cd.frameInProof.galInProof_2 m x₀ →
        cd.frameInProof.zeta m x = cd.frameInProof.zeta m x₀ → x = x₀ := by
  refine Filter.Eventually.of_forall fun m y₀ _ =>
    Filter.Eventually.of_forall fun y _ hh hg hz => ?_
  change cd.hlinImpl m y = cd.hlinImpl m y₀ at hh
  change cd.inlInProof_38 m y = cd.inlInProof_38 m y₀ at hg
  change cd.zeta m y = cd.zeta m y₀ at hz
  have hT0Impl := cd.valueNeZero_629 hT m
  have h2 : y.2 = y₀.2 := by
    rw [cd.zetaIdentity_7 Λ hli hspImpl hdec hcomp m y, cd.zetaIdentity_7 Λ hli hspImpl hdec hcomp m y₀, hz]
  have hτ : (fun i => cd.algebraMapIdentity_3 y (Sum.inr (Sum.inl i))) = fun i => cd.algebraMapIdentity_3 y₀ (Sum.inr (Sum.inl i)) := by
    have := @hinj (cd.succPos m) (fun i => cd.algebraMapIdentity_3 y (Sum.inr (Sum.inl i)), y.2)
      (fun i => cd.algebraMapIdentity_3 y₀ (Sum.inr (Sum.inl i)), y₀.2) (by
        funext j
        have e1 := cd.zetaEqSuccPos_2 m y j
        have e2 := cd.zetaEqSuccPos_2 m y₀ j
        simp only
        rw [← e1, ← e2, hz])
    exact congrArg Prod.fst this
  have h1 : y.1 = y₀.1 := by
    funext q
    obtain ⟨p, rfl⟩ := cd.mvPolynomialBound_2.surjective q
    change cd.algebraMapIdentity_3 y p = cd.algebraMapIdentity_3 y₀ p
    rcases p with e | i | l
    · have := congrFun hg e
      simp only [inlInProof_38] at this
      exact mul_left_cancel₀ hT0Impl (add_left_cancel this)
    · exact congrFun hτ i
    · have := congrFun hh l
      change y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr l))) =
        y₀.2 l - ((cd.T m : ℝ) : ℂ) * y₀.1 (cd.mvPolynomialBound_2 (Sum.inr (Sum.inr l))) at this
      rw [h2] at this
      exact mul_left_cancel₀ hT0Impl (sub_right_injective this)
  exact Prod.ext h1 h2

end subalgebraInProof_5

theorem normBoundInProof_215 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ)} {T : ℝ} {a : Fin c' → Fin k → ℤ}
    {d : ZetaCarrier_3 c c' → ℤ} {y : Fin (n + k) → ℂ} (h : SubgroupMatrixCondition pr subgroupInProof_8 T a d (finSumFinEquivInProof y)) (j : Fin (n + k)) :
    ‖y j‖ ≤ T ∧ |(y j).re| ≤ 1 := by
  have h1 := h.2.2.1 (finSumFinEquiv.symm j)
  have h2 := h.2.2.2.1 (finSumFinEquiv.symm j)
  simp only [finSumFinEquivInProof, Equiv.apply_symm_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem filterLePow_5 {n k c c' : ℕ} {pr : Fin c → Fin n × Fin n}
    {subgroupInProof_8 : Finset (MvPolynomial (ZetaCarrier n k) ℂ)} {T : ℕ → ℝ} {a : ℕ → Fin c' → Fin k → ℤ}
    {S : SequenceOfBlowups_2 (n + k) 0} {g : ℕ → X (n + k) 0 → ZetaCarrier_3 c c' → ℤ} {s' ℓ : ℕ}
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ)
    (coefficientNormInProof : ∀ m, 1 ≤ T m) (differentiableAtInProof_33 : subringInProof_3 S (fun m x => SubgroupMatrixCondition pr subgroupInProof_8 (T m) (a m) (g m x) (finSumFinEquivInProof x.1)))
    (hμ : ∀ i, μ i ∈ UnlikelyIntersections.GL.Loc T S) (p : ZetaCarrierCarrier c c' s' ℓ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ c0 : ℂ, ∀ x ∈ S m,
      ‖inlInr_113 T g μ μ' p m x - c0‖ ≤ C * T m ^ η := by
  intro η hη
  have hTendstoRpowAtTopIdentity : ∀ m, 1 ≤ T m ^ η := fun m => Real.one_le_rpow (coefficientNormInProof m) hη.le
  rcases p with e | i | l
  · refine ⟨1, ?_⟩
    filter_upwards [differentiableAtInProof_33] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hb := (hm x hx).2.1 e
    have hPowEqPolynomial : 0 < T m := by linarith [coefficientNormInProof m]
    simp only [inlInr_113, sub_zero, one_mul]
    rw [norm_div, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPowEqPolynomial]
    exact ((div_le_one hPowEqPolynomial).2 hb).trans (hTendstoRpowAtTopIdentity m)
  · have hL : μ i ∈ UnlikelyIntersections.GL.filterInProof_23 T S := hμ i
    obtain ⟨C, hC⟩ := hL η hη
    refine ⟨(∑ j, |((μ i j : ℚ) : ℝ)|) + |C|, ?_⟩
    filter_upwards [hC, differentiableAtInProof_33] with m hc hr
    obtain ⟨c0, hc0⟩ := hc
    refine ⟨(c0 : ℂ) * Complex.I, fun x hx => ?_⟩
    have hZImpl := hr x hx
    simp only [inlInr_113]
    set w : ℂ := ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j with hw
    have hreImpl : (w - (c0 : ℂ) * Complex.I).re = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re := by
      simp [hw, Complex.re_sum, Complex.mul_re]
    have himImpl : (w - (c0 : ℂ) * Complex.I).im = ∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).im - c0 := by
      simp [hw, Complex.im_sum, Complex.mul_im]
    have h1 : |∑ j, ((μ i j : ℚ) : ℝ) * (x.1 j).re| ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have : |(x.1 j).re| ≤ 1 := (normBoundInProof_215 hZImpl j).2
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans_eq (mul_one _)
    have h2 := hc0 x hx
    have h3 : C * T m ^ η ≤ |C| * T m ^ η :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith [hTendstoRpowAtTopIdentity m])
    calc ‖w - (c0 : ℂ) * Complex.I‖ ≤ |(w - (c0 : ℂ) * Complex.I).re| +
          |(w - (c0 : ℂ) * Complex.I).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (∑ j, |((μ i j : ℚ) : ℝ)|) + |C| * T m ^ η := by
          rw [hreImpl, himImpl]
          exact add_le_add h1 (h2.trans h3)
      _ ≤ ((∑ j, |((μ i j : ℚ) : ℝ)|) + |C|) * T m ^ η := by
          have := hTendstoRpowAtTopIdentity m
          have hB : 0 ≤ ∑ j, |((μ i j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith
  · refine ⟨∑ j, |((μ' l j : ℚ) : ℝ)|, ?_⟩
    filter_upwards [differentiableAtInProof_33] with m hm
    refine ⟨0, fun x hx => ?_⟩
    have hPowEqPolynomial : 0 < T m := by linarith [coefficientNormInProof m]
    have hB : 0 ≤ ∑ j, |((μ' l j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb : ‖x.1‖ ≤ T m :=
      (pi_norm_le_iff_of_nonneg hPowEqPolynomial.le).2 fun j => (normBoundInProof_215 (hm x hx) j).1
    simp only [inlInr_113, sub_zero]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPowEqPolynomial, div_le_iff₀ hPowEqPolynomial]
    calc ‖∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j‖ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * ‖x.1‖ :=
          sumBound_215 _ _
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m := mul_le_mul_of_nonneg_left hb hB
      _ ≤ (∑ j, |((μ' l j : ℚ) : ℝ)|) * T m ^ η * T m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB (hTendstoRpowAtTopIdentity m)) hPowEqPolynomial.le

theorem hcellSubgroup : UnlikelyIntersections.ModelPointCounting.ZetaCondition_2 := by
  intro hcell hq hbas h1a h1b lamInProof_88 lamInProof_79 hcongInProof_5 pf pc n k c c' pr subgroupInProof_8 T a S g σ hTT squarefreeCondition_2 containsSpecialLinearLog hσ hAlgebraMapIdentity_11
    hAddLeL Pm δ hdegImpl hSubringGtMvPolynomial
  obtain ⟨s', ℓ, μ, μ', κ, κ', hslImpl, hli, hspImpl, hdec, realInProof_51, hcomp, hInjOnEqBy⟩ :=
    hbas (n + k) (UnlikelyIntersections.GL.Loc T S)
  have coefficientNormInProof : ∀ m, 1 ≤ T m := hTT.2
  have tendstoFilter_6 : Tendsto T filterInProof_5 atTop := hTT.1
  have hμ : ∀ i, μ i ∈ UnlikelyIntersections.GL.Loc T S := fun i => hspImpl ▸ Submodule.subset_span ⟨i, rfl⟩
  have differentiableAtInProof_33 : subringInProof_3 S (fun m x => SubgroupMatrixCondition pr subgroupInProof_8 (T m) (a m) (g m x) (finSumFinEquivInProof x.1)) :=
    subringInProof_65 squarefreeCondition_2 (fun m x h => h.1)
  obtain ⟨S', x0, η', hsub, hCardEqBy_7, existsCongr, hx0, hcb⟩ := hcell pf pc (X (n + k) 0) T hTT S
    (Fintype.card (ZetaCarrierCarrier c c' s' ℓ))
    (fun q => inlInr_113 T g μ μ' ((Fintype.equivFin (ZetaCarrierCarrier c c' s' ℓ)).symm q))
    (fun q => filterLePow_5 μ μ' coefficientNormInProof differentiableAtInProof_33 hμ _) containsSpecialLinearLog
  let cd : subalgebraInProof_5 n k c c' :=
    ⟨pr, subgroupInProof_8, T, a, g, fun j => if σ j = 1 then 1 else -1, s', ℓ, μ, μ', κ, κ', x0, Pm⟩
  have hsq : ∀ j, cd.sq j = 1 ∨ cd.sq j = -1 := by
    intro j
    show (if σ j = 1 then (1 : ℚ) else -1) = 1 ∨ (if σ j = 1 then (1 : ℚ) else -1) = -1
    split_ifs
    · left; rfl
    · right; rfl
  have hSqrtBound_9 : ∀ j, ((cd.sq j : ℚ) : ℝ) = σ j := by
    intro j
    show (((if σ j = 1 then (1 : ℚ) else -1 : ℚ)) : ℝ) = σ j
    rcases hσ j with h | h
    · rw [if_pos h, h]
      simp
    · rw [if_neg (by rw [h]; norm_num), h]
      simp
  have hptImpl : ∀ᶠ m in filterInProof_5, cd.Pt S' m := by
    filter_upwards [hx0, differentiableAtInProof_33, Filter.eventually_all.2 hSubringGtMvPolynomial] with m h0 hr hp
    exact ⟨h0, fun x hx => ⟨hr x (hsub m hx), fun e => hp e x (hsub m hx)⟩⟩
  have hbase : Base T (cd.frameInProof.toRingHomInProof S') := by
    refine ⟨η', existsCongr, cd.subringFrame_2 ?_⟩
    filter_upwards [Filter.eventually_all.2 hcb] with m hm x hx
    exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (by linarith [coefficientNormInProof m]) _)).2
      fun q => hm q x hx
  have castAddInProof_9 : ∀ i : Fin n, (cd.κ' (Fin.castAdd k i) = 0 ∧
        ∀ᶠ m in filterInProof_5, ‖eeImpl (cd.succPos_2 m (Fin.castAdd k i))‖ ≤ 1 / 2) ∨
      subringInProof_3 (cd.frameInProof.toRingHomInProof S') (fun m y => submoduleInProof_23 cd.T m < (cd.succPos_2 m (Fin.castAdd k i) +
        cd.toFunInr_2 (Fin.castAdd k i) y.1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * y.2 l).im) := by
    intro i
    by_cases hj : (Pi.single (Fin.castAdd k i) (1 : ℚ) : Fin (n + k) → ℚ) ∈ UnlikelyIntersections.GL.Loc T S
    · left
      have hk := (realInProof_51 _).1 hj
      refine ⟨hk, ?_⟩
      filter_upwards [hx0, differentiableAtInProof_33] with m h0 hr
      have hz := hr (x0 m) (hsub m h0)
      have e : cd.succPos_2 m (Fin.castAdd k i) = (x0 m).1 (Fin.castAdd k i) := by
        have := sumIdentity_286 μ μ' κ κ' hdec (x0 m).1 (Fin.castAdd k i)
        rw [hk] at this
        simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
          add_zero] at this
        exact this
      rw [e]
      have himImpl := hz.2.2.2.2 i
      rw [subalgebraInProof_5.inlEqCastAdd_3] at himImpl
      exact normBoundInProof_219 _ himImpl
    · right
      refine cd.subringFrame_2 ?_
      filter_upwards [subringInProof_58 (hAddLeL _ hj) hsub] with m hm x hx
      have h1 : submoduleInProof_23 T m < σ (Fin.castAdd k i) * (x.1 (Fin.castAdd k i)).im := hm x hx
      rw [hAlgebraMapIdentity_11 i, one_mul] at h1
      show submoduleInProof_23 T m < (cd.succPos_2 m (Fin.castAdd k i) + cd.toFunInr_2 (Fin.castAdd k i) (cd.supIdentity m x).1 +
        ∑ l, ((cd.κ' (Fin.castAdd k i) l : ℚ) : ℂ) * (cd.supIdentity m x).2 l).im
      rw [← cd.zetaEqSuccPos m (cd.supIdentity m x) _, cd.zetaIdentity_6 hdec m x]
      exact h1
  have natAddInProof_7 : ∀ j : Fin k, cd.κ' (Fin.natAdd n j) = 0 ∨
      subringInProof_3 (cd.frameInProof.toRingHomInProof S') (fun m y => submoduleInProof_23 cd.T m <
        (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j)).im) := by
    intro j
    by_cases hj : (Pi.single (Fin.natAdd n j) (1 : ℚ) : Fin (n + k) → ℚ) ∈ UnlikelyIntersections.GL.Loc T S
    · exact Or.inl ((realInProof_51 _).1 hj)
    · right
      refine cd.subringFrame_2 ?_
      filter_upwards [subringInProof_58 (hAddLeL _ hj) hsub] with m hm x hx
      have h1 : submoduleInProof_23 T m < σ (Fin.natAdd n j) * (x.1 (Fin.natAdd n j)).im := hm x hx
      show submoduleInProof_23 T m < (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m (cd.supIdentity m x) (Fin.natAdd n j)).im
      rw [cd.zetaIdentity_6 hdec m x, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul, hSqrtBound_9]
      exact h1
  refine ⟨S', cd.frameInProof, hsub, hCardEqBy_7, ?_, ?_⟩
  · exact {
      inj := fun m => cd.injOnSupIdentity hdec m _
      base := hbase
      frameInProof_30 := fun q => cd.sSubgroup h1a h1b lamInProof_88 lamInProof_79 hTT hq _ hbase castAddInProof_9 natAddInProof_7 δ hdegImpl _
      hSubringIdentity := fun q => cd.subringFrame_2 (cd.subringIdentity_40 coefficientNormInProof hdec hsq S' hptImpl _)
      hFrameEqMvPolynomial := fun e => ⟨Fintype.equivFin (SubgroupCarrier_2 c c' subgroupInProof_8) (Sum.inl e), fun m x => by
        show cd.subgroupInProof_16 ((Fintype.equivFin (SubgroupCarrier_2 c c' cd.subgroupInProof_8)).symm
          (Fintype.equivFin (SubgroupCarrier_2 c c' cd.subgroupInProof_8) (Sum.inl e))) m x = _
        rw [Equiv.symm_apply_apply]
        rfl⟩
      hFrameEqToC := fun m x _ => cd.inlEqMatrix coefficientNormInProof m x
      hFrameIdentity_2 := fun m x _ => cd.zetaIdentity_6 hdec m x
      injectiveFrame := fun e e' h => Sum.inl_injective (cd.mvPolynomialBound_2.injective h)
      hFrameIdentity := fun m x e => rfl
      filterFrame := cd.zetaLeNorm tendstoFilter_6
      derivativeEqCoeff := fun m x => cd.zetaIdentity_7 _ hli hspImpl hdec hcomp m x
      maxIdentity_2 := by
        show ℓ + Module.finrank ℚ (UnlikelyIntersections.GL.Loc T S) = n + k
        rw [← hspImpl, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      hFrameNotMem := fun padicAlgCl_21 hκ hm => hκ (hcomp padicAlgCl_21 hm)
      hFrameBound := le_rfl
      hFrameIdentity_3 := cd.frameIdentity_13 coefficientNormInProof S'
      h_bound := fun _ => cd.filterLeNorm coefficientNormInProof
      encode := cd.frameIdentity_11 coefficientNormInProof hdec hsq S' hptImpl
      normLePadicAlgCl := cd.xIdentity_230 coefficientNormInProof _ hli hspImpl hdec hcomp hInjOnEqBy S' }
  · unfold ModelEmbZetaZetaData.FrameCastCondition
    exact ⟨rfl, fun l => cd.mvPolynomialBound_2 (Sum.inr (Sum.inr l)), fun m x l => rfl⟩

end

end UnlikelyIntersections.ModelPointCounting.HDetHBoundTheory
