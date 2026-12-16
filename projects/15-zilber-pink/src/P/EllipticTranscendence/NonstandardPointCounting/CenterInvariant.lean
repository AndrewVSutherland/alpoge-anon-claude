import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory_2

noncomputable section

open Filter Topology

def lamAppend_8 {ℓ : ℕ} (π flipCondition_13 : IdealIndRenameBindData ℓ) : IdealIndRenameBindData ℓ where
  r := π.r + flipCondition_13.r
  p := π.p + flipCondition_13.p
  lam := fun m => Fin.append (π.lam m) (flipCondition_13.lam m)
  c := fun m => Fin.append (π.c m) (flipCondition_13.c m)
  κ := Fin.append π.κ flipCondition_13.κ
  algebraMapDistinct_2 := fun m j => by
    induction j using Fin.addCases with
    | left i => simpa using π.algebraMapDistinct_2 m i
    | right i => simpa using flipCondition_13.algebraMapDistinct_2 m i
  tendstoGtLam_3 := by
    rw [tendsto_pi_nhds]
    intro j
    induction j using Fin.addCases with
    | left i => simpa using (tendsto_pi_nhds.1 π.tendstoGtLam_3 i)
    | right i => simpa using (tendsto_pi_nhds.1 flipCondition_13.tendstoGtLam_3 i)

theorem lamAppendEqAppend_3 {ℓ : ℕ} (π flipCondition_13 : IdealIndRenameBindData ℓ) (m : ℕ) :
    (lamAppend_8 π flipCondition_13).lam m = Fin.append (π.lam m) (flipCondition_13.lam m) := rfl

theorem lamAppendEqAppend_2 {ℓ : ℕ} (π flipCondition_13 : IdealIndRenameBindData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) :
    (lamAppend_8 π flipCondition_13).isUnitIffEval m E = Fin.append (π.isUnitIffEval m E) (flipCondition_13.isUnitIffEval m E) := by
  funext j
  induction j using Fin.addCases with
  | left i => simp [IdealIndRenameBindData.isUnitIffEval, lamAppend_8]
  | right i => simp [IdealIndRenameBindData.isUnitIffEval, lamAppend_8]

def toFunCastAdd (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def toFunNatAdd (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →ₗ[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) where
  toFun w := (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inlEqA (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r1 → ℂ) × (Fin p1 → ℂ) × (Fin N → ℂ)) :=
  ⟨toFunCastAdd r1 r2 p1 p2 N, (toFunCastAdd r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

def inrEqB (r1 r2 p1 p2 N : ℕ) :
    ((Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) →L[ℂ]
      ((Fin r2 → ℂ) × (Fin p2 → ℂ) × (Fin N → ℂ)) :=
  ⟨toFunNatAdd r1 r2 p1 p2 N, (toFunNatAdd r1 r2 p1 p2 N).continuous_of_finiteDimensional⟩

theorem castAddIdentity_13 (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    inlEqA r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.castAdd r2 i), fun j => w.2.1 (Fin.castAdd p2 j), w.2.2) := rfl

theorem natAddIdentity_8 (r1 r2 p1 p2 N : ℕ) (w : (Fin (r1 + r2) → ℂ) × (Fin (p1 + p2) → ℂ) × (Fin N → ℂ)) :
    inrEqB r1 r2 p1 p2 N w =
      (fun i => w.1 (Fin.natAdd r1 i), fun j => w.2.1 (Fin.natAdd p1 j), w.2.2) := rfl

theorem lamAppendEqArg {N ℓ : ℕ} (π flipCondition_13 : IdealIndRenameBindData ℓ) (m : ℕ) (y : X N ℓ) :
    inlEqA π.r flipCondition_13.r π.p flipCondition_13.p N ((lamAppend_8 π flipCondition_13).arg m y) = π.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_left (π.lam m) (flipCondition_13.lam m) i
  · funext i
    show (lamAppend_8 π flipCondition_13).isUnitIffEval m y.2 (Fin.castAdd flipCondition_13.p i) = π.isUnitIffEval m y.2 i
    rw [lamAppendEqAppend_2]
    exact Fin.append_left _ _ i

theorem lamAppendEqArg_2 {N ℓ : ℕ} (π flipCondition_13 : IdealIndRenameBindData ℓ) (m : ℕ) (y : X N ℓ) :
    inrEqB π.r flipCondition_13.r π.p flipCondition_13.p N ((lamAppend_8 π flipCondition_13).arg m y) = flipCondition_13.arg m y := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    exact Fin.append_right (π.lam m) (flipCondition_13.lam m) i
  · funext i
    show (lamAppend_8 π flipCondition_13).isUnitIffEval m y.2 (Fin.natAdd π.p i) = flipCondition_13.isUnitIffEval m y.2 i
    rw [lamAppendEqAppend_2]
    exact Fin.append_right _ _ i

theorem lamAppend_7 {N ℓ : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) (π flipCondition_13 : IdealIndRenameBindData ℓ) (h1 : IntegralIdentityLogCondition T π S)
    (h2 : IntegralIdentityLogCondition T flipCondition_13 S) : IntegralIdentityLogCondition T (lamAppend_8 π flipCondition_13) S := by
  intro C
  filter_upwards [h1 C, h2 C] with m hm1 hm2Impl x hx
  have a := hm1 x hx
  have b := hm2Impl x hx
  rw [lamAppendEqAppend_2]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left i => rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans a
  | right i => rw [Fin.append_right]; exact (norm_le_pi_norm _ i).trans b

theorem lamAppendGt {N ℓ s : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) (π flipCondition_13 : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (hT : AnalyticAtSubringCondition T S s π A P) (argInProof_12 : IntegralIdentityLogCondition T flipCondition_13 S) :
    AnalyticAtSubringCondition T S s (lamAppend_8 π flipCondition_13) A (fun j w => P j (inlEqA π.r flipCondition_13.r π.p flipCondition_13.p N w)) := by
  obtain ⟨hsN, hA, hP⟩ := hT
  refine ⟨hsN, lamAppend_7 T S π flipCondition_13 hA argInProof_12, fun j => ?_⟩
  obtain ⟨han, hDepPos_3, hnd, hon⟩ := hP j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : AnalyticAt ℂ (P j) (inlEqA π.r flipCondition_13.r π.p flipCondition_13.p N 0) := by rw [map_zero]; exact han
    exact h0.comp ((inlEqA π.r flipCondition_13.r π.p flipCondition_13.p N).analyticAt 0)
  · have ht : Tendsto (inlEqA π.r flipCondition_13.r π.p flipCondition_13.p N) (𝓝 0) (𝓝 0) := by
      simpa using (inlEqA π.r flipCondition_13.r π.p flipCondition_13.p N).continuous.tendsto 0
    refine (ht.eventually hDepPos_3).mono fun w hw => ?_
    simp only [castAddIdentity_13] at hw ⊢
    exact hw
  · intro h
    apply hnd
    refine h.mono fun u hu => ?_
    exact hu
  · refine hon.mono fun m hm x hx => ?_
    obtain ⟨h1, h2⟩ := hm x hx
    have hargImpl := lamAppendEqArg (N := N) π flipCondition_13 m x
    refine ⟨by beta_reduce; rw [hargImpl]; exact h1, ?_⟩
    have hd : DifferentiableAt ℂ (P j) (π.arg m x) := by
      by_contra hToListEqSublist
      exact h2 (by rw [fderiv_zero_of_not_differentiableAt hToListEqSublist]; rfl)
    have hg : HasFDerivAt (P j) (fderiv ℂ (P j) (π.arg m x))
        (inlEqA π.r flipCondition_13.r π.p flipCondition_13.p N ((lamAppend_8 π flipCondition_13).arg m x)) := hargImpl ▸ hd.hasFDerivAt
    have hh := (hg.comp ((lamAppend_8 π flipCondition_13).arg m x) (inlEqA π.r flipCondition_13.r π.p flipCondition_13.p N).hasFDerivAt).fderiv
    intro h0
    apply h2
    have hvImpl := congrArg (fun L => L ((0, 0, A.symm (argInProof N j)) : (lamAppend_8 π flipCondition_13).W N)) hh
    exact hvImpl.symm.trans h0

theorem baseInProof_14 {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : SequenceOfBlowups_2 N ℓ} (h : Base T S) (hs : ArgCondition_2 S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, subringInProof_58 h hs⟩

theorem subringInProof_440 {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : SequenceOfBlowups_2 N ℓ} {π : IdealIndRenameBindData ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : AnalyticAtSubringCondition T S s π A P) (hs : ArgCondition_2 S' S) : AnalyticAtSubringCondition T S' s π A P := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun C => subringInProof_58 (h2 C) hs,
    fun j => ⟨(h3 j).1, (h3 j).2.1, (h3 j).2.2.1, subringInProof_58 (h3 j).2.2.2 hs⟩⟩

theorem continuousArg {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) :
    Continuous fun y : X N ℓ => π.arg m y := by
  have hnuImpl : Continuous fun E : Fin ℓ → ℂ => π.isUnitIffEval m E := by
    refine continuous_pi fun j => ?_
    simp only [IdealIndRenameBindData.isUnitIffEval, eeImpl]
    fun_prop
  exact continuous_const.prodMk ((hnuImpl.comp continuous_snd).prodMk continuous_fst)

theorem signIdentity_2 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (Q : π.W N → Prop) (hB : Base T S) (hA : IntegralIdentityLogCondition T π S) (hQ : ∀ᶠ w in 𝓝 (0 : π.W N), Q w) :
    subringInProof_3 S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, hToContinuousLinearMap⟩ := hB
  have h1 : ∀ᶠ m in filterInProof_5, ‖π.lam m‖ < ε := by
    simpa [dist_zero_right] using Metric.tendsto_nhds.1 π.tendstoGtLam_3 ε hε
  have h2 : ∀ᶠ m in filterInProof_5, T m ^ (-η) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop hη).comp hT)).2 ε hε
  have h3 : ∀ᶠ m in filterInProof_5, T m ^ (-(1 : ℝ)) < ε :=
    (tendsto_order.1 ((tendsto_rpow_neg_atTop one_pos).comp hT)).2 ε hε
  filter_upwards [h1, h2, h3, hToContinuousLinearMap, hA 1] with m hm1 hm2Impl hMBound hltInProof_2 hDvdIdentity x hx
  have hx0 : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    simp only [IdealIndRenameBindData.arg, Prod.norm_mk]
    exact max_lt hm1 (max_lt ((hDvdIdentity x hx).trans_lt hMBound) ((hltInProof_2 x hx).trans_lt hm2Impl))
  exact Filter.mem_of_superset ((continuousArg π m).continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds hx0)) fun y hy => hball _ hy

theorem centerInvariant {Y : Type} [TopologicalSpace Y] (x : Y) (Z : Set Y) (d : ℕ) (g : Fin d → Y → ℂ)
    (F : Y → ℂ)
    (hidImpl : ∀ᶠ y in 𝓝[Z] x, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) = 0)
    (hfr : ∃ᶠ y in 𝓝[Z] x, F y ≠ 0) (hF0 : F x = 0) (hFc : ContinuousAt F x)
    (hgcImpl : ∀ i, ContinuousAt (g i) x) :
    ∃ i : Fin d, g i x = 0 ∧ ∃ᶠ y in 𝓝 x, g i y ≠ 0 := by
  classical
  let G : ℕ → Y → ℂ := fun i y => if h : i < d then g ⟨i, h⟩ y else 1
  have differentiableAtInProof_33 : ∀ y, G d y = 1 := fun y => by simp [G]
  have hCoeffMemSubring : ∀ i, ContinuousAt (G i) x := by
    intro i
    by_cases h : i < d
    · simpa [G, h] using hgcImpl ⟨i, h⟩
    · simpa [G, h] using (continuousAt_const : ContinuousAt (fun _ : Y => (1 : ℂ)) x)
  have hsum : ∀ y, F y ^ d + ∑ i, g i y * F y ^ (i : ℕ) =
      ∑ i ∈ Finset.range (d + 1), G i y * F y ^ i := by
    intro y
    rw [Finset.sum_range_succ, differentiableAtInProof_33, one_mul, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [G, i.isLt]
  have hArg_2 : ¬ (G d =ᶠ[𝓝 x] fun _ => 0) := fun h => by
    have := h.self_of_nhds
    simp [differentiableAtInProof_33] at this
  have hex : ∃ i, ¬ (G i =ᶠ[𝓝 x] fun _ => 0) := ⟨d, hArg_2⟩
  obtain ⟨e, he, hlt⟩ : ∃ e, ¬ (G e =ᶠ[𝓝 x] fun _ => 0) ∧ ∀ i < e, G i =ᶠ[𝓝 x] fun _ => 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hed : e ≤ d := by
    by_contra h
    exact hArg_2 (hlt d (not_le.1 h))
  let H : Y → ℂ := fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k
  have evalIdentity_510 : ∃ᶠ y in 𝓝[Z] x, H y = 0 := by
    have hz : ∀ᶠ y in 𝓝[Z] x, ∀ i ∈ Finset.range e, G i y = 0 :=
      (Filter.eventually_all_finset _).2 fun i hi =>
        ((hlt i (Finset.mem_range.1 hi)).filter_mono nhdsWithin_le_nhds).mono fun y hy => hy
    refine hfr.mp ((hidImpl.and hz).mono fun y h12 hNeInProof => ?_)
    obtain ⟨h1, h2⟩ := h12
    rw [hsum] at h1
    have hsplit : d + 1 = e + (d + 1 - e) := by omega
    rw [hsplit, Finset.sum_range_add,
      Finset.sum_eq_zero (fun i hi => by rw [h2 i hi, zero_mul]), zero_add] at h1
    have h3 : F y ^ e * H y = 0 := by
      rw [← h1]
      simp only [H, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hNeInProof)
  have hHc : ContinuousAt H x := by
    show Tendsto (fun y => ∑ k ∈ Finset.range (d + 1 - e), G (e + k) y * F y ^ k) (𝓝 x)
      (𝓝 (∑ k ∈ Finset.range (d + 1 - e), G (e + k) x * F x ^ k))
    exact tendsto_finsetSum _ fun k _ => (hCoeffMemSubring (e + k)).mul (hFc.pow k)
  have hAevalIdentity_5 : H x = G e x := by
    have h4 : d + 1 - e = (d - e) + 1 := by omega
    simp only [H]
    rw [h4, Finset.sum_range_succ']
    simp [hF0]
  have logSc : G e x = 0 := by
    by_contra hNeInProof
    have logHeightLeFinrank : ∀ᶠ y in 𝓝 x, H y ≠ 0 := hHc.eventually_ne (by rw [hAevalIdentity_5]; exact hNeInProof)
    obtain ⟨y, hy1, hy2⟩ := (evalIdentity_510.and_eventually (logHeightLeFinrank.filter_mono nhdsWithin_le_nhds)).exists
    exact hy2 hy1
  have hMulEqMulAssoc_3 : e < d := by
    rcases lt_or_eq_of_le hed with h | h
    · exact h
    · exfalso
      rw [h, differentiableAtInProof_33] at logSc
      exact one_ne_zero logSc
  have hG : G e = g ⟨e, hMulEqMulAssoc_3⟩ := by
    funext y
    simp [G, hMulEqMulAssoc_3]
  refine ⟨⟨e, hMulEqMulAssoc_3⟩, ?_, ?_⟩
  · rw [← hG]; exact logSc
  · rw [← hG]
    exact Filter.not_eventually.1 he

theorem containsSpecialLinearGt {α : Type} (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop) (S : ArgCarrier α) (d : ℕ)
    (Q : ℕ → α → Fin d → Prop) (hS : ContainsSpecialLinearImpl T S) (hQ : subringInProof_3 S (fun m x => ∃ i, Q m x i)) :
    ∃ i : Fin d, ∃ S' : ArgCarrier α, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ subringInProof_3 S' (fun m x => Q m x i) := by
  classical
  obtain ⟨η, hη, hMulEqBy_31⟩ := hS
  let matrixSubmoduleZMod_3 : Fin d → ArgCarrier α := fun i m => (S m).filter (fun x => Q m x i)
  have coefficientNormInProof : ∀ᶠ m in filterInProof_5, 1 ≤ T m := hT.eventually_ge_atTop 1
  have argumentInProof : ∀ᶠ m in filterInProof_5, (d : ℝ) ≤ T m ^ (η / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp hT).eventually_ge_atTop _
  have hcov : ∀ᶠ m in filterInProof_5, ∃ i, (S m).card ≤ d * (matrixSubmoduleZMod_3 i m).card := by
    filter_upwards [hQ, hMulEqBy_31, coefficientNormInProof] with m hm hLogEqBy_22 hm1
    have hpos : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
    have hcard : (0 : ℝ) < (S m).card := hpos.trans_le hLogEqBy_22
    have hNeInProof : (S m).Nonempty := Finset.card_pos.1 (by exact_mod_cast hcard)
    obtain ⟨x, hx⟩ := hNeInProof
    obtain ⟨i0, -⟩ := hm x hx
    have hsub : S m ⊆ Finset.univ.biUnion (fun i => matrixSubmoduleZMod_3 i m) := by
      intro y hy
      obtain ⟨i, hi⟩ := hm y hy
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hy, hi⟩⟩
    have hle : (S m).card ≤ ∑ i, (matrixSubmoduleZMod_3 i m).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hle2 : ∑ _i : Fin d, (S m).card ≤ ∑ i : Fin d, d * (matrixSubmoduleZMod_3 i m).card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left d hle
    obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le ⟨i0, Finset.mem_univ _⟩ hle2
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ m in filterInProof_5, (S m).card ≤ d * (matrixSubmoduleZMod_3 i m).card := by
    by_contra hcon
    have hcon' : ∀ i, ¬ ∀ᶠ m in filterInProof_5, (S m).card ≤ d * (matrixSubmoduleZMod_3 i m).card := fun i h => hcon ⟨i, h⟩
    have hallImpl : ∀ᶠ m in filterInProof_5, ∀ i, ¬ ((S m).card ≤ d * (matrixSubmoduleZMod_3 i m).card) := by
      rw [Filter.eventually_all]
      intro i
      exact (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (hcon' i)
    obtain ⟨m, hm1, hm2Impl⟩ := (hcov.and hallImpl).exists
    obtain ⟨i, hi⟩ := hm1
    exact hm2Impl i hi
  refine ⟨i, matrixSubmoduleZMod_3 i, fun m => Finset.filter_subset _ _, ⟨η / 2, by positivity, ?_⟩,
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.1 hx).2⟩
  filter_upwards [hi, hMulEqBy_31, coefficientNormInProof, argumentInProof] with m h1 h2 h3 h4
  have hpos : 0 < T m ^ (η / 2) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  have h1Impl : ((S m).card : ℝ) ≤ d * (matrixSubmoduleZMod_3 i m).card := by exact_mod_cast h1
  have h5 : T m ^ (η / 2) * T m ^ (η / 2) ≤ T m ^ (η / 2) * (matrixSubmoduleZMod_3 i m).card :=
    calc T m ^ (η / 2) * T m ^ (η / 2) = T m ^ η := hsq.symm
      _ ≤ (S m).card := h2
      _ ≤ d * (matrixSubmoduleZMod_3 i m).card := h1Impl
      _ ≤ T m ^ (η / 2) * (matrixSubmoduleZMod_3 i m).card := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left h5 hpos

theorem lamAppendAnaly : UnlikelyIntersections.F.AnalyticAtCondition_15 := by
  intro argInProof_20 argInProof_27 argInProof_25 hConj_2 argInProof_16 argInProof_26 N ℓ s T hT S π A P f containsSpecialLinearLog baseInProof_25 argInProof_13 hf hdiscInProof_2
  obtain ⟨flipCondition_13, hSAInProof_3, argInProof_12, hCoeffIdentity_2, γ, hγ, hunitInProof_4⟩ := hf
  have hArg_3 := lamAppendGt T S π flipCondition_13 A P argInProof_13 argInProof_12
  have hasCompactSupportInProof_5 : IntegralIdentityLogCondition T (lamAppend_8 π flipCondition_13) S := hArg_3.2.1
  have latticeInProof_18 : AnalyticAt ℂ (fun w : (lamAppend_8 π flipCondition_13).W N => hSAInProof_3 (inrEqB π.r flipCondition_13.r π.p flipCondition_13.p N w)) 0 := by
    have h0 : AnalyticAt ℂ hSAInProof_3 (inrEqB π.r flipCondition_13.r π.p flipCondition_13.p N 0) := by rw [map_zero]; exact hCoeffIdentity_2
    exact h0.comp ((inrEqB π.r flipCondition_13.r π.p flipCondition_13.p N).analyticAt 0)
  obtain ⟨d, c, hc, hidImpl⟩ := argInProof_25 _ _ _ _ A _
    ⟨hArg_3.1, fun j => ⟨(hArg_3.2.2 j).1, (hArg_3.2.2 j).2.1, (hArg_3.2.2 j).2.2.1⟩⟩ _ latticeInProof_18
  have hptImpl : subringInProof_3 S (fun m x => ∃ i : Fin d, c i ((lamAppend_8 π flipCondition_13).arg m x) = 0 ∧
      ∃ᶠ y in 𝓝 x, c i ((lamAppend_8 π flipCondition_13).arg m y) ≠ 0) := by
    have e1 := signIdentity_2 T hT S (lamAppend_8 π flipCondition_13) _ baseInProof_25 hasCompactSupportInProof_5 hidImpl
    have e2 := signIdentity_2 T hT S (lamAppend_8 π flipCondition_13)
      (fun w => (∀ i, AnalyticAt ℂ (c i) w) ∧
        AnalyticAt ℂ (fun w : (lamAppend_8 π flipCondition_13).W N => hSAInProof_3 (inrEqB π.r flipCondition_13.r π.p flipCondition_13.p N w)) w) baseInProof_25 hasCompactSupportInProof_5
      ((Filter.eventually_all.2 fun i => (hc i).1.eventually_analyticAt).and
        latticeInProof_18.eventually_analyticAt)
    filter_upwards [e1, e2, hunitInProof_4, hdiscInProof_2] with m h1 h2 h3 h4 x hx
    obtain ⟨hfx, hfr⟩ := h4 x hx
    have hrep := h3 x hx
    obtain ⟨hSelfOfNhds, hSelfOfNhds_2⟩ := (h2 x hx).self_of_nhds
    have hca := (continuousArg (N := N) (lamAppend_8 π flipCondition_13) m).continuousAt (x := x)
    refine centerInvariant x (ZsImpl π P m) d (fun i y => c i ((lamAppend_8 π flipCondition_13).arg m y))
      (fun y => hSAInProof_3 (inrEqB π.r flipCondition_13.r π.p flipCondition_13.p N ((lamAppend_8 π flipCondition_13).arg m y))) ?_ ?_ ?_ ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      filter_upwards [h1 x hx] with y hy hyZ
      have hArgIdentity_9 : ∀ j, P j (π.arg m y) = 0 := hyZ
      exact hy fun j => by
        show P j (inlEqA π.r flipCondition_13.r π.p flipCondition_13.p N ((lamAppend_8 π flipCondition_13).arg m y)) = 0
        rw [lamAppendEqArg]
        exact hArgIdentity_9 j
    · have hFibreIdentity : ∀ᶠ y in 𝓝[ZsImpl π P m] x,
          f m y = γ m * hSAInProof_3 (inrEqB π.r flipCondition_13.r π.p flipCondition_13.p N ((lamAppend_8 π flipCondition_13).arg m y)) :=
        (hrep.filter_mono nhdsWithin_le_nhds).mono fun y hy => by rw [hy, lamAppendEqArg_2]
      exact hfr.mp (hFibreIdentity.mono fun y hy hNeInProof h0 => hNeInProof (by rw [hy, h0, mul_zero]))
    · have h := hrep.eq_of_nhds
      rw [hfx] at h
      show hSAInProof_3 (inrEqB π.r flipCondition_13.r π.p flipCondition_13.p N ((lamAppend_8 π flipCondition_13).arg m x)) = 0
      rw [lamAppendEqArg_2]
      exact (mul_eq_zero.1 h.symm).resolve_left (hγ m)
    · exact hSelfOfNhds_2.continuousAt.comp hca
    · exact fun i => (hSelfOfNhds i).continuousAt.comp hca
  obtain ⟨i, S', hsub, hCardEqBy_7, existsBoundOfContinuousOn⟩ := containsSpecialLinearGt T hT S d _ containsSpecialLinearLog hptImpl
  obtain ⟨S'', hSLamAppend, hSLamAppend_2, hres⟩ := hConj_2 argInProof_16 N ℓ s T hT S' (lamAppend_8 π flipCondition_13) A _ (c i) hCardEqBy_7
    (baseInProof_14 baseInProof_25 hsub) (subringInProof_440 hArg_3 hsub) (hc i).1 (hc i).2 existsBoundOfContinuousOn
  exact ⟨S'', fun m => (hSLamAppend m).trans (hsub m), hSLamAppend_2, hres⟩

end

end UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory_2
