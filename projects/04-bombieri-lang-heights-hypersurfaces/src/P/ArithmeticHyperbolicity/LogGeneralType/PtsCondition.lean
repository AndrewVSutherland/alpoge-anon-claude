import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.LinearIndependentEqDet

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic

open Arithmetic.Hyperbolic.StepProofs.PtsConditionCondition.StarApplyMatrixDetTheory

variable {N n : ℕ}

private def consSpace_4 (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (y : Space N) (V : Fin n → Space N) :
    ℝ × ℝ × ℝ × ℝ :=
  (∑ j, C.natDegreeIdentity δ φ y (V j), ∑ j, measurableEqCons y (V j),
    cardEqT (Fin.cons y V : Fin (n + 1) → Space N) / detIdentity y ^ (n + 1), φ y)

private lemma consInProof_14 (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) {C : Cone N n} {y : Space N}
    {V : Fin n → Space N} {c : ℂ} (hc : c ≠ 0) (h : C.OrthonormalCondition y (Fin.cons y V)) :
    C.OrthonormalCondition (c • y) (Fin.cons (c • y) (c • V)) := by
  obtain ⟨hy, htan, hli⟩ := h
  have hscImpl := ((hC N n C).2.2 y hy).1 c hc
  rw [consSpace_2]
  refine ⟨hscImpl.1, fun a => ?_, ?_⟩
  · intro j
    have := hscImpl.2 _ (htan a) j
    simp only [Pi.smul_apply, dotProduct_smul, this, smul_zero]
  · have hg := ((hG N (n + 1)).1 (Fin.cons y V)).2.1
    have hg' := ((hG N (n + 1)).1 (c • (Fin.cons y V : Fin (n + 1) → Space N))).2.1
    rw [← hg', normIdentity_17 hG]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hc) _) (hg.mpr hli)

private lemma consSpaceIdentity (hG : DepLamAllDepData) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) (V : Fin n → Space N)
    {c : ℂ} (hc : c ≠ 0) : consSpace_4 C δ φ (c • y) (c • V) = consSpace_4 C δ φ y V := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have hform := ((hb y hy).2 · |>.2.2 c 0 hc)
  have hBallMembership_7 := fun W : Space N => ((hG N 0).2 y hy.1).2 W |>.2.2.2 c 0 hc
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hny := arithmeticPos_2 hy.1
  simp only [consSpace_4, Prod.mk.injEq]
  refine ⟨Finset.sum_congr rfl fun j _ => ?_, Finset.sum_congr rfl fun j _ => ?_, ?_, hφ.2 c y hc⟩
  · simpa using hform (V j)
  · simpa using hBallMembership_7 (V j)
  · rw [consSpace_2, normIdentity_17 hG, normIdentity_3]
    field_simp
    ring

private lemma spaceGtConsSpace (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {p : Space N × (Fin n → Space N)} (hp : p.1 ∈ C.pts) :
    ContinuousWithinAt (fun q : Space N × (Fin n → Space N) => consSpace_4 C δ φ q.1 q.2)
      {q | q.1 ∈ C.pts} p := by
  obtain ⟨⟨H, hHc, hH⟩, -, -, -⟩ := hF N n C δ φ hφ
  have hy : p.1 ≠ 0 := hp.1
  simp only [consSpace_4]
  refine ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ (ContinuousWithinAt.prodMk ?_ ?_))
  · have hinImpl : ContinuousWithinAt (fun q : Space N × (Fin n → Space N) => (H q.1, q.2))
        {q | q.1 ∈ C.pts} p :=
      ((hHc p.1 hp).comp continuousWithinAt_fst fun q hq => hq).prodMk continuousWithinAt_snd
    have hout : Continuous fun m : (Fin N → Fin N → ℂ) × (Fin n → Space N) =>
        ∑ j, distBound_4 (Matrix.of m.1) (m.2 j) :=
      continuous_finsetSum _ fun j _ =>
        spaceGtDistBound_2.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))
    refine (hout.continuousAt.comp_continuousWithinAt hinImpl).congr (fun q hq => ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => (hH q.1 hq).2 (q.2 j)
    · exact Finset.sum_congr rfl fun j _ => (hH p.1 hp).2 (p.2 j)
  · refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    have pairInProof_27 : ContinuousAt (fun q : Space N × (Fin n → Space N) => (q.1, q.2 j)) p :=
      (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)).continuousAt
    have hj : ContinuousAt ((fun q : Space N × Space N => measurableEqCons q.1 q.2) ∘
        fun q : Space N × (Fin n → Space N) => (q.1, q.2 j)) p :=
      ContinuousAt.comp (continuousAtGt_3 (V := p.2 j) hy) pairInProof_27
    exact hj
  · refine ContinuousAt.continuousWithinAt ?_
    have hcons : Continuous fun q : Space N × (Fin n → Space N) =>
        (Fin.cons q.1 q.2 : Fin (n + 1) → Space N) :=
      Continuous.finCons continuous_fst continuous_snd
    exact ((spaceGt.comp hcons).continuousAt).div
      ((continuousDetIdentity.comp continuous_fst).pow (n + 1)).continuousAt
      (pow_ne_zero _ (arithmeticPos_2 hy).ne')
  · refine ContinuousAt.continuousWithinAt ?_
    have hφc : ContinuousAt φ p.1 :=
      hφ.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    exact hφc.comp continuous_fst.continuousAt

private lemma consMemO (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition)
    {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y₀ : Space N}
    {V₀ : Fin n → Space N} (h₀ : C.OrthonormalCondition y₀ (Fin.cons y₀ V₀)) {O : Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : O ∈ 𝓝 (consSpace_4 C δ φ y₀ V₀)) :
    ∀ᶠ y in 𝓝 y₀, y ∈ C.pts → ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧ consSpace_4 C δ φ y V ∈ O := by
  have hy₀ : y₀ ∈ C.pts := h₀.1
  obtain ⟨-, -, hboundInProof⟩ := hC N n C.toCone
  obtain ⟨-, -, -, hchart, hcover⟩ := hboundInProof y₀ hy₀
  obtain ⟨χ, hχ, matrixInProof_954, hfr⟩ := hchart V₀ h₀
  obtain ⟨hValueEqZero_20, hSumEqSumNonneg⟩ := Fin.cons_injective2 matrixInProof_954
  set g : Space n → Space N × (Fin n → Space N) := fun t => (χ t, fun j => fderiv ℂ χ t (tendstoGtAtTop_3 j)) with hg
  have hg0 : g 0 = (y₀, V₀) := by
    simp only [hg, hValueEqZero_20, Prod.mk.injEq, true_and]
    exact hSumEqSumNonneg
  have hgt : Tendsto g (𝓝 0) (𝓝 (g 0)) := by
    refine hχ.continuousAt.prodMk (tendsto_pi_nhds.2 fun j => ?_)
    exact (hχ.fderiv.continuousAt.clm_apply continuousAt_const).tendsto
  have hEvalEqZero : Tendsto g (𝓝 0) (𝓝[{q | q.1 ∈ C.pts}] (y₀, V₀)) := by
    rw [← hg0]
    exact tendsto_nhdsWithin_iff.2 ⟨hgt, hfr.mono fun t ht => ht.1⟩
  have hmem : ∀ᶠ t in 𝓝 (0 : Space n), consSpace_4 C δ φ (g t).1 (g t).2 ∈ O :=
    ((spaceGtConsSpace hF hφ (p := (y₀, V₀)) hy₀).tendsto.comp hEvalEqZero) hO
  have hW : {t | C.OrthonormalCondition (χ t) (spaceInProof χ t) ∧ consSpace_4 C δ φ (g t).1 (g t).2 ∈ O} ∈ 𝓝 0 :=
    hfr.and hmem
  have hz := eventually_nhdsWithin_iff.1 (hcover χ 0 hχ hValueEqZero_20 hfr _ hW)
  refine hz.mono fun z hz hzC => ?_
  obtain ⟨t, ⟨htF, hOMembership_3⟩, c, rfl⟩ := hz hzC
  have hc : c ≠ 0 := by
    rintro rfl
    exact hzC.1 (zero_smul ℂ (χ t))
  refine ⟨c • fun j => fderiv ℂ χ t (tendstoGtAtTop_3 j), consInProof_14 hG hC hc htF, ?_⟩
  rw [consSpaceIdentity hG hF hφ htF.1 _ hc]
  exact hOMembership_3

private lemma normIdentity_95 (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) (c : ℂ) (V : Space N) :
    C.natDegreeIdentity δ φ y (c • V) = ‖c‖ ^ 2 * C.natDegreeIdentity δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [distBound_4, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖c‖ : ℂ) ^ 2) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma valueEqZero_1143 (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) (a : ℂ) : C.natDegreeIdentity δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  have := normIdentity_95 hF (δ := δ) hφ hy 0 0
  simpa using this

private lemma consLtN (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition)
    {C : ConeSpaceToConeEqnData N n} {δ : ℝ} (hn : 0 < n) {y : Space N} (hy : y ∈ C.pts) :
    ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧ ∑ j, C.natDegreeIdentity δ (fun _ => 0) y (V j) < n := by
  have hφ : ContDiffOnCondition (fun _ : Space N => (0 : ℝ)) := ⟨contDiffOn_const, fun _ _ _ => rfl⟩
  obtain ⟨V₀, locInl⟩ := ((hC N n C.toCone).2.2 y hy).2.1
  set s := ∑ j, C.natDegreeIdentity δ (fun _ => 0) y (V₀ j)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set t : ℝ := Real.sqrt (n / (|s| + 1))
  have ht2Impl : t ^ 2 = n / (|s| + 1) := Real.sq_sqrt (by positivity)
  have htposImpl : 0 < t := Real.sqrt_pos.mpr (by positivity)
  let d : Fin (n + 1) → ℂ := Fin.cons 1 fun _ => (t : ℂ)
  have hdetImpl : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [d, htposImpl.ne']
  obtain ⟨hli, -⟩ := linearIndependentEqDet hG locInl.2.2 _ hdetImpl
  have hfam : (fun a => ∑ b, Matrix.diagonal d a b • (Fin.cons y V₀ : Fin (n + 1) → Space N) b) =
      (Fin.cons y fun j => (t : ℂ) • V₀ j : Fin (n + 1) → Space N) := by
    funext a
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Fin.cases ?_ (fun i => ?_) a <;> simp [d]
  refine ⟨fun j => (t : ℂ) • V₀ j, ⟨hy, fun a => ?_, hfam ▸ hli⟩, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa using locInl.2.1 0
    · simpa using eqnCondition (locInl.2.1 i.succ) (t : ℂ)
  · have hsum : ∑ j, C.natDegreeIdentity δ (fun _ => 0) y ((t : ℂ) • V₀ j) = t ^ 2 * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [normIdentity_95 hF hφ hy]
      simp [Complex.norm_real, abs_of_pos htposImpl]
    rw [hsum, ht2Impl]
    have h1 : n / (|s| + 1) * s ≤ n / (|s| + 1) * |s| :=
      mul_le_mul_of_nonneg_left (le_abs_self s) (by positivity)
    have h2 : n / (|s| + 1) * |s| < n := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg s]
    linarith

private lemma valuationBoundSwap (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n}
    {δ : ℝ} {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) {V : Space N}
    (hV : C.EqnCondition y V) (hneg : C.natDegreeIdentity δ φ y V < 0) : C.SpaceConsCondition δ φ y := by
  have hboundInProof := (hC N n C.toCone).2.2 y hy
  obtain ⟨V₀, locInl⟩ := hboundInProof.2.1
  set B : Fin (n + 1) → Space N := Fin.cons y V₀ with hBdefImpl
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hboundInProof.2.2.1 B locInl V hV)
  obtain ⟨j, hj⟩ : ∃ j : Fin n, a j.succ ≠ 0 := by
    by_contra h
    simp only [not_exists, ne_eq, not_not] at h
    have : V = a 0 • y := by
      rw [← ha, Fin.sum_univ_succ]
      simp [B, h]
    rw [this, valueEqZero_1143 hF hφ hy] at hneg
    exact lt_irrefl _ hneg
  set k : Fin (n + 1) := j.succ
  set f := C.natDegreeIdentity δ φ y V
  set K := ∑ i ∈ Finset.univ \ {j}, C.natDegreeIdentity δ φ y (V₀ i)
  set E := Real.exp (-φ y) * detIdentity y ^ (n + 1)
  have hg : 0 < cardEqT B := ((hG N (n + 1)).1 B).2.1.mpr locInl.2.2
  set P := ‖a k‖ ^ 2 * cardEqT B
  have hP : 0 < P := mul_pos (by positivity) hg
  set A := (|K| + n + 1) / (-f)
  set Q := (|E| + 1) / P
  have hA : A * f = -(|K| + n + 1) := by
    simp only [A]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have hA0Impl : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hQ : Q * P = |E| + 1 := by simp only [Q]; field_simp
  have hAevalGtElim : 0 ≤ Q := div_nonneg (by positivity) hP.le
  set s := A + Q
  have hs0 : 0 ≤ s := add_nonneg hA0Impl hAevalGtElim
  have hsfImpl : K + s * f < n := by
    have : Q * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hAevalGtElim hneg.le
    have hK := le_abs_self K
    have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [add_mul]; linarith
  have hsP : E < s * P := by
    have : 0 ≤ A * P := mul_nonneg hA0Impl hP.le
    have hE := le_abs_self E
    rw [add_mul]; linarith
  set t : ℝ := Real.sqrt s
  have ht2Impl : t ^ 2 = s := Real.sq_sqrt hs0
  let W : Fin n → Space N := Function.update V₀ j ((t : ℂ) • V)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i b => if i = k then (t : ℂ) * a b else (1 : Matrix _ _ ℂ) i b
  have hM : M = 1 + Matrix.replicateCol Unit (Pi.single k (1 : ℂ)) * Matrix.replicateRow Unit ((t : ℂ) • a - Pi.single k (1 : ℂ)) := by
    ext i b
    simp only [M, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Finset.univ_unique, Finset.sum_singleton, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Matrix.one_apply]
    split_ifs <;> subst_vars <;> first | ring1 | (exfalso; exact ‹¬ _ = _› rfl)
  have hdetImpl : M.det = (t : ℂ) * a k := by
    rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Pi.single_apply]
  have hfam : (fun i => ∑ b, M i b • B b) = (Fin.cons y W : Fin (n + 1) → Space N) := by
    funext i
    by_cases hi : i = k
    · subst hi
      have hk : (Fin.cons y W : Fin (n + 1) → Space N) k = (t : ℂ) • V := by simp [W, k]
      simp only [M, ite_true]
      rw [hk, ← ha, Finset.smul_sum]
      simp only [smul_smul]
    · simp only [M, hi, ite_false, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      cases i using Fin.cases with
      | zero => simp [B]
      | succ i' =>
        have : i' ≠ j := fun h => hi (by rw [h])
        simp [B, W, this]
  have htposImpl : 0 < t := by
    apply Real.sqrt_pos.mpr
    have : 0 < Q := div_pos (by positivity) hP
    linarith
  have hdet0 : M.det ≠ 0 := by rw [hdetImpl]; exact mul_ne_zero (by exact_mod_cast htposImpl.ne') hj
  obtain ⟨hli, transvectionInProof_6⟩ := linearIndependentEqDet hG locInl.2.2 M hdet0
  rw [hfam] at hli transvectionInProof_6
  refine ⟨W, ⟨hy, fun i => ?_, hli⟩, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i' => ?_) i
    · simpa [B] using locInl.2.1 0
    · by_cases h : i' = j
      · subst h; simpa [W] using eqnCondition hV (t : ℂ)
      · simpa [W, h, B] using locInl.2.1 i'.succ
  · have hupd : (fun i => C.natDegreeIdentity δ φ y (W i)) =
        Function.update (fun i => C.natDegreeIdentity δ φ y (V₀ i)) j (C.natDegreeIdentity δ φ y ((t : ℂ) • V)) := by
      funext i
      exact Function.apply_update (fun _ v => C.natDegreeIdentity δ φ y v) V₀ j _ i
    have hsum : ∑ i, C.natDegreeIdentity δ φ y (W i) = C.natDegreeIdentity δ φ y ((t : ℂ) • V) + K := by
      rw [show ∑ i, C.natDegreeIdentity δ φ y (W i) = ∑ i, (fun i => C.natDegreeIdentity δ φ y (W i)) i from rfl, hupd,
        Finset.sum_update_of_mem (Finset.mem_univ j)]
    rw [hsum, normIdentity_95 hF hφ hy, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htposImpl, ht2Impl]
    linarith
  · rw [transvectionInProof_6, hdetImpl, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htposImpl, ht2Impl,
      mul_assoc]
    exact hsP


private lemma consIff_2 {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} {y : Space N}
    (hy : y ∈ C.pts) : C.SpaceConsCondition δ φ y ↔ ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧
      (consSpace_4 C δ φ y V).1 < n ∧ Real.exp (-(consSpace_4 C δ φ y V).2.2.2) < (consSpace_4 C δ φ y V).2.2.1 := by
  have hpos : 0 < detIdentity y ^ (n + 1) := pow_pos (arithmeticPos_2 hy.1) _
  simp only [ConeSpaceToConeEqnData.SpaceConsCondition, consSpace_4, lt_div_iff₀ hpos]

private lemma addLtExp {a b p r m : ℝ} (ha : a < m) (hr : Real.exp (-p) < r) :
    ∃ η > 0, a + η * |b| < m ∧ Real.exp (η - p) < r := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), a + η * |b| < m := by
    have : Tendsto (fun η : ℝ => a + η * |b|) (𝓝 0) (𝓝 (a + 0 * |b|)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    exact this.eventually_lt_const (by simpa using ha)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (η - p) < r := by
    have : Tendsto (fun η : ℝ => Real.exp (η - p)) (𝓝 0) (𝓝 (Real.exp (0 - p))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simpa using hr)
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h1, h2⟩

private def expInProof_74 (m η : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | x.1 + η * |x.2.1| < m ∧ Real.exp (η - x.2.2.2) < x.2.2.1}

private lemma isOpenExp (m η : ℝ) : IsOpen (expInProof_74 m η) := by
  have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 + η * |x.2.1| < m} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | Real.exp (η - x.2.2.2) < x.2.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma expInclusion (m : ℝ) : ∀ η η', 0 < η' → η' ≤ η → expInProof_74 m η ⊆ expInProof_74 m η' := by
  intro η η' _ hle x hx
  refine ⟨lt_of_le_of_lt ?_ hx.1, lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) hx.2⟩
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x.2.1)
  linarith

private lemma consMemExp {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} {y : Space N}
    (hy : y ∈ C.pts) (h : C.SpaceConsCondition δ φ y) :
    ∃ η > 0, ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧ consSpace_4 C δ φ y V ∈ expInProof_74 n η := by
  obtain ⟨V, hV, h1, h2⟩ := (consIff_2 hy).1 h
  obtain ⟨η, hη, h3, h4⟩ := addLtExp (b := (consSpace_4 C δ φ y V).2.1) h1 h2
  exact ⟨η, hη, V, hV, h3, h4⟩

private lemma ptsMembership_2 (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition)
    {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {S : Set (Space N)}
    (hS : IsCompact S) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)} (hO : ∀ η, IsOpen (O η))
    (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ S, ∃ η > 0, ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧ consSpace_4 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.pts →
      ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧ consSpace_4 C δ φ y V ∈ O η := by
  refine hS.induction_on (p := fun s => ∃ η > 0, ∀ᶠ y in 𝓝ˢ s, y ∈ C.pts →
      ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧ consSpace_4 C δ φ y V ∈ O η) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp [nhdsSet_empty]⟩
  · rintro s t hst ⟨η, hη, ht⟩
    exact ⟨η, hη, ht.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨η, hη, hs⟩ ⟨η', existsCongr, ht⟩
    have hminImpl : 0 < min η η' := lt_min hη existsCongr
    refine ⟨min η η', hminImpl, ?_⟩
    rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [hs] with y hy hyCImpl
      obtain ⟨V, hV, hVdisj⟩ := hy hyCImpl
      exact ⟨V, hV, hmono _ _ hminImpl (min_le_left _ _) hVdisj⟩
    · filter_upwards [ht] with y hy hyCImpl
      obtain ⟨V, hV, hVdisj⟩ := hy hyCImpl
      exact ⟨V, hV, hmono _ _ hminImpl (min_le_right _ _) hVdisj⟩
  · intro x hx
    obtain ⟨η, hη, V₀, locInl, hSubalgebraEqSubmodule⟩ := h x hx
    have logHeightLeFinrank := consMemO hG hC hF hφ locInl ((hO η).mem_nhds hSubalgebraEqSubmodule)
    refine ⟨interior {y | y ∈ C.pts → ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧ consSpace_4 C δ φ y V ∈ O η},
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 logHeightLeFinrank), η, hη, ?_⟩
    exact Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 subset_rfl) interior_subset

private lemma ptsMembership (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition)
    {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {O : ℝ → Set (ℝ × ℝ × ℝ × ℝ)}
    (hO : ∀ η, IsOpen (O η)) (hmono : ∀ η η', 0 < η' → η' ≤ η → O η ⊆ O η')
    (h : ∀ y ∈ C.pts, detIdentity y = 1 → ∃ η > 0, ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧ consSpace_4 C δ φ y V ∈ O η) :
    ∃ η > 0, ∀ y ∈ C.pts, ∃ V, C.OrthonormalCondition y (Fin.cons y V) ∧ consSpace_4 C δ φ y V ∈ O η := by
  obtain ⟨η, hη, logHeightLeFinrank⟩ := ptsMembership_2 hG hC hF hφ (hC N n C.toCone).1
    hO hmono (fun y hy => h y hy.1 hy.2)
  refine ⟨η, hη, fun y hy => ?_⟩
  have hpos := arithmeticPos_2 hy.1
  set r : ℝ := Real.sqrt (detIdentity y)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have hcyImpl : c • y ∈ C.pts := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have hnorm : detIdentity (c • y) = 1 := by
    rw [normIdentity_3]
    have : ‖c‖ = r⁻¹ := by simp [c, abs_of_pos hr]
    rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  obtain ⟨V, hV, hVdisj⟩ := logHeightLeFinrank.self_of_nhdsSet (c • y) ⟨hcyImpl, hnorm⟩ hcyImpl
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hyyImpl : c⁻¹ • c • y = y := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨c⁻¹ • V, ?_, ?_⟩
  · have := consInProof_14 hG hC hc' hV
    rwa [hyyImpl] at this
  · have := consSpaceIdentity hG hF hφ hcyImpl V hc' (δ := δ)
    rw [hyyImpl] at this
    rwa [this]

private lemma fderivGt_3 (C : ConeSpaceToConeEqnData N n) (δ a : ℝ) (y V : Space N) :
    C.natDegreeIdentity δ (fun _ => a) y V = C.natDegreeIdentity δ (fun _ => 0) y V := by
  simp [ConeSpaceToConeEqnData.natDegreeIdentity, fderivInProof]

private lemma spaceGt_3 (a : ℝ) : ContDiffOnCondition (fun _ : Space N => a) :=
  ⟨contDiffOn_const, fun _ _ _ => rfl⟩

private lemma ptsConditionGtA (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n}
    (δ : ℝ) (hn : 0 < n) : ∃ a : ℝ, C.PtsCondition_2 δ fun _ => a := by
  obtain ⟨m, hm, hallImpl⟩ := ptsMembership hG hC hF (C := C) (δ := δ) (spaceGt_3 0)
    (O := fun η => {x | x.1 < n ∧ η < x.2.2.1})
    (fun η => by
      have h1 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | x.1 < n} := isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : ℝ × ℝ × ℝ × ℝ | η < x.2.2.1} := isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2)
    (fun η η' _ hle x hx => ⟨hx.1, lt_of_le_of_lt hle hx.2⟩) (fun y hy _ => by
      obtain ⟨V, hV, hsum⟩ := consLtN hG hC hF (δ := δ) hn hy
      have transvectionInProof_6 : 0 < cardEqT (Fin.cons y V : Fin (n + 1) → Space N) :=
        ((hG N (n + 1)).1 _).2.1.2 hV.2.2
      have infinitePlaceInProof_41 : 0 < (consSpace_4 C δ (fun _ => 0) y V).2.2.1 :=
        div_pos transvectionInProof_6 (pow_pos (arithmeticPos_2 hy.1) _)
      exact ⟨_, half_pos infinitePlaceInProof_41, V, hV, hsum, half_lt_self infinitePlaceInProof_41⟩)
  refine ⟨-Real.log m, spaceGt_3 _, fun y hy => ?_⟩
  obtain ⟨V, hV, hsum, hlt⟩ := hallImpl y hy
  refine (consIff_2 hy).2 ⟨V, hV, ?_, ?_⟩
  · simpa [consSpace_4, fderivGt_3] using hsum
  · simpa [consSpace_4, Real.exp_log hm] using hlt

private lemma ptsCondition_2 (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n}
    {δ : ℝ} {φ : Space N → ℝ} (h : C.PtsCondition_2 δ φ) : ∀ᶠ δ' in 𝓝 δ, C.PtsCondition_2 δ' φ := by
  obtain ⟨η, hη, hallImpl⟩ := ptsMembership hG hC hF h.1 (isOpenExp n) (expInclusion n)
    (fun y hy _ => consMemExp hy (h.2 y hy))
  obtain ⟨b₀, hb₀⟩ := (hF N n C δ φ h.1).2.1
  obtain ⟨b₁, hb₁⟩ := (hF N n C (δ + 1) φ h.1).2.1
  have hlim : Tendsto (fun δ' => |δ' - δ| * (|b₀| + |b₁|)) (𝓝 δ) (𝓝 (|δ - δ| * (|b₀| + |b₁|))) :=
    ((continuous_id.sub continuous_const).abs.mul continuous_const).tendsto δ
  filter_upwards [hlim.eventually_lt_const (by simpa using hη)] with δ' hLe_2
  refine ⟨h.1, fun y hy => ?_⟩
  obtain ⟨V, hV, h1, h2⟩ := hallImpl y hy
  have hBallMembership_7 : ∀ j, 0 ≤ measurableEqCons y (V j) := fun j => ((hG N 0).2 y hy.1).2 (V j) |>.2.1
  have hj : ∀ j, C.natDegreeIdentity δ' φ y (V j) ≤ C.natDegreeIdentity δ φ y (V j) + η * measurableEqCons y (V j) := by
    intro j
    have e : C.natDegreeIdentity δ' φ y (V j) = C.natDegreeIdentity δ φ y (V j) +
        (δ' - δ) * (C.natDegreeIdentity (δ + 1) φ y (V j) - C.natDegreeIdentity δ φ y (V j)) := by
      simp only [ConeSpaceToConeEqnData.natDegreeIdentity]; ring
    have a₀ := ((hb₀ y hy).2 (V j)).1
    have a₁ := ((hb₁ y hy).2 (V j)).1
    have k₁ : (δ' - δ) * (C.natDegreeIdentity (δ + 1) φ y (V j) - C.natDegreeIdentity δ φ y (V j)) ≤
        |δ' - δ| * ((|b₀| + |b₁|) * measurableEqCons y (V j)) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (abs_sub _ _) ?_
      have := le_abs_self b₀
      have := le_abs_self b₁
      nlinarith [hBallMembership_7 j]
    have k₂ : |δ' - δ| * ((|b₀| + |b₁|) * measurableEqCons y (V j)) ≤ η * measurableEqCons y (V j) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hLe_2.le (hBallMembership_7 j)
    linarith
  have hsum : ∑ j, C.natDegreeIdentity δ' φ y (V j) ≤ ∑ j, C.natDegreeIdentity δ φ y (V j) + η * |∑ j, measurableEqCons y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hBallMembership_7 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  refine (consIff_2 hy).2 ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  exact lt_of_le_of_lt (Real.exp_le_exp.2 (by simp [consSpace_4]; linarith)) h2

private lemma expIffPts (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ}
    {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) {c : ℂ} (hc : c ≠ 0)
    (h : C.SpaceConsCondition δ φ y) : C.SpaceConsCondition δ φ (c • y) := by
  obtain ⟨V, hV, h1, h2⟩ := (consIff_2 hy).1 h
  have hcyImpl : c • y ∈ C.pts := ((hC N n C.toCone).2.2 y hy).1 c hc |>.1
  have e := consSpaceIdentity hG hF hφ hy V hc (δ := δ)
  refine (consIff_2 hcyImpl).2 ⟨c • V, consInProof_14 hG hC hc hV, ?_, ?_⟩ <;> rw [e] <;> assumption

private lemma existsPtsEqnCondition (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) (hF : SpaceContinuousOnCondition)
    {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ} (hφ : ContDiffOnCondition φ) {S : Set (Space N)}
    (hSC : S ⊆ C.pts) (hS : IsCompact S) (h : ∀ y ∈ S, C.SpaceConsCondition δ φ y) :
    ∃ η > 0, ∀ᶠ y in 𝓝ˢ S, y ∈ C.pts → ∀ ψ, φ y - η ≤ ψ y →
      (∀ V, C.EqnCondition y V → fderivInProof ψ y V ≤ fderivInProof φ y V + η * measurableEqCons y V) → C.SpaceConsCondition δ ψ y := by
  obtain ⟨η, hη, logHeightLeFinrank⟩ := ptsMembership_2 hG hC hF hφ hS (isOpenExp n)
    (expInclusion n) (fun y hy => consMemExp (hSC hy) (h y hy))
  refine ⟨η, hη, ?_⟩
  filter_upwards [logHeightLeFinrank] with y hy hyCImpl ψ hψ hBallMembership_4
  obtain ⟨V, hV, h1, h2⟩ := hy hyCImpl
  have hBallMembership_7 : ∀ j, 0 ≤ measurableEqCons y (V j) := fun j => ((hG N 0).2 y hyCImpl.1).2 (V j) |>.2.1
  have hj : ∀ j, C.natDegreeIdentity δ ψ y (V j) ≤ C.natDegreeIdentity δ φ y (V j) + η * measurableEqCons y (V j) := by
    intro j
    have := hBallMembership_4 (V j) (by simpa using hV.2.1 j.succ)
    simp only [ConeSpaceToConeEqnData.natDegreeIdentity]; linarith
  have hsum : ∑ j, C.natDegreeIdentity δ ψ y (V j) ≤ ∑ j, C.natDegreeIdentity δ φ y (V j) + η * |∑ j, measurableEqCons y (V j)| := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hBallMembership_7 j), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hj j
  have hpos : 0 < detIdentity y ^ (n + 1) := pow_pos (arithmeticPos_2 hyCImpl.1) _
  refine ⟨V, hV, lt_of_le_of_lt hsum h1, ?_⟩
  have h2' : Real.exp (η - φ y) * detIdentity y ^ (n + 1) < cardEqT (Fin.cons y V : Fin (n + 1) → Space N) := by
    have := h2; simp only [consSpace_4] at this; rwa [lt_div_iff₀ hpos] at this
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hpos.le) h2'

theorem ptsCondition : PtsConditionCondition := by
  intro hG hC hF N n C δ hn
  refine ⟨ptsConditionGtA hG hC hF δ hn, fun φ hφ => ptsCondition_2 hG hC hF hφ,
    fun φ hφ y hy => ⟨fun c hc h => expIffPts hG hC hF hφ hy hc h,
      fun V hV hneg => valuationBoundSwap hG hC hF hφ hy hV hneg⟩,
    fun φ hφ S hSC hS h => existsPtsEqnCondition hG hC hF hφ hSC hS h⟩

end Arithmetic.Hyperbolic
