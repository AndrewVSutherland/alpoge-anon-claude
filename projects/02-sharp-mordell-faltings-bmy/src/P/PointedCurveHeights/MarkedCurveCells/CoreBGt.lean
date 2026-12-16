import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open Cone CoversAndRothBounds GenusImpl Arithmetic.Hyperbolic

section Points
variable {K : Type} [Field K] [CharZero K]

private abbrev arithmeticGeneratorsCondition_2 {R : Subalgebra ℚ K} (φ : MvPolynomialAevalCondition R) : R →ₐ[ℚ] ℂ := φ

private def restrictImpl {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : MvPolynomialAevalCondition R') : R →+* ℂ :=
  ((arithmeticGeneratorsCondition_2 φ).comp (Subalgebra.inclusion hle)).toRingHom

private lemma pointEq {R : Subalgebra ℚ K} (φ : MvPolynomialAevalCondition R) {a : K} (h : a ∈ R) : φ.val a = arithmeticGeneratorsCondition_2 φ ⟨a, h⟩ := by
  simp only [MvPolynomialAevalCondition.val, h, ↓reduceDIte]

private lemma toNNRealIdentity_9 {R R' : Subalgebra ℚ K} (hle : R ≤ R') (φ : MvPolynomialAevalCondition R') (a : R) :
    restrictImpl hle φ a = φ.val (a : K) := by
  rw [pointEq φ (hle a.2)]
  rfl

private lemma valuationNeZero {R : Subalgebra ℚ K} (φ : MvPolynomialAevalCondition R) {a : K} (ha : a ≠ 0) (hR : a ∈ R) (hR' : a⁻¹ ∈ R) :
    φ.val a ≠ 0 := by
  intro h0
  have e : (⟨a, hR⟩ : R) * ⟨a⁻¹, hR'⟩ = 1 := Subtype.ext (mul_inv_cancel₀ ha)
  have := congrArg (arithmeticGeneratorsCondition_2 φ) e
  rw [map_mul, map_one, ← pointEq φ hR, h0, zero_mul] at this
  exact zero_ne_one this

private lemma mvPolynomialIdentity_17 {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ : MvPolynomialAevalCondition R) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      MvPolynomial.aeval (fun p => φ.val (x p)) r / MvPolynomial.aeval (fun p => φ.val (x p)) s := by
  let y : Fin N → R := fun p => ⟨x p, hx p⟩
  have hφ : (fun p => φ.val (x p)) = fun p => arithmeticGeneratorsCondition_2 φ (y p) := funext fun p => pointEq φ (hx p)
  have hvalImpl : ∀ t : MvPolynomial (Fin N) ℚ, MvPolynomial.aeval x t = (MvPolynomial.aeval y t : K) := fun t => by
    rw [show (MvPolynomial.aeval y t : K) = R.val (MvPolynomial.aeval y t) from rfl, MvPolynomial.comp_aeval_apply]
    rfl
  rw [hφ, ← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply, div_eq_mul_inv, div_eq_mul_inv]
  rw [hvalImpl s] at hs
  have hmem : (MvPolynomial.aeval x r) * (MvPolynomial.aeval x s)⁻¹ ∈ R := by
    rw [hvalImpl, hvalImpl]; exact R.mul_mem (MvPolynomial.aeval y r).2 hs
  rw [pointEq φ hmem]
  have e : (⟨_, hmem⟩ : R) = MvPolynomial.aeval y r * ⟨_, hs⟩ := Subtype.ext (by simp [hvalImpl])
  rw [e, map_mul]
  congr 1
  by_cases h0 : (MvPolynomial.aeval y s : K) = 0
  · have h1 : MvPolynomial.aeval y s = 0 := Subtype.ext h0
    have h2 : (⟨_, hs⟩ : R) = 0 := Subtype.ext (by simp [h0])
    rw [h2, h1, map_zero, inv_zero]
  · have e' : MvPolynomial.aeval y s * ⟨_, hs⟩ = 1 := Subtype.ext (by simp [h0])
    have := congrArg (arithmeticGeneratorsCondition_2 φ) e'
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_right this

private lemma mvPolynomialIdentity_214 {R : Subalgebra ℚ K} {N : ℕ} (x : Fin N → K) (hx : ∀ p, x p ∈ R)
    (r s : MvPolynomial (Fin N) ℚ) (hs : (MvPolynomial.aeval x s)⁻¹ ∈ R) (φ φ' : MvPolynomialAevalCondition R)
    (h : ∀ p, φ.val (x p) = φ'.val (x p)) :
    φ.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) =
      φ'.val (MvPolynomial.aeval x r / MvPolynomial.aeval x s) := by
  rw [mvPolynomialIdentity_17 x hx r s hs, mvPolynomialIdentity_17 x hx r s hs, funext h]

end Points

private lemma countableInProof_4 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (h : R.FG) : Countable R := by
  obtain ⟨G, rfl⟩ := h
  rw [Algebra.adjoin_eq_range]
  exact Set.Countable.to_subtype (Set.countable_range (MvPolynomial.aeval Subtype.val))

private lemma effectiveForm_12 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {β β' : X → ℝ} (h : U.EffectiveFormImpl β)
    (hle : U.Le β β') : U.EffectiveFormImpl β' := by
  obtain ⟨k, hk, f, ⟨t2SpaceInProof_4, hzeroImpl, C, hC⟩, hf⟩ := h
  obtain ⟨B, hB⟩ := hle
  refine ⟨k, hk, f, ⟨t2SpaceInProof_4, hzeroImpl, max C 0 * Real.exp (k * B), fun x hx => ?_⟩, hf⟩
  have h1 : ((k : ℝ) • β) x ≤ k * B + ((k : ℝ) • β') x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hB x hx, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (((k : ℝ) • β) x) := hC x hx
    _ ≤ max C 0 * Real.exp (((k : ℝ) • β) x) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (k * B + ((k : ℝ) • β') x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (le_max_right _ _)
    _ = max C 0 * Real.exp (k * B) * Real.exp (((k : ℝ) • β') x) := by rw [Real.exp_add, mul_assoc]

private lemma valuePos_15 {Q : System} (hQ : Q.ModelCondition) (c : ℕ) : 0 < Q.existsLogCard c :=
  Nat.mul_pos hQ.weights.1 (Nat.factorial_pos _)

private lemma isUnitGenus {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K) (g : ℕ) : IsUnit (small g : R) := by
  have h0 : (small g : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : K)⁻¹, ?_⟩, Subtype.ext ?_⟩
  · simpa using R.algebraMap_mem ((small g : ℚ)⁻¹)
  · simp [h0]


private lemma evalIdentityIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : CellData R g n) (ρ : R →+* R')
    (q : CardCarrier n) : (M.map ρ).evalIdentity_2 q = ρ (M.evalIdentity_2 q) := by
  rcases q with q | q <;> rfl

private lemma isForm_2 (bGt : IsAdmissibleSubsemiringDepCondition) {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} {M : CellData R g n}
    {S : Finset ℕ} (hg : 0 < g) (h : M.IsFormImpl S) (ρ : R →+* R') : (M.map ρ).IsFormImpl S := by
  refine ⟨⟨BaseChange.isAdmissibleInProof_2 ρ h.1.1, fun j w hw => ?_, BaseChange.singleIdentityMapOne ρ h.1.2.2.1, h.1.2.2.2⟩,
    ((bGt R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩
  show ρ (M.c j w) = 0
  rw [h.1.2.1 j w hw, map_zero]

private lemma isFormIdentity (bGt : IsAdmissibleSubsemiringDepCondition) (table : MatrixAddRightEmbeddingData) {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → CardCarrier n}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : DenMinpolyCondition g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    (x : Fin Q.N → K) (hx : Q.IsPointInProof x) (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (hx' : ∀ p, (x' p : K) = x p) :
    ∃ M : CellData R g n, M.IsFormImpl S₀ ∧ M.evalIdentity_2 ∘ co = x' := by
  obtain ⟨M, hM, hAevalEqZero⟩ := (hD.point K x).1 hx.1
  have hu : IsUnit (small g : R.toSubring) := by
    obtain ⟨⟨a, b, hab, hba⟩, ha⟩ := isUnitGenus R g
    exact ⟨⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, Subtype.ext (congrArg Subtype.val hab),
      Subtype.ext (congrArg Subtype.val hba)⟩, Subtype.ext (congrArg Subtype.val ha)⟩
  obtain ⟨M₀, hOneBound_23, hmapImpl⟩ := ((table g n S₀ Q co cell hg hD K).1 M hM).2.1 R.toSubring hu
    fun p => by rw [show M.evalIdentity_2 (co p) = (M.evalIdentity_2 ∘ co) p from rfl, hAevalEqZero, ← hx' p]; exact (x' p).2
  let e : R.toSubring →+* R :=
    { toFun := fun a => ⟨a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  refine ⟨M₀.map e, ?_, funext fun p => Subtype.ext ?_⟩
  · exact isForm_2 bGt hg hOneBound_23 e
  · have := congrArg (fun E : CellData K g n => E.evalIdentity_2 (co p)) hmapImpl
    simp only [evalIdentityIdentity_4] at this
    rw [show M.evalIdentity_2 (co p) = (M.evalIdentity_2 ∘ co) p from rfl, hAevalEqZero, ← hx' p] at this
    rw [Function.comp_apply, evalIdentityIdentity_4]
    exact this

section DerivationModelCondition
variable {K : Type} [Field K] [CharZero K] {n : ℕ} {R : Subalgebra ℚ K} {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n} {ξ : Fin n → K}
  {D : Fin n → Derivation ℚ K K}

private lemma arithmeticPos_2 (φ : MvPolynomialAevalCondition R) {len : ℕ} (v : Fin len → K) (hvImpl : ∀ l, v l ∈ R ∧ (v l)⁻¹ ∈ R)
    (hNeInProof : ∃ l, v l ≠ 0) : 0 < detIdentity (φ.inlIdentity v) := by
  obtain ⟨l, hl⟩ := hNeInProof
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨l, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (valuationNeZero φ hl (hvImpl l).1 (hvImpl l).2)) 2⟩

private lemma lenArithmeticPos (hU : DerivationDimKerIsClopenFormallyData U ξ D) (P : FilterCondition_2 K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hNeInProof : ∀ i, ∃ l, P.w i l ≠ 0) (i : Fin 5) : U.LinearIndependentCondition (P.vEqAlgebraicIndependent i) :=
  ⟨P.len, fun l => MvPolynomialAevalCondition.val (P.w i l), fun l => hU.detIdentityZeroLeOne _ (hw i l).1,
    fun φ _ => ⟨arithmeticPos_2 φ (P.w i) (hw i) (hNeInProof i), rfl⟩⟩

private lemma aevalIdentity_223 (hU : DerivationDimKerIsClopenFormallyData U ξ D) (P : FilterCondition_2 K) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hNeInProof : ∀ i, ∃ l, P.w i l ≠ 0) (hdom : ∀ l, DominatesImpl ℚ (P.w 2) (P.w 3 l)) : U.Le 0 P.θ := by
  choose B hB using fun l => hU.normLeEval (Fin P.len) (P.w 2) (P.w 3 l) (fun j => (hw 2 j).1) (hw 3 l).1 (hdom l)
  refine ⟨|Real.log (∑ l, B l)|, fun φ _ => ?_⟩
  have h2 := arithmeticPos_2 φ (P.w 2) (hw 2) (hNeInProof 2)
  have h3 := arithmeticPos_2 φ (P.w 3) (hw 3) (hNeInProof 3)
  have hle : detIdentity (φ.inlIdentity (P.w 3)) ≤ (∑ l, B l) * detIdentity (φ.inlIdentity (P.w 2)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hB l φ
  have hS : 0 < ∑ l, B l := pos_of_mul_pos_left (h3.trans_le hle) h2.le
  have := Real.log_le_log h3 hle
  rw [Real.log_mul hS.ne' h2.ne'] at this
  simp only [Pi.zero_apply, FilterCondition_2.θ, Pi.sub_apply, FilterCondition_2.vEqAlgebraicIndependent]
  linarith [le_abs_self (Real.log (∑ l, B l))]

end DerivationModelCondition

private lemma valueEqZero_2 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : MvPolynomialAevalCondition R) : φ.val (0 : K) = 0 := by
  unfold MvPolynomialAevalCondition.val
  split_ifs
  · exact map_zero (arithmeticGeneratorsCondition_2 φ)
  · rfl

private lemma valuationEqUnder {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} (φ : MvPolynomialAevalCondition R) {a : K} (ha : a ∈ R)
    (k : ℕ) : φ.val (a ^ k) = φ.val a ^ k := by
  simp only [MvPolynomialAevalCondition.val, ha, pow_mem ha k, ↓reduceDIte]
  exact map_pow (arithmeticGeneratorsCondition_2 φ) ⟨a, ha⟩ k

private lemma discrBase {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → CardCarrier n}
    {cell : Fin Q.r → Finset ℕ} (hD : DenMinpolyCondition g n S₀ Q co cell) {R : Type} [CommRing R] {M : CellData R g n}
    (hM : M.IsFormImpl S₀) (hu : IsUnit (small g : R)) {L : Type} [Field L] [IsAlgClosed L] (ρ : R →+* L)
    (hptImpl : Q.IsPointInProof (ρ ∘ M.evalIdentity_2 ∘ co)) : (M.map ρ).OrderDualCondition := by
  have hd := hD.discr R M Q.base hu hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
  refine (hd L ρ).1 ?_
  obtain ⟨l, hl⟩ := hptImpl.2
  refine ⟨l, ?_⟩
  have key : ρ (MvPolynomial.aeval (M.evalIdentity_2 ∘ co) (Q.δ Q.base l)) =
      MvPolynomial.aeval (ρ ∘ M.evalIdentity_2 ∘ co) (Q.δ Q.base l) :=
    congrArg (fun F => F (Q.δ Q.base l)) (MvPolynomial.comp_aeval (R := ℤ) (f := M.evalIdentity_2 ∘ co) ρ.toIntAlgHom)
  rw [key]
  exact hl

private lemma logBound_266 {g n : ℕ} {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → CardCarrier n}
    {cell : Fin Q.r → Finset ℕ} (hD : DenMinpolyCondition g n S₀ Q co cell) {K : Type} [Field K] [CharZero K]
    {R R' : Subalgebra ℚ K} (hle : R ≤ R') (M : CellData R g n) (x : Fin Q.N → K)
    (hC : ∀ p, (M.evalIdentity_2 (co p) : K) = x p) {len : ℕ} (v : Fin len → K)
    (hvImpl : insert 0 (Set.range v) = insert 0 (Set.range (Q.pow x)))
    (aevalPderiv_4 : ∀ l, v l ∈ R' ∧ (v l)⁻¹ ∈ R') (hNeInProof : ∃ l, v l ≠ 0) :
    ∃ B, ∀ φ : MvPolynomialAevalCondition R', Real.log (detIdentity (φ.inlIdentity v)) ≤ Real.log (M.map (restrictImpl hle φ)).eNNRealLeMetric + B := by
  classical
  refine ⟨Real.log len, fun φ => ?_⟩
  have hnn : ∀ q ∈ (rangeIccInProof g n).filter (fun q => 0 < q.expBound),
      0 ≤ ‖(M.map (restrictImpl hle φ)).evalIdentity_2 q‖ ^ (2 * (small g / q.expBound.toNat)) := fun _ _ => by positivity
  have htermImpl : ∀ l, ‖φ.val (v l)‖ ^ 2 ≤ (M.map (restrictImpl hle φ)).eNNRealLeMetric := by
    intro l
    by_cases h0 : v l = 0
    · rw [h0, valueEqZero_2, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    have hmem : v l ∈ insert 0 (Set.range (Q.pow x)) := hvImpl ▸ Set.mem_insert_of_mem _ ⟨l, rfl⟩
    rcases hmem with h | ⟨p, hp⟩
    · exact absurd h h0
    have hwt : 0 < Q.wt p := by
      by_contra hw
      apply h0
      simp only [← hp, System.pow, hw, ↓reduceIte]
    have hq : co p ∈ (rangeIccInProof g n).filter (fun q => 0 < q.expBound) := by
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · have : co p ∈ (rangeIccInProof g n : Set (CardCarrier n)) := hD.box.1 ▸ Set.mem_range_self p
        exact this
      · rw [← hD.box.2.1 p]; exact hwt
    have hc : (M.map (restrictImpl hle φ)).evalIdentity_2 (co p) = φ.val (x p) := by
      rw [evalIdentityIdentity_4, ← hC p, ← toNNRealIdentity_9 hle]
    have hxR : x p ∈ R' := hC p ▸ hle (M.evalIdentity_2 (co p)).2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hq)
    simp only [hc, ← hp, System.pow, hwt, ↓reduceIte]
    rw [valuationEqUnder φ hxR, norm_pow, ← pow_mul, ← hD.box.2.1 p, hD.addLtCard.1, mul_comm]
  obtain ⟨l₀, hl₀⟩ := hNeInProof
  have hpos : 0 < ‖φ.val (v l₀)‖ ^ 2 := by
    have := valuationNeZero φ hl₀ (aevalPderiv_4 l₀).1 (aevalPderiv_4 l₀).2
    positivity
  have hContDiffEqContDiffId : detIdentity (φ.inlIdentity v) = ∑ l, ‖φ.val (v l)‖ ^ 2 := rfl
  have hle1 : ‖φ.val (v l₀)‖ ^ 2 ≤ detIdentity (φ.inlIdentity v) := by
    rw [hContDiffEqContDiffId]
    exact Finset.single_le_sum (f := fun l => ‖φ.val (v l)‖ ^ 2) (fun l _ => by positivity)
      (Finset.mem_univ l₀)
  have hle2 : detIdentity (φ.inlIdentity v) ≤ len * (M.map (restrictImpl hle φ)).eNNRealLeMetric := by
    rw [hContDiffEqContDiffId]
    calc ∑ l, ‖φ.val (v l)‖ ^ 2 ≤ ∑ _l : Fin len, (M.map (restrictImpl hle φ)).eNNRealLeMetric :=
          Finset.sum_le_sum fun l _ => htermImpl l
      _ = len * (M.map (restrictImpl hle φ)).eNNRealLeMetric := by simp
  have hM : 0 < (M.map (restrictImpl hle φ)).eNNRealLeMetric := lt_of_lt_of_le hpos (htermImpl l₀)
  have hlen : (0 : ℝ) < len := Nat.cast_pos.2 (Fin.pos l₀)
  rw [add_comm, ← Real.log_mul hlen.ne' hM.ne']
  exact Real.log_le_log (lt_of_lt_of_le hpos hle1) hle2

theorem coreBGt : ArithmeticGeneratorsCondition_3 := by
  intro coreInProof_3 bGt table coreBGt_3 zXConditionY existsSubalgebraDistCondition towerImpl valuationIdentityEqAlgebraMap_2 g n S₀ Q co cell hg hD K L _ _ _ _ c x hx
    hgen hsplit hc
  have hQ : Q.ModelCondition := coreBGt_3 g n S₀ Q co cell hg hD
  obtain ⟨R, x', len, w, succAboveInProof_3, hx', hLenHx, hOneBound_37⟩ := zXConditionY Q K L c x hQ hx hsplit hc
  obtain ⟨M, hMf, hBGtTable⟩ := isFormIdentity bGt table hg hD x hx R x' hx'
  have hm := valuePos_15 hQ c
  let P : FilterCondition_2 K := ⟨len, fun i l => (w i l : K), Q.existsLogCard c⟩
  have hRK := hLenHx K R.val.toRingHom
  have hNeInProof : ∀ i, ∃ l, P.w i l ≠ 0 := fun i => by
    obtain ⟨l, hl⟩ := hRK.2.1 i
    exact ⟨l, hl⟩
  have hdom : ∀ l, DominatesImpl ℚ (P.w 2) (P.w 3 l) := fun l O _ => (hRK.2.2 O).1 l
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hcomp : (((algebraMap K L).comp R.val.toRingHom) ∘ x') = algebraMap K L ∘ x := by
    funext p; simp [hx']
  refine ⟨P, dvd_rfl, ?_, hOneBound_37, fun O _ => ?_⟩
  swap
  · have injectiveAlgebraMap_25 := ((hLenHx L ((algebraMap K L).comp R.val.toRingHom)).2.2 O).2 (hcomp ▸ hsplit)
    rw [hcomp] at injectiveAlgebraMap_25
    exact ⟨fun a ha => (injectiveAlgebraMap_25.1 a).1 ha, fun hg => injectiveAlgebraMap_25.2.1 hg⟩
  classical
  have hu := isUnitGenus R g
  have : Countable R := countableInProof_4 succAboveInProof_3
  have hEvalIdentityIdentity_10 : ProdCoeSortCondition_2 Q (M.evalIdentity_2 ∘ co) w (Q.existsLogCard c) := hBGtTable ▸ hLenHx
  have hsmooth : M.SmoothImpl := fun L _ _ ρ hρ => by
    have : CharZero L := charZero_of_injective_ringHom hρ
    exact (discrBase hD hMf hu ρ (hEvalIdentityIdentity_10 L ρ).1).1
  have hinj : Function.Injective M.val := by
    let ρ : R →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp R.val.toRingHom
    have hA := (discrBase hD hMf hu ρ (hEvalIdentityIdentity_10 _ ρ).1).2
    exact fun i j hij => hA (congrArg (fun v => ρ ∘ v) hij)
  obtain ⟨h, listHeightLog, htow⟩ := towerImpl g n R M hg hMf.2 hsmooth hinj
  obtain ⟨G, hG⟩ := succAboveInProof_3
  refine ⟨hm, hNeInProof, hdom, fun k ξ => ?_⟩
  have hξ : ∀ i, ∃ r s : MvPolynomial (Fin Q.N) ℚ,
      ξ i = MvPolynomial.aeval x r / MvPolynomial.aeval x s := fun i =>
    (IntermediateField.mem_adjoin_range_iff ℚ x (ξ i)).1 (show ξ i ∈ V.EffectiveForm.gen x from hgen ▸ IntermediateField.mem_top)
  choose r s hrs using hξ
  refine ⟨G ∪ insert (h : K)⁻¹ (Finset.univ.image fun i => (MvPolynomial.aeval x (s i))⁻¹),
    fun D R' U hU _ hTR hLogLeR => ?_⟩
  have hle : R ≤ R' := hG ▸ Algebra.adjoin_le fun a ha => hTR a (Finset.mem_union_left _ (Finset.mem_coe.1 ha))
  have hvalImpl : ∀ a : R, (fun φ => restrictImpl hle φ a) = MvPolynomialAevalCondition.val (a : K) :=
    fun a => funext fun φ => toNNRealIdentity_9 hle φ a
  have hmodImpl : ∀ a : R, U.MvPolynomialEvalCondition_3 fun φ => restrictImpl hle φ a := fun a => by
    rw [hvalImpl]; exact hU.detIdentityZeroLeOne _ (hle a.2)
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).1 ⟨G, hG⟩
  have hCellIdentity_4 := existsSubalgebraDistCondition g n S₀ Q co cell hg hD R M len (Q.existsLogCard c) k w (MvPolynomialAevalCondition R') U (restrictImpl hle) hMf hm
    hEvalIdentityIdentity_10 hU.dimKer.1 hmodImpl
  have hwt : ∀ i, expBound (restrictImpl hle) (w i) = P.vEqAlgebraicIndependent i := fun i => funext fun φ => by
    simp only [expBound, FilterCondition_2.vEqAlgebraicIndependent, toNNRealIdentity_9]
    rfl
  have hψ : ((Q.existsLogCard c : ℝ)⁻¹ • (expBound (restrictImpl hle) (w 0) - expBound (restrictImpl hle) (w 1))) = P.ψ := by
    rw [hwt, hwt]; rfl
  have hθ : expBound (restrictImpl hle) (w 2) - expBound (restrictImpl hle) (w 3) = P.θ := by
    rw [hwt, hwt]; rfl
  rw [hψ, hθ] at hCellIdentity_4
  have hcont : ∀ a : R, Continuous fun φ => restrictImpl hle φ a := fun a => by
    rw [hvalImpl]
    exact (continuous_apply (a : K)).comp (continuous_induced_dom (f := fun (φ : MvPolynomialAevalCondition R') (s : K) => φ.val s))
  have hh : ∀ φ, restrictImpl hle φ h ≠ 0 := fun φ => by
    rw [toNNRealIdentity_9]
    exact valuationNeZero φ (fun h' => listHeightLog (Subtype.ext h')) (hle h.2) (hTR _ (by simp))
  obtain ⟨A, matrixZMod_46, hdetImpl⟩ := htow k (MvPolynomialAevalCondition R') U (restrictImpl hle) P.ψ P.θ hcont hh hU.dimKer hmodImpl hCellIdentity_4
  have hLen_2 : ∀ i l, P.w i l ∈ R' ∧ (P.w i l)⁻¹ ∈ R' := hLogLeR
  have transcendentalAlgebraMap_9 := lenArithmeticPos hU P hLen_2 hNeInProof
  have hSubmoduleIdentity_55 : U.ContinuousOnClosedBallCondition P.ψ := Submodule.smul_mem _ _
    (Submodule.sub_mem _ (Submodule.subset_span (transcendentalAlgebraMap_9 0)) (Submodule.subset_span (transcendentalAlgebraMap_9 1)))
  have hLen_7 : U.ContinuousOnClosedBallCondition P.θ :=
    Submodule.sub_mem _ (Submodule.subset_span (transcendentalAlgebraMap_9 2)) (Submodule.subset_span (transcendentalAlgebraMap_9 3))
  have hform : ∀ φ, (M.map (restrictImpl hle φ)).IsFormImpl S₀ ∧ IsIntegrallyClosed (M.map (restrictImpl hle φ)).ring :=
    fun φ => ⟨isForm_2 bGt hg hMf _, (discrBase hD hMf hu _ (hEvalIdentityIdentity_10 ℂ (restrictImpl hle φ)).1).1⟩
  have hcoefImpl : ∀ q, U.MvPolynomialEvalCondition_3 fun φ => (M.map (restrictImpl hle φ)).evalIdentity_2 q := fun q => by
    simp only [evalIdentityIdentity_4]; exact hmodImpl (M.evalIdentity_2 q)
  refine ⟨⟨A, matrixZMod_46, hdetImpl⟩, ?_, ?_⟩
  · intro Y _ V ι hV hAlgebraMapEqAeval_4 hCardIdentity_59 lenInProof_16 coneInProof_52
    have hb := coreInProof_3.bounded k (MvPolynomialAevalCondition R') Y U V ι A P.ψ P.θ hU.dimKer.1 hV.1 hAlgebraMapEqAeval_4 hCardIdentity_59 lenInProof_16 hSubmoduleIdentity_55 hLen_7
      (aevalIdentity_223 hU P hLen_2 hNeInProof hdom) matrixZMod_46 hdetImpl coneInProof_52
    have lmulCharpoly_4 := (coreInProof_3.iooNeHasDerivAt k (MvPolynomialAevalCondition R') U hU.dimKer.1).2 1 Y V ι hV.1 hAlgebraMapEqAeval_4 hCardIdentity_59 lenInProof_16
    obtain ⟨E, hE⟩ := (valuationIdentityEqAlgebraMap_2 g n 1 S₀ Y V (fun y => M.map (restrictImpl hle (ι y))) (P.ψ ∘ ι) hg hV
      (lmulCharpoly_4.2.2.2 _ hSubmoduleIdentity_55) (fun q => lmulCharpoly_4.2.1 _ (hcoefImpl q)) (fun y _ => hform (ι y))
      (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, hordImpl, -⟩ := (hCellIdentity_4 (ι ∘ σ) (lmulCharpoly_4.1 σ hσ)).1
        exact ⟨N, e, C', hC', hordImpl⟩)).2 rfl hb.1 hb.2
    have hHxIdentity : ∀ p, x p ∈ R' := fun p => hx' p ▸ hle (x' p).2
    have hcoords : ∀ y ∈ V.Ω, ∀ p, (ι y).val (x p) = E.evalIdentity_2 (co p) := fun y hy p => by
      rw [← hE y hy, evalIdentityIdentity_4, toNNRealIdentity_9, ← hx' p, ← hBGtTable]; rfl
    by_cases hV0 : V.Ω.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hV0
      refine ⟨U.p (ι y₀), fun y hy => ?_⟩
      rw [hU.proj]
      funext i
      simp only [MvPolynomialAevalCondition.inlIdentity, hrs]
      exact mvPolynomialIdentity_214 x hHxIdentity (r i) (s i) (hTR _ (by simp)) _ _ fun p => by
        rw [hcoords y hy, hcoords y₀ hy₀]
    · exact ⟨0, fun y hy => (hV0 ⟨y, hy⟩).elim⟩
  · intro ε hε
    have hW := (valuationIdentityEqAlgebraMap_2 g n k S₀ (MvPolynomialAevalCondition R') U (fun φ => M.map (restrictImpl hle φ)) P.ψ hg hU.dimKer hSubmoduleIdentity_55 hcoefImpl
      (fun φ _ => hform φ) (fun σ hσ => by
        obtain ⟨N, e, C', hC', -, hordImpl, -⟩ := (hCellIdentity_4 σ hσ).1
        exact ⟨N, e, C', hC', hordImpl⟩)).1 ε hε
    obtain ⟨B, hB⟩ := logBound_266 hD hle M x (fun p => by rw [← hx' p, ← hBGtTable]; rfl) (P.w 4) hOneBound_37 (hLen_2 4)
      (hNeInProof 4)
    refine effectiveForm_12 hW ⟨B, fun φ _ => ?_⟩
    have := hB φ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hD.addLtCard.2, FilterCondition_2.vEqAlgebraicIndependent]
    push_cast
    linarith

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
