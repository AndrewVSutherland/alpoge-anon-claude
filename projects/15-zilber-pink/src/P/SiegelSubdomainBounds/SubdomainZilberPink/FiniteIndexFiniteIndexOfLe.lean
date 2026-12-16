import P.SiegelSubdomainBounds.SubdomainZilberPink.HImageDisjointAckConditionCondition
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.LieMvPolynomialCondition_3
open Matrix Complex SiegelModularVarieties
variable {g : ℕ}

def sumIffAeval (τ : Pt g) : ℝ := 1 + ((ofRealIdentity τ)ᵀ * ofRealIdentity τ).trace
lemma oneLeTrace {n : Type} [Fintype n] (Y : Matrix n n ℝ) : 1 ≤ 1 + (Yᵀ * Y).trace ∧ ∀ i j, |Y i j| ≤ 1 + (Yᵀ * Y).trace := by
  have e : (Yᵀ * Y).trace = ∑ j, ∑ i, Y i j * Y i j := rfl
  have p : ∀ j, 0 ≤ ∑ i, Y i j * Y i j := fun j => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨by rw [e]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => p j], fun i j => ?_⟩
  have h1 := Finset.single_le_sum (f := fun i => Y i j * Y i j) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h2 := Finset.single_le_sum (f := fun j => ∑ i, Y i j * Y i j) (fun j _ => p j) (Finset.mem_univ j)
  rw [e]
  have := abs_mul_abs_self (Y i j)
  nlinarith [abs_nonneg (Y i j), sq_nonneg (|Y i j| - 1)]
lemma mulBoundInProof_356 (u : Matrix (Fin g) (Fin g) ℝ) {t : ℝ} (h : ∀ i j, |u i j| ≤ t) (m : Fin g → ℝ) :
    m ⬝ᵥ u *ᵥ m ≤ g * t * (m ⬝ᵥ m) := by
  have : m ⬝ᵥ u *ᵥ m ≤ ∑ i, ∑ j, (t / 2 * (m i * m i) + t / 2 * (m j * m j)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    obtain ⟨a, b⟩ := abs_le.1 (h i j)
    nlinarith [mul_nonneg (sub_nonneg.2 b) (sq_nonneg (m i + m j)),
      mul_nonneg (by linarith : 0 ≤ t + u i j) (sq_nonneg (m i - m j))]
  refine this.trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, dotProduct]
  ring
lemma addBound_493 {x y : Matrix (Fin g) (Fin g) ℝ} (mvPolynomialBound_2 : xᵀ = x) (subIsSymm : yᵀ = y) (pyImpl : y.PosDef) {t : ℝ} (t1 : 1 ≤ t)
    (h1 : ∀ i j, |(x * y⁻¹) i j| ≤ t) (h2 : ∀ i j, |(y + x * y⁻¹ * x) i j| ≤ t) (h3 : ∀ i j, |y⁻¹ i j| ≤ t) :
    (∀ i j, |y i j| ≤ t ∧ |x i j| ≤ g * (t * t)) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ (g + 1) * (t * t) * (m ⬝ᵥ y *ᵥ m) := by
  have u := (isUnit_iff_isUnit_det _).1 pyImpl.isUnit
  have q : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ y *ᵥ m := fun m => by simpa using pyImpl.posSemidef.dotProduct_mulVec_nonneg m
  have q' : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ y⁻¹ *ᵥ m := fun m => by simpa using pyImpl.inv.posSemidef.dotProduct_mulVec_nonneg m
  have d : ∀ i, y i i ≤ t := fun i => by
    have a := q' (x *ᵥ Pi.single i 1)
    rw [← vecMul_transpose x, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec, mvPolynomialBound_2,
      single_one_dotProduct, mulVec_single_one] at a
    have b := (abs_le.1 (h2 i i)).2
    rw [Matrix.add_apply] at b
    exact le_trans (le_add_of_nonneg_right a) b
  have o : ∀ i j, |y i j| ≤ t := fun i j => by
    have s : y j i = y i j := congrFun (congrFun subIsSymm i) j
    have a := q (Pi.single i 1 + Pi.single j 1)
    have b := q (Pi.single i 1 - Pi.single j 1)
    simp only [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      single_one_dotProduct, mulVec_single_one, col_apply, Pi.add_apply, Pi.sub_apply] at a b
    exact abs_le.2 ⟨by linarith [d i, d j], by linarith [d i, d j]⟩
  refine ⟨fun i j => ⟨o i j, ?_⟩, fun m => ?_⟩
  · rw [← nonsing_inv_mul_cancel_right y x u, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (t * t) fun k _ => ?_).trans (by simp))
    rw [abs_mul]; exact mul_le_mul (h1 i k) (o k j) (abs_nonneg _) (by linarith)
  · obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (g + 1) * (t * t) := ⟨_, rfl⟩
    have g0Impl : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have hMulIdentity_454 : t ≤ t * t := by nlinarith
    have K1 : g * t ≤ K := by rw [hK]; nlinarith
    have K0 : 0 < K := by rw [hK]; positivity
    have e : y *ᵥ y⁻¹ *ᵥ m = m := by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    have e' : (y⁻¹ *ᵥ m) ⬝ᵥ y *ᵥ m = m ⬝ᵥ m := by rw [dotProduct_mulVec, ← mulVec_transpose, subIsSymm, e]
    have a := q (K • m - y⁻¹ *ᵥ m)
    rw [mulVec_sub, e, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, e', dotProduct_comm (y⁻¹ *ᵥ m) m] at a
    have b := mulBoundInProof_356 _ h3 m
    have c : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    simp only [smul_eq_mul] at a
    rw [← hK]
    refine le_of_mul_le_mul_left ?_ K0
    nlinarith [mul_le_mul_of_nonneg_right K1 c]

def LtPowSelfCondition (F : Pt g → ℝ) : Prop := ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ τ ∈ pNeEval g, |F τ| ≤ C * sumIffAeval τ ^ n
lemma oneBound_139 (τ : Pt g) : 1 ≤ sumIffAeval τ := (oneLeTrace _).1
lemma LtPowSelfCondition.mul {F F' : Pt g → ℝ} (h : LtPowSelfCondition F) (h' : LtPowSelfCondition F') : LtPowSelfCondition fun τ => F τ * F' τ := by
  obtain ⟨C, n, c, h⟩ := h
  obtain ⟨C', n', c', h'⟩ := h'
  refine ⟨C * C', n + n', mul_nonneg c c', fun τ m => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h τ m) (h' τ m) (abs_nonneg _) ((abs_nonneg _).trans (h τ m))
lemma LtPowSelfCondition.pow {F : Pt g → ℝ} (h : LtPowSelfCondition F) (k : ℕ) : LtPowSelfCondition fun τ => F τ ^ k := by
  induction k with
  | zero => exact ⟨1, 0, zero_le_one, fun τ _ => by simp⟩
  | succ k ih => simpa only [pow_succ] using ih.mul h
lemma logHeightLeFinrank_2 {τ : Pt g} (h : τ ∈ pNeEval g) : (∀ i j, |(τ.map im) i j| ≤ sumIffAeval τ ∧ |(τ.map re) i j| ≤ g * (sumIffAeval τ * sumIffAeval τ)) ∧
    ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ (g + 1) * (sumIffAeval τ * sumIffAeval τ) * (m ⬝ᵥ τ.map im *ᵥ m) :=
  addBound_493 (h.1.map _) (h.1.map _) h.2 (oneBound_139 τ) (fun i j => (oneLeTrace (ofRealIdentity τ)).2 (.inl i) (.inl j))
    (fun i j => (abs_neg _).symm.trans_le ((oneLeTrace (ofRealIdentity τ)).2 (.inl i) (.inr j)))
    fun i j => (oneLeTrace (ofRealIdentity τ)).2 (.inr i) (.inl j)
lemma detGt_7 : LtPowSelfCondition fun τ : Pt g => (τ.map im).det := ⟨g.factorial, g, Nat.cast_nonneg _, fun τ h => by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := τ.map im) fun i j => ((logHeightLeFinrank_2 h).1 i j).1
  simpa using this⟩
lemma normGt_4 (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (m0 : SequenceOfBlowupsCondition.SubmoduleSymCondition) (y : idealMvPowerSeries_2 g → ℚ) : LtPowSelfCondition fun τ => ‖polynomialMvPolynomial τ y‖ := by
  obtain ⟨-, C, n, h⟩ := (m0 g y).1
  refine ⟨|C| * (g + 1) ^ n, 2 * n, by positivity, fun τ m => ?_⟩
  have e := (j2Impl g).1 τ m
  have t := oneBound_139 τ
  have g0Impl : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have t2 : sumIffAeval τ ≤ sumIffAeval τ * sumIffAeval τ := by nlinarith
  have := h (SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg τ) (by change SequenceOfBlowupsCondition.sym (SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg τ) ∈ pNeEval g; rwa [e]) ((g + 1) * (sumIffAeval τ * sumIffAeval τ)) (by nlinarith)
    ⟨fun p => by
      obtain ⟨a, b⟩ := (logHeightLeFinrank_2 m).1 p.1.1 p.1.2
      refine (norm_le_abs_re_add_abs_im _).trans ((add_le_add b (a.trans t2)).trans (le_of_eq (by ring))),
    by rw [e]; exact (logHeightLeFinrank_2 m).2⟩
  beta_reduce at this
  rw [e] at this
  rw [abs_norm, mul_assoc, pow_mul, ← mul_pow, sq]
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
lemma mvPolynomialGt_48 (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (m0 : SequenceOfBlowupsCondition.SubmoduleSymCondition) (M : ℕ) (P : MvPolynomial (toLexInProof g M) ℂ) :
    LtPowSelfCondition fun τ => ‖MvPolynomial.eval (spanBound M τ) P‖ := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun τ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C, n, c, h⟩ := hp
    obtain ⟨C', n', c', h'⟩ := hq
    refine ⟨C + C', n + n', add_nonneg c c', fun τ m => ?_⟩
    have a := h τ m
    have b := h' τ m
    rw [abs_norm] at a b ⊢
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (a.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (oneBound_139 τ) (by omega)) c))
      (b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (oneBound_139 τ) (by omega)) c')))
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X, norm_mul]; exact hp.mul (normGt_4 j2Impl m0 _)

theorem matrixMatrix_4 (ac : SubringCoreConditionCondition) (l1 : coefficientNormImpl) (a2 : submoduleMatrix_4) (st : SubgroupOverCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (m0 : SequenceOfBlowupsCondition.SubmoduleSymCondition) : SubdomainZilberPink.LieMvPolynomialCondition_3 := by
  intro g 𝔥 G _ a j w G₀ M 𝒯 S
  have D := S.existsMvPolynomialIdeal
  obtain ⟨c1, c2, c3Impl, ofNatCond⟩ := ac g
  have z1Impl : matrixInProof_65 (1 : submoduleAddSubmonoid g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have am : ∀ δ δ' : submoduleAddSubmonoid g, ∀ τ ∈ pNeEval g, arithmeticActionImpl (δ * δ').1 τ = arithmeticActionImpl δ.1 (arithmeticActionImpl δ'.1 τ) ∧
      den (δ * δ').1 τ = den δ.1 (arithmeticActionImpl δ'.1 τ) * den δ'.1 τ := fun δ δ' τ h => by
    have := ((ofNatCond _ (c2 δ')).2.2 τ h).2.2.2 _ (c2 δ)
    rwa [show matrixInProof_65 δ * matrixInProof_65 δ' = matrixInProof_65 (δ * δ') from (Matrix.map_mul (f := Int.castRingHom ℝ)).symm, (c1 _ _).1, (c1 _ _).2,
      (c1 δ' τ).1, (c1 _ _).1, (c1 _ _).2, (c1 _ _).2] at this
  have a1 : ∀ τ : Pt g, arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := fun τ => by rw [← (c1 1 τ).1, z1Impl, c3Impl]
  have d1 : ∀ τ ∈ pNeEval g, (den (1 : submoduleAddSubmonoid g).1 τ).det = 1 := fun τ h => by
    have n := ((ofNatCond _ (c2 1)).2.2 τ h).2.2.1
    have e := congrArg det (am 1 1 τ h).2
    rw [mul_one, a1, det_mul] at e
    rw [(c1 1 τ).2] at n
    exact mul_left_cancel₀ (fun c => h.2.det_pos.ne' (by rw [← n, c]; simp)) (e.symm.trans (mul_one _).symm)
  have j1Impl : ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, j 1 τ = 1 := fun τ h => by
    have e := (((D.mul τ h).2 1).2 1).2
    rw [mul_one, (D.mul τ h).1] at e
    exact mul_left_cancel₀ (fun c => (pow_pos h.1.2.det_pos w).ne' (by rw [← D.aevalIdentity 1 τ h, c]; simp))
      (e.symm.trans (mul_one _).symm)
  let H : Subgroup (G × submoduleAddSubmonoid g) :=
    { carrier := {p | InlCondition 𝔥 a j w p.1 p.2}
      one_mem' := fun τ h => ⟨(D.mul τ h).1.trans (a1 τ).symm, (j1Impl τ h).trans (by
        rw [Prod.snd_one, d1 τ h.1, one_pow])⟩
      mul_mem' := fun {p q} hp hq τ h => by
        obtain ⟨m, e⟩ := (D.mul τ h).2 q.1
        rw [Prod.fst_mul, Prod.snd_mul, (e _).1, (e _).2, (hp _ m).1, (hp _ m).2, (hq τ h).1, (hq τ h).2,
          (am _ _ τ h.1).1, (am _ _ τ h.1).2, det_mul, mul_pow]
        exact ⟨rfl, rfl⟩
      inv_mem' := fun {p} hp τ h => by
        obtain ⟨m, e⟩ := (D.mul τ h).2 p.1⁻¹
        have e1 : a p.1 (a p.1⁻¹ τ) = τ := by rw [← (e _).1, mul_inv_cancel, (D.mul τ h).1]
        have e2 := (e p.1).2
        obtain ⟨e3Impl, e4⟩ := am p.2⁻¹ p.2 _ m.1
        rw [mul_inv_cancel, j1Impl τ h, (hp _ m).2] at e2
        rw [inv_mul_cancel, ← (hp _ m).1, e1] at e3Impl e4
        have e5 := congrArg (fun X => det X ^ w) e4
        simp only [d1 _ m.1, det_mul, mul_pow, one_pow] at e5
        rw [Prod.fst_inv, Prod.snd_inv]
        exact ⟨(a1 _).symm.trans e3Impl, (left_inv_eq_right_inv e5.symm e2.symm).symm⟩ }
  let φ : H →* G := (MonoidHom.fst _ _).comp H.subtype
  let ψ : H →* submoduleAddSubmonoid g := (MonoidHom.snd _ _).comp H.subtype
  have := (a2 g M 𝒯 S.maxIdentity).2.2.1
  have := S.fin
  have f1 : φ.range.FiniteIndex := Subgroup.finiteIndex_of_le (H := G₀) fun γ h =>
    (S.rep γ h).elim fun δ r => ⟨⟨(γ, δ), r⟩, rfl⟩
  have f2 : ((adjoinLeSubmodule g M).comap ψ).FiniteIndex := ⟨by
    rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero (H := (adjoinLeSubmodule g M).subgroupOf ψ.range)⟩
  have f3Impl : ((adjoinLeSubmodule g M).comap ψ ⊔ φ.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  obtain ⟨e, e0, -, st⟩ := st g M 𝒯 S.maxIdentity
  refine ⟨((adjoinLeSubmodule g M).comap ψ).map φ, ⟨by rw [Subgroup.index_map]; exact mul_ne_zero f3Impl.1 f1.1⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hp, fun τ h => (p.2 τ h).1⟩
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have F := st k P hP
    refine ⟨fun τ => (MvPolynomial.eval (spanBound M τ) P ^ (2 * e)) ^ w, ⟨e * k, (F.1.mono fun τ h => h.1).pow w, ?_, ?_⟩,
      fun τ _ => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ τ h
      have i := F.2 _ hp τ h.1
      have r1 : a (φ p) τ = arithmeticActionImpl (ψ p).1 τ := (p.2 τ h).1
      have r2 : j (φ p) τ = (den (ψ p).1 τ).det ^ w := (p.2 τ h).2
      beta_reduce at i ⊢
      rw [r1, r2, i]; ring
    · obtain ⟨C, n, -, hC⟩ := ((((mvPolynomialGt_48 j2Impl m0 M P).pow (2 * e)).pow w).pow 2).mul (detGt_7.pow (w * (e * k)))
      refine ⟨C, n, fun τ h Y c => ?_⟩
      rw [(((l1 g).1 τ h.1).2.2.2.2 Y).1 c, norm_pow, norm_pow]
      exact (le_abs_self _).trans (hC τ h.1)
    · beta_reduce
      rw [pow_eq_zero_iff D.pos.ne', pow_eq_zero_iff (by omega)]

end SubdomainZilberPink.LieMvPolynomialCondition_3
