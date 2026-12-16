import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem dvdMulRightDvdMulLeftGt {P Q : ℕ → Prop} (p : PrimesPminLogPminData P) (q : PrimesPminLogPminData Q) : PrimesPminLogPminData fun M => P M ∧ Q M := by
  obtain ⟨a, ha, p⟩ := p
  obtain ⟨b, hb, q⟩ := q
  exact ⟨a * b, by positivity, fun M h d =>
    ⟨p M h ((dvd_mul_right a b).trans d), q M h ((dvd_mul_left b a).trans d)⟩⟩

theorem impInProof {P Q : ℕ → Prop} (p : PrimesPminLogPminData P) (h : ∀ M, 0 < M → P M → Q M) : PrimesPminLogPminData Q :=
  p.imp fun _ p => ⟨p.1, fun M a b => h M a (p.2 M a b)⟩

theorem addLePow_3 {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem powBoundInProof_68 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

theorem mulVecIdentity : NumberFieldDifferentiableOnCondition_2 := by
  intro impLieMem finrankPosTransLe evalMemMul lt ht g
  refine impInProof (dvdMulRightDvdMulLeftGt (evalMemMul g) (dvdMulRightDvdMulLeftGt (lt g) (ht g))) ?_
  rintro M hM ⟨⟨c₁, evalMemMul⟩, ⟨c₂, lt⟩, c₃, ht⟩
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ (τ : Pt g) k, subalgebraInProof M k τ → Module.finrank ℚ (subDep τ) < r →
      ∃ N, EncArrTopEncData τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := finrankPosTransLe.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun τ k hk hr => ?_⟩
      have e := (impLieMem g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, valuationIdentity_7, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := evalMemMul τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((powBoundInProof_68 (by positivity)
          (addLePow_3 p2 (addLePow_3 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((impLieMem g τ hk.1).2.2.2.2 𝔫 valuationIdentity_7 nm nn) nm n0 nd
        obtain ⟨N₁, c1, b1Impl⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (powBoundInProof_68 (by positivity) (addLePow_3 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast b1Impl).trans
          (powBoundInProof_68 (by positivity) (addLePow_3 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((powBoundInProof_68 (by positivity)
          (addLePow_3 p2 (addLePow_3 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (Module.finrank ℚ (matrixSymplecticGroup g ℚ) + 1)
  refine ⟨(8 * M ^ 2 + 2) ^ b, b, fun d τ hτ hd => ?_⟩
  obtain ⟨d0, k, hk, derivationMvPolynomial⟩ := finrankPosTransLe.1 g M d τ hM hτ hd
  obtain ⟨N, ⟨𝔥, a, D⟩, hN⟩ := key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (subDep τ).toSubmodule))
  refine ⟨𝔥, N, a.1, (impLieMem g τ hτ).2.1 𝔥 a, D, hN.trans ?_⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem mulEqOne_9 {g : ℕ} (γ : submoduleAddSubmonoid g) : derivationInProof γ⁻¹.1 * derivationInProof γ.1 = 1 :=
  ((Int.castRingHom ℚ).mapMatrix.map_mul _ _).symm.trans (by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, map_one])

theorem arithmeticActionIdentity_2 (l2Impl : TendstoFilterCondition) {g : ℕ} (γ : submoduleAddSubmonoid g) {τ : Pt g} (h : τ ∈ pNeEval g) : arithmeticActionImpl γ⁻¹.1 (arithmeticActionImpl γ.1 τ) = τ := by
  obtain ⟨l1, l2Impl, expLeNorm, logLeMul⟩ := l2Impl g
  rw [l1, l1, ← ((logLeMul _ (l2Impl γ).1).2 τ h).2.2 _ (l2Impl γ⁻¹).1, mulEqOne_9, (expLeNorm τ).1]

theorem powEqI {m : ℕ} (m0 : 0 < m) : ex (1 / (8 * ((4 * m : ℕ) : ℂ) ^ 2)) ^ (2 * (4 * m) ^ 2) = I := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast m0.ne'
  rw [ex, ← exp_nat_mul]
  convert exp_pi_div_two_mul_I using 2
  push_cast
  field_simp
  ring

theorem baseRed_2 : FullConditionSubmonoidCondition := by
  intro base red l2Impl addBound_3 dimInProof_2 jSquaredOneApply d2 d0 d3 e5 g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog impLieMem subDep_3 g
  obtain ⟨c, c0, red⟩ := red g
  refine impInProof (dvdMulRightDvdMulLeftGt (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨⟨m, rfl⟩, 𝒯, B⟩, g1⟩
  obtain ⟨C, decayLog⟩ := decayLog g _ c 𝒯 B c0
  obtain ⟨κ, subDep_3⟩ := subDep_3 g c c0
  obtain ⟨a, e5⟩ := e5 (idealMvPowerSeries_2 g)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|C| + (g + Fintype.card (idealMvPowerSeries_2 g))) (one_lt_two (α := ℝ))
  suffices h : ∀ (τ : Pt g) k η, MatrixIsSymmHermiteHermiteData c τ → subalgebraInProof (4 * m) k τ → DerivationMvPolynomialCondition (4 * m) k τ η → ∃ N, EncArrTopEncData τ N ∧
      (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ (((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ) by
    refine ⟨((1 + (1 + n + 1) + 1 + (n + 2) + 1 + 1 + 1) * a + 1 + 1) * κ, fun τ k η hk hh => ?_⟩
    obtain ⟨γ, hγ⟩ := red τ hk.1
    have t := (subgroupInProof_2 g γ τ).2 _ c 𝒯 k B hM hk
    obtain ⟨N, cN, hN⟩ := h _ k η hγ t.1 (t.2 η hh)
    exact ⟨N, arithmeticActionIdentity_2 l2Impl γ hk.1 ▸ (subgroupInProof_2 g γ⁻¹ _).1 N cN, hN⟩
  intro τ k η hr hk hh
  have hJImpl := decayLog τ k η hr hk hh
  obtain ⟨hValuePos_3, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (impLieMem g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (addBound_3 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (jSquaredOneApply g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := powEqI m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-ofRealIdentity τ) _ s s0).2.1 g (d2 g τ hk.1)) hI hValuePos_3 (fun c => by
    have : (s • intermediateFieldInProof_9 τ) (ThetaFunctions.mulMemOfReal c) = s * spanBound (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [spanBound, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [ThetaFunctions.mulMemOfReal]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have hslInProof : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := e5 _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (jSquaredOneApply g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (hJImpl i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((dimInProof_2 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | ofRealIdentity τ ∈ submoduleInProof_2 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-ofRealIdentity τ) _ _ t0).2.2 _ _ ((d0 _ _ (-ofRealIdentity τ) _ s s0).2.2 _ _ fun σ hσ N inlInr_2 => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have natDegreeBound : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (continuousLinearMapInProof g σ τ u N mk inlInr_2).1, fun ψ h i j => natDegreeBound.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((continuousLinearMapInProof g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => natDegreeBound.trans (h.2 i j)⟩))
  obtain ⟨N', cN, hN'⟩ := subDep_3 𝔩 τ N _ hr hl hN bN S
  refine ⟨N', cN, hN'.trans ?_⟩
  have p2 : 2 ≤ Module.finrank ℚ k + η + 2 := by linarith
  have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have valuationLtOne_3 : η ≤ (Module.finrank ℚ k + η + 2) ^ 1 := by linarith
  have pxImpl : (Module.finrank ℚ k + 1) * η + 1 ≤ (Module.finrank ℚ k + η + 2) ^ 2 := by nlinarith
  generalize Module.finrank ℚ k + η + 2 = p at p2 pd valuationLtOne_3 pxImpl ⊢
  have p1 : 2 ≤ p ^ 1 := by simpa
  have existsIsUnitFactorial_2 : (2 : ℝ) ^ n ≤ p ^ n := pow_le_pow_left₀ (by norm_num) p2 n
  have g0Impl : (0 : ℝ) ≤ g + Fintype.card (idealMvPowerSeries_2 g) := by positivity
  refine powBoundInProof_68 (by positivity) (addLePow_3 p2 (powBoundInProof_68 (by positivity) (addLePow_3 p2 (addLePow_3 p2
    (addLePow_3 p2 pd ?_) ?_) p1) _) p1) _
  · rw [add_assoc]
    exact addLePow_3 p2 valuationLtOne_3 (by linarith [abs_nonneg C])
  · rw [pow_add]
    exact mul_le_mul (by linarith) pxImpl x0 (by positivity)

theorem cardAbsSumLeSumAbs {κ : Type} [Fintype κ] {f : κ → ℤ} {b : ℤ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ Fintype.card κ * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun q _ => h q).trans_eq (by simp))

theorem traceCard_3 {g : ℕ} (v : DerivationConstLinOrdCases g ℤ) {b : ℤ} (hvImpl : ∀ p q, |v p q| ≤ b) :
    |(eNNRealIdentity v (J (Fin g) ℤ) * eNNRealIdentity v (J (Fin g) ℤ)).trace| ≤ Fintype.card (idealMvPowerSeries_2 g) ^ 6 * b ^ 2 := by
  have hJImpl : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := by
    rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have ht : ∀ i j, |eNNRealIdentity v (J (Fin g) ℤ) i j| ≤ Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) * b := fun i j => by
    rw [eNNRealIdentity, of_apply]
    refine cardAbsSumLeSumAbs fun q => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hJImpl _ _)).trans (hvImpl _ _)
  generalize eNNRealIdentity v (J (Fin g) ℤ) = t at ht
  simp only [Matrix.trace, diag_apply, mul_apply]
  refine (cardAbsSumLeSumAbs fun i => cardAbsSumLeSumAbs (b := (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) * b) ^ 2) fun j => ?_).trans_eq ?_
  · rw [abs_mul, sq]
    exact mul_le_mul (ht i j) (ht j i) (abs_nonneg _) ((abs_nonneg _).trans (ht i j))
  · rw [Fintype.card_prod]
    push_cast
    ring

theorem finrankLeNcard {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem baseRed : CanonicalHeightsModelCondition := by
  intro base red l2Impl mulVecLinArithmeticAction liftInProof_8 g1 subgroupInProof_2 t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10 g
  obtain ⟨c, c0, red⟩ := red g
  refine impInProof (dvdMulRightDvdMulLeftGt (base g c c0) (g1 g)) ?_
  rintro M hM ⟨⟨-, 𝒯, B⟩, g1⟩
  obtain ⟨C, liftInProof_8⟩ := liftInProof_8 g c c0
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨κ, t3Impl⟩ := t3Impl g c c0
  obtain ⟨C₄, univPiFinset⟩ := univPiFinset g M c 𝒯 B hM
  obtain ⟨κ', powBoundInProof_10⟩ := powBoundInProof_10 g
  refine ⟨C₄ + (Fintype.card (idealMvPowerSeries_2 g) ^ 6 * A ^ 2 + 4 + 1) * κ + κ', fun τ₀ k cardInProof_149 X hk₀ hUnfoldIdentity_5 hLe_70 hMulNeZero cardInProof_148 => ?_⟩
  obtain ⟨γ, hr⟩ := red τ₀ hk₀.1
  have hk := ((subgroupInProof_2 g γ τ₀).2 M c 𝒯 k B hM hk₀).1
  obtain ⟨e1, e2, e3Impl⟩ := mulVecLinArithmeticAction g _ ((l2Impl g).2.1 γ).1
  obtain ⟨𝔫, cjImpl⟩ := e1 cardInProof_149
  have cm := (e2 τ₀ hk₀.1).1
  have tiImpl := ((e3Impl _ _ cjImpl).2.2 τ₀ hk₀.1).2.1 hUnfoldIdentity_5
  have de := (e3Impl _ _ cjImpl).2.1 γ rfl X cardInProof_148
  have isHomogeneousIdentity := (e3Impl _ _ cm).1
  have fn := (e3Impl _ _ cjImpl).1
  rw [← (l2Impl g).1] at cm tiImpl isHomogeneousIdentity
  have back := fun N h => arithmeticActionIdentity_2 l2Impl γ hk₀.1 ▸ (subgroupInProof_2 g γ⁻¹ (arithmeticActionImpl γ.1 τ₀)).1 N h
  have lieLeNorm : derivationInProof γ.1 * derivationInProof γ⁻¹.1 = 1 := mul_eq_one_comm.1 (mulEqOne_9 γ)
  have le : 𝔫 ≤ subDep (arithmeticActionImpl γ.1 τ₀) := fun Y hY => by
    have e : derivationInProof γ.1 * (derivationInProof γ⁻¹.1 * Y * derivationInProof γ.1) * (derivationInProof γ.1)⁻¹ = Y := by
      rw [inv_eq_right_inv lieLeNorm, ← mul_assoc, ← mul_assoc, lieLeNorm, one_mul, mul_assoc, lieLeNorm, mul_one]
    exact e ▸ (cm _).1 (hLe_70 ((cjImpl _).2 (e.symm ▸ hY)))
  have ne : 𝔫 ≠ ⊥ := by
    rintro rfl
    refine hMulNeZero (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.1 (fn.symm.trans ?_)))
    exact finrank_bot ℚ (matrixSymplecticGroup g ℚ)
  generalize arithmeticActionImpl γ.1 τ₀ = τ at *
  obtain ⟨v, hvImpl, idealSpan⟩ := liftInProof_8 𝔫 τ X hr tiImpl.1 de
  obtain ⟨τ₁, w, fullEqSingle⟩ := t1 g 𝔫 τ X _ tiImpl.1 de.1 (idealSpan _).1 (idealSpan _).2
  obtain ⟨S, cS, hS⟩ := t3Impl τ X (Fintype.card (idealMvPowerSeries_2 g) ^ 6 * (A * X ^ 2) ^ 2) hr
  have tr := traceCard_3 v (b := A * X ^ 2) fun p q => by
    exact_mod_cast (hvImpl p q).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := univPiFinset τ₁ k S hk.2.1 hk.2.2.1 fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk hσ
    obtain ⟨hAckBound_7, t', τ', u', a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := t2 g σ τ τ₁ u 𝔫 _ X mk tiImpl de w fullEqSingle
    obtain ⟨δ, hδ⟩ := red τ' a4Impl.tgt
    exact ⟨τ', u', δ, a4Impl, hS hAckBound_7 t' τ' δ a1 a2 a3 ackBound_2 (by rw [ackBound_3]; exact_mod_cast tr) hδ⟩
  refine ⟨τ₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ ((finrankLeNcard cS).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))), isHomogeneousIdentity ▸ Submodule.finrank_lt_finrank_of_lt
      (s := (subDep τ₁).toSubmodule) (t := (subDep τ).toSubmodule) (ltOfLeOfNeSubAddCancel g 𝔫 _ τ τ₁ tiImpl le ne w fullEqSingle), fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := powBoundInProof_10 𝔫 τ τ₁ X N₁ tiImpl.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end SiegelModularVarieties.MumfordTateBounds
