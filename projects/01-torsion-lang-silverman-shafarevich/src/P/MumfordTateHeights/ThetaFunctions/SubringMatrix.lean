import P.MumfordTateHeights.ThetaFunctions.MYTraceSmul

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.MumfordTateBounds.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def subringMatrix_4 (τ : Pt g) : Submodule ℚ (matrixSymplecticGroup g ℚ) where
  carrier := {x | ofRealIdentity τ * toR x = toR x * ofRealIdentity τ}
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [toRIdentity_4, mul_add, add_mul, ha, hb]
  zero_mem' := by simp [toR]
  smul_mem' c x (hx : _ = _) := show _ = _ by rw [toRIdentity_3, mul_smul_comm, smul_mul_assoc, hx]

theorem mulInvRoot (γ : submoduleAddSubmonoid g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem mulEqOne_9 (γ : submoduleAddSubmonoid g) : derivationInProof γ⁻¹.1 = (derivationInProof γ.1)⁻¹ :=
  (inv_eq_left_inv (by rw [← mulIdentity_12, mulInvRoot, oneIdentity_5])).symm

theorem coreCondition_25 {N e : ℕ} {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition (e * N) A B) : CoreCondition N A B := fun i j =>
  (Int.natCast_dvd_natCast.2 (Dvd.intro_left e rfl)).trans (h i j)

theorem integralIdentityIdentity_2 (h : CoreConditionToRCondition) {σ} {τ τ' : Pt g} {u} (m : SrcTgtCoreConditionToRData σ τ τ' u) {φ : matrixSymplecticGroup g ℤ} (hφ : derivationInProof φ ∈ subringMatrix_4 τ) :
    ∃ ψ, derivationInProof ψ ∈ subringMatrix_4 τ' ∧ ∀ N, 0 < N → CoreCondition N (u N * φ) (ψ * u N) := by
  obtain ⟨⟨u', -, hu⟩, h2⟩ := h g σ τ τ' u m
  obtain ⟨φ', ⟨D, A, B, hD, e1, e2, c⟩, h3⟩ := h2 _ hφ
  obtain rfl : A = (D : ℤ) • φ := injectiveInProof_6 (by rw [mapApplyMatrixEq, e1, Int.cast_natCast])
  obtain ⟨ψ, rfl⟩ := (polynomialIdentityEqZero (N := D) (A := B)).1 (by
    have h1 := matrixIff.1 (hu D hD)
    have h2 := matrixIff.1 (c D hD)
    rw [map_mul, map_one] at h1
    rw [map_mul, map_mul, polynomialIdentityEqZero.2 ⟨φ, rfl⟩, mul_zero] at h2
    rw [← mul_one (polynomialIdentity D B), ← mul_eq_one_comm.1 h1, ← mul_assoc, ← h2, zero_mul])
  rw [mapApplyMatrixEq, Int.cast_natCast] at e2
  obtain rfl := smul_right_injective _ (show (D : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hD.ne') e2
  refine ⟨ψ, h3, fun N hN => matrixIff.2 ?_⟩
  have hp := Nat.mul_pos hD hN
  rw [map_mul, map_mul, matrixIff.1 (m.zModIdentity N _ hp (Dvd.intro_left D rfl)), ← map_mul, ← map_mul]
  refine matrixIff.1 fun i j => (mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hD.ne')).1 ?_
  have := c _ hp i j
  rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this

theorem isOpenMemTarget (h3 : SubmoduleFinrankCondition) (mvPolynomialInProof : ThetaFunctions.submoduleMatrix_5) (𝔫 : Lie g) (t : matrixSymplecticGroup g ℤ) : ∃ e : ℕ, 0 < e ∧ ∀ N A, derivationInProof A ∈ 𝔫 →
    CoreCondition (e * N) (t * A) (A * t) → ∃ A₀, derivationInProof A₀ ∈ 𝔫 ∧ A₀ * t = t * A₀ ∧ CoreCondition N A A₀ := by
  classical
  obtain ⟨S, hS⟩ := ((h3 g).1 𝔫.toSubmodule).2
  choose m B hm hB using evalIff (g := g)
  have k1Impl : ∀ A, derivationInProof A ∈ 𝔫 ↔ ∀ b ∈ S, (B b * A).trace = 0 := fun A => (hS _).trans (forall₂_congr
    fun b _ => by
      rw [← Int.cast_eq_zero (α := ℚ), ← derivationEqTrace, mulIdentity_12, hB, smul_mul_assoc, trace_smul,
        smul_eq_zero_iff_right (hm b)])
  have k2Impl : ∀ (A : matrixSymplecticGroup g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun A i j => by rw [traceIdentity_7, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (mvPolynomialInProof (idealMvPowerSeries_2 g)).1 (S.image B ∪ Finset.univ.image fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g =>
    single p.2 p.1 1 * t - t * single p.2 p.1 1)
  simp only [Finset.forall_mem_union, Finset.forall_mem_image, k2Impl] at H
  refine ⟨e, he, fun N A hA c => ?_⟩
  obtain ⟨A₀, ⟨h1, h2⟩, h3⟩ := H N A ⟨fun b hb => (k1Impl A).1 hA b hb ▸ dvd_zero _,
    fun p _ => Nat.cast_mul (α := ℤ) e N ▸ c p.1 p.2⟩
  exact ⟨A₀, (k1Impl A₀).2 h1, (sub_eq_zero.1 (Matrix.ext fun i j =>
    h2 (Finset.mem_univ (i, j)))).symm, h3⟩

theorem spanIff (h2 : TendstoFilterCondition) (h3 : SubmoduleFinrankCondition) (h5 : LieSubmoduleCondition) (h10Impl : LieValuationPrimesCondition) (h12 : SymplecticGroupSubDepCondition) (continuousLinearMapInProof : CoreConditionToRCondition) (cjImpl : LieValuationPrimesCondition_2)
    (mvPolynomialInProof : ThetaFunctions.submoduleMatrix_5) (k1Impl : submoduleMatrix_9) : T2Impl := fun g σ τ τ₁ u 𝔫 t X m h dX hw p => by
  obtain ⟨hAckBound_7, h', c0, hr, -, -, c1⟩ := (cjImpl g σ τ τ u m).2 𝔫 h
  obtain ⟨τ₁', hw', v, m₁, c2⟩ := c1 τ₁ hw
  have c3Impl : SupportMonomialCondition v (mulEqDiagonal 𝔫) (mulEqDiagonal hAckBound_7) := fun N hN A hA => by
    obtain ⟨γ, -, e1, e2⟩ := c2 N hN
    obtain ⟨B, hB, e3Impl⟩ := c0 N hN A hA
    obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
    obtain ⟨𝔩, a3⟩ := a1 hAckBound_7
    obtain ⟨-, a4Impl, -, ackBound_2, -⟩ := (a2 _ _ a3).2.2 τ m.src
    refine ⟨γ.1 * B * γ⁻¹.1, ((h10Impl g 𝔩 _).2 (a4Impl h')).2.2 hAckBound_7 τ h'.1 (by
      rw [← ackBound_2, ← funext ((h2 g).1 γ.1), e1]) (by
        rw [mulIdentity_12, mulIdentity_12, mulEqOne_9]; exact (a3 _).1 hB), matrixIff.2 ?_⟩
    rw [map_mul, map_mul _ _ (v N), matrixIff.1 e2, ← map_mul _ _ (γ.1 * u N), mul_assoc _ γ⁻¹.1,
      ← mul_assoc γ⁻¹.1, mulInvRoot, one_mul, mul_assoc γ.1, map_mul, map_mul _ γ.1, ← matrixIff.1 e3Impl,
      map_mul, mul_assoc]
  obtain ⟨v', -, hvImpl⟩ := (continuousLinearMapInProof g σ τ₁ τ₁' v m₁).1
  obtain ⟨ofNatCond, ofNatCond_2⟩ := k1Impl g v v' 𝔫 hAckBound_7 hvImpl c3Impl hr
  obtain ⟨D, hD⟩ := (h5 g hAckBound_7 τ h'.1).2.2.1
  obtain ⟨t', -, dvdRflAlg⟩ := integralIdentityIdentity_2 continuousLinearMapInProof m₁ (p.2 _ p.1 rfl)
  have i1Impl : ∀ N, 0 < N → polynomialIdentity N (v' N) * polynomialIdentity N (v N) = 1 := fun N hN => by
    rw [← map_mul, matrixIff.1 (hvImpl N hN), map_one]
  have i2Impl := fun N hN => mul_eq_one_comm.1 (i1Impl N hN)
  have dvdRflMk := fun N hN => matrixIff.1 (dvdRflAlg N hN)
  simp only [map_mul] at dvdRflMk
  refine ⟨hAckBound_7, t', τ₁', v, h', ofNatCond_2 X D dX hD, hw', m₁, ⟨(mvPolynomialInProof (idealMvPowerSeries_2 g)).2 hAckBound_7.toSubmodule t' fun N hN => ?_,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (traceDivisibility (hvImpl _ (Nat.succ_pos _))
      (dvdRflAlg _ (Nat.succ_pos _)) (matrixIff.2 ?_)) (Nat.lt_succ_self _))⟩
  · obtain ⟨B, hB, e⟩ := c3Impl N hN t p.1
    refine ⟨B, hB, matrixIff.2 ?_⟩
    rw [matrixIff, map_mul, map_mul] at e
    linear_combination (norm := noncomm_ring) (e - dvdRflMk N hN) * polynomialIdentity N (v' N) -
      (polynomialIdentity N t' - polynomialIdentity N B) * i2Impl N hN
  · obtain ⟨c, A', hc, e1⟩ := evalIff A
    refine ((subringMatrix_4 τ₁').smul_mem_iff hc).1 (e1 ▸ (mvPolynomialInProof (idealMvPowerSeries_2 g)).2 (subringMatrix_4 τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := isOpenMemTarget h3 mvPolynomialInProof 𝔫 t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := ofNatCond _ hp A' (e1 ▸ hAckBound_7.toSubmodule.smul_mem _ hA)
    obtain ⟨A₀, n1, n2Impl, toNNRealSubmodule⟩ := H N B hB (by
      have e3Impl := congrArg (polynomialIdentity (e * N)) (injectiveInProof_6 (A := A' * t') (B := t' * A') (by
        rw [mulIdentity_12, mulIdentity_12, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have j1Impl := i1Impl _ hp
      have j2Impl := i2Impl _ hp
      have hValuationSubringGtPowerSeries := dvdRflMk _ hp
      simp only [matrixIff, map_mul] at e2 e3Impl ⊢
      generalize polynomialIdentity (e * N) (v _) = a, polynomialIdentity (e * N) (v' _) = a', polynomialIdentity (e * N) t = s, polynomialIdentity (e * N) t' = s',
        polynomialIdentity (e * N) B = b, polynomialIdentity (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, j1Impl, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← hValuationSubringGtPowerSeries, ← mul_assoc, j1Impl, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * j2Impl * b' - b' * j2Impl * s' - e3Impl) * a)
    obtain ⟨ψ, q1Impl, q2Impl⟩ := integralIdentityIdentity_2 continuousLinearMapInProof m₁ (p.2 _ n1 (by rw [← mulIdentity_12, n2Impl, mulIdentity_12]))
    refine ⟨ψ, q1Impl, matrixIff.2 ?_⟩
    have f1 := coreCondition_25 e2
    have f2 := coreCondition_25 (q2Impl _ hp)
    have f3Impl := coreCondition_25 (hvImpl _ hp)
    simp only [matrixIff, map_mul, map_one] at f1 f2 f3Impl toNNRealSubmodule
    rw [← one_mul (polynomialIdentity N A'), ← mul_eq_one_comm.1 f3Impl, mul_assoc, f1, toNNRealSubmodule, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 f3Impl, mul_one]
  · rw [map_mul, map_mul, ← mul_one (polynomialIdentity _ t'), ← i2Impl _ (Nat.succ_pos _), ← mul_assoc (polynomialIdentity _ t'),
      ← dvdRflMk _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, i1Impl _ (Nat.succ_pos _), one_mul]

end SiegelModularVarieties.MumfordTateBounds.T
