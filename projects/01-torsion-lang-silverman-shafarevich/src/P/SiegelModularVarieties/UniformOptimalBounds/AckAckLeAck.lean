import P.SiegelThetaBounds.ThetaNullValues.RedOneLeTwo

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds
open SiegelModularVarieties MvPolynomial
variable {g M : ℕ}

theorem SubalgebraValuationPrimesCondition_2.mono {b b' : ℕ} (h : SubalgebraValuationPrimesCondition_2 g M b) (hb : b ≤ b') : SubalgebraValuationPrimesCondition_2 g M b' := fun τ k 𝔫 X h1 h2 h3 h4 h5 =>
  let ⟨τ₁, k₁, a, b, c, d⟩ := h τ k 𝔫 X h1 h2 h3 h4 h5
  ⟨τ₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)), c, fun N₁ e =>
    let ⟨N, k1Impl, k2Impl⟩ := d N₁ e; ⟨N, k1Impl, k2Impl.trans (Nat.pow_le_pow_right (by omega) hb)⟩⟩
theorem FlipConditionCondition.mono {c C C' : ℝ} (h : FlipConditionCondition g c C) (hC : C ≤ C') : FlipConditionCondition g c C' := fun 𝔩 τ N h1 h2 h3 =>
  let ⟨v, k1Impl, k2Impl⟩ := h 𝔩 τ N h1 h2 h3; ⟨v, fun a b => (k1Impl a b).trans (by gcongr), k2Impl⟩

theorem NumberFieldFinrankCondition_5.mono {C C' : ℕ → ℕ → ℕ} {κ κ' : ℕ} (h : NumberFieldFinrankCondition_5 g M C κ) (hC : ∀ δ e, C δ e ≤ C' δ e) (h1 : ∀ δ, 1 ≤ C' δ 1)
    (hκ : κ ≤ κ') : NumberFieldFinrankCondition_5 g M C' κ' := fun Γ hΓ V hV => ⟨(h Γ hΓ V hV).1, fun δ D e K he hK hc => by
  obtain ⟨a, b, c⟩ := (h Γ hΓ V hV).2 δ D e K he hK hc
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, _, k, -⟩ := hK
    exact le_trans Module.finrank_pos k
  have k1Impl : (C δ e : ℝ) * (D : ℝ) ^ (1 / (e : ℝ)) ≤ C' δ e * (D : ℝ) ^ (1 / (e : ℝ)) := by gcongr; exact hC δ e
  have k2Impl : ((C δ 1 * D : ℝ)) ^ κ ≤ (C' δ 1 * D : ℝ) ^ κ' :=
    (by gcongr; exact hC δ 1 : _ ≤ (C' δ 1 * D : ℝ) ^ κ).trans
      (pow_le_pow_right₀ (by exact_mod_cast Nat.mul_pos (h1 δ) hD) hκ)
  refine ⟨a, b.trans k1Impl, fun W hW => ?_⟩
  obtain ⟨d, S, s1, γ, 𝔥, s2, s3Impl⟩ := c W hW
  refine ⟨fun x => ?_, S, s1, γ, 𝔥, s2, fun A hA => Submodule.span_mono ?_ (s3Impl A hA)⟩
  · obtain ⟨e', P, p1, p2⟩ := d x
    exact ⟨e', P, p1.trans k1Impl, p2⟩
  · rintro B ⟨b1Impl, Z, b2Impl, b3Impl⟩
    exact ⟨b1Impl, Z, b2Impl, fun i j => (b3Impl i j).trans k2Impl⟩⟩

theorem ackBound_27 (k x : ℕ) : iteratedTower k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, addEqPow, pow_add]
    have h1 : 2 ^ iteratedTower k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ iteratedTower k x = z at h1 ⊢
    omega
theorem ackBound_12 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, addIdentity_47]
    refine (ackBound_27 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem subringIdentityLeLam (n : ℕ) {x b₁ b₂ δ e : ℕ} (powBoundCastInjective : ContainsSpecialLinearImpl x) (x1 : b₁ ≤ x) (x2Impl : b₂ ≤ x) (powBoundInProof_2 : δ ≤ x) (powBoundInProof_8 : e ≤ x) :
    (iteratedTower 3 b₁ * (iteratedTower (n + 27) (δ + 1 + 16 * b₁ * e + b₂) + 1)) ^ 8 ≤ iteratedTower (n + 40) x := by
  have y1Impl : iteratedTower 3 b₁ ≤ iteratedTower (n + 31) x := (succPowLePowRightLe 3 x1).trans (monotoneNatOfLeSuccAddBoundLe (by omega) x)
  have y2 : iteratedTower (n + 27) (δ + 1 + 16 * b₁ * e + b₂) ≤ iteratedTower (n + 31) x := by
    have : Le 4 x (δ + 1 + 16 * b₁ * e + b₂) :=
      Le.add (Le.add (Le.add (Le.subInProof_2 powBoundInProof_2) Le.ackBound) (Le.mul (Le.mul Le.ackBound (Le.subInProof_2 x1)) (Le.subInProof_2 powBoundInProof_8))) (Le.subInProof_2 x2Impl)
    rw [show n + 31 = n + 27 + 4 from rfl, ← addIdentity_19 (n + 27) 4]
    exact succPowLePowRightLe _ (this powBoundCastInjective)
  have hEdivLtOfLtMulIdentity := powBoundCastInjective.mapDomainEqDegree (n + 31)
  rw [show n + 40 = 9 + (n + 31) by ring, ← addIdentity_19 9]
  generalize iteratedTower (n + 31) x = y at *
  generalize iteratedTower 3 b₁ = z at *
  generalize iteratedTower (n + 27) _ = w at *
  have : Le 9 y ((z * (w + 1)) ^ 8) := Le.pow (Le.mul (Le.subInProof_2 y1Impl) (Le.add (Le.subInProof_2 y2) Le.ackBound)) Le.ackBound
  exact this hEdivLtOfLtMulIdentity

theorem top (hq : ∀ g M, 0 < M → ∀ T, T ∈ univFilter_2 g M ↔ GaloisOrbitLemmas.CardSubalgebraCondition T) : HImageDisjointAckConditionCondition := by
  intro good frame powBoundInProof_36 schemeSetting_2 algebraMapIdentity_3 logLeFinrank evalMemMul eqn ht ofRealIdentity g M hM hd
  have valuationLtOne := good g M hM hd
  generalize hb : E 20 M = b at valuationLtOne
  have factorialBoundIdentity := valuationLtOne.factorialBound
  obtain ⟨e1, e2⟩ := evalMemMul g M b valuationLtOne
  have lv : GaloisOrbitLemmas.subringInProof g M := ⟨dvd_trans ⟨4, rfl⟩ valuationLtOne.dvd, ⟨_, valuationLtOne.maxIdentity, hq g M hM⟩, valuationLtOne.overSpec, _, e1⟩
  have h := ht g M _ lv ⟨valuationLtOne.mono (rBound 30 b), e1, (eqn g M b valuationLtOne lv).mono (up le_rfl)⟩
  rw [addIdentity_3] at h
  have c := ofRealIdentity g M _ (factorialBoundIdentity.E _) (cardLeMinpoly _ valuationLtOne.subalgebraBound_2) hM (cardLeMinpoly _ valuationLtOne.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [addIdentity_3] at c
  have lo := valuationLtOne.low.trans valuationLtOne.le.1
  have t := algebraMapIdentity_3 g M _ (cardLeMinpoly _ lo) (schemeSetting_2 g M b valuationLtOne)
  rw [addIdentity_3] at t
  have residueEqZero : (0 : ℝ) < N.polynomialIdentity g := by exact_mod_cast N.polynomialIdentityPos g
  have f := frame g M _ N.MatrixDiagonalCondition _ _ _ valuationLtOne.maxIdentity valuationLtOne.overSpec valuationLtOne.as (le_trans (by norm_num) (factorialBoundIdentity.E _)) (cardLeMinpoly _ valuationLtOne.le.1) (cardLeMinpoly _ valuationLtOne.le.2)
    (one_div_pos.2 residueEqZero) valuationLtOne.red.1 valuationLtOne.red.2.1 ((powBoundInProof_36 g _ b factorialBoundIdentity valuationLtOne.subalgebraBound_2 (one_div_pos.2 residueEqZero)
      (by rw [one_div, inv_inv]; exact_mod_cast valuationLtOne.red.2.2)).mono (castLeRBound le_rfl)) c (logLeFinrank g M _ hM (cardLeMinpoly _ lo) t)
  have k : E 74 b ≤ zilberPinkHeightsIdentity M := by
    rw [← hb, addIdentity_3]
    exact (ackBound_12 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine f.mono (fun δ e => ?_) (fun δ => Nat.two_pow_pos _)
    (le_trans (polynomialIdentity_2 factorialBoundIdentity (Le.mul Le.ackBound (Le.subInProof_2 le_rfl))) k)
  unfold submoduleInProof
  generalize zilberPinkHeightsIdentity M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + e + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have x2Impl : E (1 + 2) b ≤ δ + e + κ := (up le_rfl).trans x1
  have powBoundInProof_2 : δ ≤ δ + e + κ := by omega
  have powBoundInProof_8 : e ≤ δ + e + κ := by omega
  have powBoundCastInjective : ContainsSpecialLinearImpl (δ + e + κ) := (factorialBoundIdentity.E _).mono x1
  exact subringIdentityLeLam _ powBoundCastInjective x1 x2Impl powBoundInProof_2 powBoundInProof_8

end SiegelOptimalBounds
