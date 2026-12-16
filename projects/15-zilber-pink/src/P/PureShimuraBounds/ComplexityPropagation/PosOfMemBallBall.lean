import P.PureShimuraVarieties.SiegelSets.BijExistsNormLe

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.ExistsNormLeMemClosedBallIffNormTheory
open PureShimura PureShimura.Dt Matrix Complex Metric Filter Topology K MonodromyBounds.PbImpl
open MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) {R b : ℕ}

def IsOpenIsConnectedCondition (u : ℝ) : Prop := ∀ v₀ v y, G c v₀ D.y₀ → G c v y → ‖v - v₀‖ ≤ u ∧ ∀ η : ℝ, u * ‖v - v₀‖ ≤ η → 2 * η ≤ 1 → ∀ x,
  x ⬝ᵥ D.summableGtExp y *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.summableGtExp D.y₀ *ᵥ x) ∧ x ⬝ᵥ D.summableGtExp D.y₀ *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.summableGtExp y *ᵥ x)
theorem e4 : ∀ᶠ u in atTop, IsOpenIsConnectedCondition c u := by
  obtain ⟨K, -, h⟩ := detLog c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (C + C)] with u l l' v₀ v y m m'
  refine ⟨(norm_sub_le _ _).trans ((add_le_add (hC _ m'.zModIff) (hC _ m.zModIff)).trans l'), fun η k k' => ?_⟩
  exact m'.mvPolynomialEqAeval ▸ h v η (m.contDiffAtEqFderiv ▸ (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans k) (by linarith)
theorem mulLePow {s : Sc} [FInProof intermediateFieldInProof_9 s] [Dd s D 0] [K.CsImpl ℝ s c.B 1] : elimCard (s.mvPolynomialInProof_3 99) (IsOpenIsConnectedCondition c) := by
  unfold IsOpenIsConnectedCondition
  exact mvPolynomialValuationSubring s 99

theorem polynomialIdentity_2 {K : ℝ} (K0 : 0 < K) (h : IsOpenIsConnectedCondition c K) (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) (z : ℂ) (R : ℝ) (m : Set.MapsTo β (ball z R) D.X)
    (analyticAtGtPolynomial : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R)) (t : ℂ) (ht : t ∈ ball z R) (l : K * K * (‖t - z‖ / R) ≤ 1 / 2) :
    H.Eqv D (1 + 2 * (K * K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  obtain ⟨a, ha, e⟩ := algebraicIndependentEqZero (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := AutomorphicForms.P.fderivIdentityMulNonsingInv ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (appEqS ha.1 _).1
  have k := fun u hu => h _ _ _ (bijMvPolynomial MonodromyFramework.AlgImpl.memConnectedComponentInMemMem) (bijMvPolynomial (ha'.2 (β u) (m hu)))
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((AdelicGaloisAction.Ab.aevalDistinct c L.lieInProof_3 L.lieInProof_6 ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval F _).comp (analyticAtGtPolynomial u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K) d (fun u hu => by
    beta_reduce; rw [e']; exact mem_closedBall_iff_norm.2 (k u hu).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := eqvInProof_3 ha.1 (y := D.y₀) (y' := a⁻¹ *ᵥ β t) (κ := 1 + 2 * (K * K * (‖t - z‖ / R)))
    ((k t ht).2 _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) (by linarith))
  rwa [e, (appEqS ha.1 _).2] at this

open H (Eqv) in
theorem differentialEqAevalAeval {K : ℝ} (K0 : 0 < K) (h : ∀ (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      H.Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t)) {c : ℕ} (hc : 2 * K ≤ c) : MapsToBallCondition_2 D c := fun β z R m analyticAtGtPolynomial t ht => by
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have finrankEqProd : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [finrankEqProd] at l hn ⊢
  have finsuppStrictBound := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → H.Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact eqvInProof_28
  | succ k ih =>
    have k1Impl := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) finsuppStrictBound
    have k2Impl : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have tendstoGtAtTop : 0 < r := by linarith
    have intermediateFieldFrame : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, finrankEqProd]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (analyticAtGtPolynomial.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ tendstoGtAtTop]; linarith)
    rw [add_sub_cancel_left] at this
    have := eqvY (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (eqvInProof_4 (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self tendstoGtAtTop))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div tendstoGtAtTop.ne', div_le_div_iff₀ tendstoGtAtTop r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ tendstoGtAtTop.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]


theorem smallPowIdentity (h : mvPowerSeries_3 D R) (l : A 208 R ≤ b) : MapsToBallCondition_2 D b := by
  obtain ⟨c, a⟩ := small h
  have h' := castLeMatrix h (ValInvImpTheory.powIdentity_2 le_rfl (j := 106))
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl h'.1
  have : Dd (sAImpl h'.1) D 0 := ⟨h'⟩
  have := intermediateFieldMulIdentity (s := sAImpl h'.1) (j := 0) a
  have K0 : (0 : ℝ) < A 206 R := Nat.cast_pos.2 (ValInvImpTheory.coeffEqSupport h.1 (a := 1) (by omega))
  refine differentialEqAevalAeval (mul_pos K0 K0) (polynomialIdentity_2 c K0 (asIdealIdentity_2 (ValInvImpTheory.factorialBound h'.1 (j := 99)) (mulLePow c (s := sAImpl h'.1)) (e4 c) (by rw [ValInvImpTheory.addIdentity_4, ValInvImpTheory.addIdentity_4]))) ?_
  exact_mod_cast (subgroupEquivEval (sAImpl h.1) (2 * ((sAImpl h.1).mvPolynomialInProof_3 206 * (sAImpl h.1).mvPolynomialInProof_3 206)) 208).trans l
theorem polynomialIdentityExistsNatGe {F : ℕ → ℕ} (g : submoduleCompletion F) : supportMonomialSubalgebraCondition (casesZero F) := fun _ R _ h l => smallPowIdentity h ((powBoundInProof_5 g (n := 99) (by omega) R).trans l)

end PureShimuraBounds.SiegelSetBounds.ExistsNormLeMemClosedBallIffNormTheory
