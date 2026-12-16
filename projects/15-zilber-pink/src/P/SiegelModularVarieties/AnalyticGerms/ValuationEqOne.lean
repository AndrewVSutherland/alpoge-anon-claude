import P.PureShimuraBounds.PolydiscPointCounting.MapsToCondition
import P.SiegelModularVarieties.AnalyticGerms.ResCastAdd
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.SiegelModularVarieties.AnalyticGerms.Count
import P.SiegelModularVarieties.AnalyticGerms.RealAnalysisLemmas
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.AnalyticGerms.Pre

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.SetOfForallSumEqZeroIffOfNonnegTheory
open PureShimura Matrix MvPolynomial Filter Topology
open PureShimura.N.EventuallyNhdsIffBallGermTheory (algebraMapLeMul existsBall differentiableAtGtTop)
variable {n q a a' c : ℕ}

theorem coeffIffRange {P : matrixDim n a} {Q : matrixDim n a'} (h : ∀ u, ∃ u', Q *ᵥ u' = P *ᵥ u) {Y : matrixDim c n} (e : Y * Q = 0) : Y * P = 0 :=
  Matrix.ext_of_mulVec_single fun i => by
    obtain ⟨u, k⟩ := h (Pi.single i 1)
    rw [← mulVec_mulVec, ← k, mulVec_mulVec, e, zero_mulVec, zero_mulVec]
theorem starIdentity {κ P P' Q v : PrimrecConstCondition n} {Y : matrixDim n a} {Y' : matrixDim n a'} (u : κ.det ≠ 0) (e : κ * P = P'ᵀ * κ)
    (h1 : ∀ Z : PrimrecConstCondition n, Z * Q = 0 ↔ Z * Y = 0) (h2 : ∀ Z : matrixDim a n, Z * P' = 0 ↔ Z * Y' = 0) : (κ * v * Y)ᵀ * Y' = 0 ↔ P * v * Q = 0 := by
  have k : ((κ * v * Y)ᵀ * P')ᵀ = κ * (P * v * Y) := by
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e]
    simp only [Matrix.mul_assoc]
  rw [h1, ← h2, ← transpose_eq_zero, k]
  exact ⟨fun h => by rw [← nonsing_inv_mul_cancel_left κ (P * v * Y) u.isUnit, h, Matrix.mul_zero], fun h => by rw [h, Matrix.mul_zero]⟩
theorem natDegreeNeEval (κ : PrimrecConstCondition n) (S : matrixDim q a) (i : Fin n) (j : Fin a) : ∃ P : MvPolynomial (Fin n × Fin q) ℂ, P.IsHomogeneous 1 ∧
    ∀ G : matrixDim n q, eval (fun p => G p.1 p.2) P = (κ * (G * S)) i j :=
  ⟨∑ p, C (κ i p.1 * S p.2 j) * X p, IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun G => by
    simp only [map_sum, map_mul, eval_C, eval_X, mul_apply, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩
theorem singleIdentity_8 (κ : PrimrecConstCondition n) (S : matrixDim q a) (S' : matrixDim q a') : ∃ k : Fin a × Fin a' → Fin n × Fin n → MvPolynomial (Fin n × Fin q) ℂ,
    (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ (G : matrixDim n q) d, (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔
      (κ * algebraMapLeMul d * (G * S))ᵀ * (G * S') = 0 := by
  choose P p1 p2 using natDegreeNeEval (1 : PrimrecConstCondition n) S
  choose Q q1Impl q2Impl using natDegreeNeEval κᵀ S'
  refine ⟨fun l p => P p.2 l.1 * Q p.1 l.2, fun l p => ((p1 _ _).mul (q1Impl _ _)).totalDegree_le, fun G d => ?_⟩
  rw [← Matrix.ext_iff, Prod.forall, transpose_mul, transpose_mul κ, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [map_mul, p2, q2Impl, Matrix.one_mul]
  generalize κᵀ * (G * S') = W
  generalize G * S = Y
  refine forall₂_congr fun i j => Eq.congr ?_ rfl
  simp only [mul_apply, transpose_apply, Finset.mul_sum, Fintype.sum_prod_type, algebraMapLeMul, of_apply]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
theorem mvPolynomialIffMatrix (D : Dt) (S₀ : PrimrecConstCondition q) (S₁ : matrixDim q D.n) : ∃ k : (Fin q × Fin D.n) ⊕ Fin D.n × Fin q → Fin D.n × Fin D.n →
    MvPolynomial (Fin D.n × Fin q) ℂ, (∀ l p, (k l p).totalDegree ≤ 2) ∧ ∀ y ∈ D.X, ∀ G, dualNumber D S₀ S₁ y G → ∀ d,
      (∀ l, ∑ p, d p * eval (fun r => G r.1 r.2) (k l p) = 0) ↔ D.DifferentiableOnIccCondition (algebraMapLeMul d) y := by
  obtain ⟨⟨k, k1Impl, k2Impl⟩, k', k3, k4⟩ := And.intro (singleIdentity_8 (isKillingDistinct D.L ℂ) S₀ S₁) (singleIdentity_8 (isKillingDistinct D.L ℂ) S₁ S₀)
  refine ⟨Sum.elim k k', Sum.rec k1Impl k3, fun y h G f d => Sum.forall.trans ?_⟩
  have mm : D.pm y * D.pm y = D.pm y := N.AddEqOfEqSubTransposePowTheory.idealSpanIdentity_2 (N.AddEqOfEqSubTransposePowTheory.expIdentity h)
  have instNoIndexOfNat : D.natDegreeNeEval_2 y * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 y := N.AddEqOfEqSubTransposePowTheory.mulEqX (N.AddEqOfEqSubTransposePowTheory.mulIdentity_168 (N.AddEqOfEqSubTransposePowTheory.expIdentity h))
  have t : (D.pm y)ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * D.natDegreeNeEval_2 y := N.AddEqOfEqSubTransposePowTheory.idealSpanEqMul_2 _
  have t' := congrArg transpose t
  rw [transpose_mul, transpose_mul, transpose_transpose, L.matrixCastEq] at t'
  have tendstoGtAtTop : ∀ {c} (Z : matrixDim c D.n), Z * (1 - D.pm y) = 0 ↔ Z * (G * S₀) = 0 := fun Z =>
    ⟨coeffIffRange fun u => ⟨(G * S₀) *ᵥ u, by rw [sub_mulVec, one_mulVec, (f.2.2 _).2 ⟨u, rfl⟩, sub_zero]⟩,
      coeffIffRange fun u => (f.2.2 _).1 (by rw [mulVec_mulVec, mul_sub, mul_one, mm, sub_self, zero_mulVec])⟩
  have r1 : ∀ {c} (Z : matrixDim c D.n), Z * D.natDegreeNeEval_2 y = 0 ↔ Z * (G * S₁) = 0 := fun Z =>
    ⟨coeffIffRange fun u => ⟨_, (f.2.1 _).2 ⟨u, rfl⟩⟩, coeffIffRange fun u => (f.2.1 _).1 (by rw [mulVec_mulVec, instNoIndexOfNat])⟩
  exact and_congr ((k2Impl G d).trans (starIdentity (L.detNeZero D.mem) t' tendstoGtAtTop r1)) ((k4 G d).trans (starIdentity (L.detNeZero D.mem)
    (by rw [transpose_sub, transpose_one, mul_sub, sub_mul, t, mul_one, one_mul]) r1 tendstoGtAtTop))
theorem tailIdentity (k x : ℕ) : iteratedTower k x = SiegelOptimalBounds.iteratedTower k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (2 ^ ·) ih
theorem ackBound {b : ℕ} (δ e : ℕ) (B : ContainsSpecialLinearImpl b) (h : n ≤ b) : ∃ x, n * n + b ≤ x ∧ 2 * (δ * b) ≤ x ∧ 1 + 2 * b + (1 + 2 * b) ≤ x ∧ e ≤ x ∧
    MaxSynthPendingDepthDifferentiableTheory.iteratedTower (n * n + 14 + 11) x ≤ iteratedTower (n ^ 2 + 40) (δ + e + b) := by
  obtain ⟨x, hx⟩ : ∃ x, δ + e + b = x := ⟨_, rfl⟩
  have b1Impl : 65536 ≤ b := B
  have h1 := Nat.mul_le_mul (show n ≤ x by omega) (show n ≤ x by omega)
  have h2 := Nat.mul_le_mul (show δ ≤ x by omega) (show b ≤ x by omega)
  have h3 := Nat.mul_le_mul_right x (show 4 ≤ x by omega)
  have h4 : SiegelOptimalBounds.Le 2 x (2 * (x * x)) := .mul .ackBound (.mul (.subInProof_2 le_rfl) (.subInProof_2 le_rfl))
  refine ⟨2 * (x * x), by omega, by omega, by omega, by omega, ?_⟩
  rw [hx, tailIdentity, ← SiegelOptimalBounds.tailIdentity, sq]
  exact ((SiegelOptimalBounds.succPowLePowRightLe _ (h4 (show 65536 ≤ x by omega))).trans (SiegelOptimalBounds.addIdentity_19 _ 2 x).le).trans (SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (by omega) x)

theorem valuationEqOne_22 (casesOnInProof_4 : SiegelOptimalBounds.SubmoduleSubmoduleExtCondition) (padicIntDistinct : ModularOptimalSubvarieties.SubmoduleCardCondition_6) : MvPowerSeriesOrderCondition := by
  classical
  rintro D κ _ θ M b a m q y T g ι G S₀ S₁ B hn mapsToIdentity elimMono aG hz ⟨J, _, _, L, K, ζ, c1, c2, c3Impl, ofNatCond, ofNatCond_2, dvdRflAlg⟩ δ e _ he ⟨𝒢, submonoidInProof, rfl⟩ Y S v hT hS hc
  have al := MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight
  obtain ⟨F, f1, f2⟩ := SiegelOptimalBounds.C.mvPolynomialEqZero_16 𝒢
  obtain ⟨k, k1Impl, k2Impl⟩ := mvPolynomialIffMatrix D S₀ S₁
  obtain ⟨x, x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6⟩ := ackBound δ e B hn
  have cd : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have powBoundCastInjective : ∀ t, ζ t ∈ submoduleInProof_39 a := fun t => ofNatCond_2.le ⟨t, rfl⟩
  have constantCoeffEqAdd : submoduleInProof_39 a ⊆ matrixInProof_55 1 a := fun z h j => lt_trans (by norm_num) (h j).2
  have op : IsOpen (submoduleInProof_39 a) := by
    rw [submoduleInProof_39, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  choose r k3 k4 using fun P : F => (submonoidInProof P.1 (f1 P.2)).1
  have toSubmoduleInProof_2 : ∀ z ∈ submoduleInProof_39 a, (∀ P : F, eval (fun i => g z (ι i)) P.1 = 0) ↔ ∀ P ∈ 𝒢, eval (θ (y z)) P = 0 := fun z h => by
    obtain ⟨s, s0, u⟩ := (hz z h).1
    have : ∀ P : F, eval (θ (y z)) P.1 = 0 ↔ eval (fun i => g z (ι i)) P.1 = 0 := fun P => by
      rw [show θ (y z) = _ from funext u, SiegelOptimalBounds.C.mvPolynomialIdentity_2 (k4 P), mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]
    exact ⟨fun w => f2 _ fun P => (this P).2 (w P), fun w P => (this P).1 (w _ (f1 P.2))⟩
  have mvPolynomialIff := fun z h => k2Impl _ (mapsToIdentity.2.1 (constantCoeffEqAdd h)) _ (hz z h).2.1
  choose! tt ht using fun p hp => show ∃ t, y (ζ t) = p from let ⟨_, u, w⟩ := (hS p hp).2.1; let ⟨t, o⟩ := ofNatCond_2.ge u; ⟨t, (congrArg y o).trans w⟩
  obtain ⟨_, a1, _, a2, d, η, h1, h2, h3, h4, h5, h6Impl, h7⟩ := SiegelOptimalBounds.C.countImpl (φ := fun (P : F) z => eval (fun i => g z (ι i)) P.1)
    (cf := fun l p z => eval (fun r : Fin D.n × Fin q => G z r.1 r.2) (k l p)) SiegelOptimalBounds.C.unfoldENNRealTendstoHcont al padicIntDistinct K c3Impl ofNatCond
    (fun P t => (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 (elimMono _ (powBoundCastInjective t)) (ι i)))
    (fun l p t => (AnalyticOnNhd.eval_mvPolynomial (k l p) _ trivial).comp (analyticAt_pi_iff.2 fun r => aG r.1 r.2 _ (powBoundCastInjective t)))
    (u := ∑ P : F, fun t => ‖eval (fun i => g (ζ t) (ι i)) P.1‖ ^ 2) (sum_mem fun P _ => (al.1 J L 0 _).1 x x2Impl
      ((casesOnInProof_4 J L _ 0 _ 0).2.2.1 ((casesOnInProof_4 J L b δ 0 0).2.2.2.1 _ (fun i t => g (ζ t) (ι i)) P.1 (fun i => dvdRflAlg (.inl (ι i)))
        ((k4 P).totalDegree_le.trans (k3 P)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      exact forall_congr' fun P => by simp)
    (fun l p => (casesOnInProof_4 J L b 2 0 0).2.2.2.1 _ (fun (r : Fin D.n × Fin q) t => G (ζ t) r.1 r.2) (k l p) (fun r => dvdRflAlg (.inr r)) (k1Impl l p)) powBoundInProof_2
    (c2 _ .inr x (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t p => v (y (ζ t)) p.1 p.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [toSubmoduleInProof_2 _ (powBoundCastInjective _), mvPolynomialIff _ (powBoundCastInjective _), ht p hp]
      exact ⟨(hS p hp).1.2, (hS p hp).2.2.1, fun _ => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp p' hp' h => (ht p hp).symm.trans ((congrArg (fun t => y (ζ t)) h).trans (ht p' hp')), cd]
      exact (mul_le_mul (Nat.cast_le.2 valuePos_6) (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 powBoundInProof_8))) (Real.rpow_nonneg (zero_le_one.trans hT) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 a1) (Finset.mem_image.1 a2)
  choose H H0 hH using h7
  rw [← h3] at h5
  have b0Impl : η 0 ∈ submoduleInProof_39 a := h3 ▸ powBoundCastInjective _
  have b1Impl : AnalyticAt ℂ (fun s => D.co D.y₀ (y (η s))) 0 :=
    AnalyticAt.comp (g := fun z => D.co D.y₀ (y z)) (f := η) (mapsToIdentity.2.2.1 _ (constantCoeffEqAdd b0Impl)) h2
  obtain ⟨ρ, r1, r2⟩ := existsBall (b1Impl.eventually_analyticAt.and (h1.eventually_analyticAt.and ((h2.continuousAt.eventually
    ((op.eventually_mem b0Impl).and (eventually_nhdsWithin_iff.1 (hz _ b0Impl).2.2))).and
      (h6Impl.and (eventually_all.2 fun e => eventually_all.2 (hH e))))))
  have gMemIdeal := fun t ht => mapsToIdentity.2.1 (constantCoeffEqAdd (r1 t ht).2.2.1.1)
  refine ⟨p, hp, p', hp', fun t => y (η (ρ * t)), fun t => algebraMapLeMul (d (ρ * t)), ⟨differentiableAtGtTop fun t ht => (r1 t ht).1, gMemIdeal,
    by_contra fun o => h5 (r2 (fun s => η s = η 0) fun t ht => by_contra fun w =>
      o ⟨t, ht, by simpa only [mul_zero] using (r1 t ht).2.2.1.2 w⟩)⟩, differentiableAtGtTop (f := d) fun t ht => (r1 t ht).2.1, ?_, ?_,
    fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht => ⟨⟨gMemIdeal t ht, (toSubmoduleInProof_2 _ (r1 t ht).2.2.1.1).1 (r1 t ht).2.2.2.1.1⟩,
      (mvPolynomialIff _ (r1 t ht).2.2.1.1 _).1 (r1 t ht).2.2.2.1.2⟩⟩
  · change y (η (ρ * 0)) = p
    rw [mul_zero, h3, ht p hp]
  · change algebraMapLeMul (d (ρ * 0)) = _
    rw [mul_zero, h4, ht p' hp']
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl
end PureShimuraBounds.PolydiscPointCounting.SetOfForallSumEqZeroIffOfNonnegTheory
