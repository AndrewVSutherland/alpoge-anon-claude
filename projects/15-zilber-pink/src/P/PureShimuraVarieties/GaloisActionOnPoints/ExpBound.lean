import P.PureShimuraVarieties.GaloisActionOnPoints.EventuallyEqOfMemEqOn
import P.PureShimuraVarieties.GaloisActionOnPoints.SinCos

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.GaloisActionOnPoints.EventuallyEqOfMemInterSelfTheory
open Matrix Complex Filter Topology Set Pointwise
open AutomorphicForms.P (mvPolynomialEqSum logBound_2)
variable {D : Dt} {r j : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {f : DerivationMatrixCondition D} {p : MatrixMvPolynomialCondition D.n ℝ}

theorem fMembership_47 (h : D.OpensDifferentiableAtToMulData f) (m : ∀ i, (θ · i) ∈ D.castGtDet) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖θ x‖) ^ j) :
    f ∈ D.castGtDet := by
  choose B n e using fun i => (m i).2
  refine ⟨h, C * (1 + ∑ i, |B i|) ^ j, (∑ i, n i) * j, fun x hx => (b x hx).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add (one_le_pow₀ (logBound_2 x))
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (e i x hx).trans (mul_le_mul ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) (pow_le_pow_right₀ (logBound_2 x)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)))) j) c0
theorem uniformMordellCountSharpEqRoot {r₀ l : ℝ} {𝒜 : Set (FlipCondition D.n ℚ)} (tendstoGtAtTop : 0 < r₀) (l1 : 1 < l)
    (comapIffValuation : ∀ r ≥ r₀, fromBlocksIdentity D p (l * r) ⊆ ⋃ a ∈ 𝒜, (matrixInProof_4 a).mulVec '' fromBlocksIdentity D p r) :
    ∀ y ∈ D.X, ∀ᶠ m : ℕ in atTop, ∃ w ∈ 𝒜 ^ m, ∃ x ∈ fromBlocksIdentity D p r₀, matrixInProof_4 w *ᵥ x = y := by
  have k : ∀ m : ℕ, ∀ y ∈ fromBlocksIdentity D p (l ^ m * r₀), ∃ w ∈ 𝒜 ^ m, ∃ x ∈ fromBlocksIdentity D p r₀, matrixInProof_4 w *ᵥ x = y := fun m => by
    induction m with
    | zero => exact fun y h => ⟨1, by simp, y, by simpa using h, by rw [L.matrixEqOne, one_mulVec]⟩
    | succ m ih =>
      intro y h
      rw [pow_succ', mul_assoc] at h
      obtain ⟨a, q, x, h', rfl⟩ := mem_iUnion₂.1 (comapIffValuation _ (le_mul_of_one_le_left tendstoGtAtTop.le (one_le_pow₀ l1.le)) h)
      obtain ⟨w, s, x, t, rfl⟩ := ih x h'
      exact ⟨a * w, pow_succ' 𝒜 m ▸ Set.mul_mem_mul q s, x, t, by rw [L.mulIdentity_4, mulVec_mulVec]⟩
  exact fun y hy => (((tendsto_pow_atTop_atTop_of_one_lt l1).atTop_mul_const tendstoGtAtTop).eventually_gt_atTop _).mono
    fun m h => k m y ⟨hy, h⟩
theorem memOnePowZeroMem {S : Set (FlipCondition D.n ℚ)} (o : SubsemiringDepSubringCondition D 1) (h : ∀ a ∈ S, SubsemiringDepSubringCondition D a) (m : ℕ) : ∀ w ∈ S ^ m, SubsemiringDepSubringCondition D w := by
  induction m with
  | zero => exact fun w q => (Set.mem_one.1 (pow_zero S ▸ q)).symm ▸ o
  | succ m ih =>
    rw [pow_succ]
    rintro _ ⟨a, s, b, t, rfl⟩
    exact CosAddSinAddTheory.mulIdentity_35 (ih a s) (h b t)

theorem expBound_7 (cn : AutomorphicForms.BasisAevalIdentityCondition) (matrixIdentityEqToP : LamBijectiveCondition) (ofRealIdentity : ToRCondition) (vanishingIdealEqIdeal_2 : DifferentiableAnalyticOnNhdCondition) (rk : ProConditionIdealCondition) (natDegreeEqQ : ProConditionSubmoduleCondition) (boundedDegreePolynomial : ContractibleSpaceIsPreconnected) (b2Impl : SubmoduleContractibleSpaceCondition) (lieClosure : F.LieClosureCondition)
    (el : IsAlgebraicSubDepCondition) (coeffIffRange : ProConditionMatrixCondition) (e1 : ProConditionIdealCondition_2) : ProConditionCondition := by
  intro D K k r θ B ι _ j f 𝒢 Q hf g1 g2 q1Impl q2Impl
  obtain ⟨p, -, hp⟩ := closure_nonempty_iff.1 ⟨_, (lieClosure D).2.2 ⊤ _ ⟨mvPolynomialEqSum, fun _ _ _ _ => trivial, L.yMemSubmodule⟩⟩
  obtain ⟨U, u, R⟩ := coeffIffRange D K k r θ B p hp
  obtain ⟨r₀, l, n, l1, sub, 𝒜, a1, a2, a3, comapIffValuation⟩ := (boundedDegreePolynomial D p hp.1).2.2.2 U u
  have aevalMemSubmodule := fun g (h : SubsemiringDepSubringCondition D g) => GaloisActionOnPoints.K.comapIdentity_6 h.1
  have lieLeNorm : ∀ g, SubsemiringDepSubringCondition D g → ∀ x, matrixInProof_4 g⁻¹ *ᵥ matrixInProof_4 g *ᵥ x = x := fun g h x => by
    rw [mulVec_mulVec, mul_eq_one_comm.1 (GaloisActionOnPoints.K.matrixEqOne_35 h.1), one_mulVec]
  have wd := uniformMordellCountSharpEqRoot ((Nat.cast_nonneg _).trans_lt n) l1 comapIffValuation
  obtain ⟨m, h1, h2⟩ := (((eventually_all_finite g1).2 fun g q => wd _ ((aevalMemSubmodule g (g2 g q)).2 p hp.1)).and
    ((eventually_all_finite q1Impl).2 fun q h => wd q (q2Impl q h).1)).exists
  choose! w w1Impl x x1 x2Impl using h1
  choose! v v1 z z1Impl z2Impl using h2
  have gAImpl := memOnePowZeroMem (a3 1 a2).1 (fun a h => (a3 a h).1) m
  obtain ⟨S, s0, s1, s, s2⟩ : ∃ S : Set (FlipCondition D.n ℚ), S.Finite ∧ 𝒜 ⊆ S ∧ (∀ a ∈ S, SubsemiringDepSubringCondition D a ∧ matrixInProof_4 a *ᵥ p ∈ fromBlocksIdentity D p r₀) ∧
      𝒢 ⊆ S ^ (m + 1) := by
    refine ⟨_, a1.union (g1.image fun g => (w g)⁻¹ * g), subset_union_left, ?_, fun g h => ?_⟩
    · rintro _ (h | ⟨g, h, rfl⟩)
      · exact a3 _ h
      · exact ⟨CosAddSinAddTheory.mulIdentity_35 (CosAddSinAddTheory.invEqRightInvMemPtsEq (gAImpl _ (w1Impl g h))) (g2 g h), by
          rw [L.mulIdentity_4, ← mulVec_mulVec, ← x2Impl g h, lieLeNorm _ (gAImpl _ (w1Impl g h))]; exact x1 g h⟩
    · rw [pow_succ]
      exact ⟨_, pow_subset_pow_left subset_union_left (w1Impl g h), _, .inr ⟨g, h, rfl⟩, (mul_assoc _ _ _).symm.trans (by
        rw [CosAddSinAddTheory.mulEqOne_64 (gAImpl _ (w1Impl g h)), one_mul])⟩
  have univIdentityMemSpan := memOnePowZeroMem (a3 1 a2).1 fun a h => (s a h).1
  have up : ∀ i ≤ m + 1, S ^ i ⊆ S ^ (m + 1) := fun i => pow_subset_pow_right (s1 a2)
  have : ∀ i : ℕ, (S ^ i).Finite := fun i => by
    induction i with
    | zero => exact pow_zero S ▸ finite_one
    | succ i ih => exact pow_succ S i ▸ ih.mul s0
  have := (this (m + 1)).fintype
  obtain ⟨J, F, j1Impl, j2Impl, f1, f2⟩ : ∃ (J : Fin r ⊕ ι → ℕ) (F : Fin r ⊕ ι → DerivationMatrixCondition D), (∀ i, k * J (.inl i) = k) ∧ (∀ i, J (.inr i) = j i) ∧
    (∀ i, F (.inl i) = (θ · i)) ∧ ∀ i, F (.inr i) = f i := ⟨Sum.elim (fun _ => 1) j, Sum.elim (fun i => (θ · i)) f,
      fun _ => mul_one k, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have r1 : ∀ a, CardMonoCondition D (k * J a) (F a) := by
    rintro (i | i)
    · rw [j1Impl, f1]; exact bMemV cn B i
    · rw [j2Impl, f2]; exact hf i
  have r2 := fun a : ↥(S ^ (m + 1)) × (Fin r ⊕ ι) => idealMatrix_2 rk K B (dvd_mul_right _ _) (r1 a.2) (univIdentityMemSpan _ _ a.1.2)
  obtain ⟨op, powBoundInProof, -⟩ := b2Impl D p hp.1 r₀
  have p0 := (powBoundInProof n).1
  refine (R _ _ _ S r2 s0 (fun a h => ⟨(s a h).1, sub (s a h).2⟩) (z '' Q) (image_subset_iff.2 fun q h => sub (z1Impl q h))
    (q1Impl.image _) (forall_mem_image.2 fun q h => ?_)).mono fun σ ⟨θ', F', h⟩ => ?_
  · obtain ⟨α, a, -⟩ := ((el D).1 q (q2Impl q h)).2.1 0 (zero_mem _) _ univ_mem
    have := (CosAddSinAddTheory.matrixInProof_516 (CosAddSinAddTheory.invEqRightInvMemPtsEq (gAImpl _ (v1 q h))) a).2.1
    rwa [show matrixInProof_4 (v q)⁻¹ *ᵥ q = z q from (congrArg _ (z2Impl q h)).symm.trans (lieLeNorm _ (gAImpl _ (v1 q h)) _)] at this
  obtain ⟨c, ⟨rfl, rfl, c3Impl⟩, -, ofNatCond, ofNatCond_2⟩ := h p (sub p0)
  obtain ⟨θ₁, t1, t2, t3Impl⟩ := e1 D K k r θ B c θ' r₀ l 𝒜 n l1 a1 a2 c3Impl (fun a q => ⟨(a3 a q).1, (a3 a q).2,
    (ofNatCond_2 rfl a (s1 q)).1⟩) comapIffValuation fun x q => (h x (sub q)).imp fun d a => a.1
  obtain ⟨Φ, mvPolynomialAeval_74, mvPolynomialInProof_1022⟩ := natDegreeEqQ D K k r θ B c θ₁ D.X _ _ _ submoduleInProof_117 (boundedDegreePolynomial D _ hp.1).2.1 t3Impl hp.1 (GaloisTwistMatchesAt.continuousAtGt matrixIdentityEqToP ⟨rfl, rfl, c3Impl⟩ op p0 t1).2.2 r2
  have hΦ : ∀ a, ∀ x ∈ D.X, AnalyticAtCondition_2 D (Φ a) x := fun a x q => (mvPolynomialInProof_1022 x q).elim fun d e => e.1.2.1 ▸ differentiableAtGtTop matrixIdentityEqToP (e.2 a)
  have e0 : ∀ a, EqOn (F' a) (Φ a) (fromBlocksIdentity D c.y' r₀) := fun a => (vanishingIdealEqIdeal_2 D _).2.2 _ _ op
    (inter_self (fromBlocksIdentity D c.y' r₀) ▸ (boundedDegreePolynomial D _ hp.1).2.2.1 _ hp.1 r₀) (fun y q => ⟨(h y (sub q)).elim fun d e =>
      e.1.2.1 ▸ differentiableAtGtTop matrixIdentityEqToP (e.2.2.1 a), hΦ a y q.1⟩) _ p0 ((submoduleEqM matrixIdentityEqToP (ofNatCond a)).1 (mvPolynomialAeval_74 a))
  have o : 1 ∈ S ^ (m + 1) := one_mem_pow (s1 a2)
  have s1' : ∀ w φ, EqOn (idealInProof D (matrixInProof_4 1) w φ) φ D.X := fun w φ y q => L.matrixEqOne.symm ▸ GaloisActionOnPoints.K.subMemIdeal cn q
  have E : ∀ a, ∀ i ≤ m + 1, ∀ u ∈ S ^ i, ∀ hu, EqOn (Φ (⟨u, hu⟩, a)) (idealInProof D (matrixInProof_4 u) (k * J a) (Φ (⟨1, o⟩, a))) D.X := fun a i => by
    induction i with
    | zero =>
      intro _ u q hu
      obtain rfl := Set.mem_one.1 (pow_zero S ▸ q)
      exact (s1' _ _).symm
    | succ i ih =>
      rw [pow_succ S i]
      rintro le _ ⟨u, q, b, t, rfl⟩ hu y hy
      have hu' := up i (Nat.le_of_succ_le le) q
      have normLeC := aevalMemSubmodule b (s b t).1
      have e : ∀ φ, EqOn (idealInProof D (matrixInProof_4 b) (k * J a) (idealInProof D (matrixInProof_4 u) (k * J a) φ)) (idealInProof D (matrixInProof_4 (u * b)) (k * J a) φ) D.X :=
        fun φ y q => (L.mulIdentity_4 u b).symm ▸ GaloisActionOnPoints.K.idealIdentity_13 cn _ normLeC q
      exact ((vanishingIdealEqIdeal_2 D _).2.2 _ _ submoduleInProof_117 isPreconnected_connectedComponentIn (fun y q => ⟨hΦ _ y q, (mvPolynomialInProof_1022 _ (normLeC.2 y q)).elim fun d e =>
        hslImpl cn matrixIdentityEqToP ofRealIdentity normLeC q e.1.2.1 (e.2 (⟨u, hu'⟩, a))⟩) _ hp.1 (((submoduleEqM matrixIdentityEqToP (mvPolynomialAeval_74 (⟨_, hu⟩, a))).1 (symInProof matrixIdentityEqToP ((ofNatCond_2 rfl b t).2 (⟨u, hu'⟩, a))
          (e _))).trans (idealIdentity_61 normLeC ((e0 _).eventuallyEq_of_mem (op _ (s b t).2).2))) hy).trans
        ((congrArg (· / _) (ih (Nat.le_of_succ_le le) u q hu' (normLeC.2 y hy))).trans (e _ hy))
  have M : ∀ a, Φ (⟨1, o⟩, a) ∈ D.castGtDet := fun a => (int matrixIdentityEqToP rk B (r2 (⟨1, o⟩, a)) c.σ).elim fun C b =>
    fMembership_47 ((vanishingIdealEqIdeal_2 D _).1.2 (hΦ _)) t2 b.1 fun x q => (mvPolynomialInProof_1022 x q).elim fun d e => b.2 x d _ _ e.1 (e.2 _)
  have A : ∀ d : numberFieldHeight D, (∀ a, K.J d (k * J a) (F a) (Φ (⟨1, o⟩, a))) → K.idealInProof_4 d k θ (fun x i => Φ (⟨1, o⟩, .inl i) x) ∧
      ∀ i, K.J d (k * j i) (f i) (Φ (⟨1, o⟩, .inr i)) := fun d e =>
    ⟨fun i => by simpa only [j1Impl, f1] using e (.inl i), fun i => by simpa only [j2Impl, f2] using e (.inr i)⟩
  refine ⟨fun x i => Φ (⟨1, o⟩, .inl i) x, fun i => Φ (⟨1, o⟩, .inr i), fun i => M _, fun i => M _, fun y hy => ?_⟩
  obtain ⟨d, d1, d2⟩ := mvPolynomialInProof_1022 y hy
  have d3 := A d fun a => symInProof matrixIdentityEqToP (d2 (⟨1, o⟩, a)) (s1' _ _)
  refine ⟨?_, d, ⟨d1.1, d1.2.1, d3.1⟩, d3.2, fun g q => ?_⟩
  · by_cases q : y ∈ Q
    · obtain ⟨d, ⟨b1Impl, b2Impl, -⟩, b3Impl, b4Impl, -⟩ := h _ (sub (z1Impl y q))
      have hvImpl := up m m.le_succ (pow_subset_pow_left s1 (v1 y q))
      have zMod_7 := aevalMemSubmodule _ (univIdentityMemSpan _ _ hvImpl)
      obtain ⟨e, u1, primrecGtUnpair, wittVector, u4⟩ := lamGt_3 (K := K) cn matrixIdentityEqToP ofRealIdentity zMod_7 d
      have := A e fun a => mvPolynomialInProof_22 matrixIdentityEqToP (u4 _ _ _ (mvPolynomialInProof_22 matrixIdentityEqToP (b4Impl (⟨_, hvImpl⟩, a)) op (b2Impl.symm ▸ z1Impl y q) fun x t =>
        (e0 _ t).trans (E a _ le_rfl _ hvImpl hvImpl t.1))) submoduleInProof_117 e.ok.2.1 (overEqLift cn zMod_7)
      exact ⟨e, ⟨u1.trans b1Impl, by rw [wittVector, b2Impl, z2Impl y q], this.1⟩, fun _ => by rw [primrecGtUnpair, b3Impl ⟨y, q, rfl⟩, z2Impl y q], this.2⟩
    · exact ⟨d, ⟨d1.1, d1.2.1, d3.1⟩, fun t => (q t).elim, d3.2⟩
  · have := fun a => mvPolynomialInProof_22 matrixIdentityEqToP (d2 (⟨g, s2 q⟩, a)) submoduleInProof_117 d.ok.2.1 (E a _ le_rfl g (s2 q) _)
    exact ⟨fun i => by have := this (.inl i); rwa [j1Impl, f1] at this, fun i => by simpa only [j2Impl, f2] using this (.inr i)⟩

end PureShimura.GaloisActionOnPoints.EventuallyEqOfMemInterSelfTheory
