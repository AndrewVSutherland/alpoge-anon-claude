import P.PadicFrobeniusMethod.TorusFrobeniusComparison.CoprimeOneLeftEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix Dt K Polynomial IsLocalRing
open L (MvPolynomialIsHomogeneousCondition)
open Lie (IsUnitCondition)
open SubgroupZModCondition (isAlgebraicIff SingleSubmoduleSpanCoprimeData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open E (canonicalHeights_3)

theorem withZeroMultiplicative {p : ℕ} [i : Fact p.Prime] (e : Loc p) : ∃ ι : ℚ_[p] →+* ℂ, ∀ x, e.v.ν (ι x) = ‖x‖ := by
  obtain ⟨i', J, h⟩ := e.cp
  obtain rfl : i = i' := rfl
  refine ⟨J.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p]), fun x => ?_⟩
  rw [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, J.apply_symm_apply, norm_algebraMap']
variable {p n l : ℕ} [Fact p.Prime]
theorem normEqOne_23 {z : ℤ} (h : z ≠ 0) (l : z.natAbs < p) : ‖(z : ℚ_[p])‖ = 1 :=
  (Padic.norm_int_le_one z).eq_of_not_lt fun c => (Nat.le_of_dvd (Int.natAbs_pos.2 h)
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 c))).not_gt l

theorem existsPrimeLoc {a : ℂ} (h : IsAlgebraic ℚ a) : ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  rw [← hθ] at i
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  obtain ⟨Δ, hAevalGt, i'⟩ := (IsIntegral.of_mem_of_fg _ i.fg_adjoin_singleton _
    (aeval_mem_adjoin_singleton ℤ θ (p := derivative (minpoly ℤ θ)))).isAlgebraic.inv.exists_integral_multiple
  have pairIdentity := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at pairIdentity f1 i'
  refine ⟨d.natAbs + Δ.natAbs, fun p _ e ι l n s => ?_⟩
  have lieLeNorm : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := lieLeNorm θ i
  obtain ⟨w, hw⟩ := lieLeNorm _ i'
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.valuationLePow_2 _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← comapIffValuation_9]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have g0Impl : aeval θ f = 0 := Subtype.ext ((ev f).trans pairIdentity)
  have g1 : IsUnit (aeval θ (derivative f)) := isUnit_of_mul_isUnit_right (x := w) (by
    rw [show w * _ = j Δ from Subtype.ext (by
      rw [map_intCast, MulMemClass.coe_mul, hw, ev, zsmul_eq_mul, inv_mul_cancel_right₀ f1]; rfl)]
    exact (PadicInt.isUnit_iff.2 (normEqOne_23 hAevalGt (by omega))).map j)
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero mvPolynomialIsHomogeneous).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := isLocalRingIdentity_2 e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, z1Impl, z2Impl, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, g0Impl, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans g0Impl)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [z1Impl, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (z2Impl.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.valuationLePow_2 _).2 (by rw [← x, n, norm_div, normEqOne_23 d0 (by omega), div_one]; exact z.2)⟩

variable {H : SingleSubmoduleSpanCoprimeData n l}
theorem gEqDiagonal {t : FlipCondition n ℚ_[p]} (h : t ∈ ChevalleyGroups.T H ⊤) : ∃ (ν : Fin l → ℤ) (d : MatrixMvPolynomialCondition n ℚ_[p]), t = diagonal d ∧
    ∀ i, ‖d i‖ = (p : ℝ)⁻¹ ^ (H.wt i ⬝ᵥ ν) := by
  have p0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)
  induction h using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨ν, z, -, -, rfl⟩ := h
    exact ⟨z.1.valuation • ν, _, rfl, fun i => by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, Padic.norm_eq_zpow_neg_valuation z.ne_zero, dotProduct_smul, smul_eq_mul,
        _root_.zpow_mul, ← _root_.inv_zpow']⟩
  | one => exact ⟨0, 1, diagonal_one.symm, fun i => by simp⟩
  | mul a b _ _ h h' =>
    obtain ⟨ν, d, rfl, e⟩ := h
    obtain ⟨ν', d', rfl, e'⟩ := h'
    exact ⟨ν + ν', _, diagonal_mul_diagonal _ _, fun i => by rw [norm_mul, e, e', dotProduct_add, zpow_add₀ p0]⟩
theorem subalgebraEqDiagonal (σ : ChevalleyGroups.Std H) (ν : Fin l → ℤ) : ∃ h : MatrixMvPolynomialCondition n ℂ, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H h ∧ ad H.L ℂ h = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by
  have γ : ChevalleyGroups.TwoFamGenSymData H ℂ := σ.valuationLtOne le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨h, e⟩ := γ.valuationBound_6 (δ := diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ)) fun i => Matrix.ext fun k j => by
    rw [diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', L.matrixMapSmulEq, ChevalleyGroups.derivativeEqCoeff, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, map_apply, smul_eq_mul]
    by_cases c : H.L.c i k j = 0
    · simp [c]
    · rw [H.grImpl i j k c, add_dotProduct, Int.cast_add]; ring
  exact ⟨h, fun i o => γ.valueEqZero_7 (S := {0}) (fun a b c => by
    rw [← e]; exact diagonal_apply_ne _ fun z => c (by rw [z, sub_self]; rfl)) o, e.symm⟩
theorem diagonalEqG (σ : ChevalleyGroups.Std H) {g : FlipCondition n ℂ} (a : MvPolynomialIsHomogeneousCondition H.L g) (f : ∀ x, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H x → g *ᵥ x = x) : diagonal g.diag = g :=
  IsDiag.diagonal_diag fun i j o => by
    by_cases z : H.wt j = 0
    · have := congrFun (f (Pi.single j 1) fun k c => Pi.single_eq_of_ne (fun e : k = j => c (by rw [e]; exact z)) _) i
      rwa [mulVec_single_one, Pi.single_eq_of_ne o] at this
    by_contra c
    refine o (H.one j i (funext fun k => ?_) z).symm
    obtain ⟨h, h1, h2⟩ := subalgebraEqDiagonal σ (Pi.single k 1)
    have := congrFun₂ (a h) i j
    rw [f h h1, h2, mul_diagonal, diagonal_mul, mul_comm] at this
    simpa using mul_right_cancel₀ c this
theorem isUnitOfMulEqOne_2 {R : Type} [CommRing R] {L L' : LieLattice n} {P Q g : FlipCondition n R} (i : P * Q = 1) (e : ∀ x, P * ad L R x = ad L' R (P *ᵥ x) * P)
    (h : MvPolynomialIsHomogeneousCondition L' g) : MvPolynomialIsHomogeneousCondition L (Q * g * P) := fun x => (IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
  have k : P * (Q * g * P) = g * P := by rw [← mul_assoc, ← mul_assoc, i, one_mul]
  rw [← mul_assoc, k, ← mul_assoc P, e, mul_assoc _ P (_ * P), k, mulVec_mulVec, k, mul_assoc, e, ← mul_assoc, h, mulVec_mulVec,
    mul_assoc])

variable {D : Dt}
variable (D p) in
def subgroupInProof_4 : Submonoid (FlipCondition D.n ℚ) where
  carrier := {β | (∃ j, DenEqvCondition D D (p ^ j) β) ∧ matrixInProof_10 p β ∈ existsSingle D p 3}
  one_mem' := ⟨⟨0, botLtIdentity⟩, by rw [matrixIdentity_22]; exact oneMemExistsSingle⟩
  mul_mem' := fun ⟨⟨i, a⟩, b⟩ ⟨⟨j, a'⟩, b'⟩ => ⟨⟨i + j, by rw [pow_add]; exact mulApplyOfRealAdd a a'⟩, by rw [matrixIdentity_17]; exact mulMemExistsSingle b b'⟩
theorem subgroupBound_7 (derivationCondition_2 : E.DerivationCondition) (notBallCountable : E.SubfieldExplicitInequalities D) (h3 : 3 < p) :
    U D.L ℚ_[p] ≤ ((subgroupInProof_4 p D).map (Rat.castHom ℚ_[p]).mapMatrix).topologicalClosure := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨Z, z, rfl⟩
  refine (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun ε ε0 => ?_
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', a4Impl, ackBound_2⟩, ackBound_3⟩, a7⟩ := derivationCondition_2 D p 3 Z notBallCountable three_pos (c3Impl h3) z ε ε0
  have k := addIff_2.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, fderivIdentityMulNonsingInv_2 a1 a3, ⟨A, a4Impl⟩, A', ackBound_2⟩
  exact ⟨_, ⟨α, ⟨⟨j, k⟩, matrixMemExistsSingle k ackBound_3⟩, rfl⟩, (dist_pi_lt_iff ε0).2 fun i => (dist_pi_lt_iff ε0).2 fun j =>
    (dist_eq_norm' _ _).trans_lt (a7 i j)⟩
theorem existsCoprime_2 {d : ℕ} {α : FlipCondition D.n ℚ} (h : DenEqvCondition D D d α) (i : ∀ i j, ‖(α i j : ℚ_[p])‖ ≤ 1) : ∃ d', Nat.Coprime d' p ∧ DenEqvCondition D D d' α := by
  obtain ⟨-, h1, h2, h3, -⟩ := addIff_2.1 h
  obtain ⟨d, A, d0, d1, e⟩ := finitePlaceEqAlgebraMap (p := 0) {⟨⟨p, mvPolynomialIsHomogeneous⟩, mvPolynomialIsHomogeneous.ne_zero⟩} one_pos (α := α) (by
    rintro _ rfl; rw [Nat.cast_one, norm_one]; exact i)
  have c := (mvPolynomialIsHomogeneous.coprime_iff_not_dvd.2 (d1 _ rfl)).symm
  rw [Nat.cast_one, one_smul] at e
  have k := congrArg det (MvPolynomialIsHomogeneousCondition.isKillingDistinct h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_left_eq_self₀, or_iff_left (L.detNeZero D.mem)] at k
  obtain ⟨s, hs⟩ : ∃ s : ℤ, α.det = s := (mul_self_eq_one_iff.1 k).elim (fun e => ⟨1, by simpa using e⟩) fun e => ⟨-1, by simpa using e⟩
  have z : ∀ (s : ℤ) (A : FlipCondition D.n ℤ), isAlgebraicIff (s • A) = (s : ℚ) • isAlgebraicIff A := fun s A => Matrix.ext fun _ _ => Int.cast_mul _ _
  refine ⟨d * d ^ (Fintype.card (Fin D.n) - 1), c.mul_left (c.pow_left _), addIff_2.2 ⟨by positivity, h1, h2, h3,
    ⟨(d ^ (Fintype.card (Fin D.n) - 1) : ℤ) • A, ?_⟩, (d * s) • A.adjugate, ?_⟩⟩
  · rw [z, ← e, smul_smul, mul_comm]; norm_cast
  · rw [z, show isAlgebraicIff A.adjugate = (isAlgebraicIff A).adjugate from (Int.castRingHom ℚ).map_adjugate A, ← e, adjugate_smul,
      inv_eq_right_inv (B := α.det • α.adjugate) (by rw [mul_smul_comm, mul_adjugate, smul_smul, k, one_smul]), smul_smul, smul_smul, hs]
    congr 1
    push_cast
    ring

theorem canonicalHeightsLeOne (derivationCondition_2 : E.DerivationCondition) (notBallCountable : E.SubfieldExplicitInequalities D) (h3 : 3 < p) {v : FlipCondition D.n ℚ_[p]} (h : v ∈ U D.L ℚ_[p]) (A B : FlipCondition D.n ℚ_[p])
    (k : ∀ i j, ‖(A * v * B) i j‖ ≤ 1) : ∃ γ ∈ subgroupInProof_4 p D, ∀ i j, ‖(A * canonicalHeights_3 γ * B : FlipCondition D.n ℚ_[p]) i j‖ ≤ 1 := by
  have o : IsOpen (⋂ i, ⋂ j, (fun x : FlipCondition D.n ℚ_[p] => (A * x * B) i j) ⁻¹' Metric.closedBall 0 1) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j)
  obtain ⟨_, x1, γ, x2Impl, rfl⟩ := _root_.mem_closure_iff.1 (subgroupBound_7 derivationCondition_2 notBallCountable h3 h) _ o
    (Set.mem_iInter₂.2 fun i j => Set.mem_preimage.2 (mem_closedBall_zero_iff.2 (k i j)))
  exact ⟨γ, x2Impl, fun i j => mem_closedBall_zero_iff.1 (Set.mem_preimage.1 (Set.mem_iInter₂.1 x1 i j))⟩
theorem vanishingIdealIff {R : Type} [Ring R] {A V B P Q U T W : R} (i : P * Q = 1) (u : P * U = V * P) (b : B * P = P * (T * W)) :
    P * (Q * A * P * (U * T)) * W * Q = A * V * B := by
  linear_combination (norm := noncomm_ring) i * A * P * U * T * W * Q + A * u * T * W * Q - A * V * b * Q + A * V * B * i
theorem diagonalMemToSubring {V : ValuationSubring ℂ} {d : MatrixMvPolynomialCondition n ℂ} (h : ∀ i, d i ∈ V) : diagonal d ∈ V.toSubring.matrix := fun i j => by
  show diagonal d i j ∈ V
  rw [diagonal_apply]
  split_ifs
  exacts [h i, zero_mem V]
theorem linearMapKer {𝔱 : CoeffConstantZeroCondition n} {β : FlipCondition n ℚ} (h : ∀ a ∈ 𝔱, β *ᵥ a = a) {x : MatrixMvPolynomialCondition n ℂ} (m : x ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition n ℝ)))) :
    idealEqFinrank β *ᵥ x = x := by
  refine LinearMap.mem_eqLocus.1 ((Submodule.span_le (p := LinearMap.eqLocus (idealEqFinrank β).mulVecLin .id)).2 ?_ m)
  rintro _ ⟨y, m, rfl⟩
  have : matrixInProof_4 β *ᵥ y = y := LinearMap.mem_eqLocus.1 ((L.submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 β).mulVecLin .id)).2
    (fun a m => (L.matrixIdentity_8 β a).trans (congrArg isAdicCompleteIdeal (h a m))) m)
  have e : idealEqFinrank β = (matrixInProof_4 β).map Complex.ofReal := Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
  show idealEqFinrank β *ᵥ comapIdentity y = comapIdentity y
  rw [e, ← L.comapIdentityEqOfReal, this]
theorem mulEqDiagonal_13 {C : D.BaseBaseIsAlgebraicYData} (e : padicAlgCl D C p) {H : SingleSubmoduleSpanCoprimeData D.n l} (σ : ChevalleyGroups.Std H) {P Q : FlipCondition D.n ℂ} (i₀ : P * Q = 1)
    (e₀ : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P)
    (caImpl : ∀ x, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H x → P *ᵥ x ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 e.𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ)))) (ν : Fin l → ℤ) :
    ∃ β ∈ subgroupInProof_4 p D, ∃ w, idealEqFinrank β * P = P * diagonal w ∧ ∀ i, w i / (p : ℂ) ^ (H.wt i ⬝ᵥ ν) ∈ e.w.V := by
  obtain ⟨h₀, h1, h2⟩ := subalgebraEqDiagonal σ ν
  have eg : ad D.L ℂ (P *ᵥ h₀) * P = P * diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by rw [← e₀, h2]
  have fromBlocksInProof_2 := mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i₀)
  have ev : ∀ (A : FlipCondition D.n ℂ) w, A * P = P * diagonal w → ∀ i, A *ᵥ P *ᵥ Pi.single i 1 = w i • P *ᵥ Pi.single i 1 := fun A w k i => by
    rw [mulVec_mulVec, k, ← mulVec_mulVec, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', mulVec_smul]
  obtain ⟨β, ⟨j, hAevalEqDFunLike⟩, hCardEqPolynomialIdentity, hCardEqPolynomialIdentity_2, hFinrankEqBy_7⟩ := e.oneLtLog.mvPolynomialEqLam _ (caImpl _ h1) fun x μ x0 c => by
    obtain ⟨x, rfl⟩ : ∃ y, P *ᵥ y = x := ⟨Q *ᵥ x, by rw [mulVec_mulVec, i₀, one_mulVec]⟩
    obtain ⟨i, c'⟩ := Function.ne_iff.1 (show x ≠ 0 from fun z => x0 (by rw [z, mulVec_zero]))
    rw [mulVec_mulVec, eg, ← mulVec_mulVec, ← mulVec_smul] at c
    exact ⟨_, mul_right_cancel₀ c' ((congrFun (fromBlocksInProof_2 c) i).symm.trans (mulVec_diagonal _ _ i))⟩
  have dg : idealEqFinrank β * P = P * diagonal (Q * idealEqFinrank β * P).diag := by
    rw [diagonalEqG σ (isUnitOfMulEqOne_2 (g := idealEqFinrank β) i₀ e₀ (mapMatrixInProof (Rat.castHom ℂ) hAevalEqDFunLike.2.1.1)) fun x m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, linearMapKer hCardEqPolynomialIdentity (caImpl x m), mulVec_mulVec, mul_eq_one_comm.1 i₀, one_mulVec], ← mul_assoc,
      ← mul_assoc, i₀, one_mul]
  refine ⟨β, ⟨⟨j, hAevalEqDFunLike⟩, matrixMemExistsSingle hAevalEqDFunLike hCardEqPolynomialIdentity_2⟩, _, dg, fun i => (e.w.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, map_zpow₀, hFinrankEqBy_7 _ _ _ (fun z => one_ne_zero (α := ℂ) (Pi.single_eq_zero_iff.1 (fromBlocksInProof_2 (z.trans (mulVec_zero _).symm))))
    (ev _ _ eg i) (ev _ _ dg i)]
  exact div_self_le_one _

theorem factorialBoundRel (rel : ChevalleyGroups.MvPolynomialCardCondition) (aut : ChevalleyGroups.SubfieldCountableCondition) (matrixEqSubmodule : ChevalleyGroups.ForAllDataValuationSubringCondition_2) (derivationCondition_2 : E.DerivationCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) : MemOfEqOfMemCondition := fun D C g s => by
  have notBallCountable := (derivationEqTop D _ s g.factorialBound).1
  obtain ⟨σ, u₀, al, e₀, caImpl⟩ := g.derivationEqTop
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, matrixEqSubmodule⟩ := matrixEqSubmodule _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, hIsAlgebraicIdentity⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : FlipCondition D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  choose c hc using fun x : Fin D.n × Fin D.n => existsPrimeLoc (al x.1 x.2)
  choose c' hc' using fun x : Fin D.n × Fin D.n => existsPrimeLoc (hIsAlgebraicIdentity x.1 x.2)
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := withZeroMultiplicative e.toLoc
  have algebraMapIdentity_5 : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.tosubgroupInProof_12.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P colIdentityMemValuationSubring BinaryPolynomialImpl using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ algebraMapIdentity_5 i j)
  obtain ⟨P, colIdentityMemValuationSubring⟩ : ∃ P, ι.mapMatrix P = e.tosubgroupInProof_12.P₀ := ⟨P, Matrix.ext colIdentityMemValuationSubring⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext IsNoetherianRingIsAlgebraicCondition⟩
  rw [← colIdentityMemValuationSubring] at e₀ caImpl i₀ BinaryPolynomialImpl
  have ijImpl : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := ijImpl (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.tosubgroupInProof_12.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => ijImpl (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), algebraMapIdentity_2, algebraMapIdentity_2, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have matrixInProof_178 : ∀ β, ι.mapMatrix (φ β) = idealEqFinrank β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → ChevalleyGroups.SubringLamCondition c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.valuationLePow_2 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (mvPolynomialIsHomogeneous.coprime_iff_not_dvd.2 (mt mvPolynomialIsHomogeneous.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have amInProof : ∀ c, c < p → ChevalleyGroups.SubringLamCondition c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (amInProof c₁ (by omega))
  obtain ⟨-, addBound, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, k1Impl, k2Impl⟩ := ((aut _ (amInProof c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (mulEqOne_3 h)).map φ)).mul (.of_mul_eq_one _ i₁), isUnitOfMulEqOne_2 i₁ e₁ (mapMatrixInProof _ h.2.1.1)⟩).exists
  obtain ⟨k', k3, k4⟩ := (r2 k (r1 ▸ k1Impl)).2.2
  obtain ⟨u, u1, t, t1, k₀, k5, rfl⟩ := (matrixEqSubmodule ⊤ _ _ (ok c₃ (by omega)) k' k3).2
  obtain ⟨k₁, k6, frameInProof_6⟩ := (addBound k₀ k5).2.2
  obtain ⟨b, b1Impl, b2Impl⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← b2Impl, mul_smul, k2Impl, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← frameInProof_6, ← mul_assoc (u * t),
      ← mul_assoc k, k4, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem b1Impl (intCast_mem _ _)) (addBound k₁ k6).2.1
  obtain ⟨v, v1, v2⟩ := mulIdentity_110 i₁ e₁ (subalgebraBound_3 σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := gEqDiagonal t1
  obtain ⟨β, hAevalEqDFunLike, w, dg, hCardEqPolynomialIdentity⟩ := mulEqDiagonal_13 e σ i₀ e₀ caImpl ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero
  have mvPowerSeriesConstantCoeff_5 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := diagonalMemToSubring fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.tosubgroupInProof_12.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (hCardEqPolynomialIdentity i) ((e.valuationLePow_2 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have subIff : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := BinaryPolynomialImpl
  have MatrixIntermediateFieldCondition_4 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := valuationSubringInProof_4
  have m₃ := mul_mem (mul_mem (mul_mem subIff m₁) m₂) MatrixIntermediateFieldCondition_4
  rw [map_mul, map_mul, map_mul, map_mul, vanishingIdealIff (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [matrixInProof_178, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (mvPowerSeriesConstantCoeff_5 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, x2Impl, x1⟩ := canonicalHeightsLeOne derivationCondition_2 notBallCountable h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.valuationLePow_2 _).1 (m₃ i j))
  obtain ⟨⟨j, y1Impl⟩, y2⟩ := mul_mem x2Impl hAevalEqDFunLike
  obtain ⟨d', z1Impl, z2Impl⟩ := existsCoprime_2 (p := p) (mulApplyOfRealAdd h y1Impl) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, z1Impl, z2Impl, addIff y1Impl, eqvInProof_5 three_pos (by rw [← matrixIdentity_45 y1Impl, matrixIdentity_22]; exact (existsSingleMembership h3 y2).2.1),
    by rw [mul_assoc, mulEqOne_3 y1Impl, mul_one]⟩

end PureShimura.PadicFrobenius.B
