import P.MumfordTateHeights.ThetaFunctions.FinrankBound

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField OptimalSubvarieties.ThetaGaloisOrbits
open ThetaFunctions (subringIdentity detIdentity toSubmoduleInProof finrankIdentity subringInProof_7 intermediateFieldInProof addSubmonoidInProof Std SubringCondition_5 mulMemOfReal IsRat isAlgebraicIff matrixInProof_4 subalgebraEnd_2 MatrixDerivationCondition polynomialIdentity)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}

theorem sumEqZero_26 (q1Impl : IsNoetherianRingIsAlgebraicCondition) (k : snocLast) [NumberField k] {T R C : Type} [AddCommGroup T] [Finite T] [Fintype R] [Finite C]
    (S₀ : AddSubgroup T) (w : T) (n ν ρ : ℕ) (π : C → T) (Φ : R → C → ℂ) (η ε : ℝ) (y : Fin (2 * ρ + 1) → R)
    (h1 : 2 ^ n • w ∈ S₀) (h2 : Nat.card {x : T // 2 • x = 0} ≤ ν) (hValuePos_3 : 0 ≤ η) (ε0 : 0 < ε)
    (h3 : ∀ b, IsAlgebraicSubringCondition (Φ · b) ∧ (Φ · b) ≠ 0 ∧ sInfAlg (Φ · b) ≤ η)
    (h4 : ∀ σ, subgroupRingAut k σ → ∃ φ : T ≃ₗ[ℤ] T, (∀ x ∈ S₀, φ x ∈ S₀) ∧ ∃ (p : R ≃ R) (f : C ≃ C), ∀ b, π (f b) = φ (π b) ∧
      ∃ c, ∀ a, σ (Φ a b) = c * Φ (p a) (f b))
    (h5 : ∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (b : C) (j : ℤ),
      (∀ b', π b' - (π b - j • w) ∈ S₀ → ∑ i, ξ i * Φ (a i) b' = 0) →
        ‖∑ i, ξ i * Φ (a i) b‖ ≤ ε * ((∑ i, ‖ξ i‖) * ⨆ a, ‖Φ a b‖))
    (h6Impl : ∃ P : Finset C, P.card ≤ ρ ∧ ∀ b, π b ∈ S₀ → ∃ p ∈ P, ∃ c : ℂ, ∀ i, Φ (y i) b = c * Φ (y i) p)
    (h7 : 2 * ν * Module.finrank ℚ k * (η + Real.log (2 * ρ + 1)) < -Real.log ε) :
    ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ b (j : ℤ), π b - j • w ∈ S₀ → ∑ i, ξ i * Φ (y i) b = 0 := by
  obtain ⟨K, _, _, le, hK, ex⟩ := ThetaFunctions.finBasisUniv k (Set.range fun p : R × C => Φ p.1 p.2) (Set.finite_range _) (by
    rintro _ ⟨p, rfl⟩
    exact ((h3 p.2).1 p.1).isIntegral)
  have : NumberField K := {}
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : R → C → K, Φ = fun a b => (Ψ a b : ℂ) := ⟨fun a b => ⟨_, hK ⟨(a, b), rfl⟩⟩, rfl⟩
  have : Finite (T ≃ₗ[ℤ] T) := DFunLike.finite _
  obtain ⟨G, hG, instLogDetMax⟩ := finrankBound_50 k K le (A := T ≃ₗ[ℤ] T) ⟨⟨{γ | (∀ x ∈ S₀, γ.2 x ∈ S₀) ∧ ∃ (p : R ≃ R) (f : C ≃ C),
      ∀ b, π (f b) = γ.2 (π b) ∧ ∃ c, c ≠ 0 ∧ ∀ a, γ.1 (Ψ a b) = c * Ψ (p a) (f b)}, by
      rintro γ δ ⟨a1, p, f, a2⟩ ⟨b1Impl, q, e, b2Impl⟩
      refine ⟨fun x hx => a1 _ (b1Impl x hx), q.trans p, e.trans f, fun b => ⟨(a2 _).1.trans (congrArg _ (b2Impl b).1), ?_⟩⟩
      obtain ⟨c, c0, hc⟩ := (a2 (e b)).2
      obtain ⟨d, d0, hd⟩ := (b2Impl b).2
      exact ⟨γ.1 d * c, mul_ne_zero ((map_ne_zero _).2 d0) c0, fun a =>
        (congrArg γ.1 (hd a)).trans (by rw [map_mul, hc, mul_assoc]; rfl)⟩⟩,
      fun _ h => h, .refl _, .refl _, fun b => ⟨rfl, 1, one_ne_zero, fun a => (one_mul _).symm⟩⟩ fun σ hσ => by
    obtain ⟨σ', e⟩ := ex σ
    obtain ⟨φ, a1, p, f, a2⟩ := h4 σ' fun x hx => (e ⟨x, le hx⟩).trans (congrArg _ (hσ _ hx))
    refine ⟨φ, a1, p, f, fun b => ⟨(a2 b).1, ?_⟩⟩
    obtain ⟨c, hc⟩ := (a2 b).2
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (h3 b).2.1
    have := mul_ne_zero_iff.1 (hc a ▸ (map_ne_zero σ').2 ha)
    obtain ⟨c, rfl⟩ : ∃ d : K, d = c := ⟨σ (Ψ a b) / Ψ (p a) (f b), by
      rw [IntermediateField.coe_div, ← e, hc, mul_div_cancel_right₀ _ this.2]⟩
    exact ⟨c, fun h => this.1 (congrArg _ h), fun a => Subtype.ext ((e _).symm.trans (hc a))⟩
  let := DistribMulAction.compHom T ((MonoidHom.snd _ _).comp G.subtype)
  refine q1Impl K T G R C _ S₀ w n ν _ ρ π Ψ η ε y (fun γ => (hG γ γ.2).1) h1 h2 instLogDetMax hValuePos_3 ε0 (fun b => (h3 b).2.2)
    (fun γ => ?_) h5 h6Impl h7
  obtain ⟨-, p, f, h⟩ := hG γ γ.2
  choose h c c0 hc using h
  exact ⟨p, f, fun b => c b, fun b => ⟨fun e => c0 b (Subtype.ext e), h b, fun a => congrArg Subtype.val (hc b a)⟩⟩

def matrixEqAeval (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (a x : ι → ZMod (2 * N ^ 2)) : (ι → ℝ) → ℂ :=
  subringInProof_7 E (finrankIdentity N fun i => (x i).val) (subringInProof_7 E (finrankIdentity N fun i => (a i).val) θ)

omit [Fintype ι] [DecidableEq ι] in
theorem yIdentity_7 {N : ℕ} (h : 0 < N) (x : ι → ZMod (2 * N ^ 2)) : polynomialIdentity N (fun i => (x i).val) = x := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  ext i
  simp [polynomialIdentity]

def comapInProof_2 (N : ℕ) : (ι → ℤ) →+ ι → ZMod (2 * N ^ 2) := (Int.castAddHom _).compLeft ι

theorem comapEqSubring (T : intermediateFieldInProof E J θ) {N : ℕ} (h : 0 < N) (a x : ι → ℤ) :
    matrixEqAeval E θ N (comapInProof_2 N a) (comapInProof_2 N x) = subringInProof_7 E (finrankIdentity N x) (subringInProof_7 E (finrankIdentity N a) θ) := by
  rw [matrixEqAeval, symIdentity_6, symIdentity_6, ← finrankIdentityIdentity_3, ← finrankIdentityIdentity_3, subringIdentityIdentity_12 h (a' := a) (b' := x) (yIdentity_7 h (comapInProof_2 N a)) (yIdentity_7 h (comapInProof_2 N x)),
    transcendentalResidueField T h (a' := x + a) (((comapInProof_2 N).map_add _ _).trans ((congrArg₂ _ (yIdentity_7 h (comapInProof_2 N x)) (yIdentity_7 h (comapInProof_2 N a))).trans
      ((comapInProof_2 N).map_add x a).symm))]

theorem comapIdentity_25 (T : intermediateFieldInProof E J θ) {N : ℕ} (h : 0 < N) {σ : ℂ ≃+* ℂ} {u w c} (H : FinrankIdentitySubringIdentity E θ N σ u w c) (j : ℤ) (x : ι → ℤ) :
    ∃ s, ∀ a, σ (matrixEqAeval E θ N (comapInProof_2 N a) (comapInProof_2 N x) (((j : ℝ) / N) • w)) =
      s * matrixEqAeval E θ N (comapInProof_2 N (u *ᵥ a)) (comapInProof_2 N (j • c + u *ᵥ x)) (((j : ℝ) / N) • w) := by
  obtain ⟨s, hs⟩ := H.1 j
  refine ⟨s * (ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N (u *ᵥ x)) (finrankIdentity N (j • c)) / 2) / ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N (j • c)) (((j : ℝ) / N) • w) / 2)), fun a => ?_⟩
  have e := congrFun (symIdentity_6 (E := E) (finrankIdentity N (j • c)) (finrankIdentity N (u *ᵥ x)) (subringInProof_7 E (finrankIdentity N (u *ᵥ a)) θ)) (((j : ℝ) / N) • w)
  rw [subringInProof_7, symIdentity_6, ← finrankIdentityIdentity_3, ← finrankIdentityIdentity_3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at e
  rw [comapEqSubring T h, comapEqSubring T h, symIdentity_6, ← finrankIdentityIdentity_3, Pi.smul_apply, smul_eq_mul, map_mul, subringIdentityIdentity_18 H, hs, mulVec_add, smul_add,
    show ((j : ℝ) / N) • toSubmoduleInProof c = finrankIdentity N (j • c) from funext fun i => by simp [finrankIdentity, toSubmoduleInProof]; ring, mul_left_comm, mul_assoc,
    div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ (inrNeZero _)]

theorem zModEqComap (T : intermediateFieldInProof E J θ) {N : ℕ} (h : 0 < N) {σ : ℂ ≃+* ℂ} {u w c} (H : FinrankIdentitySubringIdentity E θ N σ u w c) :
    ∃ U : (ι → ZMod (2 * N ^ 2)) ≃ₗ[ZMod (2 * N ^ 2)] ι → ZMod (2 * N ^ 2), ∀ a, U (comapInProof_2 N a) = comapInProof_2 N (u *ᵥ a) := by
  obtain ⟨x, y, e⟩ := (ThetaFunctions.analyticAtAnalyticAt ι E 0 σ u N h).2 T.mNePolynomial.aevalIdentity ⟨⟨0, 0, fun a => by simp⟩, subringIdentityIdentity_18 H⟩
  have : IsUnit ((Int.castRingHom (ZMod (2 * N ^ 2))).mapMatrix u).det := by
    refine .of_mul_eq_one_right (x : ZMod _) ?_
    have z : ((2 * (N : ℤ) ^ 2 : ℤ) : ZMod (2 * N ^ 2)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * N ^ 2)
    rw [← RingHom.map_det, ← Int.cast_one, ← e, Int.cast_add, Int.cast_mul, Int.cast_mul y, z, mul_zero, add_zero]
    rfl
  exact ⟨toLinearEquiv' _ (invertibleOfIsUnitDet _ this), fun a => funext fun i =>
    (RingHom.map_mulVec (Int.castRingHom _) u a i).symm⟩

omit [DecidableEq ι] in
theorem rangeIdentity_83 (y p : ι → ℝ) (f : (ι → ℝ) → ℂ) : subringInProof_7 E y f p = ThetaFunctions.eeImpl (subringIdentity E y p / 2) * f (p + y) := rfl

theorem q2Impl (h1 : PolynomialMonicCondition) (p1 : colIdentityMemValuationSubring) (q1Impl : IsNoetherianRingIsAlgebraicCondition) : valuationSubringInProof_4 := by
  refine fun ι _ _ => ⟨12 * 2 ^ Fintype.card (Option ι) + 2, fun E J θ k _ η N' R w => ?_⟩
  rw [show 4 * R + 3 = 2 * (2 * R + 1) + 1 by ring]
  intro y T inlInr_2 hOneBound_26 hw G A lo num n
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ n * N' := ⟨_, rfl⟩
  have n0 : 0 < N := hN ▸ by positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have sj : ∀ {P : (ι → ZMod (2 * N ^ 2)) → Prop}, (∀ x, P (comapInProof_2 N x)) → ∀ x, P x := fun h x => yIdentity_7 n0 x ▸ h _
  have powBoundCastInjective : ∀ j : ℤ, j ∈ Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) ↔ |(j : ℝ) / 2 ^ n| ≤ R := fun j => by
    rw [Finset.mem_Icc, ← abs_le, abs_div, div_le_iff₀ (by positivity), abs_of_pos (a := (2 : ℝ) ^ n) (by positivity)]
    norm_cast
  replace A : ∀ j : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n), AlgImpl (isAlgClosedIsLocalRing E θ N (((j : ℝ) / 2 ^ n) • w)) ∧
      sInfAlg (isAlgClosedIsLocalRing E θ N (((j : ℝ) / 2 ^ n) • w)) ≤ η := fun j => by
    have := A N n0 (hN ▸ dvd_mul_left _ _) (j / 2 ^ n) (by exact_mod_cast (powBoundCastInjective j).1 j.2)
    exact_mod_cast this
  choose t t0 ht using fun j => (xDistinct_2 (A j).1).2
  have f1 : ∀ a : ι → ℤ, finrankIdentity N (2 ^ n • a) = finrankIdentity N' a := fun a => hN ▸ finrankIdentityIdentity (by positivity) N' a
  have f2 : ∀ a : ι → ℤ, finrankIdentity N (N • a) = toSubmoduleInProof a := finrankIdentityEqToSubmodule n0
  have oneLtValuation : ∀ x a p, ‖matrixEqAeval E θ N (comapInProof_2 N (2 ^ n • a - x)) (comapInProof_2 N x) p‖ = ‖subringInProof_7 E (finrankIdentity N' a) θ p‖ := fun x a p => by
    rw [comapEqSubring T n0, symIdentity_6, ← finrankIdentityIdentity_3, add_sub_cancel, f1, Pi.smul_apply, norm_smul, normEqExp, one_mul]
  let ψ : ℤ × (ι → ℤ) →+ ZMod (2 * N ^ 2) × (ι → ZMod (2 * N ^ 2)) :=
    .prodMap (2 ^ n • Int.castAddHom _) (N • N' • comapInProof_2 N)
  have hψ : ∀ i z, ψ (i, z) = (((2 ^ n * i : ℤ) : ZMod _), comapInProof_2 N (N • N' • z)) := fun i z =>
    Prod.ext (by simp [ψ]) (by rw [map_nsmul, map_nsmul]; rfl)
  clear_value ψ
  refine (sumEqZero_26 q1Impl k ψ.range (1, 0) n (2 ^ Fintype.card (Option ι)) (2 * R + 1)
    (fun b : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) × _ => ((b.1 : ℤ), b.2))
    (fun a b => t b.1 * matrixEqAeval E θ N a b.2 (((b.1 : ℝ) / 2 ^ n) • w)) η (Real.exp (η - R / 2)) (fun i => comapInProof_2 N (2 ^ n • y i))
    ⟨(1, 0), by clear * - hψ; simp [hψ]⟩ ?_ (by linarith) (Real.exp_pos _) (fun ⟨j, x⟩ => ?_) (fun σ hσ => ?_) (fun a ξ ⟨j₀, x⟩ j h => ?_)
    ?_ ?_).imp fun ξ ⟨hOneIdentity_16, H⟩ => ⟨hOneIdentity_16, fun j hj a => ?_⟩
  rotate_right
  · have := H (⟨j, Finset.mem_Icc.2 (abs_le.1 hj)⟩, comapInProof_2 N (N • N' • a)) j ⟨(0, a), by clear * - hψ; simp [hψ]⟩
    simp only [comapEqSubring T n0, f1, f2] at this
    simp only [rangeIdentity_83 (toSubmoduleInProof _), mul_left_comm (ξ _), ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (t0 _))).resolve_left (inrNeZero _)
  · refine le_trans (Nat.card_le_card_of_injective (fun x => ⟨fun o => o.elim x.1.1 x.1.2, funext fun o => by
      cases o
      exacts [congrArg Prod.fst x.2, congrFun (congrArg Prod.snd x.2) _]⟩) fun x y h => ?_)
      ((ThetaFunctions.sMembership_15 (Option ι)).2 N n0)
    have := congrFun (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (this none) (funext fun i => this (some i)))
  · induction x using sj with | _ x => ?_
    have le := h1.1 _ _ (fun a => t j * matrixEqAeval E θ N a (comapInProof_2 N x) (((j : ℝ) / 2 ^ n) • w)) _ 0
      (mBound_3 (y := t j • isAlgClosedIsLocalRing E θ N (((j : ℝ) / 2 ^ n) • w)) (sj fun a => by
        obtain ⟨z, c, z1Impl, e⟩ := powEqSubring T n0 (x + a)
        refine ⟨ThetaFunctions.eeImpl (subringIdentity E (finrankIdentity N a) (finrankIdentity N x) / 2) * z, 2 * (N * N), c, by positivity, by
          rw [mul_pow, ThetaFunctions.D.subringIdentityEqOne_2 E n0 n0, ← mul_assoc, pow_mul, z1Impl, one_pow, one_mul], ?_⟩
        rw [comapEqSubring T n0, symIdentity_6, ← finrankIdentityIdentity_3, Pi.smul_apply, e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring))
    obtain ⟨z, hz⟩ := Function.ne_iff.1 T.ne
    obtain ⟨a, ha⟩ := lo (((j : ℝ) / 2 ^ n) • w) z
    have ne : (fun a => t j * matrixEqAeval E θ N a (comapInProof_2 N x) (((j : ℝ) / 2 ^ n) • w)) ≠ 0 := fun h => by
      rw [← oneLtValuation x, (mul_eq_zero.1 (congrFun h _)).resolve_left (t0 j), norm_zero, mul_zero] at ha
      exact hz (norm_le_zero_iff.1 ha)
    have s := (h1.2.1 _ _ (A j).1).1 _ (t0 j)
    exact ⟨le.1 (ht j), ne, (le.2 s.1 ne).2.trans (by rw [s.2, Nat.cast_zero, add_zero]; exact (A j).2)⟩
  · obtain ⟨u, b, H⟩ := G σ hσ N n0
    obtain ⟨U, hU⟩ := zModEqComap T n0 H
    let φ := ((LinearEquiv.refl _ (ZMod (2 * N ^ 2))).skewProd U
      (LinearMap.toSpanSingleton _ _ (comapInProof_2 N (N' • N' • b)))).restrictScalars ℤ
    have hφ : ∀ (j : ℤ) x, φ (j, comapInProof_2 N x) = ((j : ZMod _), comapInProof_2 N ((j * N') • N' • b + u *ᵥ x)) := fun j x => by
      simp only [φ, LinearEquiv.restrictScalars_apply, LinearEquiv.skewProd_apply, LinearEquiv.refl_apply, hU,
        LinearMap.toSpanSingleton_apply, Int.cast_smul_eq_zsmul, map_add, mul_smul, natCast_zsmul, map_zsmul, add_comm]
    refine ⟨φ, ?_, U.toEquiv, Equiv.prodCongrRight fun j => U.toEquiv.trans (Equiv.addRight
      (((j : ℤ) : ZMod (2 * N ^ 2)) • comapInProof_2 N (N' • N' • b))), fun ⟨j, x⟩ => ⟨rfl, ?_⟩⟩
    · rintro _ ⟨⟨i, z⟩, rfl⟩
      refine ⟨(i, i • b + u *ᵥ z), ?_⟩
      rw [hψ, hψ, hφ, mulVec_smul, mulVec_smul, smul_add, smul_add]
      congr 3
      ext l
      simp [hN]
      ring
    · induction x using sj with | _ x => ?_
      obtain ⟨s, hs⟩ := comapIdentity_25 T n0 H (j * N') x
      rw [show (((j * N' : ℤ) : ℝ) / N) = j / 2 ^ n by
        rw [hN]; push_cast; exact mul_div_mul_right _ _ (by positivity)] at hs
      refine ⟨σ (t j) * s / t j, sj fun a => ?_⟩
      change _ = _ * (t j * matrixEqAeval E θ N (U _) (φ (j, comapInProof_2 N x)).2 (((j : ℝ) / 2 ^ n) • w))
      rw [map_mul, hs, hU, hφ, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (t0 j)]
  · induction x using sj with | _ x => ?_
    obtain ⟨-, a2, a3⟩ := ThetaFunctions.submoduleMatrix_30 ι E J
    have evalEqSuccAbove := norm_pos_iff.2 (t0 j₀)
    have := p1 ι E J _ (Real.exp η * ((∑ i, ‖ξ i‖) * ⨆ a, ‖t j₀ * matrixEqAeval E θ N a (comapInProof_2 N x) (((j₀ : ℝ) / 2 ^ n) • w)‖))
      ((j₀ - j) / 2 ^ n) 0 w R (a3 _ (fun i => ξ i * t j₀) (fun i => matrixEqAeval E θ N (a i) (comapInProof_2 N x)) fun i => a2 _ _ (a2 _ _ T.differentiableAtGtTop))
      (fun z => ?_) ((eq_or_ne w 0).elim (by rintro rfl; simp [detIdentity, subringIdentity]) fun h => (T.mNePolynomial.pos w h).le) hw
      (fun i hi => ?_) _ ((powBoundCastInjective _).1 j₀.2)
    · simp only [zero_add, mul_assoc] at this
      exact this.trans_eq (by rw [sub_eq_add_neg, Real.exp_add]; ring)
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_assoc, norm_mul, mul_left_comm, norm_mul, matrixEqAeval, subringInProof_7, subringInProof_7, norm_mul, norm_mul, normEqExp, normEqExp, one_mul, one_mul]
      obtain ⟨c, hc⟩ := lo (((j₀ : ℝ) / 2 ^ n) • w) (z + _ + _)
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc evalEqSuccAbove.le).trans ?_) (norm_nonneg _)
      rw [mul_left_comm, ← oneLtValuation x, ← norm_mul]
      exact mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun a => ‖t j₀ * matrixEqAeval E θ N a (comapInProof_2 N x) _‖) _) (Real.exp_pos _).le
    · have e : ((j₀ : ℝ) - j) / 2 ^ n + i = (j₀ - j + 2 ^ n * i : ℤ) / 2 ^ n := by
        push_cast
        field_simp
      rw [e] at hi ⊢
      have := h (⟨_, (powBoundCastInjective _).2 hi⟩, comapInProof_2 N x) ⟨(i, 0), by clear * - hψ; simp [hψ]⟩
      simp only [mul_left_comm (ξ _), ← Finset.mul_sum] at this
      simp only [zero_add, mul_assoc, mul_left_comm (ξ _), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ ((mul_eq_zero.1 this).resolve_left (t0 _))
  · classical
    refine ⟨Finset.univ.filter fun b => 2 ^ n ∣ (b.1 : ℤ) ∧ b.2 = 0, (Finset.card_le_card_of_injOn
      (t := Finset.Icc (-R : ℤ) R) (fun b => (b.1 : ℤ) / 2 ^ n) ?_ ?_).trans (by simp; omega), ?_⟩
    · rintro ⟨⟨_, h⟩, _⟩ hb
      obtain ⟨⟨i, rfl⟩, -⟩ := (Finset.mem_filter.1 hb).2
      have := (powBoundCastInjective _).1 h
      rw [Int.cast_mul, Int.cast_pow, Int.cast_two, mul_div_cancel_left₀ _ (by positivity)] at this
      simpa [← abs_le] using (show |i| ≤ R by exact_mod_cast this)
    · intro b hb c hc e
      have hb := (Finset.mem_filter.1 hb).2
      have hc := (Finset.mem_filter.1 hc).2
      exact Prod.ext (Subtype.ext ((Int.ediv_left_inj hb.1 hc.1).1 e)) (hb.2.trans hc.2.symm)
    · rintro ⟨j, x⟩ ⟨⟨i, z⟩, e⟩
      rw [hψ, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
      obtain ⟨e, rfl⟩ := e
      obtain ⟨c, hc⟩ := (ThetaFunctions.MvPolynomialSubgroupCondition_7 ThetaFunctions.submoduleMatrix_30 ι E J θ T).2.1 (AddSubgroup.zmultiples (N' • z))
        (((j : ℝ) / 2 ^ n) • w) _ (AddSubgroup.mem_zmultiples _)
      refine ⟨(j, 0), Finset.mem_filter.2 ⟨Finset.mem_univ _, (dvd_sub_left (dvd_mul_right _ i)).1
        (Dvd.dvd.trans ⟨2 * N' * N, by rw [hN]; push_cast; ring⟩ e), rfl⟩,
        ThetaFunctions.eeImpl (subringIdentity E (toSubmoduleInProof (N' • z)) (((j : ℝ) / 2 ^ n) • w) / 2) * c, fun l => ?_⟩
      rw [← map_zero (comapInProof_2 N), ← smul_zero (A := ι → ℤ) N]
      simp only [comapEqSubring T n0, f1, f2]
      rw [rangeIdentity_83 (toSubmoduleInProof _), rangeIdentity_83 (toSubmoduleInProof 0), show toSubmoduleInProof (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, hc,
        show ∀ p, subringIdentity E 0 p = 0 from fun _ => zero_dotProduct _, zero_div, oneIdentity_19, add_zero]
      · ring
      · rintro _ ⟨m, rfl⟩
        refine ⟨y l ⬝ᵥ E *ᵥ (m • z), ?_⟩
        simp only [subringIdentity, finrankIdentity, toSubmoduleInProof, dotProduct, mulVec, map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        simp only [nsmul_eq_mul]
        push_cast
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
    have analyticAtInProof : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by simp)
    have l1 : Real.log (2 * (2 * R + 1 : ℕ) + 1) ≤ 2 + Real.log (R + 1) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by positivity)]
      push_cast
      nlinarith [Real.quadratic_le_exp_of_nonneg zero_le_two, Nat.cast_nonneg (α := ℝ) R]
    rw [Real.log_exp]
    push_cast at num l1 ⊢
    have v0 : (0 : ℝ) ≤ 2 ^ Fintype.card (Option ι) * Module.finrank ℚ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left l1 v0, mul_nonneg v0 analyticAtInProof, mul_nonneg v0 (sub_nonneg.2 hOneBound_26),
      mul_nonneg (sub_nonneg.2 d1) (add_nonneg (zero_le_one.trans hOneBound_26) analyticAtInProof)]

end OptimalSubvarieties.ThetaValueBounds
