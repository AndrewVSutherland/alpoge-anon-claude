import P.SpecialClosureComplexity.AuxiliaryModularForms.PowBound
set_option autoImplicit false
noncomputable section

namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex PureShimura.Z.subringInProof Asymptotics
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction MvPolynomialIsHomogeneousCondition_2 Eqv MatrixTranslateIsSymmPhaseCases isAlgebraicIff)
open W (aevalIff_2 PrimeMatrixCondition SubmoduleMvPolynomialCondition PowLePowRightOneLeTwoCondition CardCondition EtaleCoordinates)
open E (snocLast DualCondition)
open SpecialClosureComplexity (submoduleInProof_31)
variable {D₀ D : Dt} {p p' E N M q : ℕ} {g g' : FlipCondition D₀.n ℚ} {α : submoduleInProof_31 D₀ D}

theorem polynomialLePow (f : Polynomial ℕ) : ∃ e : ℕ, ∀ X : ℝ, 2 ≤ X → Polynomial.aeval X f ≤ X ^ e := by
  induction f using Polynomial.induction_on' with
  | add f g a b =>
    obtain ⟨⟨e, a⟩, e', b⟩ := And.intro a b
    refine ⟨e + e' + 1, fun X h => ?_⟩
    have l := one_le_two.trans h
    rw [map_add, pow_succ]
    linarith [(a X h).trans (pow_le_pow_right₀ l (e.le_add_right e')), (b X h).trans (pow_le_pow_right₀ l (e'.le_add_left e)),
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X ^ (e + e'))]
  | monomial n a => exact ⟨a + n, fun X h => by
      rw [Polynomial.aeval_monomial, pow_add, eq_natCast]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (uniformPoints_5 h a)) (by positivity)⟩
theorem aevalIffIdentity {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : MatrixMvPolynomialCondition c ℝ) :
    aevalIff_2 (α * β) y = aevalIff_2 α (aevalIff_2 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem aevalIffEqArithmeticAction_2 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 (isAlgebraicIff γ.1) y = arithmeticAction γ y := arithmeticActionIdentity_13 γ y
theorem mulIdentity_7 {n : ℕ} (γ δ : memPts n) : isAlgebraicIff (γ * δ).1 = isAlgebraicIff γ.1 * isAlgebraicIff δ.1 := map_mul (idealEqTop n) _ _
theorem invEqRightInvSubMembershipEq {n : ℕ} (γ : memPts n) : isAlgebraicIff γ⁻¹.1 * isAlgebraicIff γ.1 = 1 := mul_eq_one_comm.1 (mulEqOne_14 γ)
theorem denIffCastRingHom {x : ℚ} (h : 0 < q) : x.den ∣ q ↔ (q : ℚ) * x ∈ (Int.castRingHom ℚ).range := ⟨fun ⟨c, e⟩ => ⟨c * x.num, by
    rw [e, eq_intCast]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩, fun ⟨z, e⟩ => by
  have : x = Rat.divInt z q := by
    rw [Rat.divInt_eq_div, eq_div_iff (by positivity), mul_comm]; exact e.symm
  exact Int.natCast_dvd_natCast.1 (this ▸ Rat.den_dvd z q)⟩
theorem denDvdMul {Y : ℕ} (h : PrimeMatrixCondition D₀ D α M Y) (M0 : 0 < M) (d : ∀ i j, (α i j).den ∣ M) (i : D₀.subsemiringDep D₀ g) (e : MvPolynomialIsHomogeneousCondition_2 q g) :
    PrimeMatrixCondition D₀ D (α * g) (M * q) Y ∧ ∀ i j, ((α * g) i j).den ∣ M * q := by
  have p := mul_pos M0 e.1
  have k : ∀ i j, ((α * g) i j).den ∣ M * q := fun i j => (denIffCastRingHom p).2 (by
    rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
    exact sum_mem fun l _ => mul_mul_mul_comm (M : ℚ) _ _ _ ▸ mul_mem ((denIffCastRingHom M0).1 (d i l))
      ((denIffCastRingHom e.1).1 (denDvdQ_2 e.1 (detIff.1 e).2.2.1 l j)))
  exact ⟨⟨⟨_, p, le_rfl, k⟩, (rank_mul_eq_left_of_isUnit_det g α (isUnitDet_4 i)).trans h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => aevalIffIdentity α g y ▸ h.2.2.2.1 _ (i.2.2.2 y m), h.2.2.2.2.1, h.2.2.2.2.2.trans (Submodule.span_mono
      fun v ⟨ω, x, a, b⟩ => ⟨ω, g⁻¹ *ᵥ x, a, by
        rw [b, mulVec_mulVec x (α * g), Matrix.mul_nonsing_inv_cancel_right _ _ (isUnitDet_4 i)]⟩)⟩, k⟩
theorem powZeroTransLeMem (h : 0 < E) : (1 : FlipCondition D.n ℚ) ∈ submoduleResidueField D p E N := ⟨subsemiringDep_6.2.2, ⟨0, (pow_zero p).trans_le h, detIff.2 ⟨by simp, by simp,
  nsmul_mem (one_mem _) _, by rw [inv_one]; exact nsmul_mem (one_mem _) _⟩⟩, eqvIffResidueIdentity.2 ⟨0, 0, zero_mem _, by simp⟩⟩
theorem addPos (h : g ∈ submoduleResidueField D₀ p E N) (h' : g' ∈ submoduleResidueField D₀ p' E N) : ∃ a b, p ^ a ≤ E ∧ p' ^ b ≤ E ∧ D₀.Hom D₀ (g * g') ∧
    MvPolynomialIsHomogeneousCondition_2 (p ^ a * p' ^ b) (g * g') ∧ Eqv (p * p') N (g * g') 1 := by
  have i := subsemiringDep_2 (subsemiringDep_11 h) (subsemiringDep_11 h')
  obtain ⟨-, ⟨a, l, d⟩, e⟩ := h
  obtain ⟨-, ⟨b, l', d'⟩, e'⟩ := h'
  obtain ⟨p0, -, d1, d2⟩ := detIff.1 d
  obtain ⟨p1, -, d3, mulLePow⟩ := detIff.1 d'
  obtain ⟨m, S, s, e⟩ := eqvIffResidueIdentity.1 e
  obtain ⟨m', S', s', e'⟩ := eqvIffResidueIdentity.1 e'
  refine ⟨a, b, l, l', i.2.2, detIff.2 ⟨mul_pos p0 p1, (isUnitDet_4 i).ne_zero, smul_mul_smul_comm (p ^ a) g _ g' ▸ mul_mem d1 d3, by
    rw [Matrix.mul_inv_rev, mul_comm, ← smul_mul_smul_comm]; exact mul_mem mulLePow d2⟩, eqvIffResidueIdentity.2 ⟨m + b + m', _, add_mem
      (nsmul_mem (mul_mem s d3) (p ^ (b + m') * p' ^ (m + m'))) (nsmul_mem s' (p ^ (m + b + m') * p' ^ (m + b))), ?_⟩⟩
  rw [smul_add, smul_comm N, smul_comm N _ S', ← smul_mul_assoc N, ← e, ← e', smul_mul_smul_comm, smul_smul, smul_smul,
    show p ^ (b + m') * p' ^ (m + m') * (p ^ m * p' ^ b) = (p * p') ^ (m + b + m') by ring,
    show p ^ (m + b + m') * p' ^ (m + b) * p' ^ m' = (p * p') ^ (m + b + m') by ring, ← smul_add, sub_mul, one_mul,
    sub_add_sub_cancel]
theorem ePosInProof_2 {C : D.BaseBaseIsAlgebraicYData} {v : MatrixSubmoduleArithmeticAction p} {x y} (h : MatrixTranslateIsSymmPhaseCases C v E N x y) : 0 < E :=
  let ⟨_, j, _, l, _⟩ := h 0 0 0 ⟨(AutomorphicForms.P.subalgebraInProof_6 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  (pow_pos v.hp.1.pos j).trans_le l
theorem aevalMemDegree {n : ℕ} (p : 0 < N) (𝒢 : Submonoid (FlipCondition n (ZMod N))) {u u' u₀ γ : FlipCondition n ℤ} (i : expSym N (u' * u) 1) (e : expSym N (u * γ) u₀)
    (a : u.map (Int.cast : ℤ → ZMod N) ∈ 𝒢) (b : u₀.map (Int.cast : ℤ → ZMod N) ∈ 𝒢) : γ.map (Int.cast : ℤ → ZMod N) ∈ 𝒢 := by
  haveI : NeZero N := ⟨p.ne'⟩
  let f := (Int.castRingHom (ZMod N)).mapMatrix (m := Fin n)
  obtain ⟨m, m0, z⟩ := (isOfFinOrder_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    ((map_mul f _ _).symm.trans ((AdelicGaloisAction.expSymIffCastRingHom.1 i).trans (map_one f)))))).exists_pow_eq_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 m0
  have := mul_mem (pow_mem (show f u ∈ 𝒢 from a) m) (show f u₀ ∈ 𝒢 from b)
  rwa [← show f u * f γ = f u₀ from (map_mul f _ _).symm.trans (AdelicGaloisAction.expSymIffCastRingHom.1 e), ← mul_assoc, ← pow_succ, z, one_mul] at this
theorem cardCondition_12 {C : D.BaseBaseIsAlgebraicYData} {k : snocLast} {y η} (m : y ∈ D.X) (h : C.DerivationMvPolynomialCondition k y η) : CardCondition η (C.θ 3 y) :=
  ⟨(b3Impl C).model.ne y m, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩
open MvPolynomial in
theorem cardCondition_13 {r : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {Ξ B s 𝔇} (h : EtaleCoordinates D z Ξ B s 𝔇) : (∀ i, SubmoduleMvPolynomialCondition D.X (B + 2 * r) 1 (s · i) z) ∧
    ∀ y ∈ D.X, ∀ η, CardCondition η (z y) → CardCondition (B + 2 * r + η) (s y) := by
  obtain ⟨⟨A, a, e⟩, ⟨d, d0, -, b⟩, -⟩ := h
  have k : ∀ i, SubmoduleMvPolynomialCondition D.X (B + 2 * r) 1 (s · i) z := fun i => W.NsmulLeNsmulLeftAddNsmulTheory.dominatesComap _ _ (r * Real.exp B) 1 1 _ _ {()} (fun _ => 0)
    (fun _ => -∑ j, C (A i j : ℂ) * X j) (fun _ _ => one_pos) (fun _ _ => ⟨(IsHomogeneous.sum _ _ _ fun _ _ =>
      isHomogeneous_C_mul_X _ _).neg, neg_mem (sum_mem fun j _ => mul_mem (W.NsmulLeNsmulLeftAddNsmulTheory.mapCMapXMem (isIntegral_intCast _)) (W.NsmulLeNsmulLeftAddNsmulTheory.mapXFactorialMem j))⟩)
    (fun y _ => by simp [e y, mulVec, dotProduct]) (by positivity) (fun σ x _ _ => by
      simp only [map_neg, norm_neg, map_sum, map_mul, map_intCast, eval₂Hom_X', Nat.sub_zero, pow_one]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Real.exp B * ‖x‖) fun j _ => ?_).trans_eq (by
        rw [Finset.card_fin, nsmul_eq_mul, mul_assoc]))
      rw [norm_mul, norm_intCast]
      exact mul_le_mul (a i j) (norm_le_pi_norm x j) (norm_nonneg _) (Real.exp_pos _).le) (by
      rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, ← mul_assoc, Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  refine ⟨k, fun y m η ⟨n, t, t0, q⟩ => ⟨fun o => n (_root_.funext fun i => ?_), t, t0, fun i => by
    simpa only [pow_one, Nat.cast_one, one_mul] using actSmulExpAdd (valueNonposIsIntegral (k i) m) q⟩⟩
  have := (valueNonposIsIntegral (b i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : Fin (complexDimension D.L D.y₀ + 1) → ℂ) = 0 from rfl, norm_zero, pow_one, mul_zero] at this
  exact (mul_eq_zero.1 (norm_le_zero_iff.1 this)).resolve_left d0
theorem logLeAdd_10 {X : ℝ} {A E a n₁ n₂ n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hE : (E : ℝ) ≤ X) (h₁ : n₁ ≤ E ^ a) (h₂ : n₂ ≤ E ^ a)
    (l : n ≤ A + A * (1 * n₁) + A * (n₁ * n₂)) : Real.log (1 + n) ≤ (2 * a + 3 : ℕ) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have k : ∀ {m : ℕ}, m ≤ E ^ a → (m : ℝ) ≤ Real.exp X ^ a := fun q => (Nat.cast_le.2 q).trans ((Nat.cast_pow _ _).trans_le
    (pow_le_pow_left₀ E.cast_nonneg (by linarith) a))
  have a2 := k h₁
  have a3 := k h₂
  have a4Impl := one_le_pow₀ (n := a) (show 1 ≤ Real.exp X by linarith)
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_nat_mul]
  have l' : (n : ℝ) ≤ A * (1 * 1) + A * (1 * n₁) + A * (n₁ * n₂) := by exact_mod_cast l.trans_eq (by ring)
  generalize Real.exp X = T at e a1 a2 a3 a4Impl ⊢
  have T1 : 1 ≤ T := by linarith
  calc (1 : ℝ) + n ≤ 1 * (1 * 1) + (A * (1 * 1) + A * (1 * n₁) + A * (n₁ * n₂)) := by linarith
    _ ≤ T * (T ^ a * T ^ a) + (T * (T ^ a * T ^ a) + T * (T ^ a * T ^ a) + T * (T ^ a * T ^ a)) := by gcongr
    _ = T ^ (2 * a + 1) * 4 := by ring
    _ ≤ T ^ (2 * a + 1) * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

end PureShimura.IsAlgebraicSubringCondition_2.Q
