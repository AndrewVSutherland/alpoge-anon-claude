import Mathlib
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.PureShimuraVarieties.AdelicGaloisAction.Cardinal
import P.PureShimuraVarieties.AdelicGaloisAction.IsAlgebraicFinrankBoundMap
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix
open SpecialClosureComplexity (adjugateMatrix MvPolynomialCardCondition_2)

theorem expSymIffCastRingHom_4 {n : ℕ} (N : ℕ) (A B : FlipCondition n ℤ) :
    expSym N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; simpa [Matrix.sub_apply] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at this; simpa [Matrix.sub_apply] using this

theorem mulEqExpSym_3 (D : Dt) (M : ℕ) (γ : memPts D.n) (h : γ ∈ D.subMembership M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ expSym M γ.1 1 := by
  unfold Dt.subMembership at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1.1, hx.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hy.1 a, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [expSymIffCastRingHom_4] at hx hy ⊢
      rw [Units.val_mul, map_mul, hx.2, hy.2, map_one, mul_one]
  | inv x _ hx =>
    refine ⟨fun a => ?_, ?_⟩
    · have h1 := hx.1 ((x⁻¹).1 *ᵥ a)
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at h1
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h3 : x.1 * (x⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (x⁻¹).1 * ad D.L ℤ a = (x⁻¹).1 * (ad D.L ℤ a * x.1) * (x⁻¹).1 := by
            rw [Matrix.mul_assoc (x⁻¹).1, Matrix.mul_assoc (ad D.L ℤ a), h3, Matrix.mul_one]
        _ = (x⁻¹).1 * (x.1 * ad D.L ℤ ((x⁻¹).1 *ᵥ a)) * (x⁻¹).1 := by rw [h1]
        _ = ad D.L ℤ ((x⁻¹).1 *ᵥ a) * (x⁻¹).1 := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    · rw [expSymIffCastRingHom_4] at hx ⊢
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have := congrArg (Int.castRingHom (ZMod M)).mapMatrix h2
      rw [map_mul, hx.2, map_one, mul_one] at this; rw [map_one]; exact this

theorem detNeZero_58 {n : ℕ} (S : FlipCondition n ℤ) (m : ℕ) (h3 : ¬ 3 ∣ m)
    (hS : (Int.castRingHom (ZMod 3)).mapMatrix S = (m : ZMod 3) • (1 : FlipCondition n (ZMod 3))) : S.det ≠ 0 := by
  intro h0
  have h1 : ((S.det : ℤ) : ZMod 3) = ((m : ZMod 3)) ^ n := by
    have := RingHom.map_det (Int.castRingHom (ZMod 3)) S
    rw [hS, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
    simpa using this
  rw [h0, Int.cast_zero] at h1
  have hm : (m : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact h3
  exact pow_ne_zero n hm h1.symm

theorem aEqZero_27 {n : ℕ} (A S : FlipCondition n ℤ) (hd : S.det ≠ 0) (h : A * S = 0) : A = 0 := by
  have : A * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact (smul_eq_zero.mp this).resolve_left hd

theorem valueEqZero_1437 {n : ℕ} (Y : FlipCondition n (ZMod 3)) : (3 : ℤ) • Y = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  ext i j; simp [zsmul_eq_mul, h]

theorem oneIdentity_314 {n : ℕ} (δ : memPts n) (h1 : expSym 3 δ.1 1) (h3 : δ ^ 3 = 1) : δ = 1 := by
  obtain ⟨B, hB⟩ : ∃ B : FlipCondition n ℤ, δ.1 = 1 + (3 : ℤ) • B := by
    refine ⟨Matrix.of fun i j => (δ.1 - 1) i j / 3, ?_⟩
    ext i j
    have := Int.mul_ediv_cancel' (h1 i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Nat.cast_ofNat] at this ⊢
    rw [this, Matrix.sub_apply]; ring
  have hvImpl : δ.1 ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
  rw [hB] at hvImpl
  have hE : B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) = 0 := by
    have h9Impl : (9 : ℤ) • (B * (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2)) = (1 + (3 : ℤ) • B) ^ 3 - 1 := by noncomm_ring
    rw [hvImpl, sub_self] at h9Impl
    exact (smul_eq_zero.mp h9Impl).resolve_left (by norm_num)
  have hd : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2 : FlipCondition n ℤ).det ≠ 0 := by
    apply detNeZero_58 _ 1 (by norm_num)
    rw [map_add, map_add, map_zsmul, map_zsmul, valueEqZero_1437, valueEqZero_1437, map_one]; simp
  have hB0 := aEqZero_27 _ _ hd hE
  apply Units.ext; rw [hB, hB0]; simp

theorem oneIdentity_312 {n : ℕ} (γ : memPts n) (h1 : expSym 3 γ.1 1) : ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hγ
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hδ : γ ^ m' = 1 := by
        apply oneIdentity_314
        · rw [expSymIffCastRingHom_4] at h1 ⊢; rw [Units.val_pow_eq_pow_val, map_pow, h1, map_one, one_pow]
        · rw [← pow_mul, mul_comm]; exact hγ
      exact ih m' (by omega) (by omega) hδ
    · have hS := mul_geom_sum γ.1 m
      rw [← Units.val_pow_eq_pow_val, hγ, Units.val_one, sub_self] at hS
      have hd := detNeZero_58 (∑ i ∈ Finset.range m, γ.1 ^ i) m h3 (by
        rw [expSymIffCastRingHom_4, map_one] at h1
        rw [map_sum]; simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
      exact Units.ext (sub_eq_zero.mp (aEqZero_27 _ _ hd hS))

theorem addIdentity_1119 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (x z : MatrixMvPolynomialCondition n R) :
    ad L R (x + z) = ad L R x + ad L R z := by
  unfold ad; simp [add_smul, Finset.sum_add_distrib]

theorem unfoldSmulSumEq_2 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (t : R) (x : MatrixMvPolynomialCondition n R) :
    ad L R (t • x) = t • ad L R x := by
  unfold ad; simp [Finset.smul_sum, smul_smul]

theorem mapMatrixIdentity_32 {n : ℕ} (L : LieLattice n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : MatrixMvPolynomialCondition n R) :
    ad L S (f ∘ a) = f.mapMatrix (ad L R a) := by
  unfold ad; ext i j
  simp [Matrix.sum_apply, map_sum, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]

def toFunMapAdd_27 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] : MatrixMvPolynomialCondition n R →ₗ[R] FlipCondition n R where
  toFun := ad L R
  map_add' := addIdentity_1119 L R
  map_smul' := unfoldSmulSumEq_2 L R

theorem castRingHomIdentity_15 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (γ : FlipCondition n ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : MatrixMvPolynomialCondition n R) :
    (Int.castRingHom R).mapMatrix γ * ad L R x =
      ad L R ((Int.castRingHom R).mapMatrix γ *ᵥ x) * (Int.castRingHom R).mapMatrix γ := by
  set g := (Int.castRingHom R).mapMatrix γ with hg
  have key : (LinearMap.mulLeft R g).comp (toFunMapAdd_27 L R) =
      (LinearMap.mulRight R g).comp ((toFunMapAdd_27 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, toFunMapAdd_27, LinearMap.coe_mk, AddHom.coe_mk]
    have e : (Pi.single i 1 : MatrixMvPolynomialCondition n R) = (Int.castRingHom R) ∘ (Pi.single i 1 : MatrixMvPolynomialCondition n ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    have e2 : g *ᵥ ((Int.castRingHom R) ∘ (Pi.single i 1 : MatrixMvPolynomialCondition n ℤ)) = (Int.castRingHom R) ∘ (γ *ᵥ Pi.single i 1) := by
      ext j; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
    rw [e, e2, mapMatrixIdentity_32, mapMatrixIdentity_32, hg, ← map_mul, h, map_mul]
  have := congrArg (fun φ => φ x) key
  simpa [toFunMapAdd_27] using this

theorem traceIdentity_79 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (x z : MatrixMvPolynomialCondition n R) :
    x ⬝ᵥ (isKillingDistinct L R *ᵥ z) = (ad L R x * ad L R z).trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast).trace = ((L.c i * L.c j).trace : R) := by
    intro i j
    change ((Int.castRingHom R).mapMatrix (L.c i) * (Int.castRingHom R).mapMatrix (L.c j)).trace = _
    rw [← map_mul]; simp [Matrix.trace, Matrix.diag, map_sum, RingHom.mapMatrix_apply]
  unfold isKillingDistinct ad
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ht]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem castRingHomIdentity_33 (D : Dt) (δ : memPts D.n) (hA : ∀ x, δ.1 * ad D.L ℤ x = ad D.L ℤ (δ.1 *ᵥ x) * δ.1)
    (y : MatrixMvPolynomialCondition D.n ℝ) (hy : arithmeticAction δ y = y) (x : MatrixMvPolynomialCondition D.n ℝ) :
    ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x) ⬝ᵥ (D.summableGtExp y *ᵥ ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x)) =
      x ⬝ᵥ (D.summableGtExp y *ᵥ x) := by
  set g := (Int.castRingHom ℝ).mapMatrix δ.1 with hg
  set gi := (Int.castRingHom ℝ).mapMatrix (δ⁻¹).1 with hgi
  have h1 : g * gi = 1 := by rw [hg, hgi, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have supportCoeff_37 := castRingHomIdentity_15 D.L ℝ δ.1 hA
  have hgy : g *ᵥ y = y := hy
  have hcomm : g * ad D.L ℝ y = ad D.L ℝ y * g := by rw [supportCoeff_37, hgy]
  have hconj : ∀ v, ad D.L ℝ (g *ᵥ v) = g * ad D.L ℝ v * gi := by
    intro v; rw [supportCoeff_37, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : ∀ u v, (g *ᵥ u) ⬝ᵥ (isKillingDistinct D.L ℝ *ᵥ (g *ᵥ v)) = u ⬝ᵥ (isKillingDistinct D.L ℝ *ᵥ v) := by
    intro u v
    rw [traceIdentity_79, traceIdentity_79, hconj, hconj]
    have : g * ad D.L ℝ u * gi * (g * ad D.L ℝ v * gi) = g * (ad D.L ℝ u * ad D.L ℝ v * gi) := by
      have h2 : gi * g = 1 := mul_eq_one_comm.mp h1
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc gi g, h2, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (ad D.L ℝ u * ad D.L ℝ v) gi g, mul_eq_one_comm.mp h1, Matrix.mul_one]
  have hc2Impl : g * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  unfold Dt.summableGtExp
  simp only [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  rw [show (1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ (g *ᵥ x) = g *ᵥ ((1 + (2:ℝ) • ad D.L ℝ y ^ 2) *ᵥ x) by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc2Impl], hB]

theorem normPos_10 {n : ℕ} (P : FlipCondition n ℝ) (hP : P.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : MatrixMvPolynomialCondition n ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) := by
  have hQc : Continuous fun x : MatrixMvPolynomialCondition n ℝ => x ⬝ᵥ (P *ᵥ x) := by fun_prop
  have hpos : ∀ x : MatrixMvPolynomialCondition n ℝ, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x) := fun x hx => by
    simpa using hP.dotProduct_mulVec_pos hx
  have hhom : ∀ (t : ℝ) (x : MatrixMvPolynomialCondition n ℝ), (t • x) ⬝ᵥ (P *ᵥ (t • x)) = t ^ 2 * (x ⬝ᵥ (P *ᵥ x)) := by
    intro t x; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  by_cases hNeInProof : (Metric.sphere (0 : MatrixMvPolynomialCondition n ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, hminImpl⟩ := (isCompact_sphere (0 : MatrixMvPolynomialCondition n ℝ) 1).exists_isMinOn hNeInProof hQc.continuousOn
    have hNeZeroOfMemUnitSphereDistinct : x₀ ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; norm_num at hx₀
    refine ⟨_, hpos x₀ hNeZeroOfMemUnitSphereDistinct, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : MatrixMvPolynomialCondition n ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have := hminImpl hu
      simp only [Set.mem_setOf_eq] at this
      rw [hhom] at this
      have e : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      calc x₀ ⬝ᵥ (P *ᵥ x₀) * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * (x ⬝ᵥ (P *ᵥ x))) * ‖x‖ ^ 2 := by gcongr
        _ = x ⬝ᵥ (P *ᵥ x) := by field_simp
  · refine ⟨1, one_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · exfalso; apply hNeInProof; refine ⟨‖x‖⁻¹ • x, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

theorem powEqOne_49 {n : ℕ} (γ : memPts n) (B : ℕ) (hB : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ B) :
    ∃ m, 0 < m ∧ γ ^ m = 1 := by
  have hS : (Set.range (fun f : Fin n → Fin n → Finset.Icc (-(B : ℤ)) B => (Matrix.of fun i j => (f i j : ℤ) : FlipCondition n ℤ))).Finite :=
    Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (γ ^ k).1)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨(γ ^ k).1 i j, Finset.mem_Icc.mpr (abs_le.mp (hB k i j))⟩, by ext; simp⟩)
  refine ⟨b - a, by omega, ?_⟩
  have h : γ ^ a = γ ^ b := Units.ext he
  rw [← Nat.add_sub_cancel' hab.le, pow_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem oneIdentity_436 (D : Dt) (γ : memPts D.n) (hγ : γ ∈ D.subMembership 3) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) (h : arithmeticAction γ y = y) :
    γ = 1 := by
  have h3 := (mulEqExpSym_3 D 3 γ hγ).2
  have hpts : y ∈ pts D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨c, hc, hQ⟩ := normPos_10 (D.summableGtExp y) hpts.2
  have hpowImpl : ∀ k : ℕ, arithmeticAction (γ ^ k) y = y := by
    intro k; induction k with
    | zero => simp [arithmeticAction]
    | succ k ih =>
      have h' : γ.1.map (Int.castRingHom ℝ) *ᵥ y = y := h
      have ih' : (γ ^ k).1.map (Int.castRingHom ℝ) *ᵥ y = y := ih
      rw [pow_succ]; unfold arithmeticAction
      show ((γ ^ k).1 * γ.1).map (Int.castRingHom ℝ) *ᵥ y = y
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, h', ih']
  set T : ℝ := ∑ j, (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℝ) ⬝ᵥ (D.summableGtExp y *ᵥ Pi.single j 1) / c
  have hb : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ ⌈T⌉₊ := by
    intro k i j
    have hl := (mulEqExpSym_3 D 3 (γ ^ k) (Subgroup.pow_mem _ hγ k)).1
    have hq := castRingHomIdentity_33 D (γ ^ k) hl y (hpowImpl k) (Pi.single j 1)
    set v := (Int.castRingHom ℝ).mapMatrix (γ ^ k).1 *ᵥ Pi.single j 1
    have hviImpl : v i = ((γ ^ k).1 i j : ℝ) := by simp [v, Matrix.mulVec_single, RingHom.mapMatrix_apply]
    have h1 := hQ v
    rw [hq] at h1
    have submoduleZMod_125 : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this
    have hj : (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℝ) ⬝ᵥ (D.summableGtExp y *ᵥ Pi.single j 1) / c ≤ T := by
      apply Finset.single_le_sum (f := fun j => (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℝ) ⬝ᵥ (D.summableGtExp y *ᵥ Pi.single j 1) / c)
        (fun j _ => div_nonneg (le_of_lt (by
          have := hQ (Pi.single j 1); have hp := normPos_10 (D.summableGtExp y) hpts.2
          exact lt_of_lt_of_le (mul_pos hc (by simp)) this)) hc.le) (Finset.mem_univ j)
    have hsq : ((γ ^ k).1 i j : ℝ) ^ 2 ≤ T := by
      rw [← hviImpl]
      calc v i ^ 2 = |v i| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := by gcongr
        _ ≤ _ := by rw [le_div_iff₀ hc]; linarith
        _ ≤ T := hj
    have hz : |((γ ^ k).1 i j)| ≤ ((γ ^ k).1 i j) ^ 2 := by
      by_cases ha : (γ ^ k).1 i j = 0
      · simp [ha]
      · have := Int.one_le_abs ha; nlinarith [sq_abs ((γ ^ k).1 i j)]
    have hLogLeR_2 : (|((γ ^ k).1 i j)| : ℝ) ≤ ⌈T⌉₊ := by
      calc (|((γ ^ k).1 i j)| : ℝ) ≤ (((γ ^ k).1 i j) ^ 2 : ℤ) := by exact_mod_cast hz
        _ ≤ T := by push_cast; exact hsq
        _ ≤ ⌈T⌉₊ := Nat.le_ceil T
    exact_mod_cast hLogLeR_2
  obtain ⟨m, hm, measurableInProof_42⟩ := powEqOne_49 γ _ hb
  exact oneIdentity_312 γ h3 m hm measurableInProof_42

section canon
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData)

theorem expSym_40 {n : ℕ} (N : ℕ) (A B : FlipCondition n ℤ) (hA : expSym N A 1) (hB : expSym N B 1) : expSym N (A * B) 1 := by
  rw [expSymIffCastRingHom_4] at *; rw [map_mul, hA, hB, map_one, mul_one]

theorem expSym_47 {n : ℕ} (N M : ℕ) (h : N ∣ M) (A B : FlipCondition n ℤ) (hA : expSym M A B) : expSym N A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr h) (hA i j)

theorem expSym_45 {n : ℕ} (N : ℕ) (A B E : FlipCondition n ℤ) (h1 : expSym N A B) (h2 : expSym N B E) : expSym N A E := by
  rw [expSymIffCastRingHom_4] at *; rw [h1, h2]

theorem expSym_33 {n : ℕ} (N : ℕ) (A B : FlipCondition n ℤ) (h1 : expSym N A B) : expSym N B A := by
  rw [expSymIffCastRingHom_4] at *; rw [h1]

theorem subMembershipBound_14 (M : ℕ) (h : 3 ∣ M) : D.subMembership M ≤ D.subMembership 3 := by
  unfold Dt.subMembership; apply Subgroup.closure_mono
  intro γ hγ; exact ⟨hγ.1, expSym_47 3 M h _ _ hγ.2⟩

theorem arithmeticActionEqY_6 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by
  unfold arithmeticAction
  show (γ⁻¹).1.map (Int.castRingHom ℝ) *ᵥ (γ.1.map (Int.castRingHom ℝ) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one] <;> simp

theorem neIffDivNeZeroGt {κ : Type} (x : κ → ℂ) (hx : x ≠ 0) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ i j, σ (x i / x j) = x i / x j) : SiegelModularVarieties.IdealIndRenameBindData x (fun i => σ (x i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  have hLogIdentity_27 : σ (x j) ≠ 0 := by simpa using hj
  refine ⟨σ (x j) / x j, div_ne_zero hLogIdentity_27 hj, ?_⟩
  funext i
  have h := hσ i j
  rw [map_div₀] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at h ⊢
  linear_combination h

theorem mulNeZeroSmulSmul_6 {κ : Type} (x y z : κ → ℂ) (h1 : SiegelModularVarieties.IdealIndRenameBindData x y) (h2 : SiegelModularVarieties.IdealIndRenameBindData y z) : SiegelModularVarieties.IdealIndRenameBindData x z := by
  obtain ⟨s, hs, rfl⟩ := h1; obtain ⟨t, ht, rfl⟩ := h2
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

theorem expSym_44 (σ : ℂ ≃+* ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (u u' : ℕ → FlipCondition D.n ℤ) (hu : C.SrcTgtCoreConditionToRData σ y y u)
    (hu' : C.SrcTgtCoreConditionToRData σ y y u') (N : ℕ) (hN : 0 < N) : expSym N (u N) (u' N) := by
  obtain ⟨u'', h'', hinv⟩ := C.inv σ y y u' hu'
  have hm := C.mul σ σ.symm y y y u u'' hu h''
  rw [RingEquiv.self_trans_symm] at hm
  have hy := (C.wf _ _ _ _ hu).1
  obtain ⟨γ, hγ, hDistEqBy_4, hcg⟩ := (C.one y hy y _).mp hm
  have h1 : γ = 1 := oneIdentity_436 D γ hγ y hy hDistEqBy_4.symm
  subst h1
  have e1 := hcg N hN; have e2 := hinv N hN
  rw [expSymIffCastRingHom_4] at e1 e2 ⊢
  rw [map_mul, Units.val_one] at e1; rw [map_mul, map_one] at e2
  have e3Impl := mul_eq_one_comm.mp e2
  calc (Int.castRingHom (ZMod N)).mapMatrix (u N) = (Int.castRingHom (ZMod N)).mapMatrix (u' N) *
        ((Int.castRingHom (ZMod N)).mapMatrix (u'' N) * (Int.castRingHom (ZMod N)).mapMatrix (u N)) := by
          rw [← mul_assoc, e3Impl, one_mul]
    _ = _ := by rw [e1, map_one, mul_one]

theorem existsExpSym_8 (σ : ℂ ≃+* ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) (M : ℕ) (hM : 0 < M) (h3 : 3 ∣ M)
    (hζ : σ (C.ζ M) = C.ζ M) (hr : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) :
    ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧ expSym M (u M) 1 := by
  obtain ⟨hex, hconj⟩ := C.ex M σ hM h3 hζ
  obtain ⟨y', u, hu, hcg⟩ := hex y hy
  have hc := hconj y y' u hu hcg
  have hb := (C.base M hM h3).1
  have hθ : C.θ M y ≠ 0 := hb.model.ne y hy
  have hp : SiegelModularVarieties.IdealIndRenameBindData (C.θ M y) (C.θ M y') := mulNeZeroSmulSmul_6 _ _ _ (neIffDivNeZeroGt _ hθ σ hr) hc.2.2
  obtain ⟨γ, hγ, hy'⟩ := (hb.sep y hy y' hc.2.1).mp hp
  have hSubMembershipEqSubgroup : γ⁻¹ ∈ D.subMembership 3 := subMembershipBound_14 M h3 (Subgroup.inv_mem _ hγ)
  have hr' : C.SrcTgtCoreConditionToRData (RingEquiv.refl ℂ) y' y (fun _ => (γ⁻¹).1) :=
    (C.one y' hc.2.1 y _).mpr ⟨γ⁻¹, hSubMembershipEqSubgroup, by rw [hy', arithmeticActionEqY_6], fun N _ => fun i j => by simp⟩
  have hm := C.mul σ (RingEquiv.refl ℂ) y y' y u _ hu hr'
  have e : σ.trans (RingEquiv.refl ℂ) = σ := RingEquiv.ext fun _ => rfl
  rw [e] at hm
  exact ⟨_, hm, expSym_40 M _ _ (mulEqExpSym_3 D M _ (Subgroup.inv_mem _ hγ)).2 hcg⟩

theorem aIdentity_119 (k : E.snocLast) (σ : matrixInProof_61 k) (a : ℂ) (ha : a ∈ k) : σ.1 a = a := by
  have := (mem_fixingSubgroup_iff valuationSubringArithmeticAction).mp σ.2 a ha
  exact this

theorem existsExpSym_7 (k : E.snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) (hk : C.subalgebraInProof k y) (σ : matrixInProof_61 k) : ∃ u, C.SrcTgtCoreConditionToRData σ.1 y y u ∧ expSym 3 (u 3) 1 :=
  existsExpSym_8 C σ.1 y hk.1 3 (by norm_num) dvd_rfl (aIdentity_119 k σ _ hk.2.2.1)
    (fun i j => aIdentity_119 k σ _ (hk.2.2.2 i j))

end canon

section padic
variable {l : ℕ} [Fact l.Prime]

abbrev idealSpan_38 (l : ℕ) [Fact l.Prime] (j : ℕ) : ℤ_[l] →+* ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ j} :=
  Ideal.Quotient.mk _

theorem idealSpanIffNorm_2 (j : ℕ) (a b : ℤ_[l]) : idealSpan_38 l j a = idealSpan_38 l j b ↔ ‖a - b‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Ideal.Quotient.eq, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem idealSpanIdentity_41 (j : ℕ) (a b : ℤ) (h : ((l ^ j : ℕ) : ℤ) ∣ a - b) : idealSpan_38 l j (a : ℤ_[l]) = idealSpan_38 l j b := by
  rw [idealSpanIffNorm_2, ← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd]; exact_mod_cast h

theorem lStrictBound_5 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem aEqZero_39 (a : ℤ_[l]) (h : ∀ j, idealSpan_38 l j a = idealSpan_38 l j 0) : a = 0 := by
  have hb : ∀ j : ℕ, ‖a‖ ≤ ((l : ℝ)⁻¹) ^ j := fun j => by
    have := (idealSpanIffNorm_2 j a 0).mp (h j); rw [sub_zero] at this; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  have ht : Filter.Tendsto (fun j : ℕ => ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ lStrictBound_5)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem aEqB_81 {n : ℕ} (A B : FlipCondition n ℤ_[l]) (h : ∀ j, (idealSpan_38 l j).mapMatrix A = (idealSpan_38 l j).mapMatrix B) :
    A = B := by
  ext a b; rw [← sub_eq_zero]; apply aEqZero_39; intro j; rw [map_sub, map_zero, sub_eq_zero]
  exact congrFun (congrFun (h j) a) b

theorem idealSpanIdentity_33 {n : ℕ} (j : ℕ) (A B : FlipCondition n ℤ) (h : expSym (l ^ j) A B) :
    (idealSpan_38 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      (idealSpan_38 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix B) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  apply idealSpanIdentity_41; simpa [Matrix.sub_apply] using h a b

theorem idealSpanIdentity_44 (s : ℕ → ℤ) (hs : ∀ j j', j ≤ j' → ((l ^ j : ℕ) : ℤ) ∣ s j' - s j) :
    ∃ z : ℤ_[l], ∀ j, idealSpan_38 l j z = idealSpan_38 l j (s j) := by
  have hc : CauchySeq (fun j => (s j : ℤ_[l])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (lStrictBound_5 (l := l)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Int.cast_sub]
    have : ‖((s m - s N : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs N m hm)
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun j => (idealSpanIffNorm_2 j _ _).mpr ?_⟩
  have ht : Filter.Tendsto (fun m => ‖(s m : ℤ_[l]) - s j‖) Filter.atTop (nhds ‖z - s j‖) :=
    (hz.sub_const _).norm
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]; refine ⟨j, fun m hm => ?_⟩
  rw [← Int.cast_sub]; exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs j m hm)

theorem idealSpanIdentity_45 {n : ℕ} (v : ℕ → FlipCondition n ℤ) (hvImpl : ∀ j j', j ≤ j' → expSym (l ^ j) (v j) (v j')) :
    ∃ Z : FlipCondition n ℤ_[l], ∀ j, (idealSpan_38 l j).mapMatrix Z = (idealSpan_38 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (v j)) := by
  have H : ∀ a b, ∃ z : ℤ_[l], ∀ j, idealSpan_38 l j z = idealSpan_38 l j (v j a b) := fun a b =>
    idealSpanIdentity_44 (fun j => v j a b) (fun j j' h => by
      have := hvImpl j j' h a b; rw [Matrix.sub_apply] at this; rw [dvd_sub_comm]; exact this)
  choose Z hZImpl using H
  refine ⟨Matrix.of Z, fun j => ?_⟩
  ext a b; simpa [RingHom.mapMatrix_apply] using hZImpl a b j

theorem normBoundInProof_140 (N : ℕ) (hN : 0 < N) : ∃ e : ℕ, e ∣ e ∧ l ^ e ∣ N ∧
    ∀ x : ℤ_[l], ‖x‖ ≤ (l : ℝ) ^ (-(e : ℤ)) → ‖(x : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨e, t, ht, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l (Fact.out : l.Prime).ne_one
  refine ⟨e, dvd_rfl, ⟨t, hNe⟩, fun x hx => ?_⟩
  have subIff_4 : ‖(t : ℤ_[l])‖ = 1 := by
    have h1 : ¬ ‖((t : ℤ) : ℤ_[l])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast ht
    have h2 := PadicInt.norm_le_one (t : ℤ_[l])
    rw [Int.cast_natCast] at h1; linarith [not_lt.mp h1]
  have : ‖(N : ℤ_[l])‖ = (l : ℝ) ^ (-(e : ℤ)) := by
    rw [hNe, Nat.cast_mul, norm_mul, subIff_4, mul_one, Nat.cast_pow, PadicInt.norm_p_pow]
  rw [← PadicInt.norm_def, ← PadicInt.coe_natCast, ← PadicInt.norm_def, this]; exact hx

end padic

section singleIdentity_5
variable {n : ℕ} (L : LieLattice n)

def SingleCondition_3 (R : Type) [CommRing R] (g : FlipCondition n R) (i : Fin n) : Prop :=
  g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g

theorem singleIdentity_149 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) :
    f ∘ (Pi.single i 1 : MatrixMvPolynomialCondition n R) = Pi.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem mapMatrixIdentity_26 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : FlipCondition n R) (v : MatrixMvPolynomialCondition n R) :
    f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) := funext fun i => RingHom.map_mulVec f M v i

theorem mapMatrixIffSingleCondition_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : FlipCondition n R) (i : Fin n) :
    f.mapMatrix (g * ad L R (Pi.single i 1)) = f.mapMatrix (ad L R (g *ᵥ Pi.single i 1) * g) ↔
      SingleCondition_3 L S (f.mapMatrix g) i := by
  unfold SingleCondition_3
  rw [map_mul, map_mul, ← mapMatrixIdentity_32, ← mapMatrixIdentity_32, mapMatrixIdentity_26, singleIdentity_149]

theorem mulIdentity_880 (R : Type) [CommRing R] (g : FlipCondition n R) (hb : ∀ i, SingleCondition_3 L R g i) (x : MatrixMvPolynomialCondition n R) :
    g * ad L R x = ad L R (g *ᵥ x) * g := by
  have key : (LinearMap.mulLeft R g).comp (toFunMapAdd_27 L R) =
      (LinearMap.mulRight R g).comp ((toFunMapAdd_27 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, toFunMapAdd_27, LinearMap.coe_mk, AddHom.coe_mk]
    exact hb i
  have := congrArg (fun φ => φ x) key
  simpa [toFunMapAdd_27] using this
end singleIdentity_5

section build
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (k : E.snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) (hk : C.subalgebraInProof k y)

def flipCondition_9 (σ : matrixInProof_61 k) : ℕ → FlipCondition D.n ℤ := Classical.choose (existsExpSym_7 C k y hk σ)

theorem flipCondition_5 (σ : matrixInProof_61 k) : C.SrcTgtCoreConditionToRData σ.1 y y (flipCondition_9 C k y hk σ) :=
  (Classical.choose_spec (existsExpSym_7 C k y hk σ)).1

theorem expSym_32 (l : ℕ) [Fact l.Prime] (σ : matrixInProof_61 k) :
    ∀ j j', j ≤ j' → expSym (l ^ j) (flipCondition_9 C k y hk σ (l ^ j)) (flipCondition_9 C k y hk σ (l ^ j')) := fun j j' h =>
  (C.wf _ _ _ _ (flipCondition_5 C k y hk σ)).2.2.2.1 (l ^ j) (l ^ j')
    (pow_pos (Fact.out : l.Prime).pos _) (pow_dvd_pow l h)

def expSym_37 (l : ℕ) [Fact l.Prime] (σ : matrixInProof_61 k) : FlipCondition D.n ℤ_[l] :=
  Classical.choose (idealSpanIdentity_45 (fun j => flipCondition_9 C k y hk σ (l ^ j)) (expSym_32 C k y hk l σ))

theorem idealSpanIdentity_47 {n : ℕ} (l j : ℕ) [Fact l.Prime] (A : FlipCondition n ℤ) :
    (idealSpan_38 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      ((idealSpan_38 l j).comp (Int.castRingHom ℤ_[l])).mapMatrix A := by
  ext a b; rfl

theorem idealSpanIdentity_36 (l : ℕ) [Fact l.Prime] (σ : matrixInProof_61 k) (u : ℕ → FlipCondition D.n ℤ) (hu : C.SrcTgtCoreConditionToRData σ.1 y y u) (j : ℕ) :
    (idealSpan_38 l j).mapMatrix (expSym_37 C k y hk l σ) = (idealSpan_38 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (u (l ^ j))) := by
  have hs := (Classical.choose_spec (idealSpanIdentity_45 (fun j => flipCondition_9 C k y hk σ (l ^ j)) (expSym_32 C k y hk l σ))) j
  exact hs.trans (idealSpanIdentity_33 j _ _ (expSym_44 C σ.1 y _ _ (flipCondition_5 C k y hk σ) hu (l ^ j) (pow_pos (Fact.out : l.Prime).pos _)))

theorem expSymIdentity_2 (l : ℕ) [Fact l.Prime] (σ τ : matrixInProof_61 k) :
    expSym_37 C k y hk l (σ * τ) = expSym_37 C k y hk l σ * expSym_37 C k y hk l τ := by
  have hm : C.SrcTgtCoreConditionToRData (σ * τ).1 y y (fun N => flipCondition_9 C k y hk σ N * flipCondition_9 C k y hk τ N) :=
    C.mul τ.1 σ.1 y y y _ _ (flipCondition_5 C k y hk τ) (flipCondition_5 C k y hk σ)
  apply aEqB_81; intro j
  rw [idealSpanIdentity_36 C k y hk l _ _ hm j]; simp only [map_mul]
  rw [idealSpanIdentity_36 C k y hk l σ _ (flipCondition_5 C k y hk σ) j, idealSpanIdentity_36 C k y hk l τ _ (flipCondition_5 C k y hk τ) j]

theorem expSymEqOne (l : ℕ) [Fact l.Prime] : expSym_37 C k y hk l 1 = 1 := by
  have hm : C.SrcTgtCoreConditionToRData (1 : matrixInProof_61 k).1 y y (fun _ => 1) :=
    (C.one y hk.1 y _).mpr ⟨1, Subgroup.one_mem _, by simp [arithmeticAction], fun N _ => fun i j => by simp⟩
  apply aEqB_81; intro j
  rw [idealSpanIdentity_36 C k y hk l _ _ hm j]; simp

theorem singleConditionExpSym (l : ℕ) [Fact l.Prime] (σ : matrixInProof_61 k) (i : Fin D.n) : SingleCondition_3 D.L ℤ_[l] (expSym_37 C k y hk l σ) i := by
  unfold SingleCondition_3
  apply aEqB_81; intro j
  rw [mapMatrixIffSingleCondition_2, idealSpanIdentity_36 C k y hk l σ _ (flipCondition_5 C k y hk σ) j, idealSpanIdentity_47, ← mapMatrixIffSingleCondition_2, ← idealSpanIdentity_47,
    ← idealSpanIdentity_47]
  exact idealSpanIdentity_33 j _ _ ((C.wf _ _ _ _ (flipCondition_5 C k y hk σ)).2.2.2.2 (l ^ j)
    (pow_pos (Fact.out : l.Prime).pos _) (Pi.single i 1)).1

def matrixInProof_934 (l : ℕ) [Fact l.Prime] : matrixInProof_61 k →* FlipCondition D.n ℚ_[l] where
  toFun σ := (PadicInt.Coe.ringHom).mapMatrix (expSym_37 C k y hk l σ)
  map_one' := by simp only [expSymEqOne, map_one]
  map_mul' σ τ := by simp only [expSymIdentity_2, map_mul]

theorem matrixEqExpSym (l : ℕ) [Fact l.Prime] (σ : matrixInProof_61 k) (a b : Fin D.n) :
    matrixInProof_934 C k y hk l σ a b = ((expSym_37 C k y hk l σ a b : ℤ_[l]) : ℚ_[l]) := rfl

theorem adjugateMatrixMatrix (l : ℕ) [Fact l.Prime] (σ : matrixInProof_61 k) : adjugateMatrix D.L (matrixInProof_934 C k y hk l σ) := by
  have h1 : matrixInProof_934 C k y hk l σ * matrixInProof_934 C k y hk l σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : matrixInProof_934 C k y hk l σ⁻¹ * matrixInProof_934 C k y hk l σ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨⟨⟨⟨_, _, h1, h2⟩, rfl⟩, fun x => ?_⟩, fun a b => ?_, fun a b => ?_⟩
  · apply mulIdentity_880
    intro i
    exact (mapMatrixIffSingleCondition_2 D.L PadicInt.Coe.ringHom _ i).mp (congrArg _ (singleConditionExpSym C k y hk l σ i))
  · rw [matrixEqExpSym, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  · rw [Matrix.inv_eq_right_inv h1, matrixEqExpSym, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _

theorem matrixCanonicalHeights_3 (l : ℕ) [Fact l.Prime] (σ : matrixInProof_61 k) (u : ℕ → FlipCondition D.n ℤ) (hu : C.SrcTgtCoreConditionToRData σ.1 y y u) (N : ℕ) (hN : 0 < N) :
    MvPolynomialCardCondition_2 ‖(N : ℚ_[l])‖ (matrixInProof_934 C k y hk l σ - E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (u N))) := by
  obtain ⟨e, -, hle, hnorm⟩ := normBoundInProof_140 (l := l) N hN
  intro a b
  have hNormLeX : (matrixInProof_934 C k y hk l σ - E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (u N)) : FlipCondition D.n ℚ_[l]) a b =
      ((expSym_37 C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
    rw [Matrix.sub_apply, matrixEqExpSym]
    simp [E.canonicalHeights_3, SubgroupZModCondition.isAlgebraicIff, Matrix.map_apply]
  rw [hNormLeX]
  apply hnorm
  have h1 : ‖expSym_37 C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    have := congrFun (congrFun (idealSpanIdentity_36 C k y hk l σ u hu e) a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    exact (idealSpanIffNorm_2 e _ _).mp this
  have h2 : ‖((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e : ℤ)) := by
    rw [PadicInt.norm_int_le_pow_iff_dvd]
    have := (C.wf _ _ _ _ hu).2.2.2.1 (l ^ e) N hN hle a b
    rw [Matrix.sub_apply] at this; exact_mod_cast this
  have : expSym_37 C k y hk l σ a b - ((u N a b : ℤ) : ℤ_[l]) =
      (expSym_37 C k y hk l σ a b - ((u (l ^ e) a b : ℤ) : ℤ_[l])) + ((u (l ^ e) a b - u N a b : ℤ) : ℤ_[l]) := by
    push_cast; ring
  rw [this]
  exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)

end build

section idealMembership_2

theorem countableMemPts_2 {D : Dt} : Countable (memPts D.n) := by
  have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  exact Function.Injective.countable (f := Units.val) fun a b h => Units.ext h

theorem matrixMembership_53 (k : E.snocLast) (σ : valuationSubringArithmeticAction) (h : ∀ a ∈ k, σ a = a) : σ ∈ matrixInProof_61 k :=
  (mem_fixingSubgroup_iff valuationSubringArithmeticAction).mpr fun a ha => h a ha

theorem finiteDimensionalMemMatrix_2 {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (k : E.snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) (hk : C.subalgebraInProof k y) (N : ℕ) (hN : 0 < N) :
    ∃ k' : E.snocLast, FiniteDimensional ℚ k' ∧ ∀ σ ∈ matrixInProof_61 k', ∃ u, C.SrcTgtCoreConditionToRData σ y y u ∧ expSym N (u N) 1 := by
  have hM : 0 < 3 * N := by omega
  have h3 : 3 ∣ 3 * N := dvd_mul_right 3 N
  have hy := hk.1
  have hb := C.base (3 * N) hM h3
  have hx : C.θ (3 * N) y ≠ 0 := hb.1.model.ne y hy
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
  replace hc₀ : C.θ (3 * N) y c₀ ≠ 0 := hc₀
  haveI : FiniteDimensional ℚ k := hk.2.1
  have hCircleIdentity : IsIntegral ℚ (C.ζ (3 * N)) := hb.2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ)) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hCircleIdentity)
  set E' : E.snocLast := k ⊔ IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) with hEImpl
  haveI haveIFiniteDimensional_6 : FiniteDimensional ℚ E' := IntermediateField.finiteDimensional_sup _ _
  have hAddLeLog : ∀ a ∈ k, a ∈ E' := fun a ha => (le_sup_left : k ≤ E') ha
  have hIsPrimitiveRootEqMapOfInjective_2 : C.ζ (3 * N) ∈ E' :=
    (le_sup_right : IntermediateField.adjoin ℚ ({C.ζ (3 * N)} : Set ℂ) ≤ E') (IntermediateField.subset_adjoin _ _ rfl)
  haveI hMulLeJ : Countable E' := (Module.finBasis ℚ E').equivFun.injective.countable
  have hcountImpl : Countable E'.toSubfield := hMulLeJ
  haveI := countableMemPts_2 (D := D)
  have hConj := SiegelModularVarieties.F.isAlgebraicFinrankBoundMap SiegelModularVarieties.F.cardinalInProof
  set ρ : Fin (C.r (3 * N)) → ℂ := fun c => C.θ (3 * N) y c / C.θ (3 * N) y c₀ with hρ
  have hColMembership : ∀ c, {z | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E'.toSubfield, σ e = e) ∧ z = σ (ρ c)}.Countable := by
    intro c
    apply (Set.countable_range (fun γ : memPts D.n => C.θ (3 * N) (arithmeticAction γ y) c / C.θ (3 * N) (arithmeticAction γ y) c₀)).mono
    rintro z ⟨σ, hσ, rfl⟩
    have hPowEqPowSucc : (σ : valuationSubringArithmeticAction) ∈ matrixInProof_61 k := matrixMembership_53 k σ fun a ha => hσ a (hAddLeLog a ha)
    obtain ⟨u₀, minimalPeriodInProof, -⟩ := existsExpSym_7 C k y hk ⟨σ, hPowEqPowSucc⟩
    have hζ : σ (C.ζ (3 * N)) = C.ζ (3 * N) := hσ _ hIsPrimitiveRootEqMapOfInjective_2
    obtain ⟨hex, hconj⟩ := C.ex (3 * N) σ hM h3 hζ
    obtain ⟨y', u, hu, hcg⟩ := hex y hy
    have hc := hconj y y' u hu hcg
    obtain ⟨v, hvImpl, -⟩ := C.inv σ y y u₀ minimalPeriodInProof
    have hm := C.mul σ.symm σ y y y' v u hvImpl hu
    rw [RingEquiv.symm_trans_self] at hm
    obtain ⟨γ, -, hDistEqBy_4, -⟩ := (C.one y hy y' _).mp hm
    refine ⟨γ, ?_⟩
    obtain ⟨s, hs, hθ⟩ := hc.2.2
    show C.θ (3 * N) (arithmeticAction γ y) c / C.θ (3 * N) (arithmeticAction γ y) c₀ = σ (ρ c)
    rw [← hDistEqBy_4, hθ]
    simp only [Pi.smul_apply, smul_eq_mul, hρ, map_div₀]
    exact mul_div_mul_left _ _ hs
  have hint : ∀ c, IsIntegral ℚ (ρ c) := by
    intro c
    have h1 : IsAlgebraic E'.toSubfield (ρ c) := (hConj E'.toSubfield hcountImpl).2.1 _ (hColMembership c)
    have h2 : IsAlgebraic E' (ρ c) := h1
    haveI : Algebra.IsIntegral ℚ E' := Algebra.IsIntegral.of_finite ℚ E'
    exact isIntegral_trans (R := ℚ) (A := E') _ h2.isIntegral
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range ρ)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro z ⟨c, rfl⟩; exact hint c)
  refine ⟨E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), IntermediateField.finiteDimensional_sup _ _, fun σ hσ => ?_⟩
  have hfix : ∀ a ∈ E' ⊔ IntermediateField.adjoin ℚ (Set.range ρ), σ a = a := fun a ha =>
    (mem_fixingSubgroup_iff valuationSubringArithmeticAction).mp hσ a ha
  have hfE : ∀ a ∈ E', σ a = a := fun a ha => hfix a ((le_sup_left : E' ≤ _) ha)
  have hPadicInt : ∀ c, σ (ρ c) = ρ c := fun c =>
    hfix _ ((le_sup_right : IntermediateField.adjoin ℚ (Set.range ρ) ≤ _) (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
  have hr : ∀ i j, σ (C.θ (3 * N) y i / C.θ (3 * N) y j) = C.θ (3 * N) y i / C.θ (3 * N) y j := by
    intro i j
    have e : C.θ (3 * N) y i / C.θ (3 * N) y j = ρ i / ρ j := by
      simp only [hρ]; rw [div_div_div_cancel_right₀ hc₀]
    rw [e, map_div₀, hPadicInt, hPadicInt]
  obtain ⟨u, hu, hcg⟩ := existsExpSym_8 C σ y hy (3 * N) hM h3 (hfE _ hIsPrimitiveRootEqMapOfInjective_2) hr
  refine ⟨u, hu, ?_⟩
  have hw := (C.wf _ _ _ _ hu).2.2.2.1 N (3 * N) hM (dvd_mul_left N 3)
  exact expSym_45 N _ _ _ hw (expSym_47 N (3 * N) (dvd_mul_left N 3) _ _ hcg)

end idealMembership_2

def matrixLim_2 {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (k : E.snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) (hk : C.subalgebraInProof k y) : PrimeMatrixLimTopData C k y where
  ϱ l _ := matrixInProof_934 C k y hk l
  ex σ := ⟨_, flipCondition_5 C k y hk σ⟩
  lim σ u hu l _ := ⟨adjugateMatrixMatrix C k y hk l σ, fun N hN => matrixCanonicalHeights_3 C k y hk l σ u hu N hN⟩
  idealMembership_2 N hN := finiteDimensionalMemMatrix_2 C k y hk N hN

theorem matrixLim : SubalgebraPrimeCondition_3 := fun _ C k y hk => ⟨matrixLim_2 C k y hk⟩

end PureShimura.GaloisRepresentations
