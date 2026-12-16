import Mathlib
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix
open SpecialClosureComplexity (adjugateMatrix MvPolynomialCardCondition_2)

theorem expSymIffCastRingHom_5 {n : ℕ} (N : ℕ) (A B : FlipCondition n ℤ) :
    expSym N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  constructor
  · intro h; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm]; simpa [Matrix.sub_apply] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_sub_comm] at this; simpa [Matrix.sub_apply] using this

theorem mulEqExpSym_2 (D : Dt) (M : ℕ) (γ : memPts D.n) (h : γ ∈ D.subMembership M) :
    (∀ x, γ.1 * ad D.L ℤ x = ad D.L ℤ (γ.1 *ᵥ x) * γ.1) ∧ expSym M γ.1 1 := by
  unfold Dt.subMembership at h
  induction h using Subgroup.closure_induction with
  | mem x hx => exact ⟨hx.1.1, hx.2⟩
  | one => exact ⟨fun x => by simp, fun i j => by simp⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun a => ?_, ?_⟩
    · rw [Units.val_mul, Matrix.mul_assoc, hy.1 a, ← Matrix.mul_assoc, hx.1, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [expSymIffCastRingHom_5] at hx hy ⊢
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
    · rw [expSymIffCastRingHom_5] at hx ⊢
      have h2 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have := congrArg (Int.castRingHom (ZMod M)).mapMatrix h2
      rw [map_mul, hx.2, map_one, mul_one] at this; rw [map_one]; exact this

theorem detNeZero_55 {n : ℕ} (S : FlipCondition n ℤ) (m : ℕ) (h3 : ¬ 3 ∣ m)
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

theorem aEqZero_30 {n : ℕ} (A S : FlipCondition n ℤ) (hd : S.det ≠ 0) (h : A * S = 0) : A = 0 := by
  have : A * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at this
  exact (smul_eq_zero.mp this).resolve_left hd

theorem valueEqZero_1086 {n : ℕ} (Y : FlipCondition n (ZMod 3)) : (3 : ℤ) • Y = 0 := by
  have h : (3 : ZMod 3) = 0 := rfl
  ext i j; simp [zsmul_eq_mul, h]

theorem oneIdentity_208 {n : ℕ} (δ : memPts n) (h1 : expSym 3 δ.1 1) (h3 : δ ^ 3 = 1) : δ = 1 := by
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
    apply detNeZero_55 _ 1 (by norm_num)
    rw [map_add, map_add, map_zsmul, map_zsmul, valueEqZero_1086, valueEqZero_1086, map_one]; simp
  have hB0 := aEqZero_30 _ _ hd hE
  apply Units.ext; rw [hB, hB0]; simp

theorem oneIdentity_488 {n : ℕ} (γ : memPts n) (h1 : expSym 3 γ.1 1) : ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hγ
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hδ : γ ^ m' = 1 := by
        apply oneIdentity_208
        · rw [expSymIffCastRingHom_5] at h1 ⊢; rw [Units.val_pow_eq_pow_val, map_pow, h1, map_one, one_pow]
        · rw [← pow_mul, mul_comm]; exact hγ
      exact ih m' (by omega) (by omega) hδ
    · have hS := mul_geom_sum γ.1 m
      rw [← Units.val_pow_eq_pow_val, hγ, Units.val_one, sub_self] at hS
      have hd := detNeZero_55 (∑ i ∈ Finset.range m, γ.1 ^ i) m h3 (by
        rw [expSymIffCastRingHom_5, map_one] at h1
        rw [map_sum]; simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
      exact Units.ext (sub_eq_zero.mp (aEqZero_30 _ _ hd hS))

theorem addIdentity_970 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (x z : MatrixMvPolynomialCondition n R) :
    ad L R (x + z) = ad L R x + ad L R z := by
  unfold ad; simp [add_smul, Finset.sum_add_distrib]

theorem unfoldSmulSumEq {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (t : R) (x : MatrixMvPolynomialCondition n R) :
    ad L R (t • x) = t • ad L R x := by
  unfold ad; simp [Finset.smul_sum, smul_smul]

theorem mapMatrixIdentity_28 {n : ℕ} (L : LieLattice n) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : MatrixMvPolynomialCondition n R) :
    ad L S (f ∘ a) = f.mapMatrix (ad L R a) := by
  unfold ad; ext i j
  simp [Matrix.sum_apply, map_sum, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply]

def toFunMapAdd_37 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] : MatrixMvPolynomialCondition n R →ₗ[R] FlipCondition n R where
  toFun := ad L R
  map_add' := addIdentity_970 L R
  map_smul' := unfoldSmulSumEq L R

theorem castRingHomIdentity_32 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (γ : FlipCondition n ℤ)
    (h : ∀ x, γ * ad L ℤ x = ad L ℤ (γ *ᵥ x) * γ) (x : MatrixMvPolynomialCondition n R) :
    (Int.castRingHom R).mapMatrix γ * ad L R x =
      ad L R ((Int.castRingHom R).mapMatrix γ *ᵥ x) * (Int.castRingHom R).mapMatrix γ := by
  set g := (Int.castRingHom R).mapMatrix γ with hg
  have key : (LinearMap.mulLeft R g).comp (toFunMapAdd_37 L R) =
      (LinearMap.mulRight R g).comp ((toFunMapAdd_37 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, toFunMapAdd_37, LinearMap.coe_mk, AddHom.coe_mk]
    have e : (Pi.single i 1 : MatrixMvPolynomialCondition n R) = (Int.castRingHom R) ∘ (Pi.single i 1 : MatrixMvPolynomialCondition n ℤ) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    have e2 : g *ᵥ ((Int.castRingHom R) ∘ (Pi.single i 1 : MatrixMvPolynomialCondition n ℤ)) = (Int.castRingHom R) ∘ (γ *ᵥ Pi.single i 1) := by
      ext j; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
    rw [e, e2, mapMatrixIdentity_28, mapMatrixIdentity_28, hg, ← map_mul, h, map_mul]
  have := congrArg (fun φ => φ x) key
  simpa [toFunMapAdd_37] using this

theorem traceIdentity_94 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (x z : MatrixMvPolynomialCondition n R) :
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

theorem castRingHomIdentity_28 (D : Dt) (δ : memPts D.n) (hA : ∀ x, δ.1 * ad D.L ℤ x = ad D.L ℤ (δ.1 *ᵥ x) * δ.1)
    (y : MatrixMvPolynomialCondition D.n ℝ) (hy : arithmeticAction δ y = y) (x : MatrixMvPolynomialCondition D.n ℝ) :
    ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x) ⬝ᵥ (D.summableGtExp y *ᵥ ((Int.castRingHom ℝ).mapMatrix δ.1 *ᵥ x)) =
      x ⬝ᵥ (D.summableGtExp y *ᵥ x) := by
  set g := (Int.castRingHom ℝ).mapMatrix δ.1 with hg
  set gi := (Int.castRingHom ℝ).mapMatrix (δ⁻¹).1 with hgi
  have h1 : g * gi = 1 := by rw [hg, hgi, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have supportCoeff_37 := castRingHomIdentity_32 D.L ℝ δ.1 hA
  have hgy : g *ᵥ y = y := hy
  have hcomm : g * ad D.L ℝ y = ad D.L ℝ y * g := by rw [supportCoeff_37, hgy]
  have hconj : ∀ v, ad D.L ℝ (g *ᵥ v) = g * ad D.L ℝ v * gi := by
    intro v; rw [supportCoeff_37, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hB : ∀ u v, (g *ᵥ u) ⬝ᵥ (isKillingDistinct D.L ℝ *ᵥ (g *ᵥ v)) = u ⬝ᵥ (isKillingDistinct D.L ℝ *ᵥ v) := by
    intro u v
    rw [traceIdentity_94, traceIdentity_94, hconj, hconj]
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

theorem normPos_8 {n : ℕ} (P : FlipCondition n ℝ) (hP : P.PosDef) :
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

theorem powEqOne_62 {n : ℕ} (γ : memPts n) (B : ℕ) (hB : ∀ k : ℕ, ∀ i j, |((γ ^ k).1 i j)| ≤ B) :
    ∃ m, 0 < m ∧ γ ^ m = 1 := by
  have hS : (Set.range (fun f : Fin n → Fin n → Finset.Icc (-(B : ℤ)) B => (Matrix.of fun i j => (f i j : ℤ) : FlipCondition n ℤ))).Finite :=
    Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => (γ ^ k).1)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨(γ ^ k).1 i j, Finset.mem_Icc.mpr (abs_le.mp (hB k i j))⟩, by ext; simp⟩)
  refine ⟨b - a, by omega, ?_⟩
  have h : γ ^ a = γ ^ b := Units.ext he
  rw [← Nat.add_sub_cancel' hab.le, pow_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem oneIdentity_248 (D : Dt) (γ : memPts D.n) (hγ : γ ∈ D.subMembership 3) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) (h : arithmeticAction γ y = y) :
    γ = 1 := by
  have h3 := (mulEqExpSym_2 D 3 γ hγ).2
  have hpts : y ∈ pts D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨c, hc, hQ⟩ := normPos_8 (D.summableGtExp y) hpts.2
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
    have hl := (mulEqExpSym_2 D 3 (γ ^ k) (Subgroup.pow_mem _ hγ k)).1
    have hq := castRingHomIdentity_28 D (γ ^ k) hl y (hpowImpl k) (Pi.single j 1)
    set v := (Int.castRingHom ℝ).mapMatrix (γ ^ k).1 *ᵥ Pi.single j 1
    have hviImpl : v i = ((γ ^ k).1 i j : ℝ) := by simp [v, Matrix.mulVec_single, RingHom.mapMatrix_apply]
    have h1 := hQ v
    rw [hq] at h1
    have submoduleZMod_125 : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this
    have hj : (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℝ) ⬝ᵥ (D.summableGtExp y *ᵥ Pi.single j 1) / c ≤ T := by
      apply Finset.single_le_sum (f := fun j => (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℝ) ⬝ᵥ (D.summableGtExp y *ᵥ Pi.single j 1) / c)
        (fun j _ => div_nonneg (le_of_lt (by
          have := hQ (Pi.single j 1); have hp := normPos_8 (D.summableGtExp y) hpts.2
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
  obtain ⟨m, hm, measurableInProof_42⟩ := powEqOne_62 γ _ hb
  exact oneIdentity_488 γ h3 m hm measurableInProof_42

section padic
variable {l : ℕ} [Fact l.Prime]

abbrev idealSpan_37 (l : ℕ) [Fact l.Prime] (j : ℕ) : ℤ_[l] →+* ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ j} :=
  Ideal.Quotient.mk _

theorem idealSpanIffNorm (j : ℕ) (a b : ℤ_[l]) : idealSpan_37 l j a = idealSpan_37 l j b ↔ ‖a - b‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Ideal.Quotient.eq, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem idealSpanIdentity_37 (j : ℕ) (a b : ℤ) (h : ((l ^ j : ℕ) : ℤ) ∣ a - b) : idealSpan_37 l j (a : ℤ_[l]) = idealSpan_37 l j b := by
  rw [idealSpanIffNorm, ← Int.cast_sub, PadicInt.norm_int_le_pow_iff_dvd]; exact_mod_cast h

theorem lStrictBound_4 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt

theorem aEqZero_49 (a : ℤ_[l]) (h : ∀ j, idealSpan_37 l j a = idealSpan_37 l j 0) : a = 0 := by
  have hb : ∀ j : ℕ, ‖a‖ ≤ ((l : ℝ)⁻¹) ^ j := fun j => by
    have := (idealSpanIffNorm j a 0).mp (h j); rw [sub_zero] at this; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  have ht : Filter.Tendsto (fun j : ℕ => ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ lStrictBound_4)
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem aEqB_157 {n : ℕ} (A B : FlipCondition n ℤ_[l]) (h : ∀ j, (idealSpan_37 l j).mapMatrix A = (idealSpan_37 l j).mapMatrix B) :
    A = B := by
  ext a b; rw [← sub_eq_zero]; apply aEqZero_49; intro j; rw [map_sub, map_zero, sub_eq_zero]
  exact congrFun (congrFun (h j) a) b

theorem idealSpanIdentity_39 {n : ℕ} (j : ℕ) (A B : FlipCondition n ℤ) (h : expSym (l ^ j) A B) :
    (idealSpan_37 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      (idealSpan_37 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix B) := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  apply idealSpanIdentity_37; simpa [Matrix.sub_apply] using h a b

theorem idealSpanIdentity_46 (s : ℕ → ℤ) (hs : ∀ j j', j ≤ j' → ((l ^ j : ℕ) : ℤ) ∣ s j' - s j) :
    ∃ z : ℤ_[l], ∀ j, idealSpan_37 l j z = idealSpan_37 l j (s j) := by
  have hc : CauchySeq (fun j => (s j : ℤ_[l])) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (lStrictBound_4 (l := l)))
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Int.cast_sub]
    have : ‖((s m - s N : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(N : ℤ)) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs N m hm)
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this; linarith
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, fun j => (idealSpanIffNorm j _ _).mpr ?_⟩
  have ht : Filter.Tendsto (fun m => ‖(s m : ℤ_[l]) - s j‖) Filter.atTop (nhds ‖z - s j‖) :=
    (hz.sub_const _).norm
  apply le_of_tendsto ht
  rw [Filter.eventually_atTop]; refine ⟨j, fun m hm => ?_⟩
  rw [← Int.cast_sub]; exact PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast hs j m hm)

theorem idealSpanIdentity_40 {n : ℕ} (v : ℕ → FlipCondition n ℤ) (hvImpl : ∀ j j', j ≤ j' → expSym (l ^ j) (v j) (v j')) :
    ∃ Z : FlipCondition n ℤ_[l], ∀ j, (idealSpan_37 l j).mapMatrix Z = (idealSpan_37 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix (v j)) := by
  have H : ∀ a b, ∃ z : ℤ_[l], ∀ j, idealSpan_37 l j z = idealSpan_37 l j (v j a b) := fun a b =>
    idealSpanIdentity_46 (fun j => v j a b) (fun j j' h => by
      have := hvImpl j j' h a b; rw [Matrix.sub_apply] at this; rw [dvd_sub_comm]; exact this)
  choose Z hZImpl using H
  refine ⟨Matrix.of Z, fun j => ?_⟩
  ext a b; simpa [RingHom.mapMatrix_apply] using hZImpl a b j

theorem normBoundInProof_115 (N : ℕ) (hN : 0 < N) : ∃ e : ℕ, e ∣ e ∧ l ^ e ∣ N ∧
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

def SingleCondition_2 (R : Type) [CommRing R] (g : FlipCondition n R) (i : Fin n) : Prop :=
  g * ad L R (Pi.single i 1) = ad L R (g *ᵥ Pi.single i 1) * g

theorem singleIdentity_114 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin n) :
    f ∘ (Pi.single i 1 : MatrixMvPolynomialCondition n R) = Pi.single i 1 := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem mapMatrixIdentity_38 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : FlipCondition n R) (v : MatrixMvPolynomialCondition n R) :
    f ∘ (M *ᵥ v) = f.mapMatrix M *ᵥ (f ∘ v) := funext fun i => RingHom.map_mulVec f M v i

theorem mapMatrixIffSingleCondition {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : FlipCondition n R) (i : Fin n) :
    f.mapMatrix (g * ad L R (Pi.single i 1)) = f.mapMatrix (ad L R (g *ᵥ Pi.single i 1) * g) ↔
      SingleCondition_2 L S (f.mapMatrix g) i := by
  unfold SingleCondition_2
  rw [map_mul, map_mul, ← mapMatrixIdentity_28, ← mapMatrixIdentity_28, mapMatrixIdentity_38, singleIdentity_114]

theorem mulIdentity_1008 (R : Type) [CommRing R] (g : FlipCondition n R) (hb : ∀ i, SingleCondition_2 L R g i) (x : MatrixMvPolynomialCondition n R) :
    g * ad L R x = ad L R (g *ᵥ x) * g := by
  have key : (LinearMap.mulLeft R g).comp (toFunMapAdd_37 L R) =
      (LinearMap.mulRight R g).comp ((toFunMapAdd_37 L R).comp (Matrix.mulVecLin g)) := by
    apply (Pi.basisFun R (Fin n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      Matrix.mulVecLin_apply, toFunMapAdd_37, LinearMap.coe_mk, AddHom.coe_mk]
    exact hb i
  have := congrArg (fun φ => φ x) key
  simpa [toFunMapAdd_37] using this
end singleIdentity_5

section ub
variable {l : ℕ} [Fact l.Prime]

theorem sumLeC_7 {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem matrixMulApply_14 {n : ℕ} (X Y : FlipCondition n ℚ_[l]) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : MvPolynomialCardCondition_2 a X) (hY : MvPolynomialCardCondition_2 b Y) :
    MvPolynomialCardCondition_2 (a * b) (X * Y) := by
  intro i j; rw [Matrix.mul_apply]
  apply sumLeC_7 _ _ _ (mul_nonneg ha hb); intro k _
  rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha

theorem maxInProof_84 {n : ℕ} (X Y : FlipCondition n ℚ_[l]) (a b : ℝ) (hX : MvPolynomialCardCondition_2 a X) (hY : MvPolynomialCardCondition_2 b Y) : MvPolynomialCardCondition_2 (max a b) (X + Y) := by
  intro i j; rw [Matrix.add_apply]; exact (Padic.nonarchimedean _ _).trans (max_le_max (hX i j) (hY i j))

theorem maxInProof_83 {n : ℕ} (X Y : FlipCondition n ℚ_[l]) (a b : ℝ) (hX : MvPolynomialCardCondition_2 a X) (hY : MvPolynomialCardCondition_2 b Y) : MvPolynomialCardCondition_2 (max a b) (X - Y) := by
  intro i j; rw [Matrix.sub_apply, sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le_max (hX i j) (by rw [norm_neg]; exact hY i j))

theorem fullCondition_28 {n : ℕ} (X : FlipCondition n ℚ_[l]) (a b : ℝ) (h : a ≤ b) (hX : MvPolynomialCardCondition_2 a X) : MvPolynomialCardCondition_2 b X :=
  fun i j => (hX i j).trans h

theorem matrixOneApplyNe {n : ℕ} : MvPolynomialCardCondition_2 1 (1 : FlipCondition n ℚ_[l]) := by
  intro i j; by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem succPowSucc_26 {n : ℕ} (X : FlipCondition n ℚ_[l]) (hX : MvPolynomialCardCondition_2 1 X) : ∀ m : ℕ, MvPolynomialCardCondition_2 1 (X ^ m) := by
  intro m; induction m with
  | zero => simpa using matrixOneApplyNe
  | succ m ih => rw [pow_succ]; simpa using matrixMulApply_14 _ _ 1 1 zero_le_one zero_le_one ih hX

theorem succPowSucc_33 {n : ℕ} (X Y : FlipCondition n ℚ_[l]) (ε : ℝ) (hε : 0 ≤ ε) (hX : MvPolynomialCardCondition_2 1 X) (hY : MvPolynomialCardCondition_2 1 Y) (h : MvPolynomialCardCondition_2 ε (X - Y)) :
    ∀ m : ℕ, MvPolynomialCardCondition_2 ε (X ^ m - Y ^ m) := by
  intro m; induction m with
  | zero => intro i j; simp [hε]
  | succ m ih =>
    have e : X ^ (m + 1) - Y ^ (m + 1) = X ^ m * (X - Y) + (X ^ m - Y ^ m) * Y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [e]
    have h1 := matrixMulApply_14 _ _ 1 ε zero_le_one hε (succPowSucc_26 X hX m) h
    have h2 := matrixMulApply_14 _ _ ε 1 hε zero_le_one ih hY
    rw [one_mul] at h1; rw [mul_one] at h2
    simpa using maxInProof_84 _ _ _ _ h1 h2

theorem tEqZero_11 {n : ℕ} (T : FlipCondition n ℚ_[l]) (C : ℝ) (h : ∀ j : ℕ, MvPolynomialCardCondition_2 (C * (l : ℝ) ^ (-(j : ℤ))) T) : T = 0 := by
  ext a b
  have ht : Filter.Tendsto (fun j : ℕ => C * ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ lStrictBound_4)).const_mul C
  rw [mul_zero] at ht
  have hb : ∀ j : ℕ, ‖T a b‖ ≤ C * ((l : ℝ)⁻¹) ^ j := fun j => by
    have := h j a b; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem normLeMul_15 {n : ℕ} (X : FlipCondition n ℚ_[l]) (u : MatrixMvPolynomialCondition n ℚ_[l]) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : MvPolynomialCardCondition_2 a X)
    (hu : ∀ i, ‖u i‖ ≤ b) : ∀ i, ‖(X *ᵥ u) i‖ ≤ a * b := by
  intro i; simp only [Matrix.mulVec, dotProduct]
  apply sumLeC_7 _ _ _ (mul_nonneg ha hb); intro k _
  rw [norm_mul]; exact mul_le_mul (hX i k) (hu k) (norm_nonneg _) ha

theorem normLePow_32 (j : ℕ) : ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(j : ℤ)) := by
  rw [Nat.cast_mul, norm_mul, Nat.cast_pow, Padic.norm_p_pow]
  have : ‖((3 : ℕ) : ℚ_[l])‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := l) 3; simpa using this
  calc ‖((3 : ℕ) : ℚ_[l])‖ * (l : ℝ) ^ (-(j : ℤ)) ≤ 1 * (l : ℝ) ^ (-(j : ℤ)) := by gcongr
    _ = _ := one_mul _
end ub

theorem mulIdentity_1330 {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ g : ι → ℤ, ∀ i, (g i : ℚ) = d * f i := by
  classical
  have hd : ∀ i, ∃ q : ℕ, (∏ j, (f j).den) = (f i).den * q := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose q hq using hd
  refine ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => (q i : ℤ) * (f i).num, fun i => ?_⟩
  have e1 : ((f i).num : ℚ) = f i * (f i).den := (Rat.mul_den_eq_num (f i)).symm
  have e2 : ((∏ j, (f j).den : ℕ) : ℚ) = (f i).den * q i := by exact_mod_cast hq i
  rw [e2]; push_cast [e1]; ring

theorem valueEqZero_941 {ι : Type} [Fintype ι] [DecidableEq ι] (τ : ι → ℤ) (G : Matrix ι ι ℤ) (h : τ = (3 : ℤ) • (G *ᵥ τ)) : τ = 0 := by
  have hk : ∀ k : ℕ, τ = ((3 : ℤ) ^ k) • (G ^ k *ᵥ τ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [h, ih]
      rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_succ', ← pow_succ']
  funext i
  have hRangeNotMem : ((3 : ℤ) ^ (τ i).natAbs) ∣ τ i := by
    have := congrFun (hk (τ i).natAbs) i
    rw [Pi.smul_apply, smul_eq_mul] at this
    exact ⟨_, this⟩
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hRangeNotMem
  rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num)

theorem aEqMatrix {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℤ)
    (h : (Int.castRingHom (ZMod 3)).mapMatrix A = (Int.castRingHom (ZMod 3)).mapMatrix B) :
    A = B + (3 : ℤ) • Matrix.of fun a b => (A - B) a b / 3 := by
  ext a b
  have e := congrFun (congrFun h a) b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.sub_apply]
  rw [Int.mul_ediv_cancel' (by rw [dvd_sub_comm]; exact_mod_cast e)]; ring

theorem vIdentity_49 {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : Matrix ι ι ℤ)
    (hψ : (Int.castRingHom (ZMod 3)).mapMatrix ψ = 1) (v : ι → ℤ) (h3 : ψ ^ 3 *ᵥ v = v) : ψ *ᵥ v = v := by
  have hB := aEqMatrix ψ 1 (by rw [hψ, map_one])
  set B := Matrix.of fun a b => (ψ - 1) a b / 3
  have hE : ψ ^ 3 - 1 = (9 : ℤ) • ((1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) * B) := by rw [hB]; noncomm_ring
  have h0 : (ψ ^ 3 - 1) *ᵥ v = 0 := by rw [Matrix.sub_mulVec, h3, Matrix.one_mulVec, sub_self]
  rw [hE, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec] at h0
  have h1 : (1 + (3 : ℤ) • B + (3 : ℤ) • B ^ 2) *ᵥ (B *ᵥ v) = 0 := by
    have := (smul_eq_zero.mp h0).resolve_left (by norm_num); exact this
  have hw : B *ᵥ v = (3 : ℤ) • ((-(B + B ^ 2)) *ᵥ (B *ᵥ v)) := by
    funext i
    have hValueNeZero_36 := congrFun h1 i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hValueNeZero_36
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul]
    linear_combination hValueNeZero_36
  have hw0 := valueEqZero_941 _ _ hw
  rw [hB, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hw0, smul_zero, add_zero]

theorem vIdentity_80 {ι : Type} [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℤ)
    (hg : (Int.castRingHom (ZMod 3)).mapMatrix g = 1) (v : ι → ℤ) : ∀ m : ℕ, 0 < m → g ^ m *ᵥ v = v → g *ᵥ v = v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hvImpl
    by_cases h3 : 3 ∣ m
    · obtain ⟨m', rfl⟩ := h3
      have hψ : (Int.castRingHom (ZMod 3)).mapMatrix (g ^ m') = 1 := by rw [map_pow, hg, one_pow]
      have h1 := vIdentity_49 (g ^ m') hψ v (by rw [← pow_mul, mul_comm]; exact hvImpl)
      exact ih m' (by omega) (by omega) h1
    · have hS := aEqMatrix (∑ i ∈ Finset.range m, g ^ i) ((m : ℤ) • 1) (by
        rw [map_sum, map_zsmul, map_one]; simp only [map_pow, hg, one_pow, Finset.sum_const, Finset.card_range]
        rw [natCast_zsmul])
      set T := Matrix.of fun a b => (∑ i ∈ Finset.range m, g ^ i - (m : ℤ) • 1) a b / 3
      set τ := (g - 1) *ᵥ v
      have h0 : (∑ i ∈ Finset.range m, g ^ i) *ᵥ τ = 0 := by
        rw [Matrix.mulVec_mulVec, geom_sum_mul, Matrix.sub_mulVec, hvImpl, Matrix.one_mulVec, sub_self]
      rw [hS, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (m : ℤ) * m = 1 + 3 * t := by
        have : ((m : ℤ) * m - 1) % 3 = 0 := by
          have hMBound : (m : ℤ) % 3 = 1 ∨ (m : ℤ) % 3 = 2 := by omega
          rcases hMBound with h | h <;> simp [Int.sub_emod, Int.mul_emod, h]
        exact ⟨((m : ℤ) * m - 1) / 3, by omega⟩
      have hτ : τ = (3 : ℤ) • ((-((m : ℤ) • T) - t • 1) *ᵥ τ) := by
        funext i
        have hValueNeZero_38 := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hValueNeZero_38
        simp only [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination (m : ℤ) * hValueNeZero_38 - τ i * ht
      have inlInProof_57 := valueEqZero_941 _ _ hτ
      have : (g - 1) *ᵥ v = 0 := inlInProof_57
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this; exact this

section cen

theorem matrixMulVecEq_10 {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R] (x z : MatrixMvPolynomialCondition n R) :
    ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  funext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  rw [L.alt]; push_cast; ring

theorem aEqB_130 {n : ℕ} {R : Type} [CommRing R] (A B : FlipCondition n R) (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := by
  ext i j; have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem aEqB_105 {n : ℕ} (A B : FlipCondition n ℝ) (h : ∀ x z, x ⬝ᵥ (A *ᵥ z) = x ⬝ᵥ (B *ᵥ z)) : A = B := by
  ext i j; have := h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem castHomIdentity_11 (D : Dt) (ω : FlipCondition D.n ℚ) (hω : ω ∈ W.TrdegOverCondition_2 D) (R : Type) [Field R] [CharZero R] (x : MatrixMvPolynomialCondition D.n R) :
    (Rat.castHom R).mapMatrix ω * ad D.L R x = ad D.L R x * (Rat.castHom R).mapMatrix ω := by
  set g := (Rat.castHom R).mapMatrix ω with hg
  have key : (LinearMap.mulLeft R g).comp (toFunMapAdd_37 D.L R) = (LinearMap.mulRight R g).comp (toFunMapAdd_37 D.L R) := by
    apply (Pi.basisFun R (Fin D.n)).ext; intro i
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Pi.basisFun_apply,
      toFunMapAdd_37, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← singleIdentity_114 (Rat.castHom R) i, mapMatrixIdentity_28, hg, ← map_mul, ← map_mul, hω]
  have := congrArg (fun φ => φ x) key
  simpa [toFunMapAdd_37] using this

theorem castHomIdentity_10 (D : Dt) (ω : FlipCondition D.n ℚ) (hω : ω ∈ W.TrdegOverCondition_2 D) (R : Type) [Field R] [CharZero R] (x : MatrixMvPolynomialCondition D.n R) :
    ad D.L R ((Rat.castHom R).mapMatrix ω *ᵥ x) = (Rat.castHom R).mapMatrix ω * ad D.L R x := by
  apply aEqB_130; intro z
  rw [matrixMulVecEq_10, Matrix.mulVec_mulVec, ← castHomIdentity_11 D ω hω R z, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    matrixMulVecEq_10 D.L R z x, Matrix.mulVec_neg, neg_neg]

theorem castHomIdentity_8 (D : Dt) (ω : FlipCondition D.n ℚ) (hω : ω ∈ W.TrdegOverCondition_2 D) :
    ((Rat.castHom ℝ).mapMatrix ω)ᵀ * D.summableGtExp D.y₀ = D.summableGtExp D.y₀ * (Rat.castHom ℝ).mapMatrix ω := by
  set g := (Rat.castHom ℝ).mapMatrix ω with hg
  have hk : gᵀ * isKillingDistinct D.L ℝ = isKillingDistinct D.L ℝ * g := by
    apply aEqB_105; intro x z
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      traceIdentity_94, traceIdentity_94, castHomIdentity_10 D ω hω ℝ, castHomIdentity_10 D ω hω ℝ, ← Matrix.mul_assoc, ← castHomIdentity_11 D ω hω ℝ x,
      Matrix.mul_assoc]
  have hc := castHomIdentity_11 D ω hω ℝ D.y₀
  rw [← hg] at hc
  have hc2Impl : g * (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2) = (1 + (2 : ℝ) • ad D.L ℝ D.y₀ ^ 2) * g := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pow_two,
      ← Matrix.mul_assoc, hc, Matrix.mul_assoc, hc, Matrix.mul_assoc]
  unfold Dt.summableGtExp
  rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hk, Matrix.mul_assoc, hc2Impl, Matrix.mul_assoc]

theorem mulIdentity_898 {n : ℕ} (P : FlipCondition n ℝ) (hP : P.PosDef) : ∃ B valuationSubringTotalDegree : FlipCondition n ℝ, Bᵀ * B = P ∧ B * valuationSubringTotalDegree = 1 ∧ valuationSubringTotalDegree * B = 1 := by
  classical
  set U := (hP.1.eigenvectorUnitary : FlipCondition n ℝ) with hUdef
  have extInProof : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hP.1.eigenvectorUnitary.2
  have hU2Impl : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hP.1.eigenvectorUnitary.2
  have hst : (star U)ᵀ = U := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hspImpl := hP.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspImpl
  set s : Fin n → ℝ := fun i => Real.sqrt (hP.1.eigenvalues i) with hs
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hP.eigenvalues_pos i)
  have hss : diagonal s * diagonal s = diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    simp [hs, Real.mul_self_sqrt (le_of_lt (hP.eigenvalues_pos i))]
  have hsi : diagonal s * diagonal (fun i => (s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hs0 i).ne'
  have his : diagonal (fun i => (s i)⁻¹) * diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; rw [← Matrix.diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hs0 i).ne'
  refine ⟨diagonal s * star U, U * diagonal (fun i => (s i)⁻¹), ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hst, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal s),
      hss, ← Matrix.mul_assoc]
    exact hspImpl.symm
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (star U), hU2Impl, Matrix.one_mul, hsi]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), his, Matrix.one_mul, extInProof]

theorem mulEqTrace_3 {n : ℕ} (P : FlipCondition n ℝ) (hP : P.PosDef) : ∃ K : ℝ, 0 ≤ K ∧ ∀ A : FlipCondition n ℝ, Aᵀ * P = P * A →
    ∀ i j, |A i j| ≤ K * (1 + (A * A).trace) := by
  obtain ⟨B, valuationSubringTotalDegree, h1, h2, h3⟩ := mulIdentity_898 P hP
  set FractionRingMvPolynomialCarrier : Fin n → Fin n → ℝ := fun i j => ∑ a, ∑ b, |valuationSubringTotalDegree i a| * |B b j|
  have hKf : ∀ i j, 0 ≤ FractionRingMvPolynomialCarrier i j := fun i j => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨∑ i, ∑ j, FractionRingMvPolynomialCarrier i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hKf i j, fun A hA i j => ?_⟩
  set A' := B * A * valuationSubringTotalDegree with hA'
  have hMulEqMatrix_14 : valuationSubringTotalDegreeᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  have e1 : Aᵀ * Bᵀ = Bᵀ * A' := by
    have this : Aᵀ * P * valuationSubringTotalDegree = P * A * valuationSubringTotalDegree := by rw [hA]
    rw [← h1] at this
    calc Aᵀ * Bᵀ = Aᵀ * (Bᵀ * B) * valuationSubringTotalDegree := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = Bᵀ * B * A * valuationSubringTotalDegree := this
      _ = Bᵀ * A' := by rw [hA']; simp only [Matrix.mul_assoc]
  have hsym : A'ᵀ = A' := by
    rw [hA', Matrix.transpose_mul, Matrix.transpose_mul, ← hA', e1, ← Matrix.mul_assoc, hMulEqMatrix_14, Matrix.one_mul]
  have htrImpl : (A * A).trace = (A' * A').trace := by
    have e2 : A' * A' = B * (A * A) * valuationSubringTotalDegree := by
      rw [hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc valuationSubringTotalDegree B, h3, Matrix.one_mul]
    rw [e2, Matrix.trace_mul_comm (B * (A * A)) valuationSubringTotalDegree, ← Matrix.mul_assoc, h3, Matrix.one_mul]
  have hsq : ∀ a b, A' a b ^ 2 ≤ (A' * A').trace := by
    have e : (A' * A').trace = ∑ a, ∑ b, A' a b ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      have := congrFun (congrFun hsym a) b
      rw [Matrix.transpose_apply] at this; rw [this]; ring
    intro a b; rw [e]
    calc A' a b ^ 2 ≤ ∑ b', A' a b' ^ 2 :=
          Finset.single_le_sum (f := fun b' => A' a b' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', A' a' b' ^ 2 := Finset.single_le_sum (f := fun a' => ∑ b', A' a' b' ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have habs : ∀ a b, |A' a b| ≤ 1 + (A * A).trace := fun a b => by
    rw [htrImpl]; nlinarith [hsq a b, abs_nonneg (A' a b), sq_abs (A' a b), sq_nonneg (|A' a b| - 1)]
  have hMvPolynomialIdentity_6 : A = valuationSubringTotalDegree * A' * B := by
    rw [hA']; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc valuationSubringTotalDegree B, h3, Matrix.one_mul, Matrix.mul_one]
  have hNormLeX : A i j = ∑ a, ∑ b, valuationSubringTotalDegree i a * A' a b * B b j := by
    conv_lhs => rw [hMvPolynomialIdentity_6]
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hpos : 0 ≤ 1 + (A * A).trace := by linarith [habs i i, abs_nonneg (A' i i)]
  calc |A i j| ≤ ∑ a, ∑ b, |valuationSubringTotalDegree i a| * |A' a b| * |B b j| := by
        rw [hNormLeX]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => by rw [abs_mul, abs_mul])))
    _ ≤ ∑ a, ∑ b, |valuationSubringTotalDegree i a| * (1 + (A * A).trace) * |B b j| := by gcongr with a _ b _; exact habs a b
    _ = FractionRingMvPolynomialCarrier i j * (1 + (A * A).trace) := by
        simp only [FractionRingMvPolynomialCarrier, Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
    _ ≤ (∑ i, ∑ j, FractionRingMvPolynomialCarrier i j) * (1 + (A * A).trace) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        exact (Finset.single_le_sum (f := fun j => FractionRingMvPolynomialCarrier i j) (fun j _ => hKf i j) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, FractionRingMvPolynomialCarrier i j) (fun i _ => Finset.sum_nonneg fun j _ => hKf i j)
            (Finset.mem_univ i))
end cen

section padicInt

def matrixInProof_745 {n : ℕ} (g gi : FlipCondition n ℤ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  Matrix.of fun p q => g p.1 q.1 * gi q.2 p.2

def fullCondition_60 {n : ℕ} (Ω : FlipCondition n ℤ) : Fin n × Fin n → ℤ := fun p => Ω p.1 p.2

theorem matrixEqMul_78 {n : ℕ} (g gi Ω : FlipCondition n ℤ) : matrixInProof_745 g gi *ᵥ fullCondition_60 Ω = fullCondition_60 (g * Ω * gi) := by
  funext p
  simp only [matrixInProof_745, fullCondition_60, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring

theorem matrixEqPow_25 {n : ℕ} (g gi : FlipCondition n ℤ) (k : ℕ) : ∀ Ω : FlipCondition n ℤ,
    matrixInProof_745 g gi ^ k *ᵥ fullCondition_60 Ω = fullCondition_60 (g ^ k * Ω * gi ^ k) := by
  induction k with
  | zero => intro Ω; simp
  | succ k ih =>
    intro Ω
    rw [pow_succ, ← Matrix.mulVec_mulVec, matrixEqMul_78, ih, pow_succ g, pow_succ' gi]
    simp only [Matrix.mul_assoc]

theorem castRingHomEqOne {n : ℕ} (g gi : FlipCondition n ℤ) (hg : expSym 3 g 1) (hgi : expSym 3 gi 1) :
    (Int.castRingHom (ZMod 3)).mapMatrix (matrixInProof_745 g gi) = 1 := by
  rw [expSymIffCastRingHom_5, map_one] at hg hgi
  ext ⟨a, b⟩ ⟨c, d⟩
  have e1 := congrFun (congrFun hg a) c
  have e2 := congrFun (congrFun hgi d) b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at e1 e2 ⊢
  simp only [matrixInProof_745, Matrix.of_apply, map_mul, e1, e2, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = c <;> by_cases h2 : d = b <;> simp [h1, h2, eq_comm] <;> exact fun h => h2 h.symm

theorem matrixSmulMulMem (D : Dt) (ω : FlipCondition D.n ℚ) (hω : ω ∈ W.TrdegOverCondition_2 D) (t : ℚ) : t • ω ∈ W.TrdegOverCondition_2 D := by
  have h : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  show ∀ z, t • ω * ad D.L ℚ z = ad D.L ℚ z * (t • ω)
  intro z; rw [Matrix.smul_mul, h z, Matrix.mul_smul]

theorem castRingHomMembership_2 (D : Dt) (γ : memPts D.n) (hγ : γ ∈ D.subMembership 3) (ω : FlipCondition D.n ℚ) (hω : ω ∈ W.TrdegOverCondition_2 D) :
    (Int.castRingHom ℚ).mapMatrix γ.1 * ω * (Int.castRingHom ℚ).mapMatrix (γ⁻¹).1 ∈ W.TrdegOverCondition_2 D := by
  have h1 := castRingHomIdentity_32 D.L ℚ γ.1 (mulEqExpSym_2 D 3 γ hγ).1
  have h2 := castRingHomIdentity_32 D.L ℚ (γ⁻¹).1 (mulEqExpSym_2 D 3 γ⁻¹ (Subgroup.inv_mem _ hγ)).1
  have hScIdentity_4 : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set g := (Int.castRingHom ℚ).mapMatrix γ.1
  set gi := (Int.castRingHom ℚ).mapMatrix (γ⁻¹).1
  have hggi : g * gi = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  show ∀ z, g * ω * gi * ad D.L ℚ z = ad D.L ℚ z * (g * ω * gi)
  intro z
  calc g * ω * gi * ad D.L ℚ z = g * ω * (gi * ad D.L ℚ z) := by rw [Matrix.mul_assoc]
    _ = g * ω * (ad D.L ℚ (gi *ᵥ z) * gi) := by rw [h2]
    _ = g * (ω * ad D.L ℚ (gi *ᵥ z)) * gi := by simp only [Matrix.mul_assoc]
    _ = g * (ad D.L ℚ (gi *ᵥ z) * ω) * gi := by rw [hScIdentity_4]
    _ = (g * ad D.L ℚ (gi *ᵥ z)) * ω * gi := by simp only [Matrix.mul_assoc]
    _ = ad D.L ℚ (g *ᵥ (gi *ᵥ z)) * g * ω * gi := by rw [h1]
    _ = ad D.L ℚ z * (g * ω * gi) := by rw [Matrix.mulVec_mulVec, hggi, Matrix.one_mulVec]; simp only [Matrix.mul_assoc]

theorem castRingHomIdentity_30 (D : Dt) (γ : memPts D.n) (hγ : γ ∈ D.subMembership 3) (ω : FlipCondition D.n ℚ) (hω : ω ∈ W.TrdegOverCondition_2 D) :
    (Int.castRingHom ℚ).mapMatrix γ.1 * ω = ω * (Int.castRingHom ℚ).mapMatrix γ.1 := by
  obtain ⟨d, hd, f, hf⟩ := mulIdentity_1330 (fun p : Fin D.n × Fin D.n => ω p.1 p.2)
  set Ω : FlipCondition D.n ℤ := Matrix.of fun i j => f (i, j) with spaceBall
  have mvPowerSeriesPderiv : (Int.castRingHom ℚ).mapMatrix Ω = (d : ℚ) • ω := by
    ext i j; simp [Ω, hf, RingHom.mapMatrix_apply]
  set X : ℕ → FlipCondition D.n ℤ := fun k => (γ ^ k).1 * Ω * ((γ ^ k)⁻¹).1 with hX
  have hXc : ∀ k, (Int.castRingHom ℚ).mapMatrix (X k) ∈ W.TrdegOverCondition_2 D := by
    intro k
    have := castRingHomMembership_2 D (γ ^ k) (Subgroup.pow_mem _ hγ k) _ (matrixSmulMulMem D ω hω d)
    rw [← mvPowerSeriesPderiv, ← map_mul, ← map_mul] at this
    exact this
  have htrImpl : ∀ k, (X k * X k).trace = (Ω * Ω).trace := by
    intro k
    have hu : ((γ ^ k)⁻¹).1 * (γ ^ k).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have e : X k * X k = (γ ^ k).1 * (Ω * Ω) * ((γ ^ k)⁻¹).1 := by
      simp only [X, Matrix.mul_assoc]; rw [← Matrix.mul_assoc ((γ ^ k)⁻¹).1 (γ ^ k).1, hu, Matrix.one_mul]
    rw [e, Matrix.trace_mul_comm ((γ ^ k).1 * (Ω * Ω)), ← Matrix.mul_assoc, hu, Matrix.one_mul]
  obtain ⟨K, hK0, hK⟩ := mulEqTrace_3 _ D.mem.2
  have hRealEqTrue : ∀ k, (Int.castRingHom ℝ).mapMatrix (X k) =
      (Rat.castHom ℝ).mapMatrix ((Int.castRingHom ℚ).mapMatrix (X k)) := by
    intro k; ext i j; simp [RingHom.mapMatrix_apply]
  set Bd : ℕ := ⌈K * (1 + |((Ω * Ω).trace : ℝ)|)⌉₊
  have hbdImpl : ∀ k i j, |X k i j| ≤ Bd := by
    intro k i j
    have hsa := castHomIdentity_8 D _ (hXc k)
    rw [← hRealEqTrue] at hsa
    have h1 := hK _ hsa i j
    have hTrdegLeCard_2 : ((Int.castRingHom ℝ).mapMatrix (X k) * (Int.castRingHom ℝ).mapMatrix (X k)).trace =
        ((Ω * Ω).trace : ℝ) := by
      rw [← map_mul, ← htrImpl k]; simp [Matrix.trace, RingHom.mapMatrix_apply]
    rw [hTrdegLeCard_2] at h1
    have h2 : |(X k i j : ℝ)| ≤ K * (1 + |((Ω * Ω).trace : ℝ)|) := by
      have e : ((Int.castRingHom ℝ).mapMatrix (X k)) i j = (X k i j : ℝ) := by simp [RingHom.mapMatrix_apply]
      rw [e] at h1
      exact h1.trans (by gcongr; exact le_abs_self _)
    have h3 : ((|X k i j| : ℤ) : ℝ) ≤ (Bd : ℝ) := by rw [Int.cast_abs]; exact h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hS : (Set.range (fun g : Fin D.n → Fin D.n → Finset.Icc (-(Bd : ℤ)) Bd =>
      (Matrix.of fun i j => (g i j : ℤ) : FlipCondition D.n ℤ))).Finite := Set.finite_range _
  obtain ⟨a, b, hab, he⟩ := hS.exists_lt_map_eq_of_forall_mem (f := X)
    (fun k => Set.mem_range.mpr ⟨fun i j => ⟨X k i j, Finset.mem_Icc.mpr (abs_le.mp (hbdImpl k i j))⟩, by ext; simp⟩)
  have hu1 : ((γ ^ a)⁻¹).1 * (γ ^ a).1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hu2 : (γ ^ a).1 * ((γ ^ a)⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXm : X (b - a) = Ω := by
    have hb : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have e : X b = (γ ^ a).1 * X (b - a) * ((γ ^ a)⁻¹).1 := by
      simp only [X, hb, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    have hOneStrictBound_4 : X a = (γ ^ a).1 * Ω * ((γ ^ a)⁻¹).1 := rfl
    rw [← he, hOneStrictBound_4] at e
    calc X (b - a) = ((γ ^ a)⁻¹).1 * ((γ ^ a).1 * X (b - a) * ((γ ^ a)⁻¹).1) * (γ ^ a).1 := by
          simp only [Matrix.mul_assoc]; rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
      _ = ((γ ^ a)⁻¹).1 * ((γ ^ a).1 * Ω * ((γ ^ a)⁻¹).1) * (γ ^ a).1 := by rw [← e]
      _ = Ω := by simp only [Matrix.mul_assoc]; rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
  have hper : matrixInProof_745 γ.1 (γ⁻¹).1 ^ (b - a) *ᵥ fullCondition_60 Ω = fullCondition_60 Ω := by
    rw [matrixEqPow_25, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow]
    have : (γ ^ (b - a)).1 * Ω * ((γ ^ (b - a))⁻¹).1 = X (b - a) := rfl
    rw [this, hXm]
  have hfix := vIdentity_80 _ (castRingHomEqOne _ _ (mulEqExpSym_2 D 3 γ hγ).2 (mulEqExpSym_2 D 3 γ⁻¹ (Subgroup.inv_mem _ hγ)).2)
    _ (b - a) (by omega) hper
  rw [matrixEqMul_78] at hfix
  have hc : γ.1 * Ω * (γ⁻¹).1 = Ω := by ext i j; exact congrFun hfix (i, j)
  have hc2Impl : γ.1 * Ω = Ω * γ.1 := by
    calc γ.1 * Ω = γ.1 * Ω * ((γ⁻¹).1 * γ.1) := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      _ = Ω * γ.1 := by rw [← Matrix.mul_assoc, hc]
  have := congrArg (Int.castRingHom ℚ).mapMatrix hc2Impl
  rw [map_mul, map_mul, mvPowerSeriesPderiv, Matrix.mul_smul, Matrix.smul_mul] at this
  exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ) ≠ 0) this
end padicInt

section main
variable {l : ℕ} [Fact l.Prime]

theorem expSym_31 {n : ℕ} (N M : ℕ) (h : N ∣ M) (A B : FlipCondition n ℤ) (hA : expSym M A B) : expSym N A B :=
  fun i j => dvd_trans (Int.natCast_dvd_natCast.mpr h) (hA i j)

theorem idealSpanIdentity_29 {n : ℕ} (j : ℕ) (A : FlipCondition n ℤ) :
    (idealSpan_37 l j).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix A) =
      ((idealSpan_37 l j).comp (Int.castRingHom ℤ_[l])).mapMatrix A := by
  ext a b; rfl

theorem expSym_42 {n : ℕ} (N : ℕ) (A B : memPts n) (h : expSym N A.1 B.1) : expSym N (A⁻¹).1 (B⁻¹).1 := by
  rw [expSymIffCastRingHom_5] at *
  have hA : (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 * (Int.castRingHom (ZMod N)).mapMatrix A.1 = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hB : (Int.castRingHom (ZMod N)).mapMatrix B.1 * (Int.castRingHom (ZMod N)).mapMatrix (B⁻¹).1 = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  calc (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 = (Int.castRingHom (ZMod N)).mapMatrix (A⁻¹).1 *
        ((Int.castRingHom (ZMod N)).mapMatrix B.1 * (Int.castRingHom (ZMod N)).mapMatrix (B⁻¹).1) := by rw [hB, mul_one]
    _ = _ := by rw [← h, ← mul_assoc, hA, one_mul]

theorem canonicalHeights_59 {n : ℕ} (A : FlipCondition n ℤ) (a b : Fin n) : (E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff A)) a b = ((A a b : ℤ) : ℚ_[l]) := by
  simp [E.canonicalHeights_3, SubgroupZModCondition.isAlgebraicIff]

theorem canonicalHeights_53 {n : ℕ} (A : FlipCondition n ℤ) : E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff A) = (Int.castRingHom ℚ_[l]).mapMatrix A := by
  ext a b; rw [canonicalHeights_59]; simp [RingHom.mapMatrix_apply]

theorem canonicalHeights_57 {n : ℕ} (A : FlipCondition n ℤ) : MvPolynomialCardCondition_2 1 (E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff A)) := fun a b => by
  rw [canonicalHeights_59]; exact Padic.norm_int_le_one _

theorem normEqOne_31 (p : ℕ) (hp : p.Prime) (hl : l ≠ p) : ‖(p : ℚ_[l])‖ = 1 := by
  have e : ‖(p : ℚ_[l])‖ = ‖((p : ℤ) : ℤ_[l])‖ := by rw [PadicInt.norm_def]; push_cast; rfl
  have h1 : ‖((p : ℤ) : ℤ_[l])‖ ≤ 1 := PadicInt.norm_le_one _
  have h2 : ¬ ‖((p : ℤ) : ℤ_[l])‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]
    intro h
    have : l ∣ p := by exact_mod_cast h
    exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).mp this)
  rw [e]; linarith [not_lt.mp h2]

theorem vEqZero_40 {n : ℕ} (V : MatrixMvPolynomialCondition n ℚ_[l]) (C : ℝ) (h : ∀ j : ℕ, ∀ i, ‖V i‖ ≤ C * (l : ℝ) ^ (-(j : ℤ))) : V = 0 := by
  funext i
  have ht : Filter.Tendsto (fun j : ℕ => C * ((l : ℝ)⁻¹) ^ j) Filter.atTop (nhds (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ lStrictBound_4)).const_mul C
  rw [mul_zero] at ht
  have hb : ∀ j : ℕ, ‖V i‖ ≤ C * ((l : ℝ)⁻¹) ^ j := fun j => by
    have := h j i; rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
  exact norm_le_zero_iff.mp (ge_of_tendsto' ht hb)

theorem normNegInProof {n : ℕ} (X Y : FlipCondition n ℚ_[l]) (ε : ℝ) (h : MvPolynomialCardCondition_2 ε (X - Y)) : MvPolynomialCardCondition_2 ε (Y - X) := fun a b => by
  rw [show (Y - X) a b = -((X - Y) a b) by simp, norm_neg]; exact h a b

theorem canonicalHeights_48 {n : ℕ} (p N : ℕ) (hplImpl : ‖(p : ℚ_[l])‖ = 1) (X Y : FlipCondition n ℚ) (h : SubgroupZModCondition.Eqv p N X Y) :
    MvPolynomialCardCondition_2 ‖(N : ℚ_[l])‖ (E.canonicalHeights_3 (l := l) X - E.canonicalHeights_3 (l := l) Y) := by
  obtain ⟨j', A, hA⟩ := h
  intro a b
  have h1 := congrFun (congrFun hA a) b
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 := congrArg (Rat.cast : ℚ → ℚ_[l]) h1
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast] at h2
  have hz : ((SubgroupZModCondition.isAlgebraicIff A a b : ℚ) : ℚ_[l]) = ((A a b : ℤ) : ℚ_[l]) := by simp [SubgroupZModCondition.isAlgebraicIff]
  rw [hz] at h2
  have hn := congrArg norm h2
  rw [norm_mul, norm_mul, norm_pow, hplImpl, one_pow, one_mul] at hn
  show ‖((X a b : ℚ) : ℚ_[l]) - ((Y a b : ℚ) : ℚ_[l])‖ ≤ _
  rw [hn]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)

theorem primeOut_13 : MatrixPrimeCondition := by
  intro D C k y R σ p v r₀ γ c EEImpl e x w 𝔱 δ₀ δ hp hγ hL l _ hl
  have hpp : p.Prime := v.hp.1
  have hAlgebraMapNeZero : 0 < l := (Fact.out : l.Prime).pos
  have basisInProof_18 : ∀ j : ℕ, SubgroupZModCondition.subringInProof p (3 * l ^ j) := fun j =>
    ⟨Nat.mul_pos (by norm_num) (pow_pos hAlgebraMapNeZero j), dvd_mul_right 3 _,
      Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes Nat.prime_three hpp).mpr (by omega),
        Nat.Coprime.pow_left j ((Nat.coprime_primes (Fact.out) hpp).mpr hl)⟩⟩
  have hRangeNotMem : ∀ j j', j ≤ j' → 3 * l ^ j ∣ 3 * l ^ j' := fun j j' h => mul_dvd_mul_left 3 (pow_dvd_pow l h)
  have hCoeffEqBy_4 := hL.zModIdentity
  have hlev : ∀ M, SubgroupZModCondition.subringInProof p M → w M ∈ D.subMembership 3 := fun M hM => (hCoeffEqBy_4 M hM).1
  have hcmp : ∀ j j', j ≤ j' → expSym (l ^ j) (w (3 * l ^ j)).1 (w (3 * l ^ j')).1 := fun j j' h =>
    expSym_31 (l ^ j) (3 * l ^ j) (dvd_mul_left _ _) _ _ ((hCoeffEqBy_4 _ (basisInProof_18 j)).2 _ (basisInProof_18 j') (hRangeNotMem j j' h))
  obtain ⟨Z, hZImpl⟩ := idealSpanIdentity_40 (l := l) (fun j => (w (3 * l ^ j)).1) hcmp
  obtain ⟨EvalElimCondition, hAlgebraicIndependentGt⟩ := idealSpanIdentity_40 (l := l) (fun j => ((w (3 * l ^ j))⁻¹).1) (fun j j' h => expSym_42 _ _ _ (hcmp j j' h))
  have hMulIdentity_400 : Z * EvalElimCondition = 1 := by
    apply aEqB_157; intro j
    rw [map_mul, hZImpl j, hAlgebraicIndependentGt j, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
  have hMulEqMulEqOneComm_4 : EvalElimCondition * Z = 1 := mul_eq_one_comm.mp hMulIdentity_400
  set tailIdentity_2 : FlipCondition D.n ℚ_[l] := (PadicInt.Coe.ringHom).mapMatrix Z with hWdef
  set flipConditionPadicInt_2 : FlipCondition D.n ℚ_[l] := (PadicInt.Coe.ringHom).mapMatrix EvalElimCondition with flipConditionPadicInt
  have hMulEqHWdef_2 : tailIdentity_2 * flipConditionPadicInt_2 = 1 := by rw [hWdef, flipConditionPadicInt, ← map_mul, hMulIdentity_400, map_one]
  have hMulEqHWdef : flipConditionPadicInt_2 * tailIdentity_2 = 1 := by rw [hWdef, flipConditionPadicInt, ← map_mul, hMulEqMulEqOneComm_4, map_one]
  have hMulBound_52 : ∀ a b, tailIdentity_2 a b = ((Z a b : ℤ_[l]) : ℚ_[l]) := fun a b => rfl
  have hW1Impl : MvPolynomialCardCondition_2 1 tailIdentity_2 := fun a b => by rw [hMulBound_52, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  have hLamMembership : ∀ M, SubgroupZModCondition.subringInProof p M → MvPolynomialCardCondition_2 ‖(M : ℚ_[l])‖ (tailIdentity_2 - E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (w M).1)) := by
    intro M hM
    obtain ⟨e', -, hle, hnorm⟩ := normBoundInProof_115 (l := l) M hM.1
    have hM' : SubgroupZModCondition.subringInProof p (M * (3 * l ^ e')) := ⟨Nat.mul_pos hM.1 (basisInProof_18 e').1, dvd_mul_of_dvd_left hM.2.1 _,
      Nat.coprime_mul_iff_left.mpr ⟨hM.2.2, (basisInProof_18 e').2.2⟩⟩
    intro a b
    have hNormLeX : (tailIdentity_2 - E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (w M).1) : FlipCondition D.n ℚ_[l]) a b =
        ((Z a b - (((w M).1 a b : ℤ) : ℤ_[l]) : ℤ_[l]) : ℚ_[l]) := by
      rw [Matrix.sub_apply, hMulBound_52, canonicalHeights_59]; push_cast; rfl
    rw [hNormLeX]; apply hnorm
    have h1 : ‖Z a b - (((w (3 * l ^ e')).1 a b : ℤ) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e' : ℤ)) := by
      have := congrFun (congrFun (hZImpl e') a) b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at this
      exact (idealSpanIffNorm e' _ _).mp this
    have h2 : ‖((((w (3 * l ^ e')).1 a b - (w M).1 a b : ℤ)) : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(e' : ℤ)) := by
      rw [PadicInt.norm_int_le_pow_iff_dvd]
      have c1 := (hCoeffEqBy_4 _ (basisInProof_18 e')).2 _ hM' (dvd_mul_left _ _) a b
      have c2 := (hCoeffEqBy_4 _ hM).2 _ hM' (dvd_mul_right _ _) a b
      rw [Matrix.sub_apply] at c1 c2
      have d1 : (l : ℤ) ^ e' ∣ (w (3 * l ^ e')).1 a b - (w (M * (3 * l ^ e'))).1 a b :=
        dvd_trans (by push_cast; exact Dvd.intro_left _ rfl) c1
      have d2 : (l : ℤ) ^ e' ∣ (w M).1 a b - (w (M * (3 * l ^ e'))).1 a b :=
        dvd_trans (by exact_mod_cast hle) c2
      have := dvd_sub d1 d2
      rw [show (w (3 * l ^ e')).1 a b - (w (M * (3 * l ^ e'))).1 a b - ((w M).1 a b - (w (M * (3 * l ^ e'))).1 a b)
        = (w (3 * l ^ e')).1 a b - (w M).1 a b by ring] at this
      exact_mod_cast this
    have : Z a b - (((w M).1 a b : ℤ) : ℤ_[l]) = (Z a b - (((w (3 * l ^ e')).1 a b : ℤ) : ℤ_[l])) +
        ((((w (3 * l ^ e')).1 a b - (w M).1 a b : ℤ)) : ℤ_[l]) := by push_cast; ring
    rw [this]; exact (PadicInt.nonarchimedean _ _).trans (max_le h1 h2)
  have hbrImpl : ∀ i, SingleCondition_2 D.L ℤ_[l] Z i := by
    intro i; unfold SingleCondition_2
    apply aEqB_157; intro j
    rw [mapMatrixIffSingleCondition, hZImpl j, idealSpanIdentity_29, ← mapMatrixIffSingleCondition, ← idealSpanIdentity_29, ← idealSpanIdentity_29,
      (mulEqExpSym_2 D 3 _ (hlev _ (basisInProof_18 j))).1]
  have infinitePlaceInProof_44 : adjugateMatrix D.L tailIdentity_2 := by
    refine ⟨⟨⟨⟨tailIdentity_2, flipConditionPadicInt_2, hMulEqHWdef_2, hMulEqHWdef⟩, rfl⟩, fun matrixLog => ?_⟩, hW1Impl, ?_⟩
    · apply mulIdentity_1008; intro i
      exact (mapMatrixIffSingleCondition D.L PadicInt.Coe.ringHom _ i).mp (congrArg _ (hbrImpl i))
    · rw [Matrix.inv_eq_right_inv hMulEqHWdef_2]; intro a b
      show ‖((EvalElimCondition a b : ℤ_[l]) : ℚ_[l])‖ ≤ 1
      rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one _

  have hgateInProof : ∀ ω ∈ W.TrdegOverCondition_2 D, tailIdentity_2 * E.canonicalHeights_3 (l := l) ω = E.canonicalHeights_3 (l := l) ω * tailIdentity_2 := by
    intro ω hω
    obtain ⟨d, hd, f, hf⟩ := mulIdentity_1330 (fun natDegreeEqEval : Fin D.n × Fin D.n => ω natDegreeEqEval.1 natDegreeEqEval.2)
    set Ω : FlipCondition D.n ℤ := Matrix.of fun i j => f (i, j) with spaceBall
    have mvPowerSeriesPderiv : (Int.castRingHom ℚ).mapMatrix Ω = (d : ℚ) • ω := by ext i j; simp [Ω, hf, RingHom.mapMatrix_apply]
    have hcomm : ∀ j, (w (3 * l ^ j)).1 * Ω = Ω * (w (3 * l ^ j)).1 := by
      intro j
      have h := castRingHomIdentity_30 D _ (hlev _ (basisInProof_18 j)) ω hω
      apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
      show (Int.castRingHom ℚ).mapMatrix ((w (3 * l ^ j)).1 * Ω) = (Int.castRingHom ℚ).mapMatrix (Ω * (w (3 * l ^ j)).1)
      rw [map_mul, map_mul, mvPowerSeriesPderiv, Matrix.mul_smul, Matrix.smul_mul, h]
    have hCastRingHomIdentity_6 : Z * (Int.castRingHom ℤ_[l]).mapMatrix Ω = (Int.castRingHom ℤ_[l]).mapMatrix Ω * Z := by
      apply aEqB_157; intro j
      set q := (idealSpan_37 l j).mapMatrix (m := Fin D.n)
      set ci := (Int.castRingHom ℤ_[l]).mapMatrix (m := Fin D.n)
      calc q (Z * ci Ω) = q Z * q (ci Ω) := map_mul _ _ _
        _ = q (ci (w (3 * l ^ j)).1) * q (ci Ω) := by rw [hZImpl j]
        _ = q (ci ((w (3 * l ^ j)).1 * Ω)) := by rw [map_mul ci, map_mul q]
        _ = q (ci (Ω * (w (3 * l ^ j)).1)) := by rw [hcomm j]
        _ = q (ci Ω) * q (ci (w (3 * l ^ j)).1) := by rw [map_mul ci, map_mul q]
        _ = q (ci Ω * Z) := by rw [map_mul q, hZImpl j]
    have hPadicIntEqCanonicalHeights : (PadicInt.Coe.ringHom).mapMatrix ((Int.castRingHom ℤ_[l]).mapMatrix Ω) = (d : ℚ_[l]) • E.canonicalHeights_3 (l := l) ω := by
      ext i j
      have h := congrArg (Rat.cast : ℚ → ℚ_[l]) (hf (i, j))
      push_cast at h
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, E.canonicalHeights_3, smul_eq_mul, Ω, Matrix.of_apply]
      rw [← h]; rfl
    have := congrArg (PadicInt.Coe.ringHom).mapMatrix hCastRingHomIdentity_6
    rw [map_mul, map_mul, hPadicIntEqCanonicalHeights, ← hWdef, Matrix.mul_smul, Matrix.smul_mul] at this
    exact smul_right_injective _ (by exact_mod_cast hd.ne' : (d : ℚ_[l]) ≠ 0) this
  have hlim := R.lim σ γ hγ l
  have hIntegral : MvPolynomialCardCondition_2 1 (R.ϱ l σ) := hlim.1.2.1
  have isIntegralInProof_184 : tailIdentity_2 * E.canonicalHeights_3 (l := l) δ ^ e = R.ϱ l σ ^ (c * e) * tailIdentity_2 := by
    set Δ := E.canonicalHeights_3 (l := l) δ ^ e with hPeriodPairIdentity_2
    set ϱ := R.ϱ l σ with sumUnivTwo
    set K₀ : ℝ := 1 + ∑ a, ∑ b, ‖Δ a b‖ with ramificationIdxInProof
    have hRangeEqSumNonneg : 0 ≤ ∑ a, ∑ b, ‖Δ a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hK₀ : 1 ≤ K₀ := by linarith
    have hΔ : MvPolynomialCardCondition_2 K₀ Δ := fun a b => by
      have h1 : ‖Δ a b‖ ≤ ∑ b', ‖Δ a b'‖ :=
        Finset.single_le_sum (f := fun b' => ‖Δ a b'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
      have h2 : ∑ b', ‖Δ a b'‖ ≤ ∑ a', ∑ b', ‖Δ a' b'‖ := Finset.single_le_sum (f := fun a' => ∑ b', ‖Δ a' b'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      linarith
    apply sub_eq_zero.mp
    apply tEqZero_11 _ K₀; intro j
    have hN : 0 < 3 * l ^ j := (basisInProof_18 j).1
    have hε := normLePow_32 (l := l) j
    have hε0 : 0 ≤ ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ := norm_nonneg _
    have hlj : 0 ≤ (l : ℝ) ^ (-(j : ℤ)) := by positivity
    set ε := ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ with univErase_21
    set w' := E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (w (3 * l ^ j)).1) with insertNthInProof_2
    set g' := E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (γ (3 * l ^ j))) with hpdegInProof
    have hW' : MvPolynomialCardCondition_2 ε (tailIdentity_2 - w') := hLamMembership _ (basisInProof_18 j)
    have hg' : MvPolynomialCardCondition_2 ε (ϱ - g') := hlim.2 _ hN
    have hw1 : MvPolynomialCardCondition_2 1 w' := canonicalHeights_57 _
    have hg1 : MvPolynomialCardCondition_2 1 g' := canonicalHeights_57 _
    have hX : w' * Δ = E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (w (3 * l ^ j)).1 * δ ^ e) := by
      show (Rat.castHom ℚ_[l]).mapMatrix _ * (Rat.castHom ℚ_[l]).mapMatrix δ ^ e = (Rat.castHom ℚ_[l]).mapMatrix _
      rw [map_mul, map_pow]
    have hY : g' ^ (c * e) * w' = E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (γ (3 * l ^ j) ^ (c * e) * (w (3 * l ^ j)).1)) := by
      show ((Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _)) ^ (c * e) *
          (Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _) =
        (Rat.castHom ℚ_[l]).mapMatrix ((Int.castRingHom ℚ).mapMatrix _)
      rw [map_mul, map_mul, map_pow, map_pow]
    have hEqImpl : MvPolynomialCardCondition_2 ε (w' * Δ - g' ^ (c * e) * w') := by
      rw [hX, hY]; exact canonicalHeights_48 p _ (normEqOne_31 p hpp hl) _ _ (hL.frob.2.2.2.2.2.2.2 _ (basisInProof_18 j))
    have e4 : tailIdentity_2 * Δ - ϱ ^ (c * e) * tailIdentity_2 = (tailIdentity_2 - w') * Δ + (w' * Δ - g' ^ (c * e) * w') +
        (g' ^ (c * e) - ϱ ^ (c * e)) * w' + ϱ ^ (c * e) * (w' - tailIdentity_2) := by noncomm_ring
    rw [e4]
    have b1Impl := matrixMulApply_14 _ _ _ _ hε0 (by linarith) hW' hΔ
    have b3Impl := matrixMulApply_14 _ _ _ _ hε0 zero_le_one
      (succPowSucc_33 g' ϱ ε hε0 hg1 hIntegral (normNegInProof _ _ _ hg') (c * e)) hw1
    have b4Impl := matrixMulApply_14 _ _ _ _ zero_le_one hε0 (succPowSucc_26 ϱ hIntegral (c * e)) (normNegInProof _ _ _ hW')
    have hallImpl := maxInProof_84 _ _ _ _ (maxInProof_84 _ _ _ _ (maxInProof_84 _ _ _ _ b1Impl hEqImpl) b3Impl) b4Impl
    apply fullCondition_28 _ _ _ _ hallImpl
    simp only [mul_one, one_mul]
    have t1 : ε * K₀ ≤ K₀ * (l : ℝ) ^ (-(j : ℤ)) := by nlinarith
    have t2 : ε ≤ K₀ * (l : ℝ) ^ (-(j : ℤ)) := by nlinarith
    exact max_le (max_le (max_le t1 t2) t2) t2
  have hdescInProof : ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ tailIdentity_2 *ᵥ SpecialClosureComplexity.submoduleMatrixProjectiveVarieties (l := l) a = tailIdentity_2 *ᵥ SpecialClosureComplexity.submoduleMatrixProjectiveVarieties (l := l) a := by
    intro a ha
    obtain ⟨d, hd, f, hf⟩ := mulIdentity_1330 a
    have hcf : zeroLocusGt f = (d : ℚ) • a := by funext i; simp [zeroLocusGt, hf]
    have hca : zeroLocusGt f ∈ 𝔱 := by rw [hcf]; exact Submodule.smul_mem _ _ ha
    set u : MatrixMvPolynomialCondition D.n ℚ_[l] := SpecialClosureComplexity.submoduleMatrixProjectiveVarieties (l := l) (zeroLocusGt f) with hudef
    have hu : u = (d : ℚ_[l]) • SpecialClosureComplexity.submoduleMatrixProjectiveVarieties (l := l) a := by
      funext i; simp [u, SpecialClosureComplexity.submoduleMatrixProjectiveVarieties, zeroLocusGt, hf]
    have hui : u = (Int.castRingHom ℚ_[l]) ∘ f := by funext i; simp [u, SpecialClosureComplexity.submoduleMatrixProjectiveVarieties, zeroLocusGt]
    have hu1 : ∀ i, ‖u i‖ ≤ 1 := fun i => by rw [hui]; exact Padic.norm_int_le_one _
    have hV : R.ϱ l σ *ᵥ (tailIdentity_2 *ᵥ u) - tailIdentity_2 *ᵥ u = 0 := by
      apply vEqZero_40 _ 1; intro j
      have hN : 0 < 3 * l ^ j := (basisInProof_18 j).1
      have hε := normLePow_32 (l := l) j
      have hε0 : 0 ≤ ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ := norm_nonneg _
      set ε := ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ with univErase_21
      set w' := E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (w (3 * l ^ j)).1) with insertNthInProof_2
      set g' := E.canonicalHeights_3 (l := l) (SubgroupZModCondition.isAlgebraicIff (γ (3 * l ^ j))) with hpdegInProof
      have hW' : MvPolynomialCardCondition_2 ε (tailIdentity_2 - w') := hLamMembership _ (basisInProof_18 j)
      have hg' : MvPolynomialCardCondition_2 ε (R.ϱ l σ - g') := hlim.2 _ hN
      have hw1 : MvPolynomialCardCondition_2 1 w' := canonicalHeights_57 _
      have e5 : R.ϱ l σ *ᵥ (tailIdentity_2 *ᵥ u) - tailIdentity_2 *ᵥ u = R.ϱ l σ *ᵥ ((tailIdentity_2 - w') *ᵥ u) + (R.ϱ l σ - g') *ᵥ (w' *ᵥ u) +
          (g' *ᵥ (w' *ᵥ u) - w' *ᵥ u) + (w' - tailIdentity_2) *ᵥ u := by
        simp only [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
      have hint : g' *ᵥ (w' *ᵥ u) - w' *ᵥ u = (Int.castRingHom ℚ_[l]) ∘
          (γ (3 * l ^ j) *ᵥ (w (3 * l ^ j)).1 *ᵥ f - (w (3 * l ^ j)).1 *ᵥ f) := by
        rw [hpdegInProof, insertNthInProof_2, canonicalHeights_53, canonicalHeights_53, hui, ← mapMatrixIdentity_38, ← mapMatrixIdentity_38]
        funext i; simp
      intro i
      rw [e5]
      have t1 := normLeMul_15 _ _ _ _ zero_le_one (mul_nonneg hε0 zero_le_one) hIntegral
        (normLeMul_15 _ _ _ _ hε0 zero_le_one hW' hu1) i
      have t2 := normLeMul_15 _ _ _ _ hε0 (mul_nonneg zero_le_one zero_le_one) hg'
        (normLeMul_15 _ _ _ _ zero_le_one zero_le_one hw1 hu1) i
      have t3Impl : ‖(g' *ᵥ (w' *ᵥ u) - w' *ᵥ u) i‖ ≤ ε := by
        rw [hint]
        obtain ⟨t, ht⟩ := hL.fix _ (basisInProof_18 j) f hca i
        simp only [Function.comp_apply, Pi.sub_apply] at ht ⊢
        rw [ht, map_mul, norm_mul]
        exact mul_le_of_le_one_right hε0 (by simpa using Padic.norm_int_le_one (p := l) t)
      have univPiFinset := normLeMul_15 _ _ _ _ hε0 zero_le_one (normNegInProof _ _ _ hW') hu1 i
      simp only [Pi.add_apply]
      refine (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans (max_le
        ((Padic.nonarchimedean _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · linarith
      · linarith
      · linarith
      · linarith
    rw [hu, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub] at hV
    exact sub_eq_zero.mp ((smul_eq_zero.mp hV).resolve_left (by exact_mod_cast hd.ne'))
  exact ⟨tailIdentity_2, hLamMembership, infinitePlaceInProof_44, hgateInProof, isIntegralInProof_184, hdescInProof⟩
end main

end PureShimura.GaloisRepresentations
