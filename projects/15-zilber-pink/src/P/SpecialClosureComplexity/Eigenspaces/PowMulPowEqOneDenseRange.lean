import P.PureShimuraVarieties.AdicGaloisImages.InvPowNormAddLeMax
import P.PureShimuraVarieties.AdicGaloisImages.MapMatrixCastSmulEqZsmul
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubmoduleIffSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.E.IsRegularIsAdicCompleteCondition
open Matrix Filter Topology IsUltrametricDist PureShimura.L
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv)
variable {n : ℕ} {L : LieLattice n} {l : ℕ}

theorem algebraMapIdentity_2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : MatrixMvPolynomialCondition n R) :
    f.mapMatrix (ad L R x) = ad L R' fun i => f (x i) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem mapMatrixIdentity_6 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') : f.mapMatrix (isKillingDistinct L R) = isKillingDistinct L R' := by
  ext p q; simp [isKillingDistinct]
theorem mapMatrixIdentity {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A : FlipCondition n R) (x : MatrixMvPolynomialCondition n R) :
    (f.mapMatrix A *ᵥ fun i => f (x i)) = fun i => f ((A *ᵥ x) i) := by
  ext p; simp [mulVec, dotProduct]

theorem matrixPosDef_4 {y : MatrixMvPolynomialCondition n ℝ} (h : y ∈ pts L) : ∀ᶠ t in 𝓝 y, (-(isKillingDistinct L ℝ * matrixInProof_21 L t)).PosDef := by
  have c0 : Continuous (ad L ℝ) := (matrixInProof_14 L ℝ).continuous_on_pi
  have c1 : Continuous fun z : MatrixMvPolynomialCondition n ℝ × MatrixMvPolynomialCondition n ℝ => z.2 ⬝ᵥ (-(isKillingDistinct L ℝ * matrixInProof_21 L z.1)) *ᵥ z.2 :=
    continuous_snd.dotProduct ((continuous_const.mul (continuous_const.add
      (((c0.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg.matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : MatrixMvPolynomialCondition n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (-(isKillingDistinct L ℝ * matrixInProof_21 L t)) *ᵥ x) fun x hx => (c1.tendsto (y, x)).eventually (lt_mem_nhds (by
      simpa [matrixInProof_21] using h.2.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))] with t ht
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x x0 => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, matrixCastEq, matrixInProof_21, transpose_add,
      transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, mulIdentity_13,
      mul_neg, ← mul_assoc, mulIdentity_13, neg_mul, neg_neg, mul_assoc, one_mul, mul_one]
  · have p := norm_pos_iff.2 x0
    have := ht (‖x‖⁻¹ • x) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    simpa using invPos (invPos this (inv_pos.2 p)) (inv_pos.2 p)
where invPos {a b : ℝ} (h : 0 < a * b) (h' : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left h').1 h

theorem bEqMul {A B : FlipCondition n ℚ} (h : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0) : ∃ C, B = C * A := by
  obtain ⟨g, hg⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨B * LinearMap.toMatrix' G, mvPolynomialIdentity_4 fun u x => ?_⟩
  have e1 : G (A *ᵥ x) = g ⟨_, x, rfl⟩ := LinearMap.congr_fun hG ⟨_, x, rfl⟩
  have e2 : A *ᵥ g ⟨_, x, rfl⟩ = A *ᵥ x := congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, x, rfl⟩)
  have e3Impl := h (x - g ⟨_, x, rfl⟩) (by rw [mulVec_sub, e2, sub_self])
  rw [mulVec_sub, sub_eq_zero] at e3Impl
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, e1, e3Impl]

theorem subalgebraInProof_143 {R : Type} [CommRing R] {S : Subring R} {A : FlipCondition n R} (h : subalgebraInProof S A) (k : ℕ) : subalgebraInProof S (A ^ k) := by
  induction k with
  | zero => intro i j; rw [pow_zero, one_apply]; split_ifs; exacts [S.one_mem, S.zero_mem]
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem powIdentity_293 {τ : FlipCondition n ℚ} (h : subalgebraInProof (subringInProof_37 l) τ) : ∀ᶠ j : ℕ in atTop, ∃ A, adjoinEqA ℚ A = ((l ^ j : ℕ) : ℚ) • τ := by
  have k : ∀ᶠ j : ℕ in atTop, ∀ a b, ∃ z : ℤ, (z : ℚ) = (l : ℚ) ^ j * τ a b := eventually_all.2 fun a => eventually_all.2 fun b => by
    obtain ⟨j, z, e⟩ := h a b
    refine eventually_atTop.2 ⟨j, fun j' hj => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨l ^ d * z, by push_cast; rw [← e]; ring⟩
  filter_upwards [k] with j hj
  choose A hA using hj
  exact ⟨of A, Matrix.ext fun a b => by simpa using hA a b⟩

theorem matrixInProof_242 (analyticAtInProof : 0 < l) {τ τ' : FlipCondition n ℚ} (i : τ * τ' = 1) (h : subalgebraInProof (subringInProof_37 l) τ) (h' : subalgebraInProof (subringInProof_37 l) τ') : ∃ j, MvPolynomialIsHomogeneousCondition_2 (l ^ j) τ := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((powIdentity_293 h).and (powIdentity_293 h')).exists
  exact ⟨j, by positivity, det_ne_zero_of_right_inverse i, A, B, a, by rw [inv_eq_right_inv i]; exact b⟩

theorem eqvPos {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {τ τ' : FlipCondition n ℚ} (i : τ * τ' = 1) (h : subalgebraInProof (subringInProof_37 l) τ) (h' : subalgebraInProof (subringInProof_37 l) τ') :
    ∃ m, 0 < m ∧ Eqv l M (τ ^ m) 1 := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((powIdentity_293 h).and (powIdentity_293 h')).exists
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨E, hE⟩ : ∃ E : FlipCondition n ℤ, E = ((l ^ j : ℕ) : ℤ) • 1 := ⟨_, rfl⟩
  have e0 : ∀ (R : Type) [CommRing R], adjoinEqA R E = ((l ^ j : ℕ) : R) • 1 := fun R _ => by rw [hE, torsionPointsEq, map_one, Int.cast_natCast]
  have e1 : A * B = E * E := Matrix.map_injective (Int.cast_injective (α := ℚ)) (show adjoinEqA ℚ _ = adjoinEqA ℚ _ by
    rw [map_mul, map_mul, a, b, e0, smul_mul_smul_comm, smul_mul_smul_comm, i, one_mul])
  have subInProof_14 : IsUnit (adjoinEqA (ZMod M) E) := by
    rw [e0, ← Algebra.algebraMap_eq_smul_one]
    exact ((ZMod.isUnit_iff_coprime _ M).2 (c.symm.pow_left j)).map _
  have powMemMem : IsUnit (adjoinEqA (ZMod M) A) := by
    have := subInProof_14.mul subInProof_14
    rw [← map_mul, ← e1, map_mul, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
  have finrankEqSubmodule : ∀ X : FlipCondition n (ZMod M), IsUnit X → X ^ Nat.card (FlipCondition n (ZMod M))ˣ = 1 := by
    rintro _ ⟨u, rfl⟩
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  refine ⟨Nat.card (FlipCondition n (ZMod M))ˣ, Nat.card_pos, ?_⟩
  generalize Nat.card (FlipCondition n (ZMod M))ˣ = m at finrankEqSubmodule
  have e2 : adjoinEqA (ZMod M) (A ^ m - E ^ m) = 0 := by rw [map_sub, map_pow, map_pow, finrankEqSubmodule _ powMemMem, finrankEqSubmodule _ subInProof_14, sub_self]
  choose C hC using fun p q => (ZMod.intCast_zmod_eq_zero_iff_dvd ((A ^ m - E ^ m) p q) M).1 (congrFun (congrFun e2 p) q)
  have e3Impl := congrArg (adjoinEqA ℚ) (show A ^ m - E ^ m = (M : ℤ) • (of C : FlipCondition n ℤ) from Matrix.ext hC)
  rw [map_sub, map_pow, map_pow, a, e0, torsionPointsEq, smul_pow, smul_pow, one_pow, ← smul_sub, Nat.cast_pow, ← pow_mul,
    Int.cast_natCast] at e3Impl
  exact ⟨_, _, e3Impl⟩

variable [Fact l.Prime]

theorem valuationSubringInProof_3 {y : MatrixMvPolynomialCondition n ℝ} {a : MatrixMvPolynomialCondition n ℚ_[l]} {U : Set (MatrixMvPolynomialCondition n ℝ)} {V : Set (MatrixMvPolynomialCondition n ℚ_[l])} (hU : U ∈ 𝓝 y) (hV : V ∈ 𝓝 a) :
    ∃ t : MatrixMvPolynomialCondition n ℚ, (fun i => (t i : ℝ)) ∈ U ∧ (fun i => (t i : ℚ_[l])) ∈ V := by
  have d1 : DenseRange fun (t : MatrixMvPolynomialCondition n ℚ) i => (t i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have d2 : DenseRange fun (t : MatrixMvPolynomialCondition n ℚ) i => (t i : ℚ_[l]) := DenseRange.piMap fun _ => Padic.denseRange_ratCast l
  obtain ⟨t₁, m₁⟩ := d1.mem_nhds (interior_mem_nhds.2 hU)
  obtain ⟨t₂, m₂⟩ := d2.mem_nhds (interior_mem_nhds.2 hV)
  have r : Tendsto (fun k : ℕ => (1 + (l : ℝ) ^ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : l.Prime).one_lt)))
  have r' : Tendsto (fun k : ℕ => (1 + (l : ℚ_[l]) ^ k)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendstoGtAtTop_10 (l := l)).const_add 1).inv₀ (by simp)
  have k1Impl : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℝ)) atTop (𝓝 fun i => (t₁ i : ℝ)) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r.mul_const ((t₂ i : ℝ) - t₁ i)).const_add (t₁ i : ℝ)
  have k2Impl : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℚ_[l])) atTop
      (𝓝 fun i => (t₂ i : ℚ_[l])) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r'.mul_const ((t₂ i : ℚ_[l]) - t₁ i)).const_add (t₁ i : ℚ_[l])
  obtain ⟨k, h1, h2⟩ := ((k1Impl.eventually (mem_interior_iff_mem_nhds.1 m₁)).and (k2Impl.eventually (mem_interior_iff_mem_nhds.1 m₂))).exists
  exact ⟨_, h1, h2⟩

theorem tor {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) {w : FlipCondition n ℚ_[l]} {t : MatrixMvPolynomialCondition n ℚ_[l]} (a : MvPolynomialIsHomogeneousCondition L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (f : w *ᵥ t = t) : ∃ y, ad L ℚ_[l] t *ᵥ y = 0 ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, MvPolynomialIsHomogeneousCondition L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := logLeNatAbs (l := l) d
  obtain ⟨y, rfl⟩ := ContinuousOnPiNormIntLeOneTheory.aevalEqPolynomial hJImpl X _ b (fun k => ⟨pow_ne_zero k analyticAtInProof, by rw [a1]; exact succPowSucc a _⟩) tendstoGtAtTop_10 a2
  refine ⟨y, ?_, fun z hz => ?_, fun s hs e => logLePow_5 d a1 a2 (by rw [hs y, e])⟩
  · have k : ∀ k, b k * (of fun i _ => t i : FlipCondition n ℚ_[l]) = 0 := fun k => by
      have := powIdentity_42 f (l ^ k)
      rw [← a1, add_mulVec, one_mulVec, add_eq_left, smul_mulVec, smul_eq_zero_iff_right (pow_ne_zero k analyticAtInProof)] at this
      exact Matrix.ext fun i _ => congrFun this i
    have := tendsto_nhds_unique (a2.mul_const (of fun i _ => t i)) (tendsto_const_nhds.congr fun i => (k i).symm)
    rw [mulVecDotProductEq, neg_eq_zero]
    exact funext fun i => congrFun (congrFun this i) i
  · have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
    have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem rangeInProof_2 (D : Dt) (mk : lieInProof D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : MatrixMvPolynomialCondition D.n ℚ} {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X)
    (matrixAddBoundGt : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(isKillingDistinct D.L ℝ * matrixInProof_21 D.L fun i => (t i : ℝ))).PosDef)
    {s s' : FlipCondition D.n ℚ_[l]} (i : s * s' = 1) (a : MvPolynomialIsHomogeneousCondition D.L s) (h : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ subfieldInProof_2 D l M, ∃ (j : ℕ) (w : FlipCondition D.n ℚ_[l]), 0 < j ∧ W.aevalIff_2 τ x = x ∧ MvPolynomialIsHomogeneousCondition D.L w ∧ ‖w - 1‖ < ε ∧ canonicalHeights_3 τ = s ^ j * w ∧
      s * w = w * s := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  have aevalIff_5 : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have hQBound_5 : ∀ (K : Type) [Field K] [CharZero K], adjoinEqA K (-(isKillingDistinct D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(isKillingDistinct D.L K * matrixInProof_21 D.L fun i => (t i : K)) := fun K _ _ => by
    have := algebraMapIdentity_2 (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, torsionPointsEq, torsionPointsEq, map_one, map_pow, mapMatrixIdentity_6, this, aevalIff_5, matrixMapSmulEq, matrixInProof_21, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have st := (h _ (valueEqZero_5 _)).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos tendstoGtAtTop 2
  obtain ⟨τ, τ', k, j, w, j0Impl, lieLeNorm, z1Impl, z2Impl, analyticAtInProof_75, hAddEqMulLeMulOfNonnegRight, mulIdentity_9, vAddRingChar⟩ := sMemEval (l := l) mk
    (Q := -(isKillingDistinct D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [hQBound_5]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) T i' a (by rw [aevalIff_5, mulVec_smul, st]) (by
      have e1 := MvPolynomialIsHomogeneousCondition.matrixInProof_21 (y := fun i => (t i : ℚ_[l])) a i
      rw [st] at e1
      rw [hQBound_5, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.isKillingDistinct i]) (lt_min e p2)
  have hPowMulPowEqOne : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have mvPowerSeries_51 : τ *ᵥ t = t := by
    rw [aevalIff_5, mulVec_smul] at hAddEqMulLeMulOfNonnegRight
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) hAddEqMulLeMulOfNonnegRight
  have hPowMulPowEqOne_2 : (idealEqFinrank ℚ_[l] τ *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    have := mapMatrixIdentity (Rat.castHom ℚ_[l]) τ t
    rwa [mvPowerSeries_51] at this
  have subringInProof_25 : MvPolynomialIsHomogeneousCondition D.L w := vAddRingChar ▸ ((succPowSucc (a.fderivIdentity i) _).mul (mapMatrixInProof_3 _ analyticAtInProof_75)).mul (succPowSucc a _)
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := tor D.mem subringInProof_25 (mulIdentity_9.trans_le (min_le_right _ _)).le (t := fun i => (t i : ℚ_[l])) (by
    rw [vAddRingChar, ← mulVec_mulVec, ← mulVec_mulVec, powIdentity_42 st, hPowMulPowEqOne_2, powIdentity_42 hPowMulPowEqOne])
  have cm : Commute s w := (hRLeY s a (h y y1Impl).1).symm
  have hPowIdentity_20 : idealEqFinrank ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = idealEqFinrank ℚ_[l] τ := by
      rw [vAddRingChar, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := bEqMul (A := ad D.L ℚ t) (B := τ - 1) fun z hz => by
    have k1Impl := mapMatrixIdentity (Rat.castHom ℚ_[l]) (ad D.L ℚ t) z
    rw [hz, algebraMapIdentity_2] at k1Impl
    replace k1Impl : ((ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ fun i => (z i : ℚ_[l])) = 0 := k1Impl.trans (funext fun _ => map_zero _)
    have k2Impl : (idealEqFinrank ℚ_[l] τ *ᵥ fun i => (z i : ℚ_[l])) = _ := mapMatrixIdentity (Rat.castHom ℚ_[l]) τ z
    rw [hPowIdentity_20, ← mulVec_mulVec, y2 _ ((h y y1Impl).2 _ k1Impl), powIdentity_42 (h _ k1Impl).1] at k2Impl
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => (Rat.castHom ℚ_[l]).injective (congrFun k2Impl i).symm
  have realInProof_74 : idealEqFinrank ℝ τ *ᵥ x = x := by
    have := congrArg (fun A => idealEqFinrank ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, algebraMapIdentity_2, ← mulVec_mulVec, sub_mulVec, one_mulVec, eq_ratCast, matrixAddBoundGt, mulVec_zero] at this
    exact sub_eq_zero.1 this
  obtain ⟨m, m0, hm⟩ := eqvPos M0 c lieLeNorm z1Impl z2Impl
  have im := pow_mul_pow_eq_one m lieLeNorm
  have fx : idealEqFinrank ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact powIdentity_42 realInProof_74 m
  refine ⟨τ ^ m, ⟨⟨succPowSucc analyticAtInProof_75 m, fun z hz => ?_⟩, matrixInProof_242 (Fact.out : l.Prime).pos im (subalgebraInProof_143 z1Impl m) (subalgebraInProof_143 z2Impl m), hm⟩, j * m, w ^ m,
    mul_pos j0Impl m0, fx, succPowSucc subringInProof_25 m, (normBoundInProof_31 ((mulIdentity_9.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ tendstoGtAtTop.le residueIffSub.le)) m).trans_lt
      (mulIdentity_9.trans_le (min_le_left _ _)), ?_, (cm.pow_right m).eq⟩
  · exact R.connectedComponentInEqMulVecMem (mapMatrixInProof_3 (Rat.castHom ℝ) (succPowSucc analyticAtInProof_75 m)) (g' := idealEqFinrank ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
      (connectedComponentIn_subset _ _ hx) (fx.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)
  · show idealEqFinrank ℚ_[l] (τ ^ m) = _
    rw [map_pow, hPowIdentity_20, (cm.pow_left j).mul_pow, ← pow_mul]

def PrimeCoprimeCondition_2 : Prop := ∀ (D : Dt) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : FlipCondition D.n ℚ_[l]) (a : MatrixMvPolynomialCondition D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.IsUnitCondition D.L s → (∀ x, ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ x = 0 → ad D.L ℚ_[l] a *ᵥ x = 0) →
  (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ subfieldInProof_2 D l M, ∃ (j : ℕ) (v v' : FlipCondition D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, W.aevalIff_2 τ x = x) ∧ Lie.IsUnitCondition D.L v ∧ Lie.IsUnitCondition D.L v' ∧ subringInProof_13 ε v 1 ∧ subringInProof_13 ε v' 1 ∧ canonicalHeights_3 τ * v = v * s ^ j * v' ∧
        s * v' = v' * s

omit [Fact l.Prime] in
theorem inlSubgroup (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) : PrimeCoprimeCondition_2 := by
  intro D l _ M s a M0 c as sp h ε e
  have e1 : 0 < min ε 1 := lt_min e one_pos
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have mvPolynomialInProof : Continuous fun t : MatrixMvPolynomialCondition D.n ℝ => (⟨t, trivial⟩ : (⊤ : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ))) := continuous_id.subtype_mk _
  obtain ⟨t, ⟨⟨x, -, hx, -, matrixAddBoundGt⟩, pd⟩, v, a', avImpl, natDegreeBound, ta, kroneckerMapEqTrace⟩ := valuationSubringInProof_3
    (((mvPolynomialInProof.tendsto D.y₀).eventually (valueEqZero_401 (V := ⊤) y0Impl (fun _ _ _ _ => trivial) trivial univ_mem)).and (matrixPosDef_4 D.mem))
    (valuationIdentity_10 sp (fun b b' m m' => (h b m).2 b' m') e1)
  obtain ⟨v', lieLeNorm, normedFieldEqNorm, hPowEqArtinLSeries⟩ := unfoldInl (natDegreeBound.trans_le (min_le_right _ _))
  obtain ⟨s', is⟩ := as.1.exists_right_inv
  have singleInProof_2 := mul_eq_one_comm.1 lieLeNorm
  have comapIffValuation : ∀ X : FlipCondition D.n ℚ_[l], v' * (v * X) = X := fun X => by rw [← mul_assoc, singleInProof_2, one_mul]
  have hMulEqMulAssoc_2 : ∀ X : FlipCondition D.n ℚ_[l], v * (v' * X) = X := fun X => by rw [← mul_assoc, lieLeNorm, one_mul]
  have mulLeCast : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → ad D.L ℚ_[l] a *ᵥ v' *ᵥ z = 0 := fun z hz => kroneckerMapEqTrace _ (by
    have := (avImpl.fderivIdentity lieLeNorm).colIdentity (v *ᵥ a') z
    rwa [mulVec_mulVec a', singleInProof_2, one_mulVec, ← ta, hz, mulVec_zero, eq_comm] at this)
  obtain ⟨τ, extRat, j, w, j0Impl, fx, subringInProof_25, mulIdentity_9, hPowIdentity_20, cm⟩ := rangeInProof_2 D (R.castRingHomIdentity fractionRingAlgebraMap l2Impl _) M0 c hx matrixAddBoundGt pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', comapIffValuation, mul_assoc, ← mul_assoc s, is, one_mul, lieLeNorm]) ((avImpl.mul as.2).mul (avImpl.fderivIdentity lieLeNorm))
    (fun z hz => ⟨by rw [← mulVec_mulVec, ← mulVec_mulVec, (h _ (mulLeCast z hz)).1, mulVec_mulVec, lieLeNorm, one_mulVec], fun z' hz' => by
      have := avImpl.colIdentity (v' *ᵥ z) (v' *ᵥ z')
      rwa [(h _ (mulLeCast z hz)).2 _ (mulLeCast z' hz'), mulVec_zero, mulVec_mulVec z, mulVec_mulVec z', lieLeNorm, one_mulVec, one_mulVec,
        eq_comm] at this⟩) e1
  have d' : ‖v' * w * v - 1‖ < min ε 1 := by
    rw [show v' * w * v - 1 = v' * (w - 1) * v by rw [mul_sub, sub_mul, mul_one, singleInProof_2]]
    exact ((finrankEqProd normedFieldEqNorm _).trans (nlImpl hPowEqArtinLSeries _)).trans_lt mulIdentity_9
  obtain ⟨u, valuationEqOne_8, -⟩ := unfoldInl (d'.trans_le (min_le_right _ _))
  have pj : ∀ j : ℕ, (v * s * v') ^ j = v * s ^ j * v' := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, lieLeNorm]
    | succ j ih => rw [pow_succ, pow_succ, ih]; simp only [mul_assoc, comapIffValuation]
  refine ⟨τ, extRat, j, v, v' * w * v, j0Impl, ⟨x, hx, fx⟩, ⟨IsUnit.of_mul_eq_one _ lieLeNorm, avImpl⟩,
    ⟨IsUnit.of_mul_eq_one _ valuationEqOne_8, ((avImpl.fderivIdentity lieLeNorm).mul subringInProof_25).mul avImpl⟩, (normIff_3 e).1 (natDegreeBound.trans_le (min_le_left _ _)),
    (normIff_3 e).1 (d'.trans_le (min_le_left _ _)), ?_, ?_⟩
  · rw [hPowIdentity_20, pj]; simp only [mul_assoc]
  · have := congrArg (fun X => v' * (X * v)) cm
    simpa only [mul_assoc, comapIffValuation, singleInProof_2, mul_one] using this

omit [Fact l.Prime] in
theorem rankLeMinpoly (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) : ContinuousUncurryCondition := fun D l _ M s a M0 c as sp =>
  inlSubgroup fractionRingAlgebraMap l2Impl D l M s a M0 c as fun _ => valueEqZero_233 sp

end PureShimura.E.IsRegularIsAdicCompleteCondition
