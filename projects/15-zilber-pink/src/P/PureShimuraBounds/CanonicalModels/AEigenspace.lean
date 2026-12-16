import P.PureShimuraBounds.CanonicalModels.SubmoduleCompletionCondition
import P.PureShimuraBounds.CanonicalModels.EvalRenameContinuousOnPi
import P.InvariantKernelsAndNorms.FixedLocusForms.RedDvdMulLeft

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
open PureShimura PureShimura.L Matrix PureShimura.AlgebraicCoordinates.K PureShimura.FixedLocusForms.ModCastBetaReduceTheory Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open W (aevalIff_2 matrixInProof_6 RankMatrixCondition)
section
variable {κ κ' : Type} {a a' a'' : κ → ℂ} {b b' c c' : κ' → ℂ}
theorem psImpl : IdealIndRenameBindData a a' → IdealIndRenameBindData a' a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem mvPolynomialEqAeval : IdealIndRenameBindData a a' → IdealIndRenameBindData a' a'' → IdealIndRenameBindData a a'' := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ => ⟨t * s, mul_ne_zero h' h, by rw [e', e, smul_smul]⟩
theorem existsIsUnitFactorial_2 (h : IdealIndRenameBindData a a') (n : a ≠ 0) : a' ≠ 0 := let ⟨_, h, e⟩ := h; e ▸ smul_ne_zero h n
theorem lamInProof_9 (n : a ≠ 0) (n' : a' ≠ 0) (h : ∀ i j, a i * a' j = a j * a' i) : IdealIndRenameBindData a a' := by
  obtain ⟨i, hi : a i ≠ 0⟩ := Function.ne_iff.1 n
  have e : a' = (a' i / a i) • a := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]; linear_combination h i j
  exact ⟨_, fun z => n' (by rw [e, z, zero_smul]), e⟩
theorem neIffReplace (n : mvPolynomialPolynomial_3 a b c ≠ 0) (h : IdealIndRenameBindData (mvPolynomialPolynomial_3 a b c) (mvPolynomialPolynomial_3 a' b' c')) : IdealIndRenameBindData a a' ∧ IdealIndRenameBindData b b' ∧ IdealIndRenameBindData c c' := by
  obtain ⟨⟨i, j, k⟩, u : a i * (b j * c k) ≠ 0⟩ := Function.ne_iff.1 n
  obtain ⟨t, t0, e⟩ := h
  replace e : ∀ i j k, a' i * (b' j * c' k) = t * (a i * (b j * c k)) := fun i j k => congrFun e (i, j, k)
  have v := (e i j k).trans_ne (mul_ne_zero t0 u)
  simp only [mul_ne_zero_iff] at u v
  obtain ⟨⟨u1, primrecGtUnpair, wittVector⟩, v1, v2, v3⟩ := And.intro u v
  refine ⟨⟨t * (b j * c k) / (b' j * c' k), by positivity, funext fun l => ?_⟩, ⟨t * (a i * c k) / (a' i * c' k), by positivity,
    funext fun l => ?_⟩, t * (a i * b j) / (a' i * b' j), by positivity, funext fun l => ?_⟩ <;>
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exacts [by linear_combination e l j k, by linear_combination e i l k, by linear_combination e i j l]
variable [Fintype κ] [Fintype κ']
theorem dNotMemAdjoin {t C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ * t ≤ C) : ‖a‖ * t ≤ C := by
  have e : ∀ x : ℝ, x * t = ‖t‖ * x := fun x => by rw [Real.norm_of_nonneg ht, mul_comm]
  rw [e, ← norm_smul]
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i => (norm_smul t (a i)).trans_le (e _ ▸ h i)
theorem normBoundInProof_223 : ‖a‖ * (‖b‖ * ‖c‖) ≤ ‖mvPolynomialPolynomial_3 a b c‖ := by
  refine dNotMemAdjoin (by positivity) (norm_nonneg _) fun i => ?_
  rw [mul_left_comm]
  refine dNotMemAdjoin (by positivity) (norm_nonneg _) fun j => ?_
  rw [← mul_assoc, mul_comm]
  refine dNotMemAdjoin (by positivity) (norm_nonneg _) fun k => le_of_eq_of_le ?_ (norm_le_pi_norm (mvPolynomialPolynomial_3 a b c) (i, j, k))
  simp only [mvPolynomialPolynomial_3, norm_mul]; ring
theorem singleEqMul_6 [DecidableEq κ'] (i : κ') : mvPolynomialPolynomial_3 a (Pi.single i 1) (Pi.single i 1) ⬝ᵥ mvPolynomialPolynomial_3 a' b c = (a ⬝ᵥ a') * (b i * c i) := by
  rw [dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => (Finset.sum_eq_single (i, i) (fun p _ h => ?_) (by simp)).trans (by simp [mvPolynomialPolynomial_3, mul_assoc])
  obtain h | h := not_and_or.1 (mt Prod.ext_iff.2 h) <;> simp [mvPolynomialPolynomial_3, Pi.single_eq_of_ne h]
end
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {α : FlipCondition D.n ℚ} {M M' w w' r Δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ}
theorem subringInt (E : RankMatrixCondition D M w z Δ) (p : 0 < M') (d : M ∣ M') : endInProof_3 D M' w z :=
  ⟨fun i => subringInProof_38 (E.isHomogeneousIdentity i) d, fun k f h => FixedLocusForms.MatrixPosDefCondition.mulBoundInProof_21 (E.int M' k f p h)⟩
theorem addGt_162 {κ κ' : Type} [Fintype κ] [Fintype κ'] {a : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {b c : MatrixMvPolynomialCondition D.n ℝ → κ' → ℂ} (p : 0 < w) (ha : endInProof_3 D M w a)
    (hb : endInProof_3 D M w' b) (hc : endInProof_3 D M w' c) : endInProof_3 D M (w + (w' + w')) fun x => mvPolynomialPolynomial_3 (a x) (b x) (c x) := by
  refine ⟨fun i => subringGtMul (ha.1 _) (subringGtMul (hb.1 _) (hc.1 _)), fun k f h => ?_⟩
  obtain ⟨⟨C₁, h1⟩, ⟨C₂, h2⟩, C₃, h3⟩ := And.intro (ha.2 _ _ (subringGtPow h w)) (And.intro (hb.2 _ _ (subringGtPow h w')) (hc.2 _ _ (subringGtPow h w')))
  refine ⟨|C₁| * (|C₂| * |C₃|) + 1, fun y hy => le_of_pow_le_pow_left₀ (n := w + (w' + w')) (by omega) (by positivity) ?_⟩
  have u : ∀ {s C t : ℝ}, s ≤ C * t → 0 ≤ t → s ≤ |C| * t := fun h t => h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) t)
  have k1Impl := u (h1 y hy) (by positivity)
  have k2Impl := u (h2 y hy) (by positivity)
  have k3 := u (h3 y hy) (by positivity)
  rw [norm_pow] at k1Impl k2Impl k3
  rw [mul_pow, ← pow_mul, mul_comm k, pow_add ‖f y‖, pow_add ‖f y‖]
  generalize (w + (w' + w')) * k = n at k1Impl k2Impl k3
  calc _ ≤ |C₁| * ‖a y‖ ^ n * (|C₂| * ‖b y‖ ^ n * (|C₃| * ‖c y‖ ^ n)) := by gcongr
    _ = |C₁| * (|C₂| * |C₃|) * (‖a y‖ * (‖b y‖ * ‖c y‖)) ^ n := by ring
    _ ≤ _ := mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by omega)))
      (pow_le_pow_left₀ (by positivity) normBoundInProof_223 n) (by positivity) (by positivity)
theorem subringEqDiagonal {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {p : ℂ → Prop} (h : ¬p 1) {u : V} (e : T u = u)
    (m : u ∈ ⨆ l, ⨆ _ : p l, T.eigenspace l) : u = 0 := by
  have l : (⨆ l, ⨆ _ : p l, T.eigenspace l) ≤ ⨆ l, ⨆ _ : l ≠ 1, T.eigenspace l := biSup_mono fun l a b => h (b ▸ a)
  exact Submodule.disjoint_def.1 (T.eigenspaces_iSupIndep 1) u (Module.End.mem_eigenspace_iff.2 (e.trans (one_smul _ _).symm)) (l m)
theorem subDivisibility_7 {v : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (vp : v ∈ D.pp y) : D.pm y *ᵥ comapIdentity v = (2 : ℂ)⁻¹ • (Complex.I • comapIdentity (ad D.L ℝ y *ᵥ v) + comapIdentity v) := by
  have e : comapIdentity (-v) = -comapIdentity v := funext fun _ => Complex.ofReal_neg _
  rw [Dt.pm, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, mulVecLinApplyMulVecMulVecEq hy vp, e, sub_neg_eq_add]
theorem xEqY_8 (gp : InvariantKernel.IsHomogeneousAevalCondition) (N : subringInProof_13 D y α) (hy : y ∈ D.X) (hx : x ∈ D.X) (e : aevalIff_2 α x = x) : x = y := by
  obtain ⟨g1, g2, continuousLinearMapInProof, O, π, -, p1, le⟩ := N
  obtain ⟨v, vp, ex, h⟩ := ((gp D).2.2.2.2 y hy).2.2.1 x hx
  replace h : matrixInProof_4 α *ᵥ v = v := h (matrixInProof_4 α) ((gp D).2.2.1 (matrixInProof_4 α) g2).1 e continuousLinearMapInProof
  have h2 : matrixInProof_4 α *ᵥ ad D.L ℝ y *ᵥ v = ad D.L ℝ y *ᵥ v := by
    rw [mulVec_mulVec, matrixIdentity_14 g1.1.2.2, show matrixInProof_4 α *ᵥ y = y from continuousLinearMapInProof, ← mulVec_mulVec, h]
  have m := le (LinearMap.mem_range_self _ (comapIdentity v))
  rw [mulVecLin_apply, subDivisibility_7 hy vp] at m
  generalize ad D.L ℝ y *ᵥ v = u at h2 m
  have k : ∀ a, matrixInProof_4 α *ᵥ a = a → (GaloisActionOnPoints.idealEqFinrank D α).mulVecLin (comapIdentity a) = comapIdentity a := fun a h => (comapIdentityEqOfReal (matrixInProof_4 α) a).symm.trans (congrArg comapIdentity h)
  have z := subringEqDiagonal (fun a => p1.ne (a.symm.trans (map_one _))) (by rw [map_smul, map_add, map_smul, k u h2, k v h]) m
  have v0 : v = 0 := funext fun i => by
    have : Complex.I * (u i : ℂ) + (v i : ℂ) = 0 := congrFun ((smul_eq_zero.1 z).resolve_left (by norm_num)) i
    simpa using congrArg Complex.re this
  rw [ex, v0, valueEqZero, NormedSpace.exp_zero, one_mulVec]

theorem colIdentityComapIdentity : SubmoduleCompletionCondition_10 := fun colIdentity gp comapIdentity_2 oneIdentity_20 D M w r z z' Δ M₁ w₁ r₁ z₁ Δ₁ α y hy E E₁ N natDegreeBound dl primrecGtEncode => by
  classical
  obtain ⟨-, M0, d3, finsuppStrictBound, -⟩ := E₁.pos
  have morSubalgebraEndGt := addGt_162 finsuppStrictBound (subringInt E₁ M0 dvd_rfl) (subringInt E M0 natDegreeBound) dl
  obtain ⟨nz, -, aevalEqCoeff_2⟩ := comapIdentity_2 D M₁ _ _ _ M0 d3 (by omega) morSubalgebraEndGt
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, c⟩ := AlgebraicCoordinates.K.ex colIdentity hβ
  have expLeNorm : ∀ {M}, 3 ∣ M → D.subMembership M ≤ D.subMembership 3 := fun d =>
    Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
  refine ⟨morSubalgebraEndGt, fun p₁ p q1Impl q => ?_⟩
  obtain ⟨a, a0, detMatrix⟩ := E₁.spanBoundLeK y hy
  obtain ⟨i, hi : p i ≠ 0⟩ := Function.ne_iff.1 (existsIsUnitFactorial_2 q (valueNeZero_12 E hy))
  have n0 : 0 < ‖(a ⬝ᵥ p₁) * (p i * p i)‖ := norm_pos_iff.2 (mul_ne_zero (by
    obtain ⟨s, s0, rfl⟩ := q1Impl
    rw [dotProduct_smul]; exact mul_ne_zero s0 a0) (mul_ne_zero hi hi))
  obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt n0 ‖mvPolynomialPolynomial_3 p₁ p p‖
  obtain ⟨K, k1Impl, k2Impl, k3⟩ := detMatrix ε ε0
  have U : ∀ᶠ x in 𝓝 y, x ∈ D.X → ∀ γ ∈ D.subMembership 3, aevalIff_2 α x = arithmeticAction γ x → γ = 1 := ((continuous_id.prodMk
    (continuous_const.matrix_mulVec continuous_id : Continuous (aevalIff_2 α))).tendsto' y (y, y) (Prod.ext rfl N.2.2.1)).eventually (oneIdentity_20 D y hy)
  have V := k2Impl.eventually_forall_of_forall_eventually (x₀ := (p₁, p)) (P := fun q x => x ∈ D.X → IdealIndRenameBindData (z₁ x) q.1 → ∃ γ ∈ D.subMembership M₁,
      arithmeticAction γ x ∈ D.X → ∀ γ' ∈ D.subMembership 3, aevalIff_2 α (arithmeticAction γ x) = arithmeticAction γ' (arithmeticAction γ x) → γ' = 1) fun x hx => by
    by_cases h : IdealIndRenameBindData (z₁ x) p₁
    · obtain ⟨γ, g, e⟩ := E₁.sep x (k1Impl hx) y hy (mvPolynomialEqAeval h (psImpl q1Impl))
      exact (((continuous_const.matrix_mulVec continuous_snd : Continuous fun t : _ × _ => arithmeticAction γ t.2).tendsto' ((p₁, p), x) y e.symm).eventually U).mono
        fun t u _ _ => ⟨γ, g, u⟩
    · obtain ⟨j, l, ne⟩ : ∃ j l, z₁ x j * p₁ l - z₁ x l * p₁ j ≠ 0 := by_contra fun n =>
        h (lamInProof_9 (valueNeZero_12 E₁ (k1Impl hx)) (existsIsUnitFactorial_2 q1Impl (valueNeZero_12 E₁ hy)) fun j l => by_contra fun m => n ⟨j, l, sub_ne_zero.2 m⟩)
      have addBound_2 : ∀ j l, ContinuousWithinAt (fun t : ((Fin r₁ → ℂ) × (Fin r → ℂ)) × MatrixMvPolynomialCondition D.n ℝ => z₁ t.2 j * t.1.1 l) {t | t.2 ∈ D.X} ((p₁, p), x) :=
        fun j l => ContinuousWithinAt.mul (f := fun t : _ × _ => z₁ t.2 j) (g := fun t : ((Fin r₁ → ℂ) × _) × _ => t.1.1 l)
          (ContinuousWithinAt.comp (g := fun x => z₁ x j) (f := Prod.snd) (x := ((p₁, p), x)) (c.mvPolynomialEqSubtype (E₁.isHomogeneousIdentity j).1.1 x (k1Impl hx))
            continuousWithinAt_snd fun _ => id) (Continuous.continuousWithinAt (by fun_prop))
      refine (eventually_nhdsWithin_iff.1 (((addBound_2 j l).sub (addBound_2 l j)).tendsto.eventually_ne ne)).mono fun t u m ⟨s, _, e⟩ => (u m ?_).elim
      change z₁ t.2 j * t.1.1 l - z₁ t.2 l * t.1.1 j = 0
      rw [show t.1.1 = s • z₁ t.2 from e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have W : ∀ᶠ t : (Fin r₁ → ℂ) × (Fin r → ℂ) in 𝓝 (p₁, p), ‖mvPolynomialPolynomial_3 t.1 t.2 t.2‖ * ε < ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖ :=
    (isOpen_lt (f := fun t : (Fin r₁ → ℂ) × (Fin r → ℂ) => ‖mvPolynomialPolynomial_3 t.1 t.2 t.2‖ * ε) (g := fun t => ‖(a ⬝ᵥ t.1) * (t.2 i * t.2 i)‖)
      (by unfold mvPolynomialPolynomial_3; fun_prop) (by fun_prop)).mem_nhds hε
  filter_upwards [V, W] with t v u cardIdentity_2
  obtain ⟨x, hx, pa⟩ := aevalEqCoeff_2 (mvPolynomialPolynomial_3 a (Pi.single i 1) (Pi.single i 1)) _ ε K k1Impl k2Impl (fun x hx => by
    rw [singleEqMul_6, norm_mul, norm_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left normBoundInProof_223 ε0.le)
    rw [← mul_assoc ε]
    gcongr
    exacts [k3 x hx, norm_le_pi_norm _ i, norm_le_pi_norm _ i]) cardIdentity_2 (by rwa [singleEqMul_6, mul_comm ε])
  obtain ⟨γ, g, v⟩ := v x hx (k1Impl hx) (neIffReplace (nz x (k1Impl hx)) pa).1
  have m := AutomorphicForms.P.arithmeticActionMembership (subgroupEquiv_2 (expLeNorm d3 g)) (k1Impl hx)
  have e : mvPolynomialPolynomial_3 _ _ _ = D.castGt (γ.1.map Int.cast) x ^ _ • mvPolynomialPolynomial_3 _ _ _ := funext fun o => (morSubalgebraEndGt.1 o).2 γ g x (k1Impl hx)
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := neIffReplace (nz _ m) (mvPolynomialEqAeval (psImpl ⟨_, fun h => nz _ m (by rw [e, h, zero_smul]), e⟩) pa)
  obtain ⟨γ', g', e'⟩ := E.sep _ m _ (N.1.1.2.2.2 _ m) (mvPolynomialEqAeval b2Impl (psImpl (mvPolynomialEqAeval (primrecGtEncode _ m) b3Impl)))
  have := xEqY_8 gp N hy m (by rw [show aevalIff_2 α _ = _ from e', v m γ' (expLeNorm E.pos.2.2.1 g') e']; exact (congrArg (· *ᵥ _) idealIdentityEqOne).trans (one_mulVec _))
  exact this ▸ ⟨b1Impl, b2Impl⟩

end PureShimuraBounds.CanonicalModels.MvPolynomialContainsSpecialLinear
