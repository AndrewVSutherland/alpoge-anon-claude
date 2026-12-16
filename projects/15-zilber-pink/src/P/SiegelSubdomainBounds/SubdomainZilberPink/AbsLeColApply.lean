import P.SiegelSubdomainBounds.SubdomainZilberPink.ForAllData
import P.SiegelSubdomainBounds.SubdomainZilberPink.Small
import P.SiegelSubdomainBounds.SubdomainZilberPink.Nonnegative
import P.SiegelSubdomainBounds.SubdomainZilberPink.SubmoduleCompletion
import P.SiegelSubdomainBounds.SubdomainZilberPink.AMemRange
set_option autoImplicit false
namespace SymplecticEmbeddingZilberPink.AbsLeDiagNonnegTheory
open Matrix Complex Set Filter SubdomainZilberPink SubdomainZilberPink.ColIdentityBallData SubdomainZilberPink.submoduleInProof_10 SubdomainZilberPink.IsDomainHenselianLocalRingCondition SubdomainZilberPink.PtsTailGtCondition
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl existsSurjectiveMapRingHom pNeEval ofRealIdentity matrixInProof_17 toR derivationInProof)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → Pt g → Pt g} {j : G → Pt g → ℂ} {ν : Pt g → ℝ} {τ : Pt g}

theorem logBound_2 (τ : Pt g) : 1 ≤ sumIffAeval τ := le_add_of_nonneg_right (traceNonneg _)
theorem singleLeSumSqNonnegLe (τ : Pt g) (p q : idealMvPowerSeries_2 g) : |ofRealIdentity τ p q| ≤ sumIffAeval τ := by
  have := Finset.single_le_sum (f := fun x : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => ofRealIdentity τ x.1 x.2 ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (p, q))
  rw [sumIffAeval, trdegIdentity, ← sq_abs] at *
  nlinarith [sq_nonneg (|ofRealIdentity τ p q| - 1), abs_nonneg (ofRealIdentity τ p q)]
theorem matrixBound_251 (h : τ ∈ pNeEval g) (p : idealMvPowerSeries_2 g) : matrixInProof_17 τ p p ≤ sumIffAeval τ ∧ (matrixInProof_17 τ)⁻¹ p p ≤ sumIffAeval τ := by
  have e : (matrixInProof_17 τ)⁻¹ = -(ofRealIdentity τ * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
    rw [matrixInProof_17, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (ofRealIdentity _), ((SiegelModularVarieties.coefficientNormInProof_2 g).1 _ h).1, neg_one_mul, mul_neg,
      J_squared, neg_neg])
  have b := fun p q => abs_le'.1 (singleLeSumSqNonnegLe τ p q)
  rw [e, matrixInProof_17]
  rcases p with p | p
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inr p) (.inl p)).1 (b (.inl p) (.inr p)).2
  · simpa [Matrix.mul_apply, J, one_apply] using And.intro (b (.inl p) (.inr p)).2 (b (.inr p) (.inl p)).1
theorem submoduleLeW (δ : submoduleAddSubmonoid g) (h : τ ∈ pNeEval g) (p q : idealMvPowerSeries_2 g) : |(δ.1 p q : ℝ)| ≤ 2 * (sumIffAeval τ * sumIffAeval (arithmeticActionImpl δ.1 τ)) := by
  have m := BijectiveFderivCondition.arithmeticActionMembership δ h
  have b := sumBound_7 ((SiegelModularVarieties.coefficientNormInProof_2 g).1 _ m).2.2.1 (toR (derivationInProof δ.1) *ᵥ Pi.single q 1) p
  rw [(surjectiveEqMatrix δ).2 τ h, single_dotProduct, one_mul, mulVec_single_one (matrixInProof_17 τ), col_apply,
    show (toR (derivationInProof δ.1) *ᵥ Pi.single q 1) p = δ.1 p q by simp [toR, derivationInProof]] at b
  nlinarith [(matrixBound_251 h q).1, (matrixBound_251 m p).2, logBound_2 τ, logBound_2 (arithmeticActionImpl δ.1 τ)]
theorem oneLeTrace (h : τ ∈ pNeEval g) (p q : Fin g) : ‖τ p q‖ ≤ (2 * g + 2) * sumIffAeval τ ^ 2 := by
  have hY := h.2
  have d : ∀ i, τ.map im i i ≤ sumIffAeval τ := fun i => by
    have b := (hY.inv.posSemidef.conjTranspose_mul_mul_same (τ.map re)).diag_nonneg (i := i)
    rw [show (τ.map re)ᴴ = τ.map re from h.1.map re] at b
    have c : -(-(τ.map im i i + (τ.map re * (τ.map im)⁻¹ * τ.map re) i i)) ≤ _ := (abs_le'.1 (singleLeSumSqNonnegLe τ (.inl i) (.inr i))).2
    linarith
  have y : ∀ i k, |τ.map im i k| ≤ 2 * sumIffAeval τ := fun i k => by
    have b := sumBound_7 hY.inv (τ.map im *ᵥ Pi.single k 1) i
    rw [nonsing_inv_nonsing_inv _ hY.det_pos.ne'.isUnit, mulVec_mulVec, nonsing_inv_mul _ hY.det_pos.ne'.isUnit,
      one_mulVec, dotProduct_single, mul_one, mulVec_single_one, col_apply, col_apply] at b
    linarith [d i, d k]
  have x : |τ.map re p q| ≤ g * (sumIffAeval τ * (2 * sumIffAeval τ)) := by
    rw [← nonsing_inv_mul_cancel_right (τ.map im) (τ.map re) hY.det_pos.ne'.isUnit, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (sumIffAeval τ * (2 * sumIffAeval τ))
      fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]
    exact mul_le_mul (singleLeSumSqNonnegLe τ (.inl p) (.inl k)) (y k q) (abs_nonneg _) (zero_le_one.trans (logBound_2 τ))
  exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add x (y p q)).trans (by nlinarith [logBound_2 τ]))
theorem aevalElim {h : Pt g → ℂ} (hh : h ∈ castGtDet 𝔥) (h0 : h τ ≠ 0) {T : Set (Pt g)} (hT : T.Finite) :
    τ ∉ T → ∃ f ∈ castGtDet 𝔥, f τ ≠ 0 ∧ (∀ x, h x = 0 → f x = 0) ∧ ∀ x ∈ T, f x = 0 := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨h, hh, h0, fun _ => id, nofun⟩
  | @insert y T _ _ ih =>
    intro n
    obtain ⟨f, ⟨f1, C, k, f2⟩, f3Impl, f4, f5⟩ := ih fun u => n (.inr u)
    obtain ⟨p, q, b⟩ : ∃ p q, τ p q ≠ y p q := by_contra fun c =>
      n (.inl (Matrix.ext fun p q => by_contra fun z => c ⟨p, q, z⟩))
    refine ⟨fun x => (x p q - y p q) * f x, ⟨(show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x p q - y p q by
      fun_prop).differentiableOn.mul f1, (2 * g + 2 + ‖y p q‖) * C, 2 + k, fun x u => ?_⟩,
      mul_ne_zero (sub_ne_zero.2 b) f3Impl, fun x u => mul_eq_zero_of_right _ (f4 x u),
      forall_mem_insert.2 ⟨mul_eq_zero_of_left (sub_self _) _, fun x u => mul_eq_zero_of_right _ (f5 x u)⟩⟩
    rw [norm_mul, pow_add, mul_mul_mul_comm]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_) (f2 x u) (norm_nonneg _) (by positivity)
    linarith [oneLeTrace u.1 p q, le_mul_of_one_le_right (norm_nonneg (y p q)) (one_le_pow₀ (n := 2) (logBound_2 x))]

theorem size (d : CardSubMembershipCondition 𝔥 a j ν) : ∃ (c : ℕ) (u : G → ℝ), Summable u ∧ ∀ γ, ∀ x ∈ existsSurjectiveMapRingHom 𝔥,
    (sumIffAeval x * sumIffAeval (a γ x))⁻¹ ^ c ≤ u γ := by
  obtain ⟨G₀, singleMembership, up⟩ := d.up
  have mul := fun δ γ x u => (((d.mul x u).2 γ).2 δ).1
  let N : Subgroup G := ⟨⟨⟨{γ | ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, a γ τ = τ}, fun {γ δ} u v x t => by rw [mul γ δ x t, v x t, u x t]⟩,
    fun x t => (d.mul x t).1⟩, fun {γ} u x t => by
      rw [← congrArg (a γ⁻¹) (u x t), ← mul _ _ x t, inv_mul_cancel, (d.mul x t).1]⟩
  have : Finite N := d.ker.to_subtype
  have b : ∀ γ : G, ∃ δ : submoduleAddSubmonoid g, ∀ x ∈ existsSurjectiveMapRingHom 𝔥, a γ x = arithmeticActionImpl δ.1 (a ((γ⁻¹ : G) : G ⧸ G₀).out⁻¹ x) := fun γ => by
    obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₀ γ⁻¹
    obtain ⟨δ, -, e⟩ := up s s.2
    exact ⟨δ, fun x u => by
      rw [← e _ ((d.mul x u).2 _).1, ← mul _ _ x u, hs, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩
  choose δ hδ using b
  choose s hs using QuotientGroup.mk_out_eq_mul N
  have b : ∀ β : G, ∃ C : ℝ, ∀ x ∈ existsSurjectiveMapRingHom 𝔥, sumIffAeval (a β x) ≤ C * sumIffAeval x := fun β => by
    obtain ⟨-, ψ, -, e⟩ := d.rat β
    exact (submatrixLeTrace ψ).imp fun C h x u => by rw [sumIffAeval, e x u]; exact h _
  choose C hC using b
  obtain ⟨B, hB⟩ := (finite_range fun q : G ⧸ G₀ => C q.out⁻¹).bddAbove
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ((G ⧸ G₀) × N)
  have r : ∀ γ, 0 ≤ ∑ p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, |((δ γ).1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := summableGtPow (fun γ (i : Option (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) => i.elim ((e ((γ⁻¹ : G), s γ) : ℕ) : ℤ)
      fun p => (δ γ).1 p.1 p.2) (fun γ γ' h => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (e.injective (Fin.ext (Nat.cast_injective (R := ℤ) (congrFun h none))))
      have e3Impl : (δ γ).1 = (δ γ').1 := Matrix.ext fun p q => congrFun h (some (p, q))
      have e4 : (γ : G ⧸ N) = γ' := QuotientGroup.eq.2 fun x u => by
        rw [mul _ _ x u, hδ γ' x u, ← e1, ← e3Impl, ← hδ γ x u, ← mul _ _ x u, inv_mul_cancel, (d.mul x u).1]
      exact mul_right_cancel ((hs γ).symm.trans (by rw [e4, hs γ', e2])))
    (fun γ => 1 + ∑ p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g, |((δ γ).1 p.1 p.2 : ℝ)|) (k + 1) 1 (fun γ => le_add_of_nonneg_right (r γ)) (by
      rintro γ (_ | p)
      · have : ((e ((γ⁻¹ : G), s γ) : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Fin.is_lt _).le
        simp only [Option.elim, Int.cast_natCast, Nat.abs_cast]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)]
      · have := Finset.single_le_sum (f := fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => |((δ γ).1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ p)
        simp only [Option.elim]
        nlinarith [r γ, k.cast_nonneg (α := ℝ)])
  refine ⟨m, _, hm.mul_left ((1 + Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) * (2 * B)) ^ m), fun γ x u => ?_⟩
  have p1 := logBound_2 x
  have p2 := logBound_2 (a γ x)
  have p3Impl := r γ
  have primrecGtPair := Finset.sum_le_card_nsmul Finset.univ (fun p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => |((δ γ).1 p.1 p.2 : ℝ)|)
    (2 * (B * sumIffAeval x * sumIffAeval (a γ x))) fun p _ => (submoduleLeW (δ γ) ((d.mul x u).2 _).1.1 p.1 p.2).trans (by
      rw [← hδ γ x u]
      have := (hC _ x u).trans (mul_le_mul_of_nonneg_right (hB ⟨(γ⁻¹ : G), rfl⟩) (zero_le_one.trans p1))
      gcongr)
  rw [Finset.card_univ, nsmul_eq_mul] at primrecGtPair
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]
theorem ackBound (d : CardSubMembershipCondition 𝔥 a j ν) (Γ : Subgroup G) :
    PowBoundAddBoundLamSqLeData (existsSurjectiveMapRingHom 𝔥) (fun γ : Γ => a γ) (fun γ => j γ) (fun x => √(ν x)) sumIffAeval := by
  obtain ⟨C, n, n0, h⟩ := d.nu
  obtain ⟨c, u, hu, h1⟩ := size d
  refine ⟨fun γ x t => ((d.mul x t).2 γ).1, fun x t => (d.mul x t).1, fun γ δ x t => ((d.mul x t).2 δ).2 γ,
    fun γ x t => ?_, fun x t => ⟨Real.sqrt_pos.2 (h x t).1, logBound_2 x⟩, ⟨C, 2 * n, by omega, fun x t => ?_⟩,
    c, _, hu.subtype _, fun γ => h1 γ⟩
  · rw [← d.aevalIdentity γ x t, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [pow_mul, Real.sq_sqrt (h x t).1.le]
    exact (h x t).2.2

theorem iffClosedForms : CanonicalHeightsSubMembership_2 := by
  intro differentiableAtGtFderiv g 𝔥 G _ a j ν d Γ W
  have K := ackBound d Γ
  obtain ⟨C, n, -, hν⟩ := d.nu
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, Subset.antisymm ?_
    fun x u => ⟨1, one_mem _, x, u, (d.mul x (e.subset u).1).1.symm⟩⟩, fun ⟨h, e⟩ => ?_⟩
  · obtain ⟨k, f1, -, B, f2⟩ := t u
    refine ⟨f1, 1 + B * C ^ k, n * k, fun x v => ?_⟩
    obtain ⟨b1Impl, b2Impl, -⟩ := hν x v
    have b3Impl := one_le_pow₀ (n := n * k) (logBound_2 x)
    have b4Impl : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le b2Impl)
      (pow_nonneg (zero_le_one.trans (logBound_2 x)) _)) b1Impl.le
    have pointSubmoduleLePow := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) b2Impl)).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right (f2 x v) (show 0 ≤ C ^ k * sumIffAeval x ^ (n * k) by positivity)))
    nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
  · rintro _ ⟨γ, u, x, v, rfl⟩
    exact e.superset ⟨((d.mul x (e.subset v).1).2 γ).1, fun f b => (t b).elim fun k c => by
      rw [c.2.1 γ u x (e.subset v).1, (e.subset v).2 f b, mul_zero]⟩
  obtain ⟨h1, h2⟩ := isClosedIffTop.1 h
  refine isClosedIffTop.2 ⟨h1, fun x u z => ?_⟩
  obtain ⟨h, b1Impl, b2Impl, b3Impl⟩ := h2 x u z
  obtain ⟨f, ⟨f1, f2⟩, f3Impl, f4, f5⟩ := aevalElim b1Impl b2Impl (((K.fin u).image fun γ : Γ => a γ x).diff (t := {x})) fun v => v.2 rfl
  obtain ⟨k, k1Impl, ⟨B, k2Impl⟩, k3⟩ := ((K.evalIffFilter f2 u f3Impl fun γ v v' => f5 _ ⟨⟨γ, v, rfl⟩, v'⟩).and_eventually
    ((K.isBoundedAtImInftyGtModularForm f2).and (K.summableGtExp f2))).exists
  have ad : SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 x := ⟨u.1, d.sp, u.2.elim fun Y v => (((SiegelModularVarieties.coefficientNormInProof_2 g).1 x u.1).2.2.2.2 Y).1 v.2 ▸ v.1⟩
  refine ⟨_, ⟨k, (differentiableAtGtFderiv g 𝔥 x ad).2 Γ (oneLtValuation (fun γ : Γ => a γ) (fun γ => j γ) k f) (fun γ => ?_) fun R => ?_,
    fun γ v y t => K.castGtNeSec k ⟨γ, v⟩ t, B ^ 2, fun y t => ?_⟩, k1Impl, fun y t => ?_⟩
  · exact (DifferentiableOn.comp (g := fun τ : Fin g → Fin g → ℂ => f (of τ)) f1 (differentiableOn_pi.2 fun p =>
      differentiableOn_pi.2 fun q => (d.differentiableAtGtTop γ).2 p q) fun y t => K.mem γ _ t).mul
      (((d.differentiableAtGtTop γ).1.pow k).inv fun y t => pow_ne_zero _ (K.valueNeZero_11 γ t))
  · obtain ⟨w, w1Impl, w2Impl⟩ := k3 R
    refine ⟨_, w1Impl.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    obtain ⟨c1, c2, -⟩ := hν y t
    have c3Impl := zero_le_one.trans (logBound_2 y)
    have ofNatCond : 1 ≤ √(ν y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul c1.le, Real.one_le_sqrt, ← mul_assoc, mul_comm (ν y)]
      exact c2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c3Impl r n)
        (pos_of_mul_pos_left (one_pos.trans_le c2) (pow_nonneg c3Impl _)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) ofNatCond)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w2Impl γ y t r) (by positivity)
  · refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) (k2Impl y t) 2)
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt (hν y t).1.le]
    rfl
  · exact (tsum_congr fun γ : Γ => div_eq_zero_iff.2 (.inl (f4 _ (b3Impl _ (e.subset ⟨γ.1, γ.2, y, t, rfl⟩))))).trans tsum_zero

end SymplecticEmbeddingZilberPink.AbsLeDiagNonnegTheory
