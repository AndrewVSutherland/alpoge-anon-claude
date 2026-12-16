import P.SiegelSubdomainBounds.SubdomainZilberPink.ForAllData
import P.SiegelSubdomainBounds.SubdomainZilberPink.Nonnegative
import P.SiegelSubdomainBounds.SubdomainZilberPink.FiniteIndexFiniteIndexOfLe
import P.SiegelSubdomainBounds.SubdomainZilberPink.AMemRange
import P.SiegelSubdomainBounds.SubdomainZilberPink.Module

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.CompDifferentiableOnSqLeSqTheory
open Matrix Complex SubdomainZilberPink SubdomainZilberPink.ColIdentityBallData SubdomainZilberPink.submoduleInProof_10 SubdomainZilberPink.IsDomainHenselianLocalRingCondition
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity submoduleInProof_2 normLeSingle SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition matrixInProof_17 SubSubmoduleCondition submoduleSubmodule)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

variable {𝔥 : Lie g}

theorem matrixIdentity_1273 (δ δ' : submoduleAddSubmonoid g) : matrixInProof_65 (δ * δ') = matrixInProof_65 δ * matrixInProof_65 δ' := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem matrixEqOne_120 : matrixInProof_65 (1 : submoduleAddSubmonoid g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrixInProof_334 {δ : submoduleAddSubmonoid g} (h : δ ∈ subgroupInProof_19 𝔥) : matrixInProof_2 𝔥 (matrixInProof_65 δ) := by
  induction h using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact fun A a => ⟨A, a, by rw [matrixEqOne_120, one_mul, mul_one]⟩
  | mul x y _ _ hx hy =>
    intro A a
    obtain ⟨B, b, e⟩ := hy A a
    obtain ⟨C, c, e'⟩ := hx B b
    exact ⟨C, c, by rw [matrixIdentity_1273, mul_assoc, e, ← mul_assoc, e', mul_assoc]⟩
  | inv x _ hx =>
    have i1Impl : matrixInProof_65 x * matrixInProof_65 x⁻¹ = 1 := by rw [← matrixIdentity_1273, mul_inv_cancel, matrixEqOne_120]
    have i2Impl : matrixInProof_65 x⁻¹ * matrixInProof_65 x = 1 := by rw [← matrixIdentity_1273, inv_mul_cancel, matrixEqOne_120]
    have inj : Function.Injective (toR (g := g)) := Matrix.map_injective (Rat.cast_injective (α := ℝ))
    let f := (LinearMap.mulLeft ℚ (derivationInProof x.1)).comp (LinearMap.mulRight ℚ (derivationInProof (x⁻¹).1))
    have z : ∀ y : submoduleAddSubmonoid g, toR (derivationInProof y.1) = matrixInProof_65 y := fun y => Matrix.ext fun _ _ => Rat.cast_intCast _
    have matrixIdentity_5 : ∀ A B : matrixSymplecticGroup g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
    have e : ∀ A, toR (f A) = matrixInProof_65 x * (toR A * matrixInProof_65 x⁻¹) := fun A => by rw [← z, ← z, ← matrixIdentity_5, ← matrixIdentity_5]; rfl
    have e' : ∀ A, matrixInProof_65 x⁻¹ * toR (f A) = toR A * matrixInProof_65 x⁻¹ := fun A => by rw [e, ← mul_assoc, i2Impl, one_mul]
    have mp : ∀ A ∈ 𝔥.toSubmodule, f A ∈ 𝔥.toSubmodule := fun A a => by
      obtain ⟨B, b, u⟩ := hx A a
      rwa [inj ((e A).trans (((mul_assoc _ _ _).symm.trans (congrArg (· * matrixInProof_65 x⁻¹) u)).trans
        ((mul_assoc _ _ _).trans (by rw [i1Impl]; exact mul_one (toR B)))))]
    intro A a
    obtain ⟨B, u⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (f.restrict mp) from fun B B' u =>
      Subtype.ext (inj (by
        rw [← mul_one (toR B.1), ← i2Impl, ← mul_assoc, ← e', show f B.1 = f B'.1 from congrArg Subtype.val u, e', mul_assoc,
          i2Impl, mul_one]))) ⟨A, a⟩
    exact ⟨B.1, B.2, (show f B.1 = A from congrArg Subtype.val u) ▸ e' B.1⟩

theorem subgroupGtArithmeticAction (ac : SubringCoreConditionCondition) (fractionRingAlgebraMap : LieSubalgebraSubgroupCondition) {τ₀ : Pt g} (h : IntegralIdentityLogCondition 𝔥 τ₀) (h0 : τ₀ ∈ existsSurjectiveMapRingHom 𝔥) :
    BaseRedAlgebraMapOnFunData 𝔥 (fun δ : subgroupInProof_19 𝔥 => arithmeticActionImpl δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 := by
  obtain ⟨a1, a2, -⟩ := ac g
  let ι : subgroupInProof_19 𝔥 →* symplecticGroup (Fin g) ℝ := MonoidHom.mk' (fun δ => ⟨matrixInProof_65 δ.1, a2 _⟩) fun _ _ => Subtype.ext (matrixIdentity_1273 _ _)
  have d := fractionRingAlgebraMap g 𝔥 ι.range h.2.1 ⟨_, h0⟩ (by rintro _ ⟨δ, rfl⟩; exact matrixInProof_334 δ.2)
    ⟨{1}, fun ⟨_, δ, e⟩ => ⟨1, Finset.mem_singleton_self _, δ.1, by rw [inv_one, mul_one]; exact congrArg Subtype.val e.symm⟩⟩
    ⟨1, one_pos, fun δ _ u => ⟨ι.rangeRestrict ⟨δ, Subgroup.subset_closure u⟩, rfl⟩⟩
  have e1 : (fun δ : subgroupInProof_19 𝔥 => arithmeticActionImpl δ.1.1) = fun δ => elimPos_3 (ι.rangeRestrict δ).1.1 := funext₂ fun δ τ => (a1 δ.1 τ).1.symm
  have e2 : (fun (δ : subgroupInProof_19 𝔥) τ => (den δ.1.1 τ).det) = fun δ τ => (ofRealToBlocks (ι.rangeRestrict δ).1.1 τ).det :=
    funext₂ fun δ τ => congrArg det (a1 δ.1 τ).2.symm
  rw [e1, e2]
  refine ⟨d.sp, d.ne, one_pos, fun τ u => ⟨?_, fun γ => ⟨((d.mul τ u).2 _).1, fun δ => ?_⟩⟩, fun γ => d.differentiableAtGtTop _,
    fun γ => d.rat _, fun γ => d.aevalIdentity _, ⊤, 1, inferInstance, inferInstance, one_pos, fun γ _ => ⟨γ.1, fun τ _ =>
      ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩, fun δ _ u => ⟨⟨δ, Subgroup.subset_closure u⟩,
        trivial, fun τ _ => ⟨(a1 _ τ).1, (congrArg det (a1 _ τ).2).trans (pow_one _).symm⟩⟩⟩
  · simp only [map_one]
    exact (d.mul τ u).1
  · simp only [map_mul]
    exact ((d.mul τ u).2 _).2 _

theorem matrixIdentity_1244 (τ : Pt g) : sumIffAeval τ = 1 + ((matrixInProof_17 τ)ᵀ * matrixInProof_17 τ).trace := by
  rw [matrixInProof_17, transpose_neg, neg_mul_neg, transpose_mul, J_transpose, mul_assoc, ← mul_assoc (-_), neg_mul, J_squared, neg_neg,
    one_mul, sumIffAeval]

theorem isUnitIffEval {τ₀ : Pt g} (h : τ₀ ∈ pNeEval g) : ArithmeticSubmoduleMatrixCarrier 𝔥 fun τ => (τ.map im).det / ‖existsDetNatAbs τ τ₀‖ ^ 2 := by
  obtain ⟨κ, mvPolynomialInProof, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ τ ∈ pNeEval g, (τ.map im).det / ‖existsDetNatAbs τ τ₀‖ ^ 2 = (κ * DDImpl (matrixInProof_17 τ) (matrixInProof_17 τ₀))⁻¹ :=
    ⟨2 ^ g * nonnegativeInProof τ₀ ^ 2, mul_pos (by positivity) (pow_pos (nonnegativeEqDet h).1 2), fun τ u => by
      have a := (nonnegativeEqDet h).1.ne'
      have b := u.2.det_pos.ne'
      rw [← (comapEqMatrix ⟨τ, u⟩ ⟨τ₀, h⟩).1, comapInProof_2, matrixZMod, div_pow, mul_pow, sq (nonnegativeInProof τ), (nonnegativeEqDet u).2, ← inv_div]
      congr 1
      field_simp⟩
  have en : ∀ τ : Pt g, 1 ≤ sumIffAeval τ ∧ ∀ i j, |matrixInProof_17 τ i j| ≤ sumIffAeval τ := fun τ => matrixIdentity_1244 τ ▸ LieMvPolynomialCondition_3.oneLeTrace (matrixInProof_17 τ)
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (idealMvPowerSeries_2 g) := ⟨_, rfl⟩
  have t0 := (en τ₀).1
  refine ⟨κ * (N.factorial * sumIffAeval τ₀ ^ N) + κ⁻¹ ^ (N + 4) * (1 + N * (N * (8 * sumIffAeval τ₀) ^ 2)), N + 4, by omega, fun τ u => ?_⟩
  obtain ⟨d1, -, d2, -⟩ := matrixLeCard_12 h u.1
  rw [addCommPosDefEq] at d1 d2
  have t1 := (en τ).1
  have d3 : DDImpl (matrixInProof_17 τ) (matrixInProof_17 τ₀) ≤ N.factorial * sumIffAeval τ₀ ^ N * sumIffAeval τ ^ (N + 4) := by
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := (2 : ℝ)⁻¹ • (matrixInProof_17 τ + matrixInProof_17 τ₀)) (x := sumIffAeval τ₀ * sumIffAeval τ) fun i j => by
      have a := abs_le.1 ((en τ).2 i j)
      have b := abs_le.1 ((en τ₀).2 i j)
      have c := mul_nonneg (sub_nonneg.2 t0) (sub_nonneg.2 t1)
      exact abs_le.2 (show -(sumIffAeval τ₀ * sumIffAeval τ) ≤ 2⁻¹ * (matrixInProof_17 τ i j + matrixInProof_17 τ₀ i j) ∧ 2⁻¹ * (matrixInProof_17 τ i j + matrixInProof_17 τ₀ i j) ≤ sumIffAeval τ₀ * sumIffAeval τ from
        ⟨by nlinarith, by nlinarith⟩)
    rw [← hN, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact ((le_abs_self _).trans this).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by omega)) (by positivity))
  have mulLePow : sumIffAeval τ ≤ (1 + N * (N * (8 * sumIffAeval τ₀) ^ 2)) * DDImpl (matrixInProof_17 τ) (matrixInProof_17 τ₀) ^ 4 := by
    have p := ((SiegelModularVarieties.coefficientNormInProof_2 g).1 τ u.1).2.2.1
    have dg : ∀ i, matrixInProof_17 τ i i ≤ 4 * DDImpl (matrixInProof_17 τ) (matrixInProof_17 τ₀) ^ 2 * sumIffAeval τ₀ := fun i => le_trans (by simpa using d2 (Pi.single i 1))
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((en τ₀).2 i i)) (by positivity))
    have of : ∀ i j, matrixInProof_17 τ i j * matrixInProof_17 τ i j ≤ (8 * sumIffAeval τ₀) ^ 2 * DDImpl (matrixInProof_17 τ) (matrixInProof_17 τ₀) ^ 4 := fun i j => by
      have s : matrixInProof_17 τ j i = matrixInProof_17 τ i j := p.1.apply i j
      have a := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
      have b := p.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
        mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, s] at a b
      have c : 0 ≤ DDImpl (matrixInProof_17 τ) (matrixInProof_17 τ₀) ^ 2 * sumIffAeval τ₀ := by positivity
      exact (sq _).ge.trans ((sq_le_sq' (b := 8 * sumIffAeval τ₀ * DDImpl (matrixInProof_17 τ) (matrixInProof_17 τ₀) ^ 2) (by linarith [dg i, dg j])
        (by linarith [dg i, dg j])).trans_eq (by ring))
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => of i j
    rw [Finset.card_univ, ← hN, nsmul_eq_mul, nsmul_eq_mul] at this
    rw [matrixIdentity_1244, add_mul, one_mul]
    exact add_le_add (one_le_pow₀ d1) (le_trans this (le_of_eq (by ring)))
  beta_reduce
  rw [hκ τ u.1]
  generalize DDImpl (matrixInProof_17 τ) (matrixInProof_17 τ₀) = D at *
  refine ⟨by positivity, ?_, le_trans ?_ (le_add_of_nonneg_left (by positivity))⟩
  · rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity), add_mul, mul_assoc κ]
    exact (mul_le_mul_of_nonneg_left d3 mvPolynomialInProof.le).trans (le_add_of_nonneg_right (by positivity))
  · rw [mul_inv, mul_pow, mul_assoc, inv_pow D]
    exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀' (by positivity)).2 (mulLePow.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by omega)) (by positivity)))) (by positivity)

theorem isSymmEqFromRows (fractionRingAlgebraMap : LieSubalgebraSubgroupCondition) : zMembershipLeRfl := by
  intro ac iffClosedForms g 𝔥 τ₀ h
  have l1 := SiegelModularVarieties.coefficientNormInProof_2
  have hToR_2 : ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, OfRealFromRowsCondition τ (ofRealIdentity τ) := fun τ u => (((l1 g).1 τ u.1).2.2.2.2 _).2 rfl
  have h0 : τ₀ ∈ existsSurjectiveMapRingHom 𝔥 := ⟨h.1, _, h.2.2, (((l1 g).1 τ₀ h.1).2.2.2.2 _).2 rfl⟩
  have d := subgroupGtArithmeticAction ac fractionRingAlgebraMap h h0
  have K := cardEqLinearMap (fun γ τ u => by
    rw [← ((ac g).1 γ τ).1, ← ((ac g).1 γ τ).2]; exact ((((ac g).2.2.2 _ ((ac g).2.1 γ)).2.2 τ u).2.2.1)) (subgroupInProof_19 𝔥)
  have hn : ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, existsDetNatAbs τ τ₀ ≠ 0 := fun τ u => K.hNeInProof ⟨τ, u.1⟩ ⟨τ₀, h.1⟩
  have hh : Differentiable ℂ fun τ : Fin g → Fin g → ℂ => existsDetNatAbs (of τ) τ₀ := by
    simp only [existsDetNatAbs, det_apply', Matrix.smul_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fun_prop
  have D : CardSubMembershipCondition 𝔥 (fun δ : subgroupInProof_19 𝔥 => arithmeticActionImpl δ.1.1) (fun δ τ => (den δ.1.1 τ).det * existsDetNatAbs (arithmeticActionImpl δ.1.1 τ) τ₀ * (existsDetNatAbs τ τ₀)⁻¹)
      fun τ => (τ.map im).det / ‖existsDetNatAbs τ τ₀‖ ^ 2 := by
    refine ⟨d.sp, d.ne, fun τ u => ⟨(d.mul τ u).1, fun γ => ⟨invMulCancelMulInvCancMem d γ u, fun δ => ⟨endMulApply d δ γ u, ?_⟩⟩⟩,
      fun γ => ⟨(DifferentiableOn.mul (d.differentiableAtGtTop γ).1 (hh.comp_differentiableOn (differentiableOn_pi.2 fun p =>
        differentiableOn_pi.2 fun q => (d.differentiableAtGtTop γ).2 p q))).mul (hh.differentiableOn.inv fun τ u => hn _ u), (d.differentiableAtGtTop γ).2⟩,
      fun γ => (d.rat γ).imp fun φ ⟨ψ, u, v⟩ => ⟨ψ, u, fun τ w =>
        ((((l1 g).1 _ (invMulCancelMulInvCancMem d γ w).1).2.2.2.2 _).1 (v τ w _ (hToR_2 τ w))).symm⟩, fun γ τ u => ?_, isUnitIffEval h.1,
      Set.Finite.subset (s := (MulAction.stabilizer (subgroupInProof_19 𝔥) (⟨τ₀, h.1⟩ : pNeEval g) : Set (subgroupInProof_19 𝔥))) (K.fin ⟨τ₀, h.1⟩)
        fun δ u => Subtype.ext (u τ₀ h0),
      ⊤, inferInstance, fun γ _ => ⟨γ.1, γ.2, fun _ _ => rfl⟩⟩
    · obtain ⟨e1, e2⟩ := ((d.mul τ u).2 γ).2 δ
      have := hn _ (invMulCancelMulInvCancMem d γ u)
      beta_reduce at e1 e2 this ⊢
      rw [e1, e2]
      field_simp
    · have e := d.aevalIdentity γ τ u
      have := norm_ne_zero_iff.2 (hn _ (invMulCancelMulInvCancMem d γ u))
      beta_reduce at e this ⊢
      rw [pow_one, pow_one] at e
      rw [← e, norm_mul, norm_mul, norm_inv]
      field_simp
  refine ⟨d, fun Γ W => ⟨fun c => ?_, fun c => ?_⟩⟩
  · obtain ⟨c1, c2⟩ := isClosedIffTop.1 c
    refine ⟨isClosedIffTop.2 ⟨c1, fun τ u v => (c2 τ u v).imp fun f w => ⟨?_, w.2⟩⟩,
      (inrBoundEqS d c1).2 fun γ u τ v => by_contra fun n => ?_⟩
    · obtain ⟨k, f1, -, C, e, f3Impl⟩ := w.1
      refine ⟨f1, 1 + |C| * g.factorial ^ k, e + g * k, fun τ u => ?_⟩
      obtain ⟨t1, t2⟩ : 1 ≤ sumIffAeval τ ∧ ∀ i j, |ofRealIdentity τ i j| ≤ sumIffAeval τ := LieMvPolynomialCondition_3.oneLeTrace (ofRealIdentity τ)
      have p := u.1.2.det_pos
      have a : ‖f τ‖ ^ 2 * (τ.map im).det ^ (1 * k) ≤ C * sumIffAeval τ ^ e := f3Impl τ u _ (hToR_2 τ u)
      have b := Matrix.det_le (abv := AbsoluteValue.abs) (A := (τ.map im)⁻¹) fun i j => t2 (.inr i) (.inl j)
      rw [det_nonsing_inv, Ring.inverse_eq_inv', Fintype.card_fin, nsmul_eq_mul] at b
      rw [one_mul, ← le_mul_inv_iff₀ (by positivity), ← inv_pow] at a
      have c : ‖f τ‖ ^ 2 ≤ |C| * sumIffAeval τ ^ e * (g.factorial * sumIffAeval τ ^ g) ^ k := a.trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (pow_le_pow_left₀ (by positivity)
          ((le_abs_self _).trans b) k) (by positivity) (by positivity))
      rw [add_mul, one_mul]
      exact le_trans (b := 1 + ‖f τ‖ ^ 2) (by nlinarith [sq_nonneg (‖f τ‖ - 1), norm_nonneg (f τ)])
        (add_le_add (one_le_pow₀ t1) (c.trans_eq (by ring)))
    · obtain ⟨f, ⟨k, f1⟩, f2, f3Impl⟩ := c2 _ (invMulCancelMulInvCancMem d γ (c1 v)) n
      exact f2 ((f1.inv γ u τ (c1 v)).trans (mul_eq_zero_of_right _ (f3Impl τ v)))
  obtain ⟨c1, c2⟩ := isClosedIffTop.1 ((iffClosedForms g 𝔥 _ _ _ _ D Γ W).2 c)
  refine isClosedIffTop.2 ⟨c1, fun τ u v => ?_⟩
  obtain ⟨f, ⟨k, f1, f2, C, f3Impl⟩, w1Impl, w2Impl⟩ := c2 τ u v
  refine ⟨fun σ => f σ * (existsDetNatAbs σ τ₀)⁻¹ ^ k, ⟨k, DifferentiableOn.mul f1 ((hh.differentiableOn.inv fun τ u => hn _ u).pow k),
    fun γ x σ y => ?_, C, 0, fun σ y _ _ => ?_⟩, mul_ne_zero w1Impl (pow_ne_zero k (inv_ne_zero (hn τ u))),
    fun σ y => mul_eq_zero_of_left (w2Impl σ y) _⟩
  · have e := f2 γ x σ y
    have := hn _ (invMulCancelMulInvCancMem d γ y)
    beta_reduce at e this ⊢
    rw [e, mul_pow, mul_pow, inv_pow (existsDetNatAbs (arithmeticActionImpl _ _) _)]
    field_simp
  · refine le_trans (le_of_eq ?_) ((f3Impl σ y).trans_eq (by rw [pow_zero, mul_one]))
    beta_reduce
    rw [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
    ring

end SymplecticEmbeddingZilberPink.CompDifferentiableOnSqLeSqTheory
