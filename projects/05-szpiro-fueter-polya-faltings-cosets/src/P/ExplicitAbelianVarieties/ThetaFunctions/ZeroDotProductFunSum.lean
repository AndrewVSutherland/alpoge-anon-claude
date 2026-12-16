import P.ExplicitAbelianVarieties.ThetaFunctions.ExplicitBoundsCondition
import P.ExplicitAbelianVarieties.ThetaFunctions.DotProductAddDifferentiableOn

open ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory
namespace ExplicitBounds.ThetaFunctions

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

section
open MeasureTheory Filter Topology

variable {k : ℝ} {F : FinInProof n → ℂ}

noncomputable def expInProof_73 (k : ℝ) (F : FinInProof n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in iocInProof_2 0,
    expInProof_3 (-(k * (explicitBounds_5 a ⬝ᵥ explicitBounds_5 x) + 2 * (explicitBounds_53 l ⬝ᵥ explicitBounds_5 x))) *
    F (a, x)

structure ExpZeroDotProductData (k : ℝ) (F : FinInProof n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + explicitBounds_81 m) = expInProof_3 (k * (explicitBounds_5 a ⬝ᵥ explicitBounds_53 m)) * F (a, x)
  p₂ : ∀ x m, F (explicitBounds_81 m, x) = expInProof_3 (-(k * (explicitBounds_53 m ⬝ᵥ explicitBounds_5 x))) * F (0, x)

omit [DecidableEq n] in
theorem dotProductEq_9 (a b : n → ℝ) :
    ((a ⬝ᵥ b : ℝ) : ℂ) = explicitBounds_5 a ⬝ᵥ explicitBounds_5 b := by simp [dotProduct, explicitBounds_5]

omit [DecidableEq n] in
theorem zpowZeroOneS {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 →
    e l = 0)
    (h : ∀ l, expDifferentiable k (explicitBounds_2 l) F = (-1 : ℂ) ^ e l • F) : ExpZeroDotProductData k F := by
  have l1 (m : n → ℤ) : explicitBounds_2 (0, m) = (0, explicitBounds_81 m) := by
    ext i <;> simp [explicitBounds_2, explicitBounds_81]
  have l2Impl (m : n → ℤ) : explicitBounds_2 (m, 0) = (explicitBounds_81 m, 0) := by
    ext i <;> simp [explicitBounds_2, explicitBounds_81]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, expDifferentiable, l1, explicitBounds] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, dotProductEq_9, explicitBoundsIdentity_16,
      Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← expIdentity_4, dotProduct_comm]
    simp [expEqOne]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, expDifferentiable, l2Impl, explicitBounds] at this
    simp only [zero_dotProduct, sub_zero, dotProductEq_9, explicitBoundsIdentity_16,
      Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← expIdentity_4]
    simp [expEqOne]

theorem expIdentity_163 (h : IsSymmPosDefCondition Ω) (hF : DifferentiableExpCondition Ω k F)
    (hi : ExpZeroDotProductData k F) (a : n → ℝ) (l : n → ℤ) :
    expInProof_73 k F a l = expInProof_3 (k * (explicitBounds_5 a ⬝ᵥ Ω *ᵥ explicitBounds_5 a) + 2 *
      (explicitBounds_53 l ⬝ᵥ Ω *ᵥ explicitBounds_5 a)) * expInProof_73 k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  have p (z : n → ℂ) (m : n → ℤ) : f (z + explicitBounds_53 m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, explicitBounds_3, addIdentity_369, explicitBoundsIdentity_16, ← add_assoc] at this
    rw [dotProduct_add _ _ (explicitBounds_53 m), mul_add, expIdentity_4, mul_comm (expInProof_3 _),
      mul_assoc] at this
    simpa only [hP, explicitBounds_3] using mul_left_cancel₀ (expNeZero_2 _)
      (mul_left_cancel₀ (expNeZero_2 _) this)
  have c := iocIdentity_16 (h := fun z =>
    expInProof_3 (-(2 * (explicitBounds_53 l ⬝ᵥ z))) * f z)
    (analyticOnNhdInProof_4 isOpen_univ (Differentiable.differentiableOn (by
      refine (differentiableExp.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, expIdentity_4, ← mul_neg _ (_ ⬝ᵥ explicitBounds_53 m),
        ← dotProduct_neg, show -explicitBounds_53 m = explicitBounds_53 (-m) from funext fun i => by
          simp [explicitBounds_53], expEqOne_10, mul_one])
    (Ω *ᵥ explicitBounds_5 a)
  simp only [expInProof_73, e, explicitBounds_3, valueEqZero_164, mulVec_zero, zero_dotProduct,
    mul_zero, zero_add, expEqOne, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← expIdentity_4, ← expIdentity_4]
  simp only [dotProduct_add]
  ring_nf

theorem fEqZero_37 {k : ℕ} (hk : k ≠ 0) (h : IsSymmPosDefCondition Ω)
    (hF : DifferentiableExpCondition Ω k F) (hi : ExpZeroDotProductData k F)
    (h0 : ∀ r : n → Fin k, expInProof_73 k F 0 (fun i => r i) = 0) : F = 0 := by
  have mvPolynomialInProof : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : expInProof_73 k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) mvPolynomialInProof
      have := Int.emod_nonneg (l i) mvPolynomialInProof.ne'
      omega⟩
    have e : explicitBounds_53 l = explicitBounds_53 (fun i => r i) + (k : ℂ) • explicitBounds_53 fun i =>
      l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) mvPolynomialInProof.ne'), Int.emod_add_mul_ediv]
      simp only [explicitBounds_53, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := expIdentity_163 h hF hi (explicitBounds_81 fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, expInProof_73, expInProof_73]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← expIdentity_4, e, explicitBoundsIdentity_16, valueEqZero_164]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuousInProof
  have := gEqZero_7 (g := fun x =>
    expInProof_3 (-(k * (explicitBounds_5 a ⬝ᵥ explicitBounds_5 x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, addIdentity_369, explicitBoundsIdentity_16, dotProduct_add, ← mul_assoc,
      ← expIdentity_4, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := expIdentity_163 h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [expInProof_73, ← mul_assoc, ← expIdentity_4, neg_add, add_comm,
        ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (expNeZero_2 _)

omit [DecidableEq n] in
theorem expIdentity_198 {α : Type} [Fintype α] {F : α → FinInProof n → ℂ} (c : ∀ i,
    Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) :
      expInProof_73 k (∑ i, g i • F i) a l = ∑ i, g i * expInProof_73 k (F i) a l := by
  simp only [expInProof_73, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => integrableOnIoc_2 (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem ExpZeroDotProductData.mprInProof {α : Type} [Fintype α] {F : α → FinInProof n → ℂ} (h : ∀ i,
    ExpZeroDotProductData k (F i)) (g : α → ℂ) :
    ExpZeroDotProductData k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem sumInductionDifferentiableConst {α : Type} [Fintype α] {F : α → FinInProof n → ℂ} (h : ∀ i,
    DifferentiableExpCondition Ω k (F i)) (g : α → ℂ) :
    DifferentiableExpCondition Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (DifferentiableExpCondition Ω k) (fun _ _ => DifferentiableExpCondition.add) ⟨0,
    differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem expInProof_136 (h : IsSymmPosDefCondition Ω) : ExpZeroDotProductData 1 (expInProof_6 Ω) :=
  zpowZeroOneS (fun _ => id) h.expDifferentiableEqPow

theorem expIdentity_63 (h : IsSymmPosDefCondition Ω) (a : n → ℝ) :
    expInProof_73 1 (expInProof_6 Ω) a 0 = expInProof_3 (explicitBounds_5 a ⬝ᵥ Ω *ᵥ explicitBounds_5 a) := by
  have z : explicitBounds_53 (0 : n → ℤ) = 0 := funext fun i => by simp [explicitBounds_53]
  have e (l : n → ℤ) (x : n → ℝ) :
    expInProof_3 (explicitBounds_53 l ⬝ᵥ (Ω *ᵥ explicitBounds_53 l + 2 • explicitBounds_5 x)) =
      expInProof_3 (explicitBounds_53 l ⬝ᵥ Ω *ᵥ explicitBounds_53 l) * expInProof_3
        (2 * (explicitBounds_53 l ⬝ᵥ explicitBounds_5 x)) := by
    rw [dotProduct_add, expIdentity_4, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖expInProof_3 (2 * (explicitBounds_53 l ⬝ᵥ explicitBounds_5 x))‖ = 1 := by
    rw [← explicitBoundsIdentity_16, ← dotProductEq_9, expInProof_3, norm_exp]
    simp
  have n2Impl (l : n → ℤ) : ‖expInProof_3 (explicitBounds_53 l ⬝ᵥ Ω *ᵥ explicitBounds_53 l)‖ =
      Real.exp (-(Real.pi * (explicitBounds_81 l ⬝ᵥ Ω.map im *ᵥ explicitBounds_81 l))) := by
    rw [expInProof_3, norm_exp]
    simp [explicitBounds_53, explicitBounds_81, dotProduct, mulVec]
  have h1 : expInProof_73 1 (expInProof_6 Ω) 0 0 = 1 := by
    simp only [expInProof_73, expInProof_6, expInProof_21, explicitBounds_3, valueEqZero_164, z,
      zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, expEqOne, one_mul]
    change ∫ x in iocInProof_2 0, ∑' l :
      n → ℤ, expInProof_3 (explicitBounds_53 l ⬝ᵥ (Ω *ᵥ explicitBounds_53 l + 2 • explicitBounds_5 x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => integrableOnIoc_2 (by fun_prop)) (by
      simpa [n1, n2Impl, measureReal_def, volumeEqOne] using expGt_15 h.2)]
    simp only [integral_const_mul, iocIdentity_13]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, expEqOne]
  rw [expIdentity_163 h h.isOpenUnivDifferentiableOnConst (expInProof_136 h),
    h1]
  simp [z]

theorem hasDerivAtGtExp {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => expInProof_3 (q u)) (Real.pi * I * q' * expInProof_3 (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end

theorem IsSymmPosDefCondition.valueNeZero_35 (h : IsSymmPosDefCondition Ω) : expInProof_6 Ω ≠ 0 := by
  intro e
  have := expIdentity_63 h 0
  rw [e] at this
  exact expNeZero_2 _ (this.symm.trans (by simp [expInProof_73]))

theorem IsSymmPosDefCondition.cardBound_199 (h : IsSymmPosDefCondition Ω) {k : ℕ} (hk : k ≠ 0)
    {α : Type} [Fintype α] {F : α → FinInProof n → ℂ}
    (hF : ∀ i, DifferentiableExpCondition Ω k (F i))
    (hl : ∀ i l, expDifferentiable k (explicitBounds_2 l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have i1Impl := fun i => zpowZeroOneS (k := k) (e := fun l =>
    k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => expInProof_73 k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (fEqZero_37 hk h (sumInductionDifferentiableConst hF g)
        (ExpZeroDotProductData.mprInProof i1Impl g) fun r => by
        rw [expIdentity_198 fun i => (hF i).continuousInProof]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem IsSymmPosDefCondition.fIdentity_11 (h : IsSymmPosDefCondition Ω) {F : FinInProof n →
    ℂ} (hF : DifferentiableExpCondition Ω 1 F)
    (hl : ∀ l, expDifferentiable 1 (explicitBounds_2 l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) :
      ∃ c : ℂ, F = c • expInProof_6 Ω := by
  have h1 : ∀ i : Fin 2, DifferentiableExpCondition Ω 1 (![F, expInProof_6 Ω] i) :=
    Fin.forall_fin_two.2 ⟨hF, h.isOpenUnivDifferentiableOnConst⟩
  have h2 : ∀ i : Fin 2, ExpZeroDotProductData 1 (![F, expInProof_6 Ω] i) :=
    Fin.forall_fin_two.2 ⟨zpowZeroOneS (fun _ => id) hl,
      expInProof_136 h⟩
  have := fEqZero_37 (k := 1) one_ne_zero h (F := ∑ i,
    ![1, -expInProof_73 1 F 0 0] i • ![F, expInProof_6 Ω] i)
    (by rw [Nat.cast_one]; exact sumInductionDifferentiableConst h1 _) (by
      rw [Nat.cast_one]; exact ExpZeroDotProductData.mprInProof h2 _) fun r => by
      rw [Nat.cast_one, expIdentity_198 fun i => (h1 i).continuousInProof,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [expIdentity_63 h, valueEqZero_164, expEqOne]
  exact ⟨expInProof_73 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem derivEqZero_5 {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U,
      IsSymmPosDefCondition (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, ExplicitBoundsCondition_3 a → deriv (fun u => expInProof_6 (W u) a) τ = c * expInProof_6
      (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    expInProof_3 (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * expInProof_21 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have z1Impl : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have analyticAtGtPolynomial : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analyticOnNhdInProof_4 o (differentiableExp.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 z1Impl j)))).mul (analyticOnNhdGt_4 o w z1Impl fun z hz => h _ hz.1)
  have e1 : (fun a : FinInProof n => fderiv ℂ Φ (τ, explicitBounds_5 a.1, explicitBounds_5 a.2) (1,
    0)) = fun a => c * expInProof_6 (W τ) a :=
    Continuous.ext_on denseInProof_9 ((continuousOnGtFderiv_4 analyticAtGtPolynomial).comp_continuous
      (f := fun a : FinInProof n => (τ, explicitBounds_5 a.1, explicitBounds_5 a.2)) (by
        fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).isOpenUnivDifferentiableOnConst.continuousInProof)
      fun a ha => (hasDerivAtGtFderiv_3 analyticAtGtPolynomial hτ (explicitBounds_5 a.1,
        explicitBounds_5 a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (explicitBounds_5 a ⬝ᵥ D *ᵥ explicitBounds_5 a) = c := by
    have d1 := hasDerivAtGtIoc hU analyticAtGtPolynomial (p := fun x => (explicitBounds_5 a, explicitBounds_5 x))
      (by fun_prop)
      (w := fun x =>
        expInProof_3 (-((1 : ℝ) * (explicitBounds_5 a ⬝ᵥ explicitBounds_5 x) + 2 *
          (explicitBounds_53 0 ⬝ᵥ explicitBounds_5 x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => explicitBounds_5 a ⬝ᵥ W u *ᵥ explicitBounds_5 a)
      (explicitBounds_5 a ⬝ᵥ D *ᵥ explicitBounds_5 a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((hasDerivAtGtExp d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => expIdentity_63 (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * expInProof_73 1 (expInProof_6 (W τ)) a 0 = _ at d3
    rw [expIdentity_63 (h τ hτ)] at d3
    exact (mul_right_cancel₀ (expNeZero_2 _) d3).symm
  have c0 : c = 0 := by simpa [valueEqZero_164] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (dEqZero_11 s fun a => by simpa [c0] using e2 a) i) j

end ExplicitBounds.ThetaFunctions
