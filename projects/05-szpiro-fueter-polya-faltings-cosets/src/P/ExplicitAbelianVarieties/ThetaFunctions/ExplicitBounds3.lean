import P.ExplicitAbelianVarieties.ThetaFunctions.SuccNsmulFinsumMul
import P.ExplicitAbelianVarieties.ThetaFunctions.Chart
import P.ExplicitAbelianVarieties.ThetaFunctions.ExplicitBounds2
import P.ExplicitAbelianVarieties.ThetaFunctions.CastRingHomToAddMonoidHom

section
open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.TorusAlgebraization ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.RingAutContinuousTheory

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {B : IrredInlCondition M}
    {w : B.X ⟶ B.X}
  {j : FinInProof (Fin g) →+ AdditiveOverSpecCarrier_2 B (e.comp (algebraMap M algebraicClosureInProof))} {σ : RingAut ℂ}
section
section
open MvPolynomial

theorem powNeZeroNeZero_2 {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : ExplicitBoundsCarrier (Fin g) →
    k} (h : EvenSubmoduleCardAddSubgroupData r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : SubmoduleCondition_25 r θ) :
      LawMvPolynomialIsWeightedData_2 r (explicitBounds_24 (r ^ 2) e θ) := by
  have tendstoGtAtTop : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 tendstoGtAtTop
  have hValuationIdentity_15 : ∀ a (b : FactorialCarrier (Fin g) (r ^ 2)), explicitBounds_24 (r ^ 2) e θ a b = explicitBounds_56 e θ
    (r ^ 2 • a) (explicitBounds_9 b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have natDegreeBound : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have valuationSubringInProof_2 : ∀ b : FactorialCarrier (Fin g) (r ^ 2),
    -explicitBounds_9 (-b) - explicitBounds_9 b ∈ submoduleInProof_55 (Fin g) := fun b => by
    choose f hf using natDegreeBound
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact submoduleIff_20.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => uNeMul h (valuationSubringInProof_2 b)
  have nIdentity_3 : ∀ a (b : FactorialCarrier (Fin g) (r ^ 2)),
    explicitBounds_56 e θ (-(r ^ 2 • a)) (explicitBounds_9 b) =
      u (-b) * explicitBounds_24 (r ^ 2) e θ a (-b) := fun a b => by
    rw [hValuationIdentity_15, ← hu, neg_neg, ← negAddEvenEq_2 h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have submoduleInProof_2 : ∀ B : ExplicitBoundsCarrier (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, b1Impl, b2Impl⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := submoduleIff_20.1 (powMemSubmodule_9 b1Impl)
    obtain ⟨i, h1, -⟩ := submoduleIdentity_77 m0 hz
    obtain ⟨v, -, hvImpl⟩ := uNeMul h h1
    have := hvImpl (r ^ 2 • a)
    rw [← hValuationIdentity_15, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (valueNeZero_154 h _) b2Impl this
  · obtain ⟨b, b1Impl, b2Impl⟩ :=
      hs (explicitBounds_9 i - explicitBounds_9 j + ∑ s, explicitBounds_9 (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → ExplicitBoundsCarrier (Fin g) :=
      Function.update (fun _ => c) o (explicitBounds_9 i - explicitBounds_9 j + ∑ s,
      explicitBounds_9 (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using b2Impl
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := prodEqSum_19 h tendstoGtAtTop h₀ cd
      (Sum.elim (fun _ => explicitBounds_9 j) (Sum.elim (fun _ =>
        -explicitBounds_9 i) (Sum.elim γ fun s => -explicitBounds_9 (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact submoduleMembership_13 m0 j
        · exact smul_neg (r ^ 2) (explicitBounds_9 i) ▸ neg_mem
            (submoduleMembership_13 m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (submoduleMembership_13 m0 i)
              (submoduleMembership_13 m0 j))
              (sum_mem fun s _ => submoduleMembership_13 m0 _))
                (powMemSubmodule_9 b1Impl)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact powMemSubmodule_9 c1
        · exact smul_neg (r ^ 2) (explicitBounds_9 (l s)) ▸ neg_mem
            (submoduleMembership_13 m0 _))
      (by
        convert add_mem b1Impl (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (explicitBounds_9 (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, submoduleInProof_2]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique,
        negAddEvenEq_2 h,
        Pi.zero_apply, mapZeroOneIdentityEq h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, nIdentity_3, ← hValuationIdentity_15] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

theorem expEqSubalgebraOpens (m : ℕ) (a : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_24 m (fun t => expInProof_3 t) (fun a =>
      expInProof_6 Ω (explicitBounds_6 a)) a = subalgebraOpens_2 m Ω (explicitBounds_6 a) := by
  funext b
  simp only [explicitBounds_24, subalgebraOpens_2, expDifferentiable]
  congr 2
  · simp [explicitBounds_7, explicitBounds, explicitBounds_9, explicitBounds_4, explicitBounds_6,
      dotProduct]
  · ext <;> simp [explicitBounds_6, explicitBounds_9, explicitBounds_4]

theorem addSubgroupIff_9 {a : FinInProof (Fin g)} :
    a ∈ addSubgroupInProof_14 g ↔ ∃ l, a = explicitBounds_2 l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, valueEqZero_64.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (addIdentity_14 l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [explicitBounds_2]⟩

private theorem aEqAdd_7 (h : IsSymmPosDefCondition Ω)
    {a a' : FinInProof (Fin g)} {c : ℂ} (k : subalgebraOpens_2 4 Ω a = c • subalgebraOpens_2 4 Ω a') :
    ∃ l, a = a' + explicitBounds_2 l := by
  have k₁ : ∀ x, expDifferentiable 1 ((4 : ℝ)⁻¹ • explicitBounds_2 x) (expInProof_6 Ω) ((4 : ℝ) • a) =
      c * expDifferentiable 1 ((4 : ℝ)⁻¹ • explicitBounds_2 x) (expInProof_6 Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := valuationIntegerIdentity_2 (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show valuationInteger (0 : FactorialCarrier (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := expIdentity_14 1 (explicitBounds_4 r) (explicitBounds_2 l) (expInProof_6 Ω)
    rw [h.expDifferentiableEqPow, expDifferentiableIdentity,
      show explicitBounds_4 r + explicitBounds_2 l = (4 : ℝ)⁻¹ • explicitBounds_2 x by
      rw [hl, addIdentity_14, explicitBoundsEq, smul_add, Int.cast_natCast,
        valuationIntegerIdentity]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have e3Impl : expDifferentiable 1 (explicitBounds_4 r) (expInProof_6 Ω)
      ((4 : ℝ) • a) = c * expDifferentiable 1 (explicitBounds_4 r) (expInProof_6 Ω) ((4 : ℝ) • a') :=
      congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (expNeZero _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, e3Impl, mul_left_comm]
  have k₂ : ∀ x a i, subalgebraOpens_2 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • explicitBounds_2 x) i =
      expInProof_3 (explicitBounds (explicitBounds_4 i) ((4 : ℝ)⁻¹ • explicitBounds_2 x) : ℝ) * expInProof_3
        (-explicitBounds (explicitBounds_2 x) a : ℝ) *
        expDifferentiable 1 ((4 : ℝ)⁻¹ • explicitBounds_2 (x + (2 : ℤ) • valuationInteger i)) (expInProof_6 Ω)
          ((4 : ℝ) • a) := fun x a i => by
    rw [subalgebraOpens_2, expDifferentiable, expDifferentiable, valuationIntegerIdentity,
      addIdentity_14, explicitBoundsEq, ← mul_assoc, ← expIdentity_4, ← expIdentity_4]
    congr 2
    · simp only [smul_add, smul_smul, explicitBoundsIdentity_3, explicitBoundsIdentity_5,
        explicitBoundsIdentity, explicitBoundsIdentity_2]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, expInProof_3 (explicitBounds (explicitBounds_2 x) a : ℝ) • subalgebraOpens_2 2 Ω
    ((2 : ℝ) • a + (8 : ℝ)⁻¹ • explicitBounds_2 x) =
      (c * expInProof_3 (explicitBounds (explicitBounds_2 x) a' : ℝ)) • subalgebraOpens_2 2 Ω
        ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • explicitBounds_2 x) := fun x => by
    have z : ∀ t : ℝ, expInProof_3 t * expInProof_3 (-t : ℝ) = 1 :=
      fun t => by rw [← expIdentity_4]; simp [expEqOne]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (expInProof_3 (explicitBounds (explicitBounds_4 i)
      ((4 : ℝ)⁻¹ • explicitBounds_2 x) : ℝ) * c *
      expDifferentiable 1 ((4 : ℝ)⁻¹ • explicitBounds_2 (x + (2 : ℤ) • valuationInteger i)) (expInProof_6 Ω)
        ((4 : ℝ) • a')) *
        (z (explicitBounds (explicitBounds_2 x) a) - z (explicitBounds (explicitBounds_2 x) a'))
  obtain ⟨l, hl⟩ :=
    h.aEqAdd_2 ((eq_inv_smul_iff₀ (expNeZero _)).2 (k₃ 0) |>.trans
    (smul_smul _ _ _))
  rw [valueEqZero_64, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • explicitBounds_2 l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, expInProof_3 (explicitBounds (explicitBounds_2 x) a' : ℝ) * expInProof_3 (8 * explicitBounds a'
    (explicitBounds_2 l) : ℝ) *
      expInProof_3 (explicitBounds (explicitBounds_2 x) (explicitBounds_2 l) : ℝ) = c * expInProof_3
        (explicitBounds (explicitBounds_2 x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.subalgebraOpensEqExp_2 even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.subalgebraOpensNeZero even_two two_ne_zero _) this)
    simp only [← expIdentity_4, explicitBoundsIdentity_3, explicitBoundsIdentity_5,
      explicitBoundsIdentity, explicitBoundsIdentity_2]
    congr 1
    push_cast
    ring
  have hCBound_3 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [valueEqZero_64, show ∀ y : FinInProof (Fin g), explicitBounds 0 y = 0 by
      simp [explicitBounds], Complex.ofReal_zero, expEqOne,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (expInProof_3 _),
      mul_eq_left₀ (mul_ne_zero (expNeZero _) (expNeZero _))] at e1
    obtain ⟨z, hz⟩ :=
      rEqK_2 (r := explicitBounds (explicitBounds_2 x)
      (explicitBounds_2 l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [subIdentity_5, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => hCBound_3 (0, -Pi.single i 1)
  choose q hq using fun i => hCBound_3 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [explicitBounds_2, hp, hq]

end

theorem subalgebraOpens_15 (h : IsSymmPosDefCondition Ω) :
    LawMvPolynomialIsWeightedData_2 2 (subalgebraOpens_2 4 Ω) := by
  refine ⟨h.subalgebraOpensNeZero (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ :=
    (powNeZeroNeZero_2 (expGt_2 h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.subalgebraOpensNeZero even_two two_ne_zero (explicitBounds_6 ((2 : ℚ)⁻¹ • a)))
    rw [← expEqSubalgebraOpens, explicitBounds_24, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat,
      smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, submoduleMembership_13 two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => subalgebraOpens_2 4 Ω a b := fun b =>
    (h.isOpenUnivDifferentiableOnConst.expDifferentiable h _).continuousInProof.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (denseInProof_9.prod denseInProof_9).induction
    (P := fun x : FinInProof _ × FinInProof _ =>
    MvPolynomial.eval (Sum.elim (subalgebraOpens_2 4 Ω x.1) (subalgebraOpens_2 4 Ω x.2)) P =
      subalgebraOpens_2 4 Ω (x.1 + x.2) i * subalgebraOpens_2 4 Ω (x.1 - x.2) i' * ∏ t,
        subalgebraOpens_2 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := xIdentity_11 hx
    obtain ⟨y, rfl⟩ := xIdentity_11 hy
    have := p2 x y
    simp only [expEqSubalgebraOpens] at this
    rwa [show explicitBounds_6 (x + y) = explicitBounds_6 x + explicitBounds_6 y by ext <;> simp [explicitBounds_6],
      show explicitBounds_6 (x - y) = explicitBounds_6 x - explicitBounds_6 y by
        ext <;> simp [explicitBounds_6]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem addSubgroupIff_6 (h : IsSymmPosDefCondition Ω) :
    ∃ Λ, (∀ a, explicitBounds_3 Ω a ∈ Λ ↔ a ∈ addSubgroupInProof_14 g) ∧
    NormedAddCommGroupNormedSpaceAddData_2 (RingHom.id ℂ) Λ (expInProof_24 4 Ω) := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  obtain ⟨K, k1Impl, k2Impl⟩ := isCompactEqAdd_3 (n := Fin g)
  have differentiableOnGtEval : ∀ m, Differentiable ℂ (expInProof_24 m Ω) := fun m => differentiableOn_univ.1
    (analyticOnNhdGt_3 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (addSubgroupInProof_14 g).map (P : FinInProof (Fin g) →+ Fin g → ℂ) ↔
    a ∈ addSubgroupInProof_14 g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : FinInProof (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, differentiableOnGtEval 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, k1Impl.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, expIdentity_99 h]
    exact smul_ne_zero (inv_ne_zero (expNeZero _)) (h.subalgebraOpensNeZero (by
      decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, addSubgroupIff_9, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := aEqAdd_7 h (a := a) (a' := b) (by
        rw [h.subalgebraOpensEqExp, k, expIdentity_99 h,
          smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, expIdentity_99 h,
        h.subalgebraOpensEqExp_2   (by
          decide), h.subalgebraOpensEqExp, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : FactorialCarrier (Fin g) 2 → FactorialCarrier (Fin g) 4 :=
      fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, explicitBounds_4 (D b) = explicitBounds_4 b :=
      fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, expInProof_24 2 Ω ((2 : ℂ) • z) = fun b =>
      expInProof_24 4 Ω z (D b) := fun z => funext fun b => by
      simp only [expInProof_24, e1, smul_smul]
      norm_num
    have d1 := ((differentiableOnGtEval 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul
      (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (differentiableOnGtEval 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => expInProof_24 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.tEqZero_2 (z := (2 : ℂ) • z) (t := (2 : ℂ) • t)
      (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := k2Impl a
    exact ⟨_, ⟨x, hx, rfl⟩, by
      rw [← map_sub, mem, add_sub_cancel_left]; exact addSubgroupIff_9.2 ⟨l, rfl⟩⟩

end ExplicitBounds.RingAutContinuousTheory

end

section
open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.RingAutContinuousTheory

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {B : IrredInlCondition M}
    {w : B.X ⟶ B.X}
  {j : FinInProof (Fin g) →+ AdditiveOverSpecCarrier_2 B (e.comp (algebraMap M algebraicClosureInProof))} {σ : RingAut ℂ}

theorem explicitBounds_71 {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : ExplicitBoundsCarrier (Fin g) → k} (h : EvenSubmoduleCardAddSubgroupData r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : SubmoduleCondition_25 r θ) :
      LawMvPolynomialIsWeightedData_2 r (explicitBounds_24 (r ^ 2) E θ) := powNeZeroNeZero_2 h hr h₀ hs

end ExplicitBounds.RingAutContinuousTheory

end
