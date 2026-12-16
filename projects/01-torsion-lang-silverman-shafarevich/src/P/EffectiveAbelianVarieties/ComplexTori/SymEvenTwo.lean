import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ExistsDotProduct
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SmulSndSmulFst
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.NormedField
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixGtEval
import P.EffectiveAbelianVarieties.ComplexUniformization.InjDiff
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialIsWeightedData

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting ThetaCharacteristics.K ChartsAndUniformization Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : snocLast} {e : AlgebraicNumbers →+* ℂ} {B : OverSpecGrpGaloisData M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AllData.Pt B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
namespace RingAutSumUpdateOfMemTheory

section
open MvPolynomial AddSubAssocZsmulOneTheory

theorem powNeZeroNeZero {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : ZmultiplesCarrier (Fin g) → k} (h : EvenSubmoduleCardZmultiplesData r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : ElimCondition r θ) : LawMvPolynomialIsWeightedData r (subIffIdeal (r ^ 2) e θ) := by
  have tendstoGtAtTop : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 tendstoGtAtTop
  have hValuationIdentity_15 : ∀ a (b : toLexInProof (Fin g) (r ^ 2)), subIffIdeal (r ^ 2) e θ a b = T e θ (r ^ 2 • a) (natDegreeEqEval b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have natDegreeBound : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have valuationSubringInProof_2 : ∀ b : toLexInProof (Fin g) (r ^ 2), -natDegreeEqEval (-b) - natDegreeEqEval b ∈ submoduleInProof_19 (Fin g) := fun b => by
    choose f hf using natDegreeBound
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact isIntegralIff_2.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => uNeMul_2 h (valuationSubringInProof_2 b)
  have nIdentity_3 : ∀ a (b : toLexInProof (Fin g) (r ^ 2)), T e θ (-(r ^ 2 • a)) (natDegreeEqEval b) =
      u (-b) * subIffIdeal (r ^ 2) e θ a (-b) := fun a b => by
    rw [hValuationIdentity_15, ← hu, neg_neg, ← negAddEvenEq h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have submoduleInProof_2 : ∀ B : ZmultiplesCarrier (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, b1Impl, b2Impl⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := isIntegralIff_2.1 (evalMemPow b1Impl)
    obtain ⟨i, h1, -⟩ := subIdentity_37 m0 hz
    obtain ⟨v, -, hvImpl⟩ := uNeMul_2 h h1
    have := hvImpl (r ^ 2 • a)
    rw [← hValuationIdentity_15, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (algebraMapNeZero_2 h _) b2Impl this
  · obtain ⟨b, b1Impl, b2Impl⟩ := hs (natDegreeEqEval i - natDegreeEqEval j + ∑ s, natDegreeEqEval (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → ZmultiplesCarrier (Fin g) := Function.update (fun _ => c) o (natDegreeEqEval i - natDegreeEqEval j + ∑ s, natDegreeEqEval (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using b2Impl
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := cardEqSum h tendstoGtAtTop h₀ cd
      (Sum.elim (fun _ => natDegreeEqEval j) (Sum.elim (fun _ => -natDegreeEqEval i) (Sum.elim γ fun s => -natDegreeEqEval (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact castNeZeroFieldSimpMem m0 j
        · exact smul_neg (r ^ 2) (natDegreeEqEval i) ▸ neg_mem (castNeZeroFieldSimpMem m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (castNeZeroFieldSimpMem m0 i) (castNeZeroFieldSimpMem m0 j))
              (sum_mem fun s _ => castNeZeroFieldSimpMem m0 _)) (evalMemPow b1Impl)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact evalMemPow c1
        · exact smul_neg (r ^ 2) (natDegreeEqEval (l s)) ▸ neg_mem (castNeZeroFieldSimpMem m0 _))
      (by
        convert add_mem b1Impl (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (natDegreeEqEval (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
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
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, negAddEvenEq h,
        Pi.zero_apply, minIdentity h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, nIdentity_3, ← hValuationIdentity_15] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

open SpanBoundArithmeticActionCondition

theorem intermediateFieldEqInlIdentity (m : ℕ) (a : ZmultiplesCarrier (Fin g)) :
    subIffIdeal m (fun t => ex t) (fun a => intermediateFieldInProof Ω (existsEncArr a)) a = inlIdentity m Ω (existsEncArr a) := by
  funext b
  simp only [subIffIdeal, ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero]
  congr 2
  · simp [subIsSymm, sym, natDegreeEqEval, mvPolynomialEqAeval, existsEncArr, dotProduct]
  · ext <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]

theorem addSubgroupIff_2 {a : V (Fin g)} : a ∈ addSubgroupInProof g ↔ ∃ l, a = weierstrassPIdentity l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, valueEqZero_40.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (addIdentity_8 l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [weierstrassPIdentity]⟩

theorem inj (h : subringMvPolynomial Ω) {a a' : V (Fin g)} {c : ℂ} (k : inlIdentity 4 Ω a = c • inlIdentity 4 Ω a') :
    ∃ l, a = a' + weierstrassPIdentity l := by
  have k₁ : ∀ x, algebraicIndependentEqZero 1 ((4 : ℝ)⁻¹ • weierstrassPIdentity x) (intermediateFieldInProof Ω) ((4 : ℝ) • a) =
      c * algebraicIndependentEqZero 1 ((4 : ℝ)⁻¹ • weierstrassPIdentity x) (intermediateFieldInProof Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := polynomialIdentity (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show SpanBoundArithmeticActionCondition.up (0 : toLexInProof (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := symIdentity_6 1 (mvPolynomialEqAeval r) (weierstrassPIdentity l) (intermediateFieldInProof Ω)
    rw [h.intermediateFieldIdentity_2, symEq_3, show mvPolynomialEqAeval r + weierstrassPIdentity l = (4 : ℝ)⁻¹ • weierstrassPIdentity x by
      rw [hl, addIdentity_8, symEq, smul_add, Int.cast_natCast, wittVectorIdentity]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have e3Impl : algebraicIndependentEqZero 1 (mvPolynomialEqAeval r) (intermediateFieldInProof Ω) ((4 : ℝ) • a) = c * algebraicIndependentEqZero 1 (mvPolynomialEqAeval r) (intermediateFieldInProof Ω) ((4 : ℝ) • a') := congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (valueNeZero _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, e3Impl, mul_left_comm]
  have k₂ : ∀ x a i, inlIdentity 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • weierstrassPIdentity x) i =
      ex (sym (mvPolynomialEqAeval i) ((4 : ℝ)⁻¹ • weierstrassPIdentity x) : ℝ) * ex (-sym (weierstrassPIdentity x) a : ℝ) *
        algebraicIndependentEqZero 1 ((4 : ℝ)⁻¹ • weierstrassPIdentity (x + (2 : ℤ) • SpanBoundArithmeticActionCondition.up i)) (intermediateFieldInProof Ω) ((4 : ℝ) • a) := fun x a i => by
    rw [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, algebraicIndependentEqZero, wittVectorIdentity, addIdentity_8, symEq, ← mul_assoc, ← addEqMul, ← addEqMul]
    congr 2
    · simp only [smul_add, smul_smul, symIdentity_8, symIdentity_7, symIdentity, symIdentity_3]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, ex (sym (weierstrassPIdentity x) a : ℝ) • inlIdentity 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • weierstrassPIdentity x) =
      (c * ex (sym (weierstrassPIdentity x) a' : ℝ)) • inlIdentity 2 Ω ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • weierstrassPIdentity x) := fun x => by
    have z : ∀ t : ℝ, ex t * ex (-t : ℝ) = 1 := fun t => by rw [← addEqMul]; simp [oneIdentity]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (ex (sym (mvPolynomialEqAeval i) ((4 : ℝ)⁻¹ • weierstrassPIdentity x) : ℝ) * c *
      algebraicIndependentEqZero 1 ((4 : ℝ)⁻¹ • weierstrassPIdentity (x + (2 : ℤ) • SpanBoundArithmeticActionCondition.up i)) (intermediateFieldInProof Ω) ((4 : ℝ) • a')) *
        (z (sym (weierstrassPIdentity x) a) - z (sym (weierstrassPIdentity x) a'))
  obtain ⟨l, hl⟩ := h.injectiveInlIdentity ((eq_inv_smul_iff₀ (valueNeZero _)).2 (k₃ 0) |>.trans (smul_smul _ _ _))
  rw [valueEqZero_40, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • weierstrassPIdentity l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, ex (sym (weierstrassPIdentity x) a' : ℝ) * ex (8 * sym a' (weierstrassPIdentity l) : ℝ) *
      ex (sym (weierstrassPIdentity x) (weierstrassPIdentity l) : ℝ) = c * ex (sym (weierstrassPIdentity x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.inlIdentityEqSym even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.valueNeZero_10 even_two two_ne_zero _) this)
    simp only [← addEqMul, symIdentity_8, symIdentity_7, symIdentity, symIdentity_3]
    congr 1
    push_cast
    ring
  have hCBound_3 : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [valueEqZero_40, show ∀ y : V (Fin g), sym 0 y = 0 by simp [sym], Complex.ofReal_zero, oneIdentity,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (ex _), mul_eq_left₀ (mul_ne_zero (valueNeZero _) (valueNeZero _))] at e1
    obtain ⟨z, hz⟩ := rEqK (r := sym (weierstrassPIdentity x) (weierstrassPIdentity l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [symEqSub, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => hCBound_3 (0, -Pi.single i 1)
  choose q hq using fun i => hCBound_3 (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [weierstrassPIdentity, hp, hq]

end RingAutSumUpdateOfMemTheory

open RingAutSumUpdateOfMemTheory

theorem inlIdentity_11 (h : subringMvPolynomial Ω) : LawMvPolynomialIsWeightedData 2 (inlIdentity 4 Ω) := by
  refine ⟨h.valueNeZero_10 (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ := (powNeZeroNeZero (intermediateFieldGt_2 h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.valueNeZero_10 even_two two_ne_zero (existsEncArr ((2 : ℚ)⁻¹ • a)))
    rw [← intermediateFieldEqInlIdentity, subIffIdeal, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => inlIdentity 4 Ω a b := fun b =>
    (h.differentiableAtGtTop.algebraicIndependentEqZero h _).continuousInProof.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (denseIsRat.prod denseIsRat).induction (P := fun x : V _ × V _ =>
    MvPolynomial.eval (Sum.elim (inlIdentity 4 Ω x.1) (inlIdentity 4 Ω x.2)) P =
      inlIdentity 4 Ω (x.1 + x.2) i * inlIdentity 4 Ω (x.1 - x.2) i' * ∏ t, inlIdentity 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 hx
    obtain ⟨y, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 hy
    have := p2 x y
    simp only [intermediateFieldEqInlIdentity] at this
    rwa [show existsEncArr (x + y) = existsEncArr x + existsEncArr y by ext <;> simp [existsEncArr],
      show existsEncArr (x - y) = existsEncArr x - existsEncArr y by ext <;> simp [existsEncArr]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem addSubgroupIff_3 (h : subringMvPolynomial Ω) : ∃ Λ, (∀ a, mapsToIdentity Ω a ∈ Λ ↔ a ∈ addSubgroupInProof g) ∧
    NormedAddCommGroupNormedSpaceAddData (RingHom.id ℂ) Λ (periodPair 4 Ω) := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨K, k1Impl, k2Impl⟩ := isCompactEqAdd (n := Fin g)
  have differentiableOnGtEval : ∀ m, Differentiable ℂ (periodPair m Ω) := fun m => differentiableOn_univ.1
    (analyticOnNhdGt (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (addSubgroupInProof g).map (P : V (Fin g) →+ Fin g → ℂ) ↔ a ∈ addSubgroupInProof g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : V (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, differentiableOnGtEval 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, k1Impl.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, inlIdentityIdentity_7 h]
    exact smul_ne_zero (inv_ne_zero (valueNeZero_7 _)) (h.valueNeZero_10 (by decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, addSubgroupIff_2, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := inj h (a := a) (a' := b) (by
        rw [h.inlIdentityEqPow, k, inlIdentityIdentity_7 h, smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, inlIdentityIdentity_7 h, h.inlIdentityEqSym (by decide), h.inlIdentityEqPow, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : toLexInProof (Fin g) 2 → toLexInProof (Fin g) 4 := fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, mvPolynomialEqAeval (D b) = mvPolynomialEqAeval b := fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, periodPair 2 Ω ((2 : ℂ) • z) = fun b => periodPair 4 Ω z (D b) := fun z => funext fun b => by
      simp only [periodPair, e1, smul_smul]
      norm_num
    have d1 := ((differentiableOnGtEval 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (differentiableOnGtEval 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => periodPair 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.tEqZero (z := (2 : ℂ) • z) (t := (2 : ℂ) • t) (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := k2Impl a
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← map_sub, mem, add_sub_cancel_left]; exact addSubgroupIff_2.2 ⟨l, rfl⟩⟩

end ComplexTori.T
