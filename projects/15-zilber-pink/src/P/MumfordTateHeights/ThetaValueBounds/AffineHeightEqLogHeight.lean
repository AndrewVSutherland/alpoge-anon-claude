import P.MumfordTateHeights.ThetaFunctions.FinrankBound
import P.MumfordTateHeights.ThetaFunctions.Shift
import P.IntegralShimuraModels.HeckeFrobenius.IsAlgebraic
import P.SiegelThetaBounds.IntegralClosureBounds.IsIntegralElemSuccMul

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds.I
open NumberField OptimalSubvarieties.ThetaGaloisOrbits
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) (y : κ' → ℂ)

theorem leCiSupFiniteRangeLe (i) : ν (x i) ≤ dNotMemAdjoin ν x := Finset.le_sup (f := fun i => ν (x i)) (Finset.mem_univ i)
theorem logBound_23 {ν : ℂ →*₀ Γ} {x : κ → ℂ} {b} (h : ∀ i, ν (x i) ≤ b) : dNotMemAdjoin ν x ≤ b := Finset.sup_le fun i _ => h i
theorem existsMatrix_10 [Nonempty κ] : ∃ i, dNotMemAdjoin ν x = ν (x i) :=
  (Finset.exists_mem_eq_sup _ Finset.univ_nonempty _).imp fun _ h => h.2

theorem matrixInProof_260 [Nonempty κ] [Nonempty κ'] : dNotMemAdjoin ν (fun p : κ × κ' => x p.1 * y p.2) = dNotMemAdjoin ν x * dNotMemAdjoin ν y := by
  obtain ⟨i, hi⟩ := existsMatrix_10 ν x
  obtain ⟨j, hj⟩ := existsMatrix_10 ν y
  exact (logBound_23 fun p => (map_mul ν _ _).trans_le (mul_le_mul' (leCiSupFiniteRangeLe ν x _) (leCiSupFiniteRangeLe ν y _))).antisymm
    (by rw [hi, hj, ← map_mul]; exact leCiSupFiniteRangeLe ν (fun p : κ × κ' => x p.1 * y p.2) (i, j))

theorem powLeTotalDegree [Nonempty κ] (n : ℕ) : dNotMemAdjoin ν (x ^ n) = dNotMemAdjoin ν x ^ n := by
  obtain ⟨i, hi⟩ := existsMatrix_10 ν x
  exact (logBound_23 fun p => (map_pow ν _ _).trans_le (pow_le_pow_left' (leCiSupFiniteRangeLe ν x _) n)).antisymm
    (by rw [hi, ← map_pow]; exact leCiSupFiniteRangeLe ν (x ^ n) i)

theorem mulInvMulMulMulCommEq [Nonempty κ] (s : ℂ) : dNotMemAdjoin ν (s • x) = ν s * dNotMemAdjoin ν x := by
  obtain ⟨i, hi⟩ := existsMatrix_10 ν x
  exact (logBound_23 fun p => (map_mul ν _ _).trans_le (mul_le_mul' le_rfl (leCiSupFiniteRangeLe ν x _))).antisymm
    (by rw [hi, ← map_mul]; exact leCiSupFiniteRangeLe ν (s • x) i)

end

theorem valuationLeB {x : κ → ℂ} {y : κ' → ℂ} {e} (h : Le e x y) (O : ValuationSubring ℂ) {b}
    (hy : ∀ j, O.valuation (y j) ≤ b) (i) : O.valuation (x i) ≤ b := by
  have := h _ O.valuation.toMonoidWithZeroHom 1 ⟨le_rfl, fun a b => (O.valuation.map_add a b).trans_eq (one_mul _).symm⟩
  rw [one_pow, one_mul] at this
  exact ((leCiSupFiniteRangeLe _ x i).trans this).trans (logBound_23 hy)

theorem isIntegralTransAlgebraicClosure {x : κ → ℂ} {y : κ' → ℂ} {e} (h : Le e x y) (hy : IsAlgebraicSubringCondition y) : IsAlgebraicSubringCondition x := fun i =>
  (isIntegral_trans (A := algebraicClosure ℚ ℂ) _ ((SiegelModularVarieties.IntegralClosureBounds.isIntegralIffPolynomial (algebraMap (algebraicClosure ℚ ℂ) ℂ)).2 fun O hO =>
    (O.valuation_le_one_iff _).1 (valuationLeB h O (fun j => (O.valuation_le_one_iff _).2
      (hO ⟨_, mem_algebraicClosure_iff.2 (hy j)⟩)) i))).isAlgebraic

theorem detIdentity_2 {x : κ → ℂ} {y : κ' → ℂ} (hx : IsAlgebraicSubringCondition x) (hy : IsAlgebraicSubringCondition y) : ∃ (K : snocLast) (_ : NumberField K) (a : κ → K) (b : κ' → K),
    (x = fun i => (a i : ℂ)) ∧ y = fun i => (b i : ℂ) := by
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := Set.range (Sum.elim x y))
    (Set.forall_mem_range.2 (Sum.forall.2 ⟨fun i => (hx i).isIntegral, fun i => (hy i).isIntegral⟩))
  exact ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), ⟨⟩,
    fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩,
    fun i => ⟨y i, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩, rfl, rfl⟩

theorem primrecGtUnpair_2 {K : snocLast} [NumberField K] {a : κ → K} {x : κ → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (e : s • x = fun i => (a i : ℂ)) : a ≠ 0 ∧ polynomialMvPolynomial_31 x (Height.logHeight a / Module.finrank ℚ K) :=
  have : a ≠ 0 := fun h => smul_ne_zero s0 x0 (by rw [e, h]; rfl)
  ⟨this, K, ‹_›, a, s⁻¹, inv_ne_zero s0, this, fun i => (eq_inv_mul_iff_mul_eq₀ s0).2 (congrFun e i),
    (div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')).symm⟩

theorem finitePlaceGtHasFiniteMulSupport {K : Type} [Field K] [NumberField K] {a : κ → K} (h : a ≠ 0) :
    (fun v : FinitePlace K => ⨆ i, v (a i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : Nonempty κ := ⟨i⟩
  refine (Set.finite_iUnion fun j : {j // a j ≠ 0} => FinitePlace.hasFiniteMulSupport j.2).subset fun v hvImpl =>
    by_contra fun n => hvImpl ?_
  replace n : ∀ j, a j ≠ 0 → v (a j) = 1 := fun j h => by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨j, h⟩, m⟩)
  exact (ciSup_le fun j => (eq_or_ne (a j) 0).elim (fun h => by simp [h]) fun h => (n j h).le).antisymm
    (Finite.le_ciSup_of_le i (n i hi).ge)

theorem heightBound (c1 : ThetaFunctions.MvPolynomialAlgebraicNumbers) {K : snocLast} [NumberField K] {a : κ → K} {b : κ' → K} {e} (a0 : a ≠ 0) (b0Impl : b ≠ 0)
    (h : Le e (fun i => (a i : ℂ)) fun i => (b i : ℂ)) :
    Height.logHeight a ≤ Height.logHeight b + e * Module.finrank ℚ K := by
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 b0Impl
  have : Nonempty κ := (Function.ne_iff.1 a0).nonempty
  have : Nonempty κ' := ⟨j₀⟩
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _), Real.exp_add,
    Height.logHeight_eq_log_mulHeight, Real.exp_log (Height.mulHeight_pos _), mulHeight_eq a0, mulHeight_eq b0Impl,
    mul_comm (e : ℝ), Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, mul_right_comm,
    ← Finset.prod_mul_distrib]
  have p : ∀ v : InfinitePlace K, 0 ≤ ⨆ i, v (a i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  have p' : ∀ v : FinitePlace K, 0 ≤ ⨆ i, v (a i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  have := Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ => pow_nonneg (p v) v.mult)
    (g := fun v => (⨆ i, v (b i)) ^ v.mult * Real.exp e ^ v.mult) fun v _ => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (p v) (ciSup_le fun i => ?_) _
      obtain ⟨σ, hσ⟩ := ThetaFunctions.existsFiniteEmptyInclusion c1 K v.embedding.toRatAlgHom
      have k : ∀ z : K, (nnnormHom.comp σ.toRingHom.toMonoidWithZeroHom z : ℝ) = v z := fun z =>
        (congrArg norm (hσ z)).trans (v.norm_embedding_eq z)
      obtain ⟨j, e1⟩ := existsMatrix_10 (nnnormHom.comp σ.toRingHom.toMonoidWithZeroHom) fun i => (b i : ℂ)
      have := NNReal.coe_le_coe.2 ((leCiSupFiniteRangeLe _ _ i).trans (h _ (nnnormHom.comp σ.toRingHom.toMonoidWithZeroHom) 2 ⟨one_le_two,
        fun x y => ((congrArg nnnorm (map_add σ x y)).trans_le (nnnorm_add_le _ _)).trans
          ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)⟩))
      rw [e1, NNReal.coe_mul, k, k, mul_comm, NNReal.coe_pow, NNReal.coe_ofNat] at this
      refine this.trans (mul_le_mul (Finite.le_ciSup (fun i => v (b i)) j) ?_ (by positivity)
        (Real.iSup_nonneg fun i => apply_nonneg v _))
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
  refine mul_le_mul this (finprod_le_finprod₀ (finitePlaceGtHasFiniteMulSupport a0) p' (finitePlaceGtHasFiniteMulSupport b0Impl) fun v => ciSup_le fun i => ?_)
    (finprod_nonneg p') ((Finset.prod_nonneg fun v _ => pow_nonneg (p v) _).trans this)
  obtain ⟨O, hO⟩ := SiegelModularVarieties.hPowIdentity_8.comapEqW (algebraMap K ℂ)
    { carrier := {z | v z ≤ 1}
      mul_mem' := fun {x y} hx hy => (map_mul v x y).trans_le (mul_le_one₀ hx (apply_nonneg v _) hy)
      one_mem' := (map_one v).le
      add_mem' := fun {x y} hx hy => (v.add_le x y).trans (max_le hx hy)
      zero_mem' := (map_zero v).trans_le zero_le_one
      neg_mem' := fun {x} hx => (v.1.map_neg x).trans_le hx
      mem_or_inv_mem' := fun x => (le_total (v x) 1).imp_right fun h => (map_inv₀ v x).trans_le (inv_le_one_of_one_le₀ h) }
  obtain ⟨j, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => v (b j)) Finset.univ_nonempty
  have q := (v.1.pos hj).trans_le (hm j₀ (Finset.mem_univ _))
  have k : ∀ z : K, O.valuation z ≤ O.valuation (b j) ↔ v z ≤ v (b j) := fun z => by
    rw [← div_le_one₀ q, ← map_div₀, ← div_le_one₀ ((Valuation.pos_iff _).2
      (ZeroMemClass.coe_eq_zero.not.2 (v.1.pos_iff.1 q))), ← map_div₀, O.valuation_le_one_iff]
    exact SetLike.ext_iff.1 hO (z / b j)
  exact ((k _).1 (valuationLeB h O (fun l => (k _).2 (hm l (Finset.mem_univ _))) i)).trans
    (Finite.le_ciSup (fun i => v (b i)) j)

theorem affineHeightEqLogHeight (c1 : ThetaFunctions.MvPolynomialAlgebraicNumbers) (h0 : submoduleField) : PolynomialMonicCondition := by
  have q : ∀ {κ : Type} [Fintype κ] {v : κ → ℂ} {t}, polynomialMvPolynomial_31 v t → sInfAlg v = t := fun h => ((h0.1 _ _).1 _ h).1
  refine ⟨fun κ κ' _ _ x y e h => ⟨isIntegralTransAlgebraicClosure h, fun hy x0 => ?_⟩, fun κ _ x ⟨t, hx⟩ => ?_, fun κ κ' _ _ x y hx hy => ?_⟩
  · obtain ⟨y0Impl, s, s0, hs⟩ := xDistinct_2 hy
    have : Nonempty κ := (Function.ne_iff.1 x0).nonempty
    have : Nonempty κ' := (Function.ne_iff.1 y0Impl).nonempty
    replace h : Le e (s • x) (s • y) := fun Γ _ ν t p => by
      rw [mulInvMulMulMulCommEq, mulInvMulMulMulCommEq, mul_left_comm]
      exact mul_le_mul' le_rfl (h Γ ν t p)
    obtain ⟨K, _, a, b, e1, e2⟩ := detIdentity_2 (isIntegralTransAlgebraicClosure h hs) hs
    obtain ⟨a0, ha⟩ := primrecGtUnpair_2 s0 x0 e1
    obtain ⟨b0Impl, hb⟩ := primrecGtUnpair_2 s0 y0Impl e2
    have d : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨⟨_, ha⟩, ?_⟩
    rw [q ha, q hb, div_add' _ _ _ d.ne', div_le_div_iff_of_pos_right d]
    rw [e1, e2] at h
    exact heightBound c1 a0 b0Impl h
  · rw [q hx]
    obtain ⟨K, _, a, r, tendstoGtAtTop, a0, e, h⟩ := hx
    refine ⟨fun s s0 => (and_iff_left_of_imp q).2 ⟨K, ‹_›, a, s * r, mul_ne_zero s0 tendstoGtAtTop, a0, fun i => by
      rw [mul_assoc, ← e]; rfl, h⟩ |>.imp_left fun h => ⟨_, h⟩, fun n => (and_iff_left_of_imp q).2
        ⟨K, ‹_›, a ^ n, r ^ n, pow_ne_zero _ tendstoGtAtTop, Function.ne_iff.2 ((Function.ne_iff.1 a0).imp fun i => pow_ne_zero n),
          fun i => by rw [Pi.pow_apply, e, mul_pow]; rfl, by rw [Height.logHeight_pow, h, mul_assoc]⟩
            |>.imp_left fun h => ⟨_, h⟩⟩
  · obtain ⟨x0, s, s0, hs⟩ := xDistinct_2 hx
    obtain ⟨y0Impl, r, tendstoGtAtTop, hr⟩ := xDistinct_2 hy
    obtain ⟨K, _, a, b, e1, e2⟩ := detIdentity_2 hs hr
    obtain ⟨a0, ha⟩ := primrecGtUnpair_2 s0 x0 e1
    obtain ⟨b0Impl, hb⟩ := primrecGtUnpair_2 tendstoGtAtTop y0Impl e2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 y0Impl
    have := (primrecGtUnpair_2 (a := fun p : κ × κ' => a p.1 * b p.2) (x := fun p => x p.1 * y p.2) (mul_ne_zero s0 tendstoGtAtTop)
      (Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩) (funext fun p => (mul_mul_mul_comm _ _ _ _).trans
        (congrArg₂ _ (congrFun e1 p.1) (congrFun e2 p.2)))).2
    exact ⟨⟨_, this⟩, by rw [q this, q ha, q hb, Height.logHeight_fun_mul_eq a0 b0Impl, add_div]⟩

end OptimalSubvarieties.ThetaValueBounds.I
