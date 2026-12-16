import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SubringMembership

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix GaloisIsCommMonObjOfIsProperOfTheory ThetaConstants.K

def castLEInProof_3 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def castLEInProof_2 (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def rangeSum_2 (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i => f i * s ^ i).sum

def RangeSumCondition (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * castLEInProof_3 N g B i
  let u' := fun i => M / N * castLEInProof_2 N g B i
  let l := castLEInProof_3 (N * M) g L
  let l' := castLEInProof_2 (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i => u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (rangeSum_2 (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

theorem rangeIdentity_66 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i := Finset.sum_range f

theorem symmApplyApplyEq (b : toLexInProof (Fin g) s) (i : Fin g) :
    castLEInProof_3 s g (finProdFinEquivFinFunctionFinEquiv b) i = b.1 i ∧ castLEInProof_2 s g (finProdFinEquivFinFunctionFinEquiv b) i = b.2 i :=
  ⟨congrArg (fun c : toLexInProof (Fin g) s => (c.1 i : ℕ)) ((ixImpl g s).symm_apply_apply b),
    congrArg (fun c : toLexInProof (Fin g) s => (c.2 i : ℕ)) ((ixImpl g s).symm_apply_apply b)⟩

theorem rangeSumIdentity {f f' : ℕ → ℕ} (b : toLexInProof (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧ f' i = b.2 i) :
    rangeSum_2 s g f f' = finProdFinEquivFinFunctionFinEquiv b := by
  simp [rangeSum_2, rangeIdentity_66, finProdFinEquivFinFunctionFinEquiv, finFunctionFinEquiv_apply, h]

theorem powIffValuationIdentity [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) {W : ℕ → ℕ → ℂ}
    (polyInProof : ∀ r : toLexInProof (Fin g) M, intermediateFieldInProof_3 M Ω r = W (rangeSum_2 (N * M) g (castLEInProof_3 M g (finProdFinEquivFinFunctionFinEquiv r))
      (castLEInProof_2 M g (finProdFinEquivFinFunctionFinEquiv r))) 0) (l : toLexInProof (Fin g) (N * M)) (b : toLexInProof (Fin g) N) :
    RangeSumCondition g N M (ex (1 / M ^ 2)) W (finProdFinEquivFinFunctionFinEquiv l) (finProdFinEquivFinFunctionFinEquiv b) ↔
      valuationIdentity_4 N Ω (nNeValuation M (up l)) b = W (finProdFinEquivFinFunctionFinEquiv l) (finProdFinEquivFinFunctionFinEquiv b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : toLexInProof (Fin g) M := (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have mvPolynomialEqEval (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) : (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M + (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by exact_mod_cast Nat.mod_add_div _ M
    rw [mvPolynomialEqEval, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : nNeValuation M (up l) + mvPolynomialEqAeval b = mvPolynomialEqAeval r + weierstrassPIdentity q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : ex t ^ n = ex (n * t) := by rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]
  have col := polyInProof r
  simp only [rangeSum_2, rangeIdentity_66, symmApplyApplyEq] at col
  simp only [RangeSumCondition, rangeSum_2, rangeIdentity_66, symmApplyApplyEq, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (valueNeZero_7 _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (valueNeZero_7 _)), valuationIdentityEqIntermediate h, algebraicIndependentEqZero, e, addEqSym_2 h, ← mulEqPow, ← addEqMul, ← mul_assoc,
    ← addEqMul, mul_right_comm, power, power, ← addEqMul, intermediateFieldInProof_3]
  congr 2
  simp only [sym, dotProduct, mvPolynomialEqAeval, mvPolynomialEqEval, nNeValuation, weierstrassPIdentity, up, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem isPrimitiveRootIffAlgebraicNumbers [NeZero M] {ζ : AlgebraicNumbers} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : AlgebraicNumbers →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem nDvdRangeSum : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → AlgebraicNumbers) (y : ℕ → AlgebraicNumbers),
    M ≠ 0 → 8 ∣ N → N ∣ M →
    (∀ j < M ^ g * M ^ g, y j = W (rangeSum_2 (N * M) g (castLEInProof_3 M g j) (castLEInProof_2 M g j)) 0) →
    (AlgebraicNumbersValuationIdentity (g := g) (N := N) (M := M) (s := N * M) (fun l b => W (finProdFinEquivFinFunctionFinEquiv l) (finProdFinEquivFinFunctionFinEquiv b)) ↔
      ∃ ζ, IsPrimitiveRoot ζ (2 * M ^ 2) ∧ ((polynomialInProof_3 fun b => y (ixImpl g M b) ≠ 0) ∧
        MvPolynomialTotalDegreeCondition_2 ζ (D (g + M)) (T (g + M)) fun b => y (ixImpl g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, RangeSumCondition g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := subringMembership_13
  obtain ⟨A, hA, -, distBound_76⟩ := frameInProof.sumEqZero_8
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y M₀ h8Impl hM hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : toLexInProof (Fin g) M) : intermediateFieldInProof Ω (ChartsAndUniformization.existsEncArr (ChartsAndUniformization.natDegreeEqEval c)) = intermediateFieldInProof_3 M Ω c :=
    congrArg _ (by ext <;> simp [mvPolynomialEqAeval, ChartsAndUniformization.existsEncArr, ChartsAndUniformization.natDegreeEqEval])
  have rule {e : AlgebraicNumbers →+* ℂ} {κ ζ} (infinitePlaceInProof : κ ≠ 0) (L B) :
      RangeSumCondition g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ RangeSumCondition g N M ζ W L B := by
    simp only [RangeSumCondition]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' infinitePlaceInProof, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨e, Ω, κ, h, infinitePlaceInProof, w⟩ => ?_, fun ⟨ζ, p, ⟨mulIdentity_5, aevalNeEval⟩, w⟩ => ?_⟩
  · obtain ⟨ε, hε⟩ := algebraicNumbersIdentity_2 e
    have z : e (ε (1 / M ^ 2)) = ex (1 / M ^ 2) := (hε _).trans (by simp)
    have col (r : toLexInProof (Fin g) M) : intermediateFieldInProof_3 M Ω r = κ * e (W (rangeSum_2 (N * M) g (castLEInProof_3 M g (finProdFinEquivFinFunctionFinEquiv r))
        (castLEInProof_2 M g (finProdFinEquivFinFunctionFinEquiv r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [valuationIdentityEqIntermediate h, algebraicIndependentEqZero, show mvPolynomialEqAeval (0 : toLexInProof (Fin g) N) = 0 by ext <;> simp [mvPolynomialEqAeval], ← rangeSumIdentity (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (symmApplyApplyEq r),
        ← rangeSumIdentity (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (intermediateFieldInProof Ω) (wittVectorIdentity r)).trans (.trans (b := intermediateFieldInProof Ω (nNeValuation M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, rangeSum_2, ex] using this
    have v (r : toLexInProof (Fin g) M) : intermediateFieldInProof Ω (ChartsAndUniformization.existsEncArr (ChartsAndUniformization.natDegreeEqEval r)) = κ * e (y (ixImpl g M r)) := by
      rw [val, hy _ (ixImpl g M r).2]
      exact col r
    refine ⟨_, isPrimitiveRootIffAlgebraicNumbers.2 ⟨e, z⟩, ⟨fun b => (frameInProof.polynomialNeZero_3 (h8Impl.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := distBound_76 g M l (.trans (by decide) (h8Impl.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, ThetaConstants.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [frameInProof.normedFieldEqNorm, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => infinitePlaceInProof))
    · obtain ⟨l, hl⟩ := (ixImpl g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (ixImpl g N).surjective ⟨B, hB⟩
      obtain rfl : finProdFinEquivFinFunctionFinEquiv l = L := congrArg Fin.val hl
      obtain rfl : finProdFinEquivFinFunctionFinEquiv b = B := congrArg Fin.val hb
      exact (rule infinitePlaceInProof _ _).1 (z ▸ (powIffValuationIdentity hM h col l b).2 (w l b))
  obtain ⟨e, z⟩ := isPrimitiveRootIffAlgebraicNumbers.1 p
  obtain ⟨κ, Ω, infinitePlaceInProof, h, v⟩ := null g M AlgebraicNumbers e ζ z (h8Impl.trans hM) M₀ _ mulIdentity_5 fun l le x hx => aevalNeEval l le x fun P _ => hx P le_top
  exact ⟨e, Ω, κ, h, infinitePlaceInProof, fun l b => (powIffValuationIdentity (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (ixImpl g M r).2)))) l b).1 (z ▸ (rule infinitePlaceInProof _ _).2 (w _ (ixImpl g _ l).2 _ (ixImpl g _ b).2))⟩

end ExplicitAbelianVarieties
