module
public import P.EffectiveHeightBounds.FormHeights.AlgebraMap3
public import P.EffectiveHeightBounds.FormHeights.ConsFinrank
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth6

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField Polynomial

def arithmeticRoth_76 (d : ℕ) : ℕ := d * (2 * 6 ^ d + 1) ^ (d + 1) + 1

def arithmeticRoth_27 (d : ℕ) : ℕ := 2 * d * arithmeticRoth_76 d

variable {K : Type} [Field K] [NumberField K]

private theorem isIntegralInProof_45 (γ : K)
    (h : ∀ v : FinitePlace K, v γ ≤ 1) : IsIntegral ℤ γ := by
  have hvImpl : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), v.valuation K γ ≤ 1 := by
    intro v
    have h1 := h (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h1
    have h2 : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K γ) ≤ 1 := by exact_mod_cast h1
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp h2
  obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K γ hvImpl
  rw [← hy, ← RingOfIntegers.coe_eq_algebraMap]
  exact RingOfIntegers.isIntegral_coe y

private theorem finiteNormCons_6 (v : FinitePlace K) (γ : K) :
    v γ ≤ finiteNorm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  unfold finiteNorm
  exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp)

private theorem finiteNormCons_8 (v : FinitePlace K) (γ : K) :
    finiteNorm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤ relativeLogHeight (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
  classical
  have hs := finitePlaceFiniteNorm_3 (F := K) ![γ]
  have hfin : finiteNorm v (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ≤
      ∏ᶠ u : FinitePlace K, finiteNorm u (Fin.cons 1 ![γ] : Fin (1 + 1) → K) := by
    rw [finprod_eq_prod_of_mulSupport_toFinset_subset _ hs (Finset.subset_insert v hs.toFinset),
      ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self v _)]
    exact le_mul_of_one_le_right (zero_le_one.trans (finiteNormCons v ![γ]))
      (Finset.one_le_prod₀ fun u _ => finiteNormCons u ![γ])
  have hinf : 1 ≤ ∏ w : InfinitePlace K, infiniteNorm w (Fin.cons 1 ![γ] : Fin (1 + 1) → K) ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infiniteNormCons w ![γ])
  unfold relativeLogHeight
  exact hfin.trans (le_mul_of_one_le_left
    (zero_le_one.trans ((finiteNormCons v ![γ]).trans hfin)) hinf)

private def piFinsetIcc_12 (d C : ℕ) : Finset ℤ[X] :=
  (Fintype.piFinset fun _ : Fin (d + 1) => Finset.Icc (-(C : ℤ)) C).image
    fun c => ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)

private theorem cardLePow_78 (d C : ℕ) :
    (piFinsetIcc_12 d C).card ≤ (2 * C + 1) ^ (d + 1) := by
  unfold piFinsetIcc_12
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private theorem natDegreeLeD_14 {d C : ℕ} {p : ℤ[X]} (hp : p ∈ piFinsetIcc_12 d C) :
    p.natDegree ≤ d := by
  unfold piFinsetIcc_12 at hp
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hp
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans ?_
  exact Nat.lt_succ_iff.mp i.isLt

private theorem pMembership_24 {d C : ℕ} (p : ℤ[X]) (hdegImpl : p.natDegree ≤ d)
    (hc : ∀ i, |p.coeff i| ≤ C) : p ∈ piFinsetIcc_12 d C := by
  unfold piFinsetIcc_12
  refine Finset.mem_image.mpr ⟨fun i => p.coeff i, ?_, ?_⟩
  · simp only [Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun i => abs_le.mp (hc i)
  · rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i)) (d + 1)]
    exact (p.as_sum_range' (d + 1) (Nat.lt_succ_of_le hdegImpl)).symm

open scoped Classical in
private def biUnionAlgebraMap (K : Type) [Field K] (d C : ℕ) : Finset K :=
  (piFinsetIcc_12 d C).biUnion fun p => (p.map (algebraMap ℤ K)).roots.toFinset

private theorem cardLePow_80 (d C : ℕ) :
    (biUnionAlgebraMap K d C).card ≤ (2 * C + 1) ^ (d + 1) * d := by
  classical
  unfold biUnionAlgebraMap
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ d fun p hp => ?_).trans ?_)
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (natDegreeLeD_14 hp)))
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (cardLePow_78 d C)

private theorem xMemFinrank {x : K} (hx : IsIntegral ℤ x) (hφ : ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 3) :
    x ∈ biUnionAlgebraMap K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K) := by
  classical
  have hminImpl := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hx
  refine Finset.mem_biUnion.mpr ⟨minpoly ℤ x, pMembership_24 _ ?_ ?_, ?_⟩
  · rw [← (minpoly.monic hx).natDegree_map (algebraMap ℤ ℚ), ← hminImpl]
    exact minpoly.natDegree_le x
  · intro i
    have hb := Embeddings.coeff_bdd_of_norm_le (A := ℂ) hφ i
    rw [hminImpl, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at hb
    have h3 : max (3 : ℝ) 1 = 3 := by norm_num
    rw [h3] at hb
    have hch : (((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℕ) : ℝ) ≤
        2 ^ Module.finrank ℚ K := by
      exact_mod_cast Nat.choose_le_two_pow _ _
    have hr : |((minpoly ℤ x).coeff i : ℝ)| ≤ ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by
      calc |((minpoly ℤ x).coeff i : ℝ)|
          ≤ 3 ^ Module.finrank ℚ K * ((Module.finrank ℚ K).choose (Module.finrank ℚ K / 2) : ℝ) :=
            hb
        _ ≤ 3 ^ Module.finrank ℚ K * 2 ^ Module.finrank ℚ K := by gcongr
        _ = ((6 ^ Module.finrank ℚ K : ℕ) : ℝ) := by push_cast; rw [← mul_pow]; norm_num
    rw [← Int.cast_abs] at hr
    exact_mod_cast hr
  · rw [Multiset.mem_toFinset]
    refine (mem_roots ((minpoly.monic hx).map (algebraMap ℤ K)).ne_zero).mpr ?_
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval ℤ x

private theorem powEqOne_30 {γ : K} (h0 : γ ≠ 0) {a b : ℕ} (hab : a < b)
    (h : γ ^ a = γ ^ b) : γ ^ (b - a) = 1 := by
  have h1 : γ ^ a * γ ^ (b - a) = γ ^ a * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hab.le, mul_one, h]
  exact mul_left_cancel₀ (pow_ne_zero _ h0) h1

theorem finrankCastPos_3 : NumberFieldFinrankCondition_65 arithmeticRoth_27 := by
  classical
  intro K _ _ d hd γ hValueNonneg_24 oneLeExpExp
  subst hd
  have hDPos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have listHeightLog : 0 ≤ formHeight ![γ] := formHeightNonneg _
  have hE : (Module.finrank ℚ K : ℝ) * formHeight ![γ] =
      Real.log (relativeLogHeight (Fin.cons 1 ![γ] : Fin (1 + 1) → K)) := by
    unfold formHeight affineHeight
    rw [mul_div_cancel₀ _ hDPos.ne']
  have hN1 : (1 : ℝ) ≤ (arithmeticRoth_76 (Module.finrank ℚ K) : ℝ) := by
    unfold arithmeticRoth_76; exact_mod_cast Nat.le_add_left 1 _
  have hC : (arithmeticRoth_27 (Module.finrank ℚ K) : ℝ) * formHeight ![γ] =
      2 * ((arithmeticRoth_76 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight ![γ])) := by
    unfold arithmeticRoth_27; push_cast; ring
  by_cases hint : ∀ v : FinitePlace K, v γ ≤ 1
  ·
    have hIsLtIdentity := isIntegralInProof_45 γ hint
    by_contra hlt
    push_neg at hlt
    have hFinrankEqMulNonneg_3 : 0 ≤ (Module.finrank ℚ K : ℝ) * formHeight ![γ] := mul_nonneg hDPos.le listHeightLog
    have finsuppSingle_53 : (arithmeticRoth_76 (Module.finrank ℚ K) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight ![γ])
        ≤ 1 := by
      have := mul_nonneg (zero_le_one.trans hN1) hFinrankEqMulNonneg_3
      linarith
    have hpowImpl : ∀ k : Fin (arithmeticRoth_76 (Module.finrank ℚ K)), ∀ φ : K →+* ℂ,
        ‖φ (γ ^ ((k : ℕ) + 1))‖ ≤ 3 := by
      intro k φ
      have h1 := consFinrank K φ γ
      have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (arithmeticRoth_76 (Module.finrank ℚ K) : ℝ) := by
        exact_mod_cast k.isLt
      rw [map_pow, norm_pow]
      calc ‖φ γ‖ ^ ((k : ℕ) + 1)
          ≤ Real.exp ((Module.finrank ℚ K : ℝ) * formHeight ![γ]) ^ ((k : ℕ) + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans h1) _
        _ = Real.exp ((((k : ℕ) + 1 : ℕ) : ℝ) * ((Module.finrank ℚ K : ℝ) * formHeight ![γ])) := by
            rw [← Real.exp_nat_mul] <;> congr 1 <;> push_cast <;> ring
        _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hk hFinrankEqMulNonneg_3).trans finsuppSingle_53)
        _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hinj : Function.Injective
        fun k : Fin (arithmeticRoth_76 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1) := by
      intro a b hab
      simp only at hab
      by_contra hNeInProof
      have hne' : (a : ℕ) ≠ b := fun h => hNeInProof (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hab' | hab'
      · exact oneLeExpExp _ (by omega) (powEqOne_30 hValueNonneg_24 (by omega) hab)
      · exact oneLeExpExp _ (by omega) (powEqOne_30 hValueNonneg_24 (by omega) hab.symm)
    have hcard : arithmeticRoth_76 (Module.finrank ℚ K) ≤
        (biUnionAlgebraMap K (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)).card := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ)
        (fun k : Fin (arithmeticRoth_76 (Module.finrank ℚ K)) => γ ^ ((k : ℕ) + 1))
        (fun k _ => xMemFinrank (hIsLtIdentity.pow _) (hpowImpl k)) hinj.injOn
      simpa using this
    have hle := cardLePow_80 (K := K) (Module.finrank ℚ K) (6 ^ Module.finrank ℚ K)
    unfold arithmeticRoth_76 at hcard
    rw [Nat.mul_comm] at hle
    omega
  ·
    push_neg at hint
    obtain ⟨v, hvImpl⟩ := hint
    have h2 : (2 : ℝ) ≤ v γ := by
      rw [← FinitePlace.norm_embedding_eq v γ] at hvImpl ⊢
      exact FinitePlace.two_le_norm_of_one_lt_norm K _ hvImpl
    have hR : (2 : ℝ) ≤ relativeLogHeight (Fin.cons 1 ![γ] : Fin (1 + 1) → K) :=
      h2.trans ((finiteNormCons_6 v γ).trans (finiteNormCons_8 v γ))
    have differentiableOnEqExp : Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * formHeight ![γ] := by
      rw [hE]
      exact Real.log_le_log (by norm_num) hR
    have hFinrankEqMulNonneg_3 : 0 ≤ (Module.finrank ℚ K : ℝ) * formHeight ![γ] := mul_nonneg hDPos.le listHeightLog
    have hm := mul_le_mul_of_nonneg_right hN1 hFinrankEqMulNonneg_3
    rw [hC]
    linarith [Real.log_two_gt_d9]

end Arithmetic.Roth.Subspace
