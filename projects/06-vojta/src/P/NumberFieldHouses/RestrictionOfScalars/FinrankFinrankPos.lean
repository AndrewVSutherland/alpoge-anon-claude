import P.AbcPolynomialMethod.AllDegreesAbc.SuccNormBound
import P.AbcPolynomialMethod.AllDegreesAbc.IsLtLeDef
import P.AbcPolynomialMethod.AllDegreesAbc.LogGramSchmidt
import P.AbcPolynomialMethod.AllDegreesAbc.ClogBound
import P.AbcPolynomialMethod.AllDegreesAbc.SumIdentity
import P.AbcPolynomialMethod.AllDegreesAbc.EuclideanMixedSpace

namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module InnerProductSpace
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem houseLeNorm (x : F) : house x ≤ ‖euclideanMixedSpace F 1 x‖ := by
  have h := normEqInfinitePlace_3 F 1 x
  unfold house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (euclideanMixedSpace F 1 x))).2 fun σ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h]
  simpa using Finset.single_le_sum (f := fun w : InfinitePlace F => (w x) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (InfinitePlace.mk σ))

private theorem normLeFinrank_2 (x : F) : ‖euclideanMixedSpace F 1 x‖ ≤ finrank ℚ F * house x := by
  have h := normEqInfinitePlace_3 F 1 x
  have hc : (Fintype.card (InfinitePlace F) : ℝ) ≤ finrank ℚ F := by
    rw [← Embeddings.card F ℂ]
    exact_mod_cast Fintype.card_le_of_surjective _ fun w : InfinitePlace F => ⟨w.embedding, w.mk_embedding⟩
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs : ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2 ≤ (finrank ℚ F * house x) ^ 2 := by
    calc ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2
        ≤ ∑ _w : InfinitePlace F, house x ^ 2 := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Pi.one_apply, div_one, ← w.norm_embedding_eq]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_embedding_le_house x _) 2
      _ = Fintype.card (InfinitePlace F) * house x ^ 2 := by simp
      _ ≤ (finrank ℚ F * house x) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hc.trans (le_self_pow₀ hd two_ne_zero)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity [house_nonneg x]) two_ne_zero).1 (h ▸ hs)

private theorem clogLeExp (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2)) ≤
      Real.exp (4 * (1 + Real.log d) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hc : (Nat.clog 2 d : ℝ) ≤ 1 + 2 * Real.log d := by
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · have h : ((2 : ℝ) ^ (Nat.clog 2 d).pred) < d := by exact_mod_cast Nat.pow_pred_clog_lt_self (by norm_num) h1
      have h' := Real.log_lt_log (by positivity) h
      rw [Real.log_pow] at h'
      have h2 := Real.log_two_gt_d9
      have h3 : (Nat.clog 2 d : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) + 1 := by
        exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : Nat.clog 2 d ≤ (Nat.clog 2 d).pred + 1)
      have h4 : (0 : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) := Nat.cast_nonneg _
      nlinarith
    · obtain rfl : d = 1 := by omega
      simp
  have hpowImpl : (d : ℝ) ^ Nat.clog 2 d = Real.exp (Nat.clog 2 d * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hd']
  rw [hpowImpl]
  nth_rewrite 1 [← Real.exp_log hd']
  nth_rewrite 2 [← Real.exp_log hd']
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hc hl]

theorem finrankFinrankPos_4 : NumberFieldCondition_13 := by
  intro F _ _
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := Module.finrank_pos
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let ψ : 𝓞 F →+ euclidean.mixedSpace F := (euclideanMixedSpace F 1).comp (algebraMap (𝓞 F) F).toAddMonoidHom
  have honeImpl : ∀ a : 𝓞 F, a ≠ 0 → 1 ≤ ‖ψ a‖ := fun a ha =>
    (one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe a) (by simpa using ha)).trans (houseLeNorm _)
  have hinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun a h => by
    by_contra ha
    have h1 := honeImpl a ha
    rw [h, norm_zero] at h1
    linarith
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin d :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (integralBasis F)).symm
  let v := (RingOfIntegers.basis F).reindex e
  have polynomialAeval_26 : (fun i => algebraMap (𝓞 F) F (v i)) = (integralBasis F).reindex e := by
    funext i
    simp [v, integralBasis_apply]
  have hvImpl : LinearIndependent ℝ (ψ ∘ v) :=
    linearIndependentGt F 1 (fun _ => one_ne_zero) _ (polynomialAeval_26 ▸ ((integralBasis F).reindex e).linearIndependent)
  obtain ⟨b, hb, hspanImpl, hLogLeZ_2⟩ := succNormBound _ d (ψ ∘ v) hvImpl
  have hrange : Submodule.span ℤ (Set.range b) ≤ LinearMap.range ψ.toIntLinearMap := by
    rw [hspanImpl, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  have hupImpl : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ d * Real.exp (cfInProof F) := by
    refine isLtLeDef _ d b _ hb hLogLeZ_2 fun y _ hy hSpanGtWithLp => ?_
    have hsub : Submodule.span ℤ (euclideanMixedSpace F 1 '' ((1 : FractionalIdeal (𝓞 F)⁰ F) : Set F)) ≤
        Submodule.span ℤ (Set.range b) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).1 hx
      rw [hspanImpl]
      change ψ a ∈ _
      rw [← v.sum_repr a, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_zsmul]
        exact zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := ⇑ψ ∘ ⇑v) i)) _
    have h := finrankLeNorm F 1 one_ne_zero 1 (fun _ => one_pos) y hy fun x hx => hSpanGtWithLp x (hsub hx)
    have hD : 0 < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, FractionalIdeal.absNorm_one, Rat.cast_one, one_mul] at h
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero hD.ne', Real.log_one, zero_sub,
      neg_mul, ← div_eq_mul_inv, ← cfInProof] at h
    have hs : 1 ≤ √(finrank ℚ F : ℝ) := Real.one_le_sqrt.2 hd1Impl
    have he := Real.exp_pos (-cfInProof F)
    calc (1 : ℝ) = Real.exp (cfInProof F) * Real.exp (-cfInProof F) := by rw [← Real.exp_add]; simp
      _ ≤ Real.exp (cfInProof F) * ‖y‖ := by gcongr; nlinarith
  have hΛ : 1 ≤ Real.exp (Real.log d * (1 + Real.log d / 2)) :=
    Real.one_le_exp (mul_nonneg (Real.log_nonneg hd1Impl) (by linarith [Real.log_nonneg hd1Impl]))
  have hlowImpl : ∀ k, 1 / Real.exp (Real.log d * (1 + Real.log d / 2)) ≤ ‖gramSchmidt ℝ b k‖ := by
    intro k
    have h0 := gramSchmidt_def'' ℝ b ⟨0, hd⟩
    rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero]
      at h0
    obtain ⟨a, ha⟩ := hrange (Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hb.ne_zero ⟨0, hd⟩ (by rw [← ha, map_zero])
    have h1 : 1 ≤ ‖gramSchmidt ℝ b ⟨0, hd⟩‖ := by
      rw [← h0, ← ha]
      exact honeImpl a ha0
    have h2 := logGramSchmidt _ d b hb hLogLeZ_2 ⟨0, hd⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_comm (‖gramSchmidt ℝ b k‖) (Real.exp (Real.log d * (1 + Real.log d / 2)))]
  obtain ⟨U, hU, mulLeAdd, hcoord⟩ := clogBound b (by positivity) hupImpl hlowImpl
  obtain ⟨ω, hω⟩ := sumIdentity_54 ψ hinj v b hb hspanImpl U hU
  have hS := clogLeExp d hd
  have hK : (0 : ℝ) ≤ (d : ℝ) ^ Nat.clog 2 d := by positivity
  refine ⟨ω, fun j => ?_, fun a i => ?_⟩
  · have h := (houseLeNorm _).trans ((le_of_eq (congrArg norm (hω j))).trans (mulLeAdd j))
    calc house (algebraMap (𝓞 F) F (ω j)) ≤ d * (d : ℝ) ^ Nat.clog 2 d * (d * Real.exp (cfInProof F)) := h
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d) * 1 * Real.exp (cfInProof F) := by ring
      _ ≤ (d * d * (d : ℝ) ^ Nat.clog 2 d) * Real.exp (Real.log d * (1 + Real.log d / 2)) *
            Real.exp (cfInProof F) := by gcongr
      _ ≤ expLog F * Real.exp (cfInProof F) := by gcongr; exact hS
  · have hsum : ∑ k, (ω.repr a k : ℝ) • ∑ j, (U k j : ℝ) • b j = ψ a := by
      conv_rhs => rw [← ω.sum_repr a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, hω k, Int.cast_smul_eq_zsmul]
    have h := hcoord (fun k => (ω.repr a k : ℝ)) i
    rw [hsum] at h
    have hn := normLeFinrank_2 (algebraMap (𝓞 F) F a)
    rw [← hSubEqD] at hn
    change ‖ψ a‖ ≤ _ at hn
    have hh := house_nonneg (algebraMap (𝓞 F) F a)
    calc |(ω.repr a i : ℝ)| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖ψ a‖ / (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := h
      _ ≤ d * (d : ℝ) ^ Nat.clog 2 d * (d * house (algebraMap (𝓞 F) F a)) /
            (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := by gcongr
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2))) *
            house (algebraMap (𝓞 F) F a) := by field_simp
      _ ≤ expLog F * house (algebraMap (𝓞 F) F a) := by gcongr; exact hS

end Arithmetic.AllDegreesForm
