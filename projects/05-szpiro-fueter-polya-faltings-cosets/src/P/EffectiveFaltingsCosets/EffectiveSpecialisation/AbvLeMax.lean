module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.EffectiveForm
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AbvLeMax2
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity2
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AevalMvPowerSeriesTheory
open NumberField MvPolynomial Arithmetic.V.EffectiveForm GeneratedCotangent GeneratedCotangent.AevalMvPowerSeriesTheory

variable {k : Type} [Field k] {r : ℕ} {carrierInProof_17 : Type} {ρ : carrierInProof_17 → MvPolynomial (Fin (r + 1)) k}

theorem aevalIdentity_193 {F : Type} [Field F] [Algebra k F] (ω : LogForms ρ)
    (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (hzo : z o = 1) (ho : ω.Λ o = ∅) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : Arithmetic.AmpleCotangent.Tangent ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) *
        ((y l - z l / z b * y b) / z b) := by
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => (hy.2 i).1
  have hWittVectorEqSubtype : z o ≠ 0 := by rw [hzo]; exact one_ne_zero
  have hint : Interior ω.Λ z := ⟨o, ho, hWittVectorEqSubtype⟩
  have hglue := ω.glue F z y hy hint a o b hWittVectorEqSubtype hzb
  have hradImpl := ω.radial F z hz hint a b hzb
  simp only [logValue, ho, Finset.notMem_empty, if_false, mul_one, hzo, one_pow, div_one] at hglue
  rw [logValue, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hzb)] at hradImpl
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) *
        ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) *
          ∑ l, aeval z (ω.c a b l) * (if l ∈ ω.Λ b then z b / z l else 1) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).mvPolynomialIdentity_19]
    ring
  rw [hglue, hR, hradImpl, mul_zero, sub_zero, inv_pow, pow_succ]
  field_simp

private lemma abvLeM {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma abvIdentity {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have hq1Impl : q = -1 := by linear_combination h0
      simp [hq1Impl] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma inlInrEqBif {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (z : Fin (r + 1) → F) (b l : Fin (r + 1)) (β : Bool) :
    inlInr_38 T x z (inrInProof_16 T b l β) = bif β then 1 + z l / z b else z l / z b := by
  cases β <;> rfl

private lemma inlInrEqPointSubmodule {ι F : Type} [DecidableEq ι] [Field F] (T : Finset ι)
    (v : T → ι → F) (pointSubmodule : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (s : T) (b l : Fin (r + 1))
    (β : Bool) :
    inlInr_49 T v pointSubmodule z s (inrInProof_16 T b l β) = (v s (pointSubmodule l) - z l / z b * v s (pointSubmodule b)) / z b := by
  cases β <;> rfl

theorem abvLeMax {g : ℕ} [NumberField k] {θ : k} [Fintype carrierInProof_17] (ω : LogForms ρ)
    (hD : LogCotangent.IntermediateFieldAdjoinCondition_2 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) (hzo : z o = 1) (ho : ω.Λ o = ∅) (hz : ∀ i, aeval z (ρ i) = 0)
    {ι : Type} [DecidableEq ι] (T : Finset ι) (x : ι → F) (pointSubmodule : Fin (r + 1) → ι)
    (v : T → ι → F) (hvT : ∀ s, Arithmetic.AmpleCotangent.Tangent ρ z (fun l => v s (pointSubmodule l)))
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g)
    (hI₀ : matrixAeval_2 ω.mvPolynomialInProof_64 z o v pointSubmodule ν I₀ ≠ 0) (abv : AbsoluteValue F ℝ) :
    ∃ J : T → T ⊕ CorollariesGeneratedCotangentCarrier ι T r, matrixDet_3 (inlInr_38 T x z) (inlInr_49 T v pointSubmodule z) J ≠ 0 ∧
      (∀ t, inlInr_38 T x z (J t) ≠ 0) ∧ (IsNonarchimedean abv → (∃ t, abv (inlInr_38 T x z (J t)) ≠ 1) →
        ∀ o', ω.Λ o' = ∅ → ∃ j, abv (z o') < abv (z j)) ∧
      ∀ I : Fin n → Fin ω.g,
        abv (matrixAeval_2 ω.mvPolynomialInProof_64 z o v pointSubmodule ν I) ≤
            ((r + 1) * 2 ^ (g + 1) * max 1 (abv (algebraMap k F θ)) ^ g) ^ n *
              abv (matrixDet_3 (inlInr_38 T x z) (inlInr_49 T v pointSubmodule z) J) ∧
          (IsNonarchimedean abv → abv (matrixAeval_2 ω.mvPolynomialInProof_64 z o v pointSubmodule ν I) ≤
            max 1 (abv (algebraMap k F θ)) ^ (g * n) *
              abv (matrixDet_3 (inlInr_38 T x z) (inlInr_49 T v pointSubmodule z) J)) := by
  classical
  set R := max 1 (abv (algebraMap k F θ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0Impl : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨b, hb, hArithmeticFunctionBound⟩ : ∃ b, (∀ l, abv (z l) ≤ abv (z b)) ∧
      (ω.Λ b ≠ ∅ → ∀ o', ω.Λ o' = ∅ → ∃ j, abv (z o') < abv (z j)) := by
    by_cases h : ∃ b, ω.Λ b = ∅ ∧ ∀ l, abv (z l) ≤ abv (z b)
    · obtain ⟨b, hb0Impl, hb⟩ := h
      exact ⟨b, hb, fun h' => (h' hb0Impl).elim⟩
    · obtain ⟨b, -, hb⟩ :=
        Finset.exists_max_image Finset.univ (fun l => abv (z l)) Finset.univ_nonempty
      refine ⟨b, fun l => hb l (Finset.mem_univ l), fun _ o' ho' => ?_⟩
      by_contra hc
      push_neg at hc
      exact h ⟨o', ho', hc⟩
  have hAbvEqMemUniv : 1 ≤ abv (z b) := by simpa [hzo] using hb o
  have hzb : z b ≠ 0 := abv.pos_iff.mp (one_pos.trans_le hAbvEqMemUniv)
  have hint : Interior ω.Λ z := ⟨o, ho, by rw [hzo]; exact one_ne_zero⟩
  have hq (l) : abv (z l / z b) ≤ 1 := by
    rw [map_div₀, div_le_one (one_pos.trans_le hAbvEqMemUniv)]
    exact hb l
  have hchoice (l) : ∃ β : Bool, (bif β then 1 + z l / z b else z l / z b) ≠ 0 ∧
      abv (bif β then 1 + z l / z b else z l / z b) ≤ 2 ∧
      (l ∉ ω.Λ b → IsNonarchimedean abv → abv (bif β then 1 + z l / z b else z l / z b) = 1) ∧
      (l ∈ ω.Λ b → β = false) := by
    by_cases hl : l ∈ ω.Λ b
    · refine ⟨false, ?_, ?_, fun h => (h hl).elim, fun _ => rfl⟩
      · simp only [Bool.cond_false]
        exact div_ne_zero (ω.unit F z hz hint b hzb l hl) hzb
      · simp only [Bool.cond_false]
        linarith [hq l]
    · obtain ⟨β, h1, h2, h3⟩ := abvIdentity abv (hq l)
      exact ⟨β, h1, h2, fun _ => h3, fun h => (hl h).elim⟩
  choose β hβ using hchoice
  obtain ⟨U, hU⟩ : ∃ U : Fin (r + 1) → T ⊕ CorollariesGeneratedCotangentCarrier ι T r, ∀ l, U l = inrInProof_16 T b l (β l) :=
    ⟨_, fun _ => rfl⟩
  have hInlInrEqBif (l) : inlInr_38 T x z (U l) = bif β l then 1 + z l / z b else z l / z b := by
    rw [hU, inlInrEqBif]
  have hUne (l) : inlInr_38 T x z (U l) ≠ 0 := by
    rw [hInlInrEqBif]
    exact (hβ l).1
  obtain ⟨frame, hframe⟩ : ∃ frame : (Fin n → Fin (r + 1)) → T → T ⊕ CorollariesGeneratedCotangentCarrier ι T r,
      ∀ J t, frame J t = U (J (ν.symm t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨jac, hjacImpl⟩ : ∃ jac : (Fin n → Fin (r + 1)) → F,
      ∀ J, jac J = matrixDet_3 (inlInr_38 T x z) (inlInr_49 T v pointSubmodule z) (frame J) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨coef, hcoefImpl⟩ : ∃ coef : Fin ω.g → Fin (r + 1) → F, ∀ a l, coef a l =
      aeval (fun j => z j / z b) (ω.c a b l) * (if l ∈ ω.Λ b then 1 else inlInr_38 T x z (U l)) :=
    ⟨_, fun _ _ => rfl⟩
  have hHfDim (I) : matrixAeval_2 ω.mvPolynomialInProof_64 z o v pointSubmodule ν I =
      ∑ J : Fin n → Fin (r + 1), (∏ i, coef (I i) (J i)) * jac J := by
    obtain ⟨coeffIdentity_2, hCardEqBy_8⟩ : ∃ coeffIdentity_2 : Fin (r + 1) → Fin n → F,
        ∀ l s, coeffIdentity_2 l s = inlInr_49 T v pointSubmodule z (ν s) (U l) / inlInr_38 T x z (U l) :=
      ⟨_, fun _ _ => rfl⟩
    have hentry : (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (pointSubmodule l)) =
        Matrix.of fun i s => ∑ l, coef (I i) l * coeffIdentity_2 l s := by
      ext i s
      simp only [Matrix.of_apply]
      rw [aevalIdentity_193 ω z o b hzo ho hzb (fun l => v (ν s) (pointSubmodule l)) (hvT (ν s)) (I i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hNeInProof := hUne l
      rw [hcoefImpl, hCardEqBy_8, hU l, inlInrEqPointSubmodule, ← hU l]
      by_cases hl : l ∈ ω.Λ b
      · have hzlImpl : z l ≠ 0 := ω.unit F z hz hint b hzb l hl
        rw [if_pos hl, if_pos hl, hInlInrEqBif l, (hβ l).2.2.2 hl]
        simp only [Bool.cond_false]
        field_simp
      · rw [if_neg hl, if_neg hl]
        field_simp
    unfold matrixAeval_2
    rw [show (ω.mvPolynomialInProof_64.c) = ω.c from rfl, hentry, matrixGtDet]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [hjacImpl, matrixDet_3, ← Matrix.det_submatrix_equiv_self ν.symm, ← Matrix.det_transpose]
    congr 1
    ext s t
    simp [hCardEqBy_8, hframe]
  have hAbvLePow (a l) : abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ 2 ^ g * R ^ g ∧
      (IsNonarchimedean abv → abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ R ^ g) := by
    obtain ⟨p, hp, hspImpl⟩ := hD.mvPolynomialInProof_64.arithmeticIdentity a b l
    have hy (i : Option (Fin (r + 1))) :
        abv ((fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) i) ≤
          R := by
      rcases i with _ | j
      · exact le_max_right _ _
      · exact (hq j).trans hR1
    have he : aeval (fun j => z j / z b) (ω.c a b l) =
        aeval (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b))
          p := by
      rw [show ω.c a b l = ω.mvPolynomialInProof_64.c a b l from rfl, ← hspImpl, aevalIdentity_48 θ p
        (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) rfl]
      rfl
    rw [he]
    exact ⟨mvPolynomialLeSupport_2 abv hp _ hR1 hy,
      fun hna => mvPolynomialLeMax abv hna hp _ hR1 hy⟩
  have hAbvLePow_2 (a l) : abv (coef a l) ≤ 2 ^ (g + 1) * R ^ g ∧
      (IsNonarchimedean abv → abv (coef a l) ≤ R ^ g) := by
    have hc := hAbvLePow a l
    have hMulBound_24 : 0 ≤ 2 ^ g * R ^ g := by positivity
    rw [hcoefImpl, map_mul]
    by_cases hl : l ∈ ω.Λ b
    · rw [if_pos hl, map_one, mul_one]
      refine ⟨hc.1.trans ?_, hc.2⟩
      rw [pow_succ]
      nlinarith
    · rw [if_neg hl]
      have hu := hβ l
      rw [← hInlInrEqBif] at hu
      refine ⟨?_, fun hna => ?_⟩
      · calc _ ≤ 2 ^ g * R ^ g * 2 :=
              mul_le_mul hc.1 hu.2.1 (abv.nonneg _) hMulBound_24
          _ = _ := by ring
      · rw [hu.2.2.1 hl hna, mul_one]
        exact hc.2 hna
  obtain ⟨hHJmax, -, hJmaxImpl⟩ :=
    Finset.exists_max_image Finset.univ (fun J => abv (jac J)) Finset.univ_nonempty
  have hbound (I : Fin n → Fin ω.g) :
      abv (matrixAeval_2 ω.mvPolynomialInProof_64 z o v pointSubmodule ν I) ≤
          ((r + 1) * 2 ^ (g + 1) * R ^ g) ^ n * abv (jac hHJmax) ∧
        (IsNonarchimedean abv →
          abv (matrixAeval_2 ω.mvPolynomialInProof_64 z o v pointSubmodule ν I) ≤ R ^ (g * n) * abv (jac hHJmax)) := by
    rw [hHfDim]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ J : Fin n → Fin (r + 1), abv ((∏ i, coef (I i) (J i)) * jac J) :=
            abv.sum_le _ _
        _ ≤ ∑ _J : Fin n → Fin (r + 1), (2 ^ (g + 1) * R ^ g) ^ n * abv (jac hHJmax) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [map_mul, map_prod]
          refine mul_le_mul ?_ (hJmaxImpl J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
          calc _ ≤ ∏ _i : Fin n, 2 ^ (g + 1) * R ^ g :=
                Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (hAbvLePow_2 _ _).1)
            _ = _ := by simp
        _ = ((r + 1 : ℕ) : ℝ) ^ n * (2 ^ (g + 1) * R ^ g) ^ n * abv (jac hHJmax) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
        _ = _ := by
          rw [← mul_pow]
          congr 2
          push_cast
          ring
    · refine abvLeM hna _ _ (by positivity) fun J _ => ?_
      rw [map_mul, map_prod, pow_mul]
      refine mul_le_mul ?_ (hJmaxImpl J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
      calc _ ≤ ∏ _i : Fin n, R ^ g :=
            Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (hAbvLePow_2 _ _).2 hna)
        _ = _ := by simp
  refine ⟨frame hHJmax, fun h0 => ?_, fun t => ?_, fun hna ⟨t, ht⟩ o' ho' => ?_, fun I => ?_⟩
  · have h1 := (hbound I₀).1
    rw [hjacImpl, h0, map_zero, mul_zero] at h1
    exact hI₀ (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  · rw [hframe]
    exact hUne _
  · by_cases hb0Impl : ω.Λ b = ∅
    · refine (ht ?_).elim
      rw [hframe, hInlInrEqBif]
      exact (hβ _).2.2.1 (by rw [hb0Impl]; exact Finset.notMem_empty _) hna
    · exact hArithmeticFunctionBound hb0Impl o' ho'
  · rw [← hjacImpl]
    exact hbound I

end Corollaries.LogCotangent.AevalMvPowerSeriesTheory
