module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
import P.DiophantineApplications.FunctionSizeBounds.FactorialLeMulIdentity
import P.DiophantineApplications.FunctionSizeBounds.ReflectReverse

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData
open Corollaries.Curves.InvertibleNatDegreeMulLeTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

set_option maxHeartbeats 1600000 in
private theorem submoduleIdentity_47 {P : F[X][X]} {t y : K} {e g : ℕ} {H : ℝ} {ι : Type} [Fintype ι]
    {f : ι → K} (hM : IsModel P t y) (hSubringGtMvPolynomial : P.Monic) (boundedDegree_141 : DegreeLe P g)
    (coeffInProof_61 : height P ≤ H) (hι : Fintype.card ι ≤ g)
    (hw : IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e))
    (hinf : ∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]),
      q.eval 0 ≠ 0 ∧
      aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j)
    (hf : ∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ InlCondition F t y g H (f i))
    (hspanImpl : ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
      x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i)
    (d : ℕ) :
    ∃ s : Finset K, s.card ≤ g * (d + (g * g + (g + 1) ^ 2) + 1) + g ∧
      (∀ b ∈ s, b ∈ submoduleInProof_58 F t d ∧
        InlCondition F t y (d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g)
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
            (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) +
              (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
                ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
                  (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) *
            (1 + H)) b) ∧
      ∀ x ∈ submoduleInProof_58 F t d, x ∈ Submodule.span F (s : Set K) := by
  classical
  set SubmoduleNontrivialCondition := g * g + (g + 1) ^ 2 with hDN
  set mulIdentity := g * (d + SubmoduleNontrivialCondition + 1) + g with hMulIdentityEqSqrt
  set C0 : ℝ := 4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) with hC0Impl
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => valueNonneg_2 _) coeffInProof_61
  set n := P.natDegree with hn
  have hn0Impl : 0 < n := hM.natDegree_pos
  have hng : n ≤ g := boundedDegree_141.1
  have hAlgebraicNumbersDivisibility : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0 := hM.root
  have hHahnSeriesIdentity : (1 : ℝ) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) := one_le_pow₀ (by linarith)
  have hGerm : ((g : ℝ) + 2) ^ (g + 1) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) :=
    pow_le_pow_right₀ (by linarith) (by nlinarith)
  have hEntry_2 : 0 ≤ C0 := by positivity
  choose A B hB0 hAevalEqMulLeMulRight hAevalEqMulLeMulRight_2 hByIdentity_48 hHH_2 hAB using fun i => (hf i).2
  choose Q R entryInProof idealAbsNorm_16 hDegreeLeMul hByIdentity_312 using fun i => qEqNatDegree hSubringGtMvPolynomial boundedDegree_141 coeffInProof_61 (hAevalEqMulLeMulRight i) (hByIdentity_48 i) hH hH
  set Bc : F[X] := ∏ i, B i with hBc
  have hValueNonneg_82 : Bc ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hB0 i
  obtain ⟨hUniv_6, hUniv_7⟩ := infinitePlaceEqFinrank_3 Finset.univ B hH hAevalEqMulLeMulRight_2 hHH_2
  have hNatDegreeEqMulLeMulRight : Bc.natDegree ≤ g * g := hUniv_6.trans (Nat.mul_le_mul_right _ hι)
  have hCoeffEqBy_25 : ∀ m, ht (Bc.coeff m) ≤ C0 * (1 + H) := by
    intro m
    refine (hUniv_7 m).trans ?_
    have : ((g : ℝ) + 2) ^ (Finset.univ.card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
      pow_le_pow_right₀ (by linarith) (by simpa using Nat.succ_le_succ hι)
    have h4 : (1 : ℝ) ≤ 4 * ((g : ℝ) + 2) ^ 2 := by
      have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
          mul_le_mul_of_nonneg_right (this.trans hGerm) (by linarith)
      _ = 1 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) := by ring
      _ ≤ 4 * ((g : ℝ) + 2) ^ 2 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [hC0Impl]; ring
  set EffectiveFormInjectiveCondition : ι → F[X] := fun i => ∏ k ∈ Finset.univ.erase i, B k with isOpenInProof_33
  have hsplit : ∀ i, Bc = B i * EffectiveFormInjectiveCondition i := fun i =>
    (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)).symm
  set coeffInProof_69 : ι → Fin n → F[X] := fun i j => EffectiveFormInjectiveCondition i * (R i).coeff j with coeffInProof_71
  have hBf : ∀ i, aeval t Bc * f i = ∑ j : Fin n, aeval t (coeffInProof_69 i j) * y ^ (j : ℕ) := by
    intro i
    have hr : (A i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        (R i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [entryInProof i, eval₂_add, eval₂_mul, hAlgebraicNumbersDivisibility, zero_mul, zero_add]
    rw [hsplit i, map_mul, mul_comm (aeval t (B i)), mul_assoc, hAB i, hr,
      eval₂_eq_sum hn0Impl (idealAbsNorm_16 i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coeffInProof_71, map_mul]
    ring
  have hTotalDegreeLeD : ∀ i j, (coeffInProof_69 i j).natDegree ≤ SubmoduleNontrivialCondition := by
    intro i j
    obtain ⟨hd, -⟩ := infinitePlaceEqFinrank_3 (Finset.univ.erase i) B hH hAevalEqMulLeMulRight_2 hHH_2
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    calc _ ≤ (EffectiveFormInjectiveCondition i).natDegree + ((R i).coeff j).natDegree := natDegree_mul_le
      _ ≤ g * g + (g + 1) ^ 2 := add_le_add (hd.trans (Nat.mul_le_mul_right _ hc)) (hDegreeLeMul i j)
  have hCoeffEqBy_13 : ∀ i j m, ht ((coeffInProof_69 i j).coeff m) ≤ C0 * (1 + H) := by
    intro i j m
    obtain ⟨hd, hh⟩ := infinitePlaceEqFinrank_3 (Finset.univ.erase i) B hH hAevalEqMulLeMulRight_2 hHH_2
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    have hCoeffEqBy_27 : ∀ k, ht ((EffectiveFormInjectiveCondition i).coeff k) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H) := by
      intro k
      refine (hh k).trans ?_
      have : ((g : ℝ) + 2) ^ ((Finset.univ.erase i).card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
            mul_le_mul_of_nonneg_right (this.trans hGerm) (by linarith)
        _ = _ := by ring
    have h1 := coeffLeAdd_3 (D := g * g) (hd.trans (Nat.mul_le_mul_right _ hc)) hCoeffEqBy_27
      (fun k => hByIdentity_312 i j k) (by positivity) m
    refine h1.trans ?_
    have hgg : ((g * g : ℕ) : ℝ) + 1 ≤ ((g : ℝ) + 2) ^ 2 := by push_cast; nlinarith
    set Y := ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)
    have hS : Y * (1 + H) + Y * (1 + H + H) + 1 ≤ 4 * Y * (1 + H) := by nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ 2 * (4 * Y * (1 + H)) :=
          mul_le_mul hgg hS (by positivity) (by positivity)
      _ = _ := by rw [hC0Impl]; ring
  set AdjoinRangeCondition := d + SubmoduleNontrivialCondition with hDa
  let E : ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → K := Sum.elim (fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ)) f
  let SubgroupEquivSubmoduleCondition : (((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → F) → Fin n → F[X] := fun v j =>
    (∑ p : Fin n × Fin (AdjoinRangeCondition + 1),
      if p.1 = j then C (v (Sum.inl p)) * (Bc * X ^ (p.2 : ℕ)) else 0) +
      ∑ i, C (v (Sum.inr i)) * coeffInProof_69 i j
  let entry : Fin n → ℕ → ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → F := fun j m => Sum.elim
    (fun p => if p.1 = j then (Bc * X ^ (p.2 : ℕ)).coeff m else 0) (fun i => (coeffInProof_69 i j).coeff m)
  have hcoeff : ∀ v j m, (SubgroupEquivSubmoduleCondition v j).coeff m = ∑ c, entry j m c * v c := by
    intro v j m
    simp only [SubgroupEquivSubmoduleCondition, entry, coeff_add, finsetSum_coeff, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · split_ifs
      · rw [coeff_C_mul, mul_comm]
      · simp
    · rw [coeff_C_mul, mul_comm]
  have hAevalIdentity_27 : ∀ i, aeval t Bc * f i = ∑ j : Fin n, aeval t (coeffInProof_69 i j) * y ^ (j : ℕ) := hBf
  have hident : ∀ v : ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → F, aeval t Bc * ∑ c, v c • E c =
      ∑ j : Fin n, aeval t (SubgroupEquivSubmoduleCondition v j) * y ^ (j : ℕ) := by
    intro v
    have h1 : ∑ j : Fin n, ∑ p : Fin n × Fin (AdjoinRangeCondition + 1),
        aeval t (if p.1 = j then C (v (Sum.inl p)) * (Bc * X ^ (p.2 : ℕ)) else 0) * y ^ (j : ℕ) =
        ∑ p : Fin n × Fin (AdjoinRangeCondition + 1), aeval t Bc * (v (Sum.inl p) • E (Sum.inl p)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.1 (fun j _ hj => by
        rw [ite_eq_right (fun h => hj h.symm), map_zero,
        zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, E,
        Sum.elim_inl]
      ring
    have h2 : ∑ j : Fin n, ∑ i, aeval t (C (v (Sum.inr i)) * coeffInProof_69 i j) * y ^ (j : ℕ) =
        ∑ i, aeval t Bc * (v (Sum.inr i) • E (Sum.inr i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [E, Sum.elim_inr]
      rw [Algebra.smul_def, mul_left_comm, hAevalIdentity_27 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, aeval_C]
      ring
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← h1, ← h2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [SubgroupEquivSubmoduleCondition, map_add, add_mul, map_sum, Finset.sum_mul]
  set realInProof_167 := AdjoinRangeCondition + g * g + SubmoduleNontrivialCondition + 1 with hIdealComap
  have hNatDegreeEqBy_28 : ∀ v j, (SubgroupEquivSubmoduleCondition v j).natDegree ≤ AdjoinRangeCondition + g * g + SubmoduleNontrivialCondition := by
    intro v j
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
      split_ifs
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have h1 := p.2.isLt
        have h2 := natDegree_X_pow_le (R := F) (p.2 : ℕ)
        linarith
      · simp
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ((hTotalDegreeLeD i j).trans ?_)
      linarith
  have hNormLeX : ∀ j m c, ht (entry j m c) ≤ C0 * (1 + H) := by
    intro j m c
    cases c with
    | inl p =>
      simp only [entry, Sum.elim_inl]
      split_ifs
      · rw [coeff_mul_X_pow']
        split_ifs
        · exact hCoeffEqBy_25 _
        · rw [valueEqZero_19]; positivity
      · rw [valueEqZero_19]; positivity
    | inr i => exact hCoeffEqBy_13 i j m
  have hkerImpl : ∀ v : ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → F,
      Matrix.mulVec (fun (r : {r : Fin n × Fin realInProof_167 //
        d + Bc.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c => entry r.1.1 r.1.2 c) v = 0 ↔
      ∀ j : Fin n, ∀ m, d + Bc.natDegree < m + e * (j : ℕ) → (SubgroupEquivSubmoduleCondition v j).coeff m = 0 := by
    intro v
    constructor
    · intro h j m hm
      by_cases hmM : m < realInProof_167
      · have := congrFun h ⟨(j, ⟨m, hmM⟩), hm⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [hcoeff]
        exact this
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hNatDegreeEqBy_28 v j) (by omega))
    · intro h
      funext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hcoeff]
      exact h _ _ r.2
  obtain ⟨w, hw0, hLam_7, hEntry_3⟩ := submoduleLeCard_3
    (fun (r : {r : Fin n × Fin realInProof_167 // d + Bc.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c =>
      entry r.1.1 r.1.2 c) (C0 * (1 + H)) (by positivity) (fun r c => hNormLeX _ _ _)
  have hIsIntegralIdentity_17 : IsIntegral (Algebra.adjoin F {t}) t := by
    have : t = algebraMap (Algebra.adjoin F {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have hIsIntegralIdentity_2 := isIntegralAdjoin_9 hM hSubringGtMvPolynomial
  have hPullIdentity_2 : ∀ v : ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → F,
      IsIntegral (Algebra.adjoin F {t}) (∑ c, v c • E c) := by
    intro v
    refine Subalgebra.sum_mem (integralClosure (Algebra.adjoin F {t}) K) fun c _ => ?_
    change IsIntegral _ _
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
    refine isIntegral_algebraMap.mul ?_
    cases c with
    | inl p => exact (hIsIntegralIdentity_17.pow _).mul (hIsIntegralIdentity_2.pow _)
    | inr i => exact (hf i).1
  have hidImpl : ∀ v : ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → F, aeval t Bc * ∑ c, v c • E c =
      ∑ j ∈ Finset.range n, aeval t (if h : j < n then SubgroupEquivSubmoduleCondition v ⟨j, h⟩ else 0) * y ^ j := by
    intro v
    rw [hident, ← Fin.sum_univ_eq_sum_range
      (fun j => aeval t (if h : j < n then SubgroupEquivSubmoduleCondition v ⟨j, h⟩ else 0) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt]
  have hmem : ∀ v : ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → F,
      (∀ j : Fin n, ∀ m, d + Bc.natDegree < m + e * (j : ℕ) → (SubgroupEquivSubmoduleCondition v j).coeff m = 0) →
      ∑ c, v c • E c ∈ submoduleInProof_58 F t d := by
    intro v hvImpl
    refine ⟨hPullIdentity_2 v, (coeffEqZero_18 hM e d hw hinf Bc hValueNonneg_82 _ _ (hPullIdentity_2 v) (hidImpl v)).mpr ?_⟩
    intro j hj m hm
    rw [dite_eq_left hj]
    exact hvImpl ⟨j, hj⟩ m hm
  have hcard : Fintype.card ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) ≤ mulIdentity := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hMulIdentityEqSqrt]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hng) hι
  have hCoeffBound_6 : ∀ k j m, ht ((SubgroupEquivSubmoduleCondition (w k) j).coeff m) ≤
      (mulIdentity : ℝ) * (C0 + mulIdentity.factorial * (mulIdentity * C0 + 1) + 1) * (1 + H) := by
    intro k j m
    rw [hcoeff]
    refine (sumLeLog_3 _ _).trans ?_
    set N := Fintype.card ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι)
    have htermImpl : ∀ c, ht (entry j m c * w k c) ≤
        C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1) :=
      fun c => (mulLeAdd_2 _ _).trans (add_le_add (hNormLeX j m c) (hEntry_3 k c))
    calc _ ≤ ∑ c : ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι),
          (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) +
            ((Finset.univ : Finset ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι)).card : ℝ) :=
          add_le_add (Finset.sum_le_sum fun c _ => htermImpl c) le_rfl
      _ = N * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := factorialLeMulIdentity hcard hEntry_2 hH
  have hSqrtEqOneLeSqrt : 1 ≤ mulIdentity := by rw [hMulIdentityEqSqrt]; nlinarith
  refine ⟨Finset.univ.image (fun k => ∑ c, w k c • E c), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hcard)
  · intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
    have hk := (hkerImpl (w k)).mp (hw0 k)
    refine ⟨hmem _ hk, ?_⟩
    have hasCompactSupportInProof_5 : ∀ i, (∑ j : Fin n, C (SubgroupEquivSubmoduleCondition (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = 0 ∨
        ∃ j, (∑ j : Fin n, C (SubgroupEquivSubmoduleCondition (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = SubgroupEquivSubmoduleCondition (w k) j := by
      intro i
      simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hi : i < n
      · right
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm))
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      · left
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : i = (j : ℕ)) => hi (h ▸ j.isLt)
    have hbig : C0 * (1 + H) ≤ (mulIdentity : ℝ) * (C0 + mulIdentity.factorial * (mulIdentity * C0 + 1) + 1) * (1 + H) := by
      have h1 : (1 : ℝ) ≤ mulIdentity := by exact_mod_cast hSqrtEqOneLeSqrt
      have h2 : C0 ≤ (mulIdentity : ℝ) * (C0 + mulIdentity.factorial * (mulIdentity * C0 + 1) + 1) := by
        have : C0 ≤ C0 + mulIdentity.factorial * (mulIdentity * C0 + 1) + 1 := by
          have : (0 : ℝ) ≤ mulIdentity.factorial * (mulIdentity * C0 + 1) := by positivity
          linarith
        nlinarith
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    refine ⟨∑ j : Fin n, C (SubgroupEquivSubmoduleCondition (w k) j) * (X : F[X][X]) ^ (j : ℕ), Bc, hValueNonneg_82, ⟨?_, fun i => ?_⟩,
      ?_, fun i m => ?_, fun m => (hCoeffEqBy_25 m).trans hbig, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.isLt
      linarith
    · rcases hasCompactSupportInProof_5 i with h | ⟨j, h⟩
      · rw [h]; simp
      · rw [h]; refine (hNatDegreeEqBy_28 _ _).trans ?_; linarith
    · linarith
    · rcases hasCompactSupportInProof_5 i with h | ⟨j, h⟩
      · rw [h, coeff_zero, valueEqZero_19]; positivity
      · rw [h]; exact hCoeffBound_6 k j m
    · rw [hident]
      simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
      rfl
  · intro x hx
    obtain ⟨A0Impl, c, hx0⟩ := hspanImpl x hx.1
    set intermediateFieldFrame := A0Impl %ₘ P with hR0Impl
    have hCoeffIdentity_65 : ∀ j, n ≤ j → intermediateFieldFrame.coeff j = 0 := by
      intro j hj
      apply coeff_eq_zero_of_degree_lt
      calc intermediateFieldFrame.degree < P.degree := degree_modByMonic_lt _ hSubringGtMvPolynomial
        _ = n := degree_eq_natDegree hSubringGtMvPolynomial.ne_zero
        _ ≤ j := by exact_mod_cast hj
    have hA0Impl : A0Impl.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        intermediateFieldFrame.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      conv_lhs => rw [← modByMonic_add_div A0Impl P]
      rw [eval₂_add, eval₂_mul, hAlgebraicNumbersDivisibility, zero_mul, add_zero]
    let M' : Fin n → F[X] := fun j => Bc * intermediateFieldFrame.coeff j + ∑ i, C (c i) * coeffInProof_69 i j
    have hAevalIdentity_68 : aeval t Bc * x = ∑ j : Fin n, aeval t (M' j) * y ^ (j : ℕ) := by
      have h2 : ∑ i, aeval t Bc * (algebraMap F K (c i) * f i) =
          ∑ j : Fin n, ∑ i, aeval t (C (c i) * coeffInProof_69 i j) * y ^ (j : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, hAevalIdentity_27 i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, aeval_C]
        ring
      rw [hx0, hA0Impl, eval₂_eq_sum hn0Impl hCoeffIdentity_65, mul_add, Finset.mul_sum, Finset.mul_sum, h2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M', map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
      ring
    have hAevalEqRange : aeval t Bc * x = ∑ j ∈ Finset.range n,
        aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j := by
      rw [hAevalIdentity_68, ← Fin.sum_univ_eq_sum_range
        (fun j => aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
    have hcondImpl := (coeffEqZero_18 hM e d hw hinf Bc hValueNonneg_82 _ x hx.1 hAevalEqRange).mp hx.2
    have hCoeffIdentity_22 : ∀ j : Fin n, ∀ m, d + Bc.natDegree < m + e * (j : ℕ) → (M' j).coeff m = 0 := by
      intro j m hm
      have := hcondImpl j j.isLt m hm
      rwa [dite_eq_left j.isLt] at this
    have hCoeffEqBy_29 : ∀ j : Fin n, (intermediateFieldFrame.coeff j).natDegree < AdjoinRangeCondition + 1 := by
      intro j
      have hNatDegreeIdentity_55 : (M' j).natDegree ≤ d + Bc.natDegree :=
        natDegree_le_iff_coeff_eq_zero.mpr fun m hm => hCoeffIdentity_22 j m (by
          have : d + Bc.natDegree < m := by exact_mod_cast hm
          omega)
      have hS : (∑ i, C (c i) * coeffInProof_69 i j).natDegree ≤ SubmoduleNontrivialCondition :=
        natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hTotalDegreeLeD i j)
      by_cases h0 : intermediateFieldFrame.coeff j = 0
      · rw [h0, natDegree_zero]; omega
      have heq : Bc * intermediateFieldFrame.coeff j = M' j - ∑ i, C (c i) * coeffInProof_69 i j := by
        simp only [M', add_sub_cancel_right]
      have h1 : (Bc * intermediateFieldFrame.coeff j).natDegree = Bc.natDegree + (intermediateFieldFrame.coeff j).natDegree :=
        natDegree_mul hValueNonneg_82 h0
      have h2 : (Bc * intermediateFieldFrame.coeff j).natDegree ≤ d + Bc.natDegree + SubmoduleNontrivialCondition := by
        rw [heq]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact hNatDegreeIdentity_55.trans (Nat.le_add_right _ _)
        · exact hS.trans (Nat.le_add_left _ _)
      rw [h1] at h2
      linarith only [h2, hDa]
    obtain ⟨v, hvdef⟩ : ∃ v : ((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → F,
        v = Sum.elim (fun p => (intermediateFieldFrame.coeff p.1).coeff p.2) c := ⟨_, rfl⟩
    have hsum : ∀ a : F[X], a.natDegree < AdjoinRangeCondition + 1 →
        ∑ k : Fin (AdjoinRangeCondition + 1), C (a.coeff k) * X ^ (k : ℕ) = a := by
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun k => C (a.coeff k) * X ^ k)]
      conv_rhs => rw [as_sum_range' a (AdjoinRangeCondition + 1) ha]
      simp only [C_mul_X_pow_eq_monomial]
    have hZInProof : ∀ j, SubgroupEquivSubmoduleCondition v j = M' j := by
      intro j
      simp only [SubgroupEquivSubmoduleCondition, M', hvdef, Sum.elim_inl, Sum.elim_inr]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j
        (fun b _ hb => Finset.sum_eq_zero fun k _ => ite_eq_right hb)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      conv_rhs => rw [← hsum (intermediateFieldFrame.coeff j) (hCoeffEqBy_29 j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hEntry := (hkerImpl v).mpr fun j m hm => by rw [hZInProof]; exact hCoeffIdentity_22 j m hm
    have hByIdentity_323 := hLam_7 v hEntry
    have incInProof : ∑ c', v c' • E c' = x := by
      rw [Fintype.sum_sum_type, hx0, hA0Impl, eval₂_eq_sum hn0Impl hCoeffIdentity_65]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [aeval_eq_sum_range' (hCoeffEqBy_29 j), Finset.sum_mul,
          ← Fin.sum_univ_eq_sum_range (fun k => (intermediateFieldFrame.coeff j).coeff k • t ^ k * y ^ (j : ℕ))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hvdef, E, Sum.elim_inl, smul_mul_assoc]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hvdef, E, Sum.elim_inr, Algebra.smul_def]
    let L : (((Fin n × Fin (AdjoinRangeCondition + 1)) ⊕ ι) → F) →ₗ[F] K :=
      { toFun := fun u => ∑ c', u c' • E c'
        map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have := Submodule.apply_mem_span_image_of_mem_span L hByIdentity_323
    rw [← incInProof]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)

theorem liftCondition_131 : LiftCondition_181 := by
  intro G G' hGG' F K _ _ _ _ P t y e g H ι _ f _ hM hSubringGtMvPolynomial boundedDegree_141 coeffInProof_61 _ hι hw hinf hf hspanImpl d
  obtain ⟨s, hs, hsmImpl, hspImpl⟩ := submoduleIdentity_47 hM hSubringGtMvPolynomial boundedDegree_141 coeffInProof_61 hι hw hinf hf hspanImpl d
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => valueNonneg_2 _) coeffInProof_61
  have hg : 1 ≤ g := hM.natDegree_pos.trans_le boundedDegree_141.1
  obtain ⟨h1, h2, h3⟩ := powBoundInProof_140 hGG'.1 (d := d) hg
  have hMap_14 : G^[6] (g + d) ≤ G' (g + d) :=
    (monotoneGtPow hGG'.1 (by norm_num : 6 ≤ 99) le_rfl).trans (hGG'.2 _)
  refine ⟨s, hs.trans (h1.trans hMap_14), fun b hb => ⟨(hsmImpl b hb).1, inlCondition (hsmImpl b hb).2
    (h2.trans hMap_14) ?_⟩, hspImpl⟩
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have h3Impl := h3.trans hMap_14
  have : (((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
      (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) +
        (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
            (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) : ℕ) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast h3Impl
  refine le_trans (le_of_eq ?_) this
  push_cast
  ring

end Corollaries.Curves
