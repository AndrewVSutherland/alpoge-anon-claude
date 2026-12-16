import P.AbcPolynomialMethod.SubspaceTheoremHeights.LogLePow
import P.AbcPolynomialMethod.SubspaceTheoremHeights.HeightLogHeight
import P.AbcPolynomialMethod.SubspaceTheoremHeights.ExpIdentity
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa32
section

noncomputable section

namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth.Subspace
open _root_.NumberField Matrix CastLEProdNonnegTheory

theorem lamDim {C₃ : ℕ → ℕ → ℕ → ℕ} (h₃ : NumberFieldFinrankCondition_31 C₃) : NumberFieldFinrankCondition_32 (kappa35
    C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T infinitePlaceInProof_42 submoduleZMod_2 hF a b x lam hminImpl k hk hk1Impl hMatrixBound
  by_contra hNeInProof
  set ω := dimInProof_4 (castLEInProof x k hk.le) with expInProof_161
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hAlgebraMapEqEval
  set I₀ := cardInProof_38 n k hk.le with hI₀
  have hd0Impl : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨hlam, hmono⟩ := heightLogHeight_2.2.2.2.2.2.2.2 K n R L T infinitePlaceInProof_42 submoduleZMod_2 hF a b x lam hminImpl
  have hquotInProof : 0 ≤ Real.log |(discr K : ℝ)| := (heightLogHeight_2.2.2.2.2.2.2.1 K n R L T).1
  have isIntegralInProof_186 : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (hminImpl.2 j).1.1 i
  have hIntervalIntegrableEqBy : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have isIntegralInProof_185 : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have hDetDistinct_8 : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_cols_iff_isUnit (A := X)).mp hminImpl.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have hMatrixIdentity_59 : matrixInProof_120 k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← singleIdentity_54 hk.le, ← (matrixIdentity_99 K n k X X).2.2, expInProof_161]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have hValueNeZero_18 : ω ≠ 0 := by
    intro h
    have h2 := congrFun (yEqZero_5 hDetDistinct_8 (hMatrixIdentity_59.trans h)) I₀
    simp at h2
  have hPreimageStrictBound : ω ∈ submoduleInProof_107 L ω := dimEqZero_2.mpr fun J hJImpl => hJImpl
  obtain ⟨ω₁, hSubmoduleSubmodule, hω₁⟩ : ∃ ω₁ ∈ submoduleInProof_107 L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push_neg at h
    exact hNeInProof (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hPreimageStrictBound)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hValueNeZero_18
  let φ : ({g : Fin k → Fin R // dimInProof_6 L g ⬝ᵥ ω = 0} ⊕ Unit) → Fin (n.choose k) → K :=
    Sum.elim (fun g => dimInProof_6 L g.1) (fun _ => Pi.single c₀ 1)
  have hspanImpl : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have hSubmoduleIdentity_63 : ω₂ ∈ submoduleInProof_107 L ω := Submodule.sub_mem _ hSubmoduleSubmodule (Submodule.smul_mem _ _ hPreimageStrictBound)
    have hMulNeZeroDistinct_2 : ω c₀ ≠ 0 := hc₀
    have hApplyNonneg_5 : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hMulNeZeroDistinct_2, sub_self]
    have hApplyNonneg_6 : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have hYIdentity_2 : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact dimEqZero_2.mp hSubmoduleIdentity_63 g hg
        · simp [φ, single_dotProduct, hApplyNonneg_5]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply hApplyNonneg_6
    funext l
    have := hYIdentity_2 (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have hDimIdentity_11 : ∀ (g : Fin k → Fin R) l, dimInProof_6 L g l ∈ S := fun g l =>
    detMemS_2 S _ fun a b => (isIntegralInProof_185 _).mpr (hIntervalIntegrableEqBy _ _)
  have hAbcAndLogarithmicRadicalBound : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact hDimIdentity_11 g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, Pi.single_apply, h, S.zero_mem]
  have hInfinitePlace_19 : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (dimInProof_6 L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := detLeFactorial (absoluteValueSumLeGt w.1) (Matrix.of fun a b => L (g b) (cardOrderEmbOfFin n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (CastLEProdNonnegTheory.houseBound_2 w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact hInfinitePlace_19 w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, if_false, map_zero]
        linarith
  obtain ⟨y, hy0, hHball_24, hyS, hyv⟩ := factorialBound_16 (Nat.choose_pos hk.le) φ hspanImpl
  have isAlgebraicInProof_148 : ∀ g : Fin k → Fin R, dimInProof_6 L g ⬝ᵥ ω = 0 → dimInProof_6 L g ⬝ᵥ y = 0 :=
    fun g hg => hHball_24 (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using hHball_24 (Sum.inr ())
  have hIsIntegralIdentity_2 : ∀ l, IsIntegral ℤ (y l) := fun l => (isIntegralInProof_185 _).mp (hyS S hAbcAndLogarithmicRadicalBound l)
  set Bd : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with hBd
  have hByIdentity_92 : 0 ≤ Bd := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ Bd := fun w l =>
    hyv w.1 _ (absoluteValueSumLeGt w.1) _ hc1 (hφw w) l
  haveI : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := matrixInProof_120 k (adjugate X) *ᵥ y with hAddIdentity_8
  obtain ⟨I, hApplyNonneg_8, hIsIntegralEqBy_10⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push_neg at h
    have hEvalIdentity_3 : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have isCoprimeInProof_29 : X.det ^ k • y = δ I₀ • ω := by
      have h1 : matrixInProof_120 k X *ᵥ δ = X.det ^ k • y := by
        have hIntegrableGtMul := matrixEqDet_6 k X
        calc matrixInProof_120 k X *ᵥ δ = (matrixInProof_120 k X * matrixInProof_120 k (adjugate X)) *ᵥ y := by
              rw [hAddIdentity_8, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [hIntegrableGtMul, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = matrixInProof_120 k X *ᵥ δ := h1.symm
        _ = matrixInProof_120 k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ hEvalIdentity_3
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, hMatrixIdentity_59]
    have h2 := congrFun isCoprimeInProof_29 c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at isCoprimeInProof_29
    exact hy0 ((smul_eq_zero.mp isCoprimeInProof_29).resolve_left (pow_ne_zero _ hDetDistinct_8))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine detMemS_2 S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [Pi.single_apply, hc, S.zero_mem]
    · exact (isIntegralInProof_185 _).mpr (isIntegralInProof_186 c r)
  have hIsIntegralIdentity_20 : IsIntegral ℤ (δ I) := by
    rw [← isIntegralInProof_185, hAddIdentity_8]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ => S.mul_mem (detMemS_2 S _ fun a b => hadj _ _) (hyS S hAbcAndLogarithmicRadicalBound J)
  have hIsIntegralIdentity_25 : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (isIntegralInProof_185 _).mp (detMemS_2 S _ fun a b => (isIntegralInProof_185 _).mpr (isIntegralInProof_186 _ _))
  have hOnePointDistinct : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j)).mp (hF.1 w))).ne_zero
  have hMatrixIdentity_5 : ∀ v ∈ T, (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det ≠ 0 := fun v hvImpl =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (submoduleZMod_2 v i) j)).mp (hF.2 v hvImpl))).ne_zero
  have wittVector_115 : ∀ v : FinitePlace K, 0 < idealAbsNorm_2 v := fun v => by
    unfold idealAbsNorm_2
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have submoduleInProof_679 : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(hminImpl.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hEqInProof_36 : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (submoduleZMod_2 v i) j) *ᵥ x j) i) ≤ idealAbsNorm_2 v ^ (-(a v i : ℤ)) * 1 := by
    intro v hvImpl i j
    rw [mul_one]
    exact (hminImpl.2 j).1.2 v hvImpl i
  have hinf := fun w : InfinitePlace K => dimNeMatrix (absoluteValueSumLeGt w.1)
    (fun m => Nat.cast_nonneg m) L (infinitePlaceInProof_42 w) (hOnePointDistinct w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) hlam (submoduleInProof_679 w) (Real.exp_pos h₁).le
    (fun r l => (CastLEProdNonnegTheory.houseBound_2 w _).trans (hL r l).2) hk.le hValueNeZero_18 y isAlgebraicInProof_148 I
  choose realInProof_100 applyNonneg_4 hValuePos_35 using hinf
  have hfin := fun (v : FinitePlace K) (hvImpl : v ∈ T) => dimNeMatrix
    (oneMulSumInductionGt v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (submoduleZMod_2 v) (hMatrixIdentity_5 v hvImpl) x
    (fun i => idealAbsNorm_2 v ^ (-(a v i : ℤ))) (fun _ => 1) (fun i => zpow_pos (wittVector_115 v) _)
    (fun _ => one_pos) (hEqInProof_36 v hvImpl) zero_le_one (fun r l => oneBound_9 v (hIntervalIntegrableEqBy r l))
    hk.le hValueNeZero_18 y isAlgebraicInProof_148 I
  choose! castAddNatAdd applyNonneg_3 hJvImpl using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => hlam j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (cardOrderEmbOfFin n k I b))⁻¹ with hρ
  have kInProof : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (hlam _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (hlam _).le))
  have hNpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set CastCharZeroIntegerData : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with hCwImpl
  have hByIdentity_10 : 0 < CastCharZeroIntegerData := by rw [hCwImpl]; positivity
  have hApplyNonneg_3 : 0 < Bd := by rw [hBd]; positivity
  have hAevalEqZero_2 : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det ^ k * w (δ I) *
        w (dimInProof_6 L (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) ⬝ᵥ ω) ≤
      CastCharZeroIntegerData * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Bd * ρ := fun w =>
    (hValuePos_35 w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) hByIdentity_92) (mul_nonneg hByIdentity_10.le (pow_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _))) kInProof)
  have comapAlgebraMap_11 : ∀ v ∈ T,
      v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det ^ k * v (δ I) *
        v (dimInProof_6 L (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) ⬝ᵥ ω) ≤
      (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k := by
    intro v hvImpl
    have hHahnSeriesIdentity : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => oneBound_9 v (hIsIntegralIdentity_2 l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (wittVector_115 v) _).le) _
    refine (hJvImpl v hvImpl).trans ?_
    calc _ = (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k * 1 := mul_le_mul_of_nonneg_left hHahnSeriesIdentity hP0
      _ = _ := mul_one _
  have hmainImpl := multBound_3 (k := k) T
    (fun w => w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det) (fun w => w (δ I))
    (fun w => w (dimInProof_6 L (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) ⬝ᵥ ω))
    (fun w => CastCharZeroIntegerData * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Bd * ρ)
    (fun v => v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det) (fun v => v (δ I))
    (fun v => v (dimInProof_6 L (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    hAevalEqZero_2 comapAlgebraMap_11
  have hU : (∏ w : InfinitePlace K,
        (CastCharZeroIntegerData * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Bd * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, idealAbsNorm_2 v ^ (-(a v i : ℤ))) ^ k =
      CastCharZeroIntegerData ^ d * Bd ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (CastCharZeroIntegerData * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * Bd * ρ) ^ w.mult =
        (CastCharZeroIntegerData * Bd * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (CastCharZeroIntegerData * Bd * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, expIdentity_51]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T infinitePlaceInProof_42 submoduleZMod_2 hF a b x lam hminImpl
  have hLamBound_6 : (∏ j, lam j) ^ d * Real.exp (infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * logDiscr_5 K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := oneLeMult hIsIntegralEqBy_10 hIsIntegralIdentity_20 (house_nonneg (δ I))
      (fun w => CastLEProdNonnegTheory.houseBound_2 w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set subalgebraInProof_5 : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with carrierInProof_16
  have hSubalgebraEqOneLeMulOfOneLeOfOneLe : 1 ≤ subalgebraInProof_5 := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have hApplyNonneg_2 : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => infinitePlaceInProof_42 w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => infinitePlaceInProof_42 w = γ),
          w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det) *
        subalgebraInProof_5 ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have hGenNeMulNeZero : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => infinitePlaceInProof_42 w = γ),
          w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases hNeInProof : (Finset.univ.filter fun w => infinitePlaceInProof_42 w = γ).Nonempty ∨
        (T.filter fun v => submoduleZMod_2 v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases hNeInProof with ⟨w, hw⟩ | ⟨v, hvImpl⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact hOnePointDistinct w
        · rw [Finset.mem_filter] at hvImpl
          rw [← hvImpl.2]
          exact hMatrixIdentity_5 v hvImpl.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (isIntegralInProof_185 _).mp (detMemS_2 S _ fun i j => (isIntegralInProof_185 _).mpr (hIntervalIntegrableEqBy _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ subalgebraInProof_5 := fun w =>
        (detLeFactorial (absoluteValueSumLeGt w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by
            rw [mul_one]; exact (CastLEProdNonnegTheory.houseBound_2 w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [carrierInProof_16]))
      have h1 := oneLeMult hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => infinitePlaceInProof_42 w = γ) (T.filter fun v => submoduleZMod_2 v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => infinitePlaceInProof_42 w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => infinitePlaceInProof_42 w = γ),
            w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => submoduleZMod_2 v = γ), v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det :=
        Finset.prod_congr rfl fun v hvImpl => by rw [(Finset.mem_filter.mp hvImpl).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((multLeFinrank hSubalgebraEqOneLeMulOfOneLeOfOneLe _).trans_eq (by rw [hd])) hGenNeMulNeZero)
    · rw [not_or] at hNeInProof
      rw [Finset.not_nonempty_iff_eq_empty.mp hNeInProof.1, Finset.not_nonempty_iff_eq_empty.mp hNeInProof.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ hSubalgebraEqOneLeMulOfOneLeOfOneLe
  have hMultBoundIdentity := multBound infinitePlaceInProof_42 T submoduleZMod_2 (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det) hApplyNonneg_2 (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at hMultBoundIdentity
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have hOneLeMulOfOneLeOfOneLeIdentity_2 : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  obtain ⟨hrel0, finrankBound_20⟩ := heightLogHeight_2.2.2.1 K _ ω hValueNeZero_18
  have hFderivDistinct : (d : ℝ) ≠ 0 := hd0Impl.ne'
  have hLogEqAffineHeight : Real.log (relativeLogHeight ω) = (d : ℝ) * affineHeight ω := by
    rw [affineHeight, hd]
    field_simp
  have hRelEqRelBound : 1 ≤ relativeLogHeight ω := by
    have h0 : 0 ≤ Real.log (relativeLogHeight ω) := by rw [hLogEqAffineHeight]; exact mul_nonneg hd0Impl.le finrankBound_20
    exact (Real.log_nonneg_iff hrel0).mp h0
  have hApplyNonneg_4 : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) = γ),
          infiniteNorm w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) = γ), finiteNorm v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) = γ),
          w (dimInProof_6 L (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) = γ),
          v (dimInProof_6 L (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) ⬝ᵥ ω)) * (c₂ ^ d * relativeLogHeight ω) := by
    intro γ
    by_cases hNeInProof : (Finset.univ.filter fun w => (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) =
        γ).Nonempty ∨
        (T.filter fun v => (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) = γ).Nonempty
    · have hDistEqBy_4 : dimInProof_6 L γ ⬝ᵥ ω ≠ 0 := by
        rcases hNeInProof with ⟨w, hw⟩ | ⟨v, hvImpl⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact applyNonneg_4 w
        · rw [Finset.mem_filter] at hvImpl
          rw [← hvImpl.2]
          exact applyNonneg_3 v hvImpl.1
      have hDimEqBy_6 : ∀ w : InfinitePlace K, w (dimInProof_6 L γ ⬝ᵥ ω) ≤ c₂ * infiniteNorm w ω := by
        intro w
        have h := absoluteValueSumLeGt w.1 (Fin (n.choose k)) (fun l => dimInProof_6 L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * infiniteNorm w ω)
          (mul_nonneg (by positivity) (CastLEProdNonnegTheory.infiniteNormNonneg w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (hInfinitePlace_19 w γ l) (infiniteNormCons_2 w ω l) (apply_nonneg _ _) (by positivity))
        calc w (dimInProof_6 L γ ⬝ᵥ ω) = w.1 (∑ l, dimInProof_6 L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * infiniteNorm w ω := by rw [Fintype.card_fin, hc₂]; ring
      have hDimEqBy_7 : ∀ v : FinitePlace K, v (dimInProof_6 L γ ⬝ᵥ ω) ≤ finiteNorm v ω := by
        intro v
        have h := oneMulSumInductionGt v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => dimInProof_6 L γ l * ω l) (finiteNorm v ω) (CastLEProdNonnegTheory.finiteNormNonneg v ω) (fun l => by
            rw [map_mul]
            calc v.1 (dimInProof_6 L γ l) * v.1 (ω l) ≤ 1 * finiteNorm v ω :=
                  mul_le_mul (oneBound_9 v ((isIntegralInProof_185 _).mp (hDimIdentity_11 γ l))) (finiteNormCons_2 v ω l)
                    (apply_nonneg _ _) zero_le_one
              _ = finiteNorm v ω := one_mul _)
        calc v (dimInProof_6 L γ ⬝ᵥ ω) = v.1 (∑ l, dimInProof_6 L γ l * ω l) := rfl
          _ ≤ 1 * finiteNorm v ω := h
          _ = finiteNorm v ω := one_mul _
      have h1 := infiniteNormLeMult hValueNeZero_18 hDistEqBy_4 (by linarith) hDimEqBy_6 hDimEqBy_7
        (Finset.univ.filter fun w => (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) = γ)
        (T.filter fun v => (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) = γ),
            w (dimInProof_6 L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) = γ),
            w (dimInProof_6 L (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) = γ),
            v (dimInProof_6 L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) = γ),
            v (dimInProof_6 L (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v hvImpl => by rw [(Finset.mem_filter.mp hvImpl).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((multLeFinrank hOneLeMulOfOneLeOfOneLeIdentity_2 _).trans_eq (by rw [hd])) hrel0.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at hNeInProof
      rw [Finset.not_nonempty_iff_eq_empty.mp hNeInProof.1, Finset.not_nonempty_iff_eq_empty.mp hNeInProof.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeMulOfOneLeOfOneLeIdentity_2) hRelEqRelBound
  have hMultBoundIdentity_2 := multBound (fun w => fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) T
    (fun v => fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) (fun w => infiniteNorm w ω)
    (fun w => w (dimInProof_6 L (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) ⬝ᵥ ω)) (fun v => finiteNorm v ω)
    (fun v => v (dimInProof_6 L (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) ⬝ᵥ ω)) hApplyNonneg_4
    (fun w => CastLEProdNonnegTheory.infiniteNormNonneg w ω) (fun v => CastLEProdNonnegTheory.finiteNormNonneg v ω)
  have hEncardUnionLe := relativeLogHeightLeInfiniteNorm hValueNeZero_18 hIsIntegralIdentity_25 T
  have hCompletionIdentityPos : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (hlam _) (hlam _)
  have hLamEqBy_23 : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have qParamInProof_5 : 0 < ∏ b, lam (cardOrderEmbOfFin n k I b) := Finset.prod_pos fun b _ => hlam _
    have hl := hlam ⟨k - 1, by omega⟩
    have h := lamBound_32 hlam hmono hk hk1Impl hApplyNonneg_8
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (cardOrderEmbOfFin n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos qParamInProof_5 hl)).mpr h
  have hFrameIdentity_4 : 0 ≤ (∏ w : InfinitePlace K,
        w (dimInProof_6 L (fun a => infinitePlaceInProof_42 w (cardOrderEmbOfFin n k (realInProof_100 w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (dimInProof_6 L (fun a => submoduleZMod_2 v (cardOrderEmbOfFin n k (castAddNatAdd v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (infinitePlaceInProof_42 w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (submoduleZMod_2 v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hValueNonneg_68 : 0 ≤ (∏ j, lam j) ^ d * Real.exp (infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b) := by positivity
  have differentiableOnEqExp := logBound_134 hrel0 hCompletionIdentityPos hByIdentity_10 hApplyNonneg_3 kInProof hValueNonneg_68 (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < subalgebraInProof_5) hFrameIdentity_4 hD0 hEncardUnionLe hMultBoundIdentity_2 hΔ hMultBoundIdentity
    (hmainImpl.trans_eq hU) hLamBound_6 hLamEqBy_23
  rw [Real.log_exp] at differentiableOnEqExp
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at differentiableOnEqExp
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (infinitePlaceInProof_42 w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := logLePow_18 hk.le hR1 hh₁
  rw [← hCwImpl, ← hBd, ← hc₂, ← carrierInProof_16] at hconst
  have hs : 1 + h₁ ≤ logDiscr_5 K h₁ := by unfold logDiscr_5; linarith
  have hAevalGtElim : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have colIdentityMemValuationSubring := mul_le_mul_of_nonneg_left hconst hd0Impl.le
  have BinaryPolynomialImpl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hAevalGtElim) hd0Impl.le
  have aevalCoeff_5 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have subIff := mul_le_mul_of_nonneg_right aevalCoeff_5 (mul_nonneg hd0Impl.le finrankBound_20)
  have hLogDiscrEqMulNonneg : 0 ≤ (C₃ n R d : ℝ) * logDiscr_5 K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold logDiscr_5; linarith)
  have hd1Impl : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have factorialInProof_2 : (k : ℝ) ≤ d * n := by
    have hknImpl : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := hknImpl
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right hd1Impl (Nat.cast_nonneg n)
  have ModelSpecCondition := mul_le_mul_of_nonneg_right factorialInProof_2 hLogDiscrEqMulNonneg
  have hMatrixBound_10 := hMatrixBound
  push_cast [kappa35] at hMatrixBound_10
  have ModelSpecCondition_2 := mul_lt_mul_of_pos_left hMatrixBound_10 hd0Impl
  have AlgebraicNumbersSubgroupCondition := mul_nonneg hd0Impl.le finrankBound_20
  rw [hLogEqAffineHeight] at differentiableOnEqExp
  linarith [differentiableOnEqExp, colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff, ModelSpecCondition, ModelSpecCondition_2, AlgebraicNumbersSubgroupCondition]

end ExplicitBounds.SubspaceTheorem
