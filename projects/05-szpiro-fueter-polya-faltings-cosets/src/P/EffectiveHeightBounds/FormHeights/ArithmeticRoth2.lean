module
public import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem infinitePlaceNormEmbeddingEqEq_3 (w : InfinitePlace ℚ) (k : ℤ) : w (k : ℚ) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem infinitePlaceEqOne_2 : ∑ v : InfinitePlace ℚ, v.mult = 1 := by
  rw [InfinitePlace.sum_mult_eq, Module.finrank_self]

theorem multEqOne_2 (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hle : w.mult ≤ ∑ v : InfinitePlace ℚ, v.mult :=
    Finset.single_le_sum (fun v _ => Nat.zero_le v.mult) (Finset.mem_univ w)
  have hpos : 0 < w.mult := w.mult_pos
  rw [infinitePlaceEqOne_2] at hle
  omega

theorem cardEqOne : Fintype.card (InfinitePlace ℚ) = 1 := by
  have hs := infinitePlaceEqOne_2
  simp only [multEqOne_2, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at hs
  exact hs

theorem infinitePlaceInProof_31 : Nonempty (InfinitePlace ℚ) :=
  Fintype.card_pos_iff.mp (by rw [cardEqOne]; exact Nat.one_pos)

theorem oneBound_154 (v : FinitePlace ℚ) (k : ℤ) : v (k : ℚ) ≤ 1 := by
  have h := FinitePlace.norm_le_one ℚ v.maximalIdeal (k : 𝓞 ℚ)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

theorem oneIdentity_277 (v : FinitePlace ℚ) : v (1 : ℚ) = 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_one, norm_one]

theorem finiteNormEqOne_3 {n : ℕ} (v : FinitePlace ℚ) (z : Fin n → ℤ) (i₀ : Fin n)
    (h1 : z i₀ = 1) : finiteNorm v (fun i => (z i : ℚ)) = 1 := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  apply le_antisymm
  · exact ciSup_le fun i => oneBound_154 v (z i)
  · have h := le_ciSup (Set.finite_range fun i => v (z i : ℚ)).bddAbove i₀
    simp only [h1, Int.cast_one, oneIdentity_277] at h
    exact h

theorem infiniteNormIdentity_2 {n : ℕ} (w : InfinitePlace ℚ) (z : Fin n → ℤ) :
    infiniteNorm w (fun i => (z i : ℚ)) = arithmeticRoth_4 z := by
  unfold infiniteNorm arithmeticRoth_4
  simp only [infinitePlaceNormEmbeddingEqEq_3]

theorem relativeLogHeightIdentity_3 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    relativeLogHeight (fun i => (z i : ℚ)) = arithmeticRoth_4 z := by
  have hw : ∀ w : InfinitePlace ℚ, infiniteNorm w (fun i => (z i : ℚ)) ^ w.mult = arithmeticRoth_4 z := fun w => by
    rw [multEqOne_2, pow_one, infiniteNormIdentity_2]
  unfold relativeLogHeight
  rw [finprod_congr fun v => finiteNormEqOne_3 v z i₀ h1, finprod_one, mul_one,
    Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
    cardEqOne, pow_one]

theorem affineHeightEqLog_2 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    affineHeight (fun i => (z i : ℚ)) = Real.log (arithmeticRoth_4 z) := by
  unfold affineHeight
  rw [relativeLogHeightIdentity_3 z i₀ h1, Module.finrank_self, Nat.cast_one, div_one]

theorem mIdentity_42 {n : ℕ} (z : Fin n → ℤ) (M : ℝ) (j : Fin n) (hj : |(z j : ℝ)| = M)
    (h : ∀ i, |(z i : ℝ)| ≤ M) : arithmeticRoth_4 z = M := by
  have : Nonempty (Fin n) := ⟨j⟩
  apply le_antisymm (ciSup_le h)
  rw [← hj]
  exact le_ciSup (Set.finite_range fun i => |(z i : ℝ)|).bddAbove j

theorem logEqZero_11 : Real.log |(discr ℚ : ℝ)| = 0 := by
  rw [NumberField.discr_rat]; simp

theorem oneLeLog_36 (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B < Real.log N := by
  refine ⟨⌈Real.exp B⌉₊ + 1, by omega, ?_⟩
  have h : Real.exp B < ((⌈Real.exp B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (Real.exp B)]
  have := Real.log_lt_log (Real.exp_pos B) h
  rwa [Real.log_exp] at this

def singleInProof_40 : Fin 3 → Fin 3 → ℚ := fun r => Pi.single r 1

theorem singleIdentity_127 (r : Fin 3) (x : Fin 3 → ℚ) : singleInProof_40 r ⬝ᵥ x = x r := by
  simp [singleInProof_40, dotProduct, Pi.single_apply]

theorem linearIndependentSingle : LinearIndependent ℚ singleInProof_40 := by
  convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
  funext r
  simp [singleInProof_40]

theorem framesGt :
    Frames singleInProof_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) :=
  ⟨fun _ => linearIndependentSingle, fun v hvImpl => by simp at hvImpl⟩

theorem formHeightEqZero_2 (r : Fin 3) : formHeight (singleInProof_40 r) = 0 := by
  have e : (Fin.cons 1 (singleInProof_40 r) : Fin (3 + 1) → ℚ) =
      fun i => (((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℚ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [singleInProof_40, h]
  have hb : ∀ i, |(((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℝ)| ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [h]
  unfold formHeight
  rw [e, affineHeightEqLog_2 _ 0 (by simp), mIdentity_42 _ 1 0 (by simp) hb, Real.log_one]

theorem listHeightEqZero : listHeight singleInProof_40 = 0 := by
  unfold listHeight
  simp [formHeightEqZero_2]

theorem singleEqOne_6 : prodMemF singleInProof_40 (∅ : Finset (FinitePlace ℚ)) = 1 := by
  unfold prodMemF idealAbsNorm
  rw [listHeightEqZero, logEqZero_11, Finset.prod_empty, Real.log_one]
  norm_num

theorem singleEqOne_7 : listHeightLog_2 singleInProof_40 = 1 := by
  unfold listHeightLog_2
  rw [listHeightEqZero, logEqZero_11]
  norm_num

theorem lhsEqZero (x : Fin 3 → ℚ) (hx : x 2 = 0) :
    lhs singleInProof_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x = 0 := by
  obtain ⟨w⟩ := infinitePlaceInProof_31
  have h0 : w (0 : ℚ) = 0 := by simp
  unfold lhs
  rw [Finset.prod_empty, mul_one]
  refine Finset.prod_eq_zero (Finset.mem_univ w) (Finset.prod_eq_zero (Finset.mem_univ 2) ?_)
  simp only [id, singleIdentity_127, hx, multEqOne_2, pow_one]
  rw [h0, zero_div]

def arithmeticRoth_114 (N : ℕ) : Fin 3 → ℤ := ![1, N, 0]

def arithmeticRoth_109 : Fin 3 → ℤ := ![0, 0, 1]

def arithmeticRoth_103 (N : ℕ) : Fin 3 → ℤ := ![1, N, -((N : ℤ) + 1)]

theorem nIdentity_49 (N : ℕ) (hN : 1 ≤ N) : arithmeticRoth_4 (arithmeticRoth_114 N) = N := by
  refine mIdentity_42 _ _ 1 (by simp [arithmeticRoth_114]) fun i => ?_
  fin_cases i <;> simp [arithmeticRoth_114, hN]

theorem oneIdentity_376 : arithmeticRoth_4 arithmeticRoth_109 = 1 := by
  refine mIdentity_42 _ _ 2 (by simp [arithmeticRoth_109]) fun i => ?_
  fin_cases i <;> simp [arithmeticRoth_109]

theorem addIdentity_662 (N : ℕ) : arithmeticRoth_4 (arithmeticRoth_103 N) = (N : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hj : |((arithmeticRoth_103 N 2 : ℤ) : ℝ)| = (N : ℝ) + 1 := by
    show |(((-((N : ℤ) + 1)) : ℤ) : ℝ)| = _
    push_cast
    rw [abs_neg, abs_of_nonneg h0]
  refine mIdentity_42 _ _ 2 hj fun i => ?_
  fin_cases i
  · simp [arithmeticRoth_103]
  · simp [arithmeticRoth_103]
  · exact hj.le

theorem affineHeightDistinct_5 (t : ℕ) (B : ℝ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      lhs singleInProof_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
        relativeLogHeight x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
      B < affineHeight x ∧ ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y = 0 := by
  obtain ⟨N, hN, hB⟩ := oneLeLog_36 B
  refine ⟨fun i => (arithmeticRoth_114 N i : ℚ), ?_, ?_, ?_, fun i => (arithmeticRoth_109 i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [arithmeticRoth_114] at this
  · rw [lhsEqZero _ (by simp [arithmeticRoth_114]),
      relativeLogHeightIdentity_3 (arithmeticRoth_114 N) 0 (by simp [arithmeticRoth_114]), nIdentity_49 N hN]
    positivity
  · rwa [affineHeightEqLog_2 (arithmeticRoth_114 N) 0 (by simp [arithmeticRoth_114]), nIdentity_49 N hN]
  · intro h
    have := congrFun h 2
    simp [arithmeticRoth_109] at this
  · simp [dotProduct, Fin.sum_univ_three, arithmeticRoth_114, arithmeticRoth_109]
  · rw [affineHeightEqLog_2 arithmeticRoth_109 2 (by simp [arithmeticRoth_109]), oneIdentity_376, Real.log_one]

theorem affineHeightDistinct_4 (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧
      Frames singleInProof_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) ∧
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
        lhs singleInProof_40 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
          relativeLogHeight x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * prodMemF singleInProof_40 (∅ : Finset (FinitePlace ℚ)) < affineHeight x ∧
        ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
          affineHeight y ≤ A * prodMemF singleInProof_40 (∅ : Finset (FinitePlace ℚ)) := by
  obtain ⟨x, hx, hl, hB, y, hy, hxy, hy0⟩ :=
    affineHeightDistinct_5 t ((A : ℝ) * prodMemF singleInProof_40 (∅ : Finset (FinitePlace ℚ)))
  refine ⟨Module.finrank_self ℚ, framesGt, x, hx, hl, hB, y, hy, hxy, ?_⟩
  rw [hy0, singleEqOne_6]
  positivity

theorem logDistinct_6 (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧ LinearIndependent ℚ (fun i : Fin 3 => singleInProof_40 (id i)) ∧
      ∃ x : Fin 3 → ℤ, x ≠ 0 ∧
        ∏ i : Fin 3, ‖∑ j : Fin 3, (Rat.castHom ℂ) (singleInProof_40 (id i) j) * (x j : ℂ)‖ ≤
          arithmeticRoth_4 x ^ (-(1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * listHeightLog_2 singleInProof_40 < Real.log (arithmeticRoth_4 x) ∧
        ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (arithmeticRoth_4 y) ≤ A * listHeightLog_2 singleInProof_40 := by
  obtain ⟨N, hN, hB⟩ := oneLeLog_36 ((A : ℝ) * listHeightLog_2 singleInProof_40)
  refine ⟨Module.finrank_self ℚ, linearIndependentSingle, arithmeticRoth_114 N, ?_, ?_, ?_,
    arithmeticRoth_109, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [arithmeticRoth_114] at this
  · rw [Finset.prod_eq_zero (Finset.mem_univ 2)
      (by simp [singleInProof_40, Pi.single_apply, arithmeticRoth_114]),
      nIdentity_49 N hN]
    positivity
  · rwa [nIdentity_49 N hN]
  · intro h
    have := congrFun h 2
    simp [arithmeticRoth_109] at this
  · simp [dotProduct, Fin.sum_univ_three, arithmeticRoth_114, arithmeticRoth_109]
  · rw [oneIdentity_376, Real.log_one, singleEqOne_7]
    positivity

theorem sumEqZero_44 (N : ℕ) : ∑ i : Fin 3, (arithmeticRoth_103 N i : ℚ) = 0 := by
  simp [Fin.sum_univ_three, arithmeticRoth_103]
  ring

theorem univCondition_4 (N : ℕ) (hN : 1 ≤ N) :
    NoVanishingSubsum (n := 2) (fun i : Fin 3 => (arithmeticRoth_103 N i : ℚ)) := by
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  intro I hNeInProof huniv
  have e : ∑ i ∈ I, (arithmeticRoth_103 N i : ℚ) =
      ∑ i : Fin 3, if i ∈ I then (arithmeticRoth_103 N i : ℚ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
    by_cases h2 : (2 : Fin 3) ∈ I
  · exact absurd (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption) huniv
  all_goals first
    | (obtain ⟨i, hi⟩ := hNeInProof; fin_cases i <;> contradiction)
    | (simp only [h0, h1, h2, ite_true, ite_false]
       simp only [arithmeticRoth_103, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
         Matrix.cons_val_two, Matrix.tail_cons]
       push_cast
       intro h
       linarith)

theorem sumEqUnivCondition (B : ℝ) :
    ∃ x : Fin 3 → ℚ, ∑ i, x i = 0 ∧ NoVanishingSubsum (n := 2) x ∧ B < affineHeight x := by
  obtain ⟨N, hN, hB⟩ := oneLeLog_36 B
  refine ⟨fun i => (arithmeticRoth_103 N i : ℚ), sumEqZero_44 N,
    univCondition_4 N hN, ?_⟩
  rw [affineHeightEqLog_2 (arithmeticRoth_103 N) 0 (by simp [arithmeticRoth_103]), addIdentity_662 N]
  exact hB.trans (Real.log_lt_log (by exact_mod_cast hN) (by linarith))


theorem univDistinct_2 {n : ℕ} (y : Fin n → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (z : Fin n → ℤ), c ≠ 0 ∧ Finset.univ.gcd z = 1 ∧ y = c • fun i => (z i : ℚ) := by
  classical
  have hD : (∏ j, ((y j).den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (y j).den_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ i, (w i : ℚ) = (∏ j, ((y j).den : ℚ)) * y i := by
    refine ⟨fun i => (y i).num * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℤ), fun i => ?_⟩
    have hp : ((y i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℚ) =
        ∏ j, ((y j).den : ℚ) :=
      Finset.mul_prod_erase _ (fun j => ((y j).den : ℚ)) (Finset.mem_univ i)
    push_cast
    rw [← hp, ← Rat.mul_den_eq_num]
    ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨z, hz, hgcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have hg : ((Finset.univ.gcd w : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have h1 : w i₀ = 0 :=
      Finset.gcd_eq_zero_iff.mp (by exact_mod_cast h0) i₀ (Finset.mem_univ _)
    have h2 := hw i₀
    rw [h1, Int.cast_zero] at h2
    exact mul_ne_zero hD hi₀ h2.symm
  refine ⟨((Finset.univ.gcd w : ℤ) : ℚ) / ∏ j, ((y j).den : ℚ), z, div_ne_zero hg hD, hgcd, ?_⟩
  funext i
  have h1 := hw i
  rw [hz i (Finset.mem_univ i)] at h1
  push_cast at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination -h1

private theorem relativeLogHeightEqHeight_2 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hx : x ≠ 0) : relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem affineHeightEqLog_3 {n : ℕ} [Nonempty (Fin n)] (c : ℚ) (z : Fin n → ℤ) (hc : c ≠ 0)
    (hz : Finset.univ.gcd z = 1) :
    affineHeight (c • fun i => (z i : ℚ)) = Real.log (((⨆ i, |z i| : ℤ)) : ℝ) := by
  have hz0Impl : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ℤ)
    rw [← hz]
    refine Finset.gcd_eq_zero_iff.mpr fun i _ => ?_
    have := congrFun h i
    simpa using this
  unfold affineHeight
  rw [relativeLogHeightEqHeight_2 _ (smul_ne_zero hc hz0Impl), Height.mulHeight_smul_eq_mulHeight _ hc,
    Module.finrank_self, Nat.cast_one, div_one,
    show (fun i => (z i : ℚ)) = Int.cast ∘ z from rfl, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz]

def arithmeticRoth_120 (N : ℕ) : Fin 3 → ℤ := ![1, N, (N : ℤ) ^ 2]

theorem aIdentity_177 (N : ℕ) (hN : 1 ≤ N) (a b c : ℤ) (ha : |a| < N)
    (hb : |b| < N) (h : a + b * N + c * (N : ℤ) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have inlInr : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(b + c * N), by linear_combination h⟩ ha
  subst ha0
  have h' : b + c * N = 0 := by
    have h2 : (N : ℤ) * (b + c * N) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left inlInr
  have hb0Impl : b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-c, by linear_combination h'⟩ hb
  subst hb0Impl
  refine ⟨rfl, rfl, ?_⟩
  have h3 : c * N = 0 := by linear_combination h'
  exact (mul_eq_zero.mp h3).resolve_right inlInr

theorem logLeAffineHeight (N : ℕ) (hN : 1 ≤ N) (y : Fin 3 → ℚ) (hy : y ≠ 0)
    (hyx : y ⬝ᵥ (fun i => (arithmeticRoth_120 N i : ℚ)) = 0) : Real.log N ≤ affineHeight y := by
  obtain ⟨c, z, hc, hz, hyz⟩ := univDistinct_2 y hy
  subst hyz
  rw [affineHeightEqLog_3 c z hc hz]
  have hrel : z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 = 0 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, arithmeticRoth_120,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hyx
    push_cast at hyx
    have h1 : c * (((z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 : ℤ)) : ℚ) = 0 := by
      push_cast
      linear_combination hyx
    exact_mod_cast (mul_eq_zero.mp h1).resolve_left hc
  have hM : ∀ i, |z i| ≤ ⨆ j, |z j| := fun i =>
    le_ciSup (Set.finite_range fun j => |z j|).bddAbove i
  have hNM : (N : ℤ) ≤ ⨆ j, |z j| := by
    refine not_lt.mp fun hlt => ?_
    obtain ⟨h0, h1, h2⟩ := aIdentity_177 N hN (z 0) (z 1) (z 2)
      ((hM 0).trans_lt hlt) ((hM 1).trans_lt hlt) hrel
    have h3 : Finset.univ.gcd z = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by fin_cases i <;> assumption
    rw [hz] at h3
    exact one_ne_zero h3
  exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNM)

theorem powIdentity_769 (N : ℕ) (hN : 1 ≤ N) : arithmeticRoth_4 (arithmeticRoth_120 N) = (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hPowBound_4 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hj : |((arithmeticRoth_120 N 2 : ℤ) : ℝ)| = (N : ℝ) ^ 2 := by
    show |((((N : ℤ) ^ 2) : ℤ) : ℝ)| = _
    push_cast
    exact abs_of_nonneg (by positivity)
  refine mIdentity_42 _ _ 2 hj fun i => ?_
  fin_cases i
  · show |(((1 : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_one, abs_one]
    exact hN2
  · show |(((N : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_natCast, Nat.abs_cast]
    exact hPowBound_4
  · exact hj.le

theorem singleEqOne_3 : listHeightLog singleInProof_40 = 1 := by
  unfold listHeightLog
  rw [listHeightEqZero, logEqZero_11]
  norm_num

theorem singleDistinct (A : ℕ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∀ y : Fin 3 → ℚ, y ≠ 0 → affineHeight y ≤ A * listHeightLog singleInProof_40 → y ⬝ᵥ x ≠ 0) ∧
      (A : ℝ) * listHeightLog singleInProof_40 < affineHeight x := by
  obtain ⟨N, hN, hB⟩ := oneLeLog_36 ((A : ℝ) * listHeightLog singleInProof_40)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun i => (arithmeticRoth_120 N i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [arithmeticRoth_120] at this
  · intro y hy hyA hyx
    have := logLeAffineHeight N hN y hy hyx
    linarith
  · rw [affineHeightEqLog_2 (arithmeticRoth_120 N) 0 (by simp [arithmeticRoth_120]), powIdentity_769 N hN]
    exact hB.trans_le (Real.log_le_log (by linarith) (by nlinarith))

end Arithmetic.Roth.Subspace
