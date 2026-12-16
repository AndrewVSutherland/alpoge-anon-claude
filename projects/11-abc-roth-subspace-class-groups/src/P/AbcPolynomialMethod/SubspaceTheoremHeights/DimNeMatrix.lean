import P.AbcPolynomialMethod.SubspaceTheoremHeights.MvPolynomialGtBit
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.CastLEProdNonnegTheory
open Arithmetic Arithmetic.Roth.Subspace
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem infiniteNormNonneg (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

theorem finiteNormNonneg (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
theorem infiniteNormCons_2 (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ infiniteNorm w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

theorem finiteNormCons_2 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ finiteNorm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

theorem mulSupportGtFiniteNorm {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => finiteNorm v x).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v hvImpl
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply hvImpl
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (finiteNormCons_2 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

theorem oneBound_9 (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha

theorem houseBound_2 (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)

theorem finiteNormLeOne (v : FinitePlace K) {x : Fin n → K} (hx : ∀ i, IsIntegral ℤ (x i)) :
    finiteNorm v x ≤ 1 :=
  Real.iSup_le (fun i => oneBound_9 v (hx i)) zero_le_one

theorem multLeFinrank {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem finitePlaceIdentity_4 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, finiteNorm v x) = ∏ v ∈ F, finiteNorm v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := mulSupportGtFiniteNorm hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v hvImpl => by simp [hvImpl], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v hvImpl => by simp [hvImpl]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v hvImpl => by simp [hvImpl]

open Classical in
theorem infiniteNormLeMult {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * infiniteNorm w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ finiteNorm v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * relativeLogHeight x) := by
  classical
  obtain ⟨F, uniformPoints_4, hMvPolynomialEqZero_3, hstalk⟩ := finitePlaceIdentity_4 hx hy B
  have hP := prod_abs_eq_one hy
  rw [hMvPolynomialEqZero_3, ← Finset.prod_sdiff uniformPoints_4, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : relativeLogHeight x = ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) * ∏ w ∈ A, infiniteNorm w x ^ w.mult) *
      ((∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, finiteNorm v x) := by
    rw [relativeLogHeight, hstalk, Finset.prod_sdiff uniformPoints_4, Finset.prod_sdiff (Finset.subset_univ A)]
  have ha2Impl : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, finiteNorm v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w x) _)
      (Finset.prod_nonneg fun v _ => finiteNormNonneg v x)
  have ha1Impl : 0 ≤ ∏ w ∈ A, w y ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w
      y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have hc2Impl : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
        ∏ v ∈ F \ B, finiteNorm v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha2Impl ha1Impl) (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg hc2Impl hX2) ha1Impl)
      _ = _ := by ring
  calc (∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x
      = ((∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, infiniteNorm w x ^ w.mult) *
            ∏ v ∈ F \ B, finiteNorm v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring

omit [NumberField K] in
theorem infiniteNormEqOne (w : InfinitePlace K) : infiniteNorm w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [infiniteNorm]

theorem finiteNormEqOne_2 (v : FinitePlace K) : finiteNorm v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [finiteNorm]

theorem relativeLogHeightEqOne : relativeLogHeight (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [relativeLogHeight, infiniteNormEqOne, finiteNormEqOne_2]

open Classical in
theorem oneLeMult {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := infiniteNormLeMult (x := fun _ : Fin 1 => (1 : K)) (fun h => one_ne_zero
      (congrFun h 0)) hz hc
    (fun w => by rw [infiniteNormEqOne, mul_one]; exact hinf w)
    (fun v => by rw [finiteNormEqOne_2]; exact oneBound_9 v hzi) A B
  simpa [infiniteNormEqOne, finiteNormEqOne_2, relativeLogHeightEqOne] using h

theorem relativeLogHeightLeInfiniteNorm {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    relativeLogHeight x ≤ (∏ w, infiniteNorm w x ^ w.mult) * ∏ v ∈ B, finiteNorm v x := by
  classical
  obtain ⟨F, uniformPoints_4, -, hstalk⟩ := finitePlaceIdentity_4 hx one_ne_zero B
  rw [relativeLogHeight, hstalk, ← Finset.prod_sdiff uniformPoints_4]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNormNonneg w x) _)
  calc (∏ v ∈ F \ B, finiteNorm v x) * ∏ v ∈ B, finiteNorm v x ≤ 1 * ∏ v ∈ B, finiteNorm v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => finiteNormNonneg v x)
          fun v _ => finiteNormLeOne v hxi) (Finset.prod_nonneg fun v _ => finiteNormNonneg v x)
    _ = _ := one_mul _


omit [NumberField K] in
theorem dimNeMatrix {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hvImpl : NumberFieldMatrixCondition_12 v κ)
    (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K) (f : Fin n → Fin R)
    (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K) (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : dimInProof_4 (castLEInProof x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R, dimInProof_6 L J ⬝ᵥ dimInProof_4 (castLEInProof x k hk) = 0 →
      dimInProof_6 L J ⬝ᵥ y = 0) (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      dimInProof_6 L (fun a => f (cardOrderEmbOfFin n k J a)) ⬝ᵥ dimInProof_4 (castLEInProof x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((matrixInProof_120 k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (dimInProof_6 L (fun a => f (cardOrderEmbOfFin n k J a)) ⬝ᵥ dimInProof_4 (castLEInProof x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (cardOrderEmbOfFin n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with hBdefImpl
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hAlgebraMapEqEval
  set ω := dimInProof_4 (castLEInProof x k hk) with expInProof_161
  set Y := ⨆ l, v (y l) with hAlgebraMapEqAeval
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have hYEqSingle : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [hBdefImpl, hAlgebraMapEqEval, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, dimInProof_6 L (fun a => f (cardOrderEmbOfFin n k J a)) ⬝ᵥ ω = (matrixInProof_120 k B *ᵥ ω) J :=
    fun J => (matrixEqDim L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (cardOrderEmbOfFin n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have hMaxIdentity_5 : ∀ J : Fin (n.choose k), 0 < ∏ b, β (cardOrderEmbOfFin n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have hNeInProof : (Finset.univ.filter fun J : Fin (n.choose k) => (matrixInProof_120 k B *ᵥ ω) J ≠
      0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (yEqZero_5 hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, hminImpl⟩ := Finset.exists_min_image _ (fun J => ∏ b, α (cardOrderEmbOfFin n k J b)) hNeInProof
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ hminImpl
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((matrixInProof_120 k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [matrixEqDim, dotProduct]
    have h := hvImpl (Fin (n.choose k))
      (fun I' => dimInProof_6 L (fun a => f (cardOrderEmbOfFin n k J a)) I' * y I') ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (hYEqSingle I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := detLeFactorial hvImpl
          (Matrix.of fun a b => L (f (cardOrderEmbOfFin n k J b)) (cardOrderEmbOfFin n k I' a)) (fun _ => c) (fun _ => 1)
          (fun _ => hc) (fun _ => zero_le_one) (fun a b => by simpa using hL _ _)
        simpa [dimInProof_6, dimInProof_4] using this)
    simpa [Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have hE0 : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set powerSeries := (κ k.factorial * E ^ k * ((∏ a, β (cardOrderEmbOfFin n k I a))⁻¹ * (∏ b, α (cardOrderEmbOfFin n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with hT0Impl
  have hAlgebraMapNeMapNeZero_2 : 0 ≤ powerSeries :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hE0 _))
      (mul_nonneg (inv_nonneg.mpr (hMaxIdentity_5 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have htermImpl : ∀ J, v (matrixInProof_120 k (adjugate (B * X)) I J * (matrixInProof_120 k B *ᵥ y) J) ≤ powerSeries := by
    intro J
    by_cases hJImpl : (matrixInProof_120 k B *ᵥ ω) J = 0
    · have h0 : (matrixInProof_120 k B *ᵥ y) J = 0 := by
        rw [matrixEqDim]
        exact hy _ (by rw [hθ]; exact hJImpl)
      rw [h0, mul_zero, map_zero]
      exact hAlgebraMapNeMapNeZero_2
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hE0 _))
          (mul_nonneg (inv_nonneg.mpr (hMaxIdentity_5 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (matrixLeFactorial_2 hvImpl hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (hMaxIdentity_5 I).le)) (mul_nonneg (hκ _) (pow_nonneg hE0 _))
      exact inv_anti₀ (hPα J₀) (hminImpl J hJImpl)
  have hδ : B.det ^ k * (matrixInProof_120 k (adjugate X) *ᵥ y) I =
      ∑ J, matrixInProof_120 k (adjugate (B * X)) I J * (matrixInProof_120 k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (detEqMatrix_5 k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (matrixInProof_120 k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * powerSeries := by
    rw [hδ]
    simpa [Fintype.card_fin] using hvImpl (Fin (n.choose k)) _ powerSeries hAlgebraMapNeMapNeZero_2 htermImpl
  have hBStrictBound : v ((matrixInProof_120 k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (cardOrderEmbOfFin n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [expInProof_161, ← (matrixIdentity_99 K n k B B).2.2 (castLEInProof x k hk)]
    exact detLeFactorial hvImpl _ (fun a => α (cardOrderEmbOfFin n k J₀ a)) (fun b => β (Fin.castLE hk b))
      (fun _ => (hα _).le) (fun _ => (hβ _).le) (fun a b => by simpa [castLEInProof] using hG _ _)
  have hNeIdentity_4 := (hPα J₀).ne'
  have hWeightNotMem := (hMaxIdentity_5 I).ne'
  calc v B.det ^ k * v ((matrixInProof_120 k (adjugate X) *ᵥ y) I) *
        v (dimInProof_6 L (fun a => f (cardOrderEmbOfFin n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (matrixInProof_120 k (adjugate X) *ᵥ y) I) * v ((matrixInProof_120 k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * powerSeries) *
        (κ k.factorial * ((∏ a, α (cardOrderEmbOfFin n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum hBStrictBound (v.nonneg _) (mul_nonneg (hκ _) hAlgebraMapNeMapNeZero_2)
    _ = _ := by
        rw [hT0Impl, hE]
        field_simp
        ring

end ExplicitBounds.SubspaceTheorem.CastLEProdNonnegTheory
