import P.SiegelModularVarieties.UniformizingMaps.FromRowsMulVecToRows

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.ComapIdentityIsGaloisCondition
open Matrix Complex PureShimura
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData pNeEval ofRealIdentity coefficientNormImpl matrixInProof_36 matrixInProof_37)
open SiegelModularVarieties.SequenceOfBlowupsCondition (isTranscendenceBasisEqTrdeg sym)
open OptimalSubvarieties (analyticAtIdentity bkImpl SubringSubalgebraCondition MorGtIsSymmCondition DetMatrixCondition matrixInProof_12 rankLeMinpoly morGt ssImpl detEqUniv subringInProof_9 subalgebraInProof_3 e3Impl)
variable {ι a b c d : Type} {z : ι → ℝ} {R : Subalgebra ℂ (ι → ℂ)} {g r : ℕ}
theorem up {C X : ℝ} {N N' : ℕ} (h : N ≤ N') : C * (1 + |X|) ^ N ≤ |C| * (1 + |X|) ^ N' :=
  mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (by simp) h) (by positivity) (abs_nonneg C)
def PbImpl (z : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, ‖f t‖ ≤ C * (1 + |z t|) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => (norm_mul_le _ _).trans
    ((mul_le_mul (h t) (h' t) (norm_nonneg _) ((norm_nonneg _).trans (h t))).trans_eq (by ring))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun t => (norm_add_le _ _).trans
    ((add_le_add ((h t).trans (up (N.le_add_right N'))) ((h' t).trans (up (N'.le_add_left N)))).trans_eq (by ring))⟩
  algebraMap_mem' c := ⟨‖c‖, 0, fun t => by simp⟩
def PrImpl (z X : ι → ℝ) : Prop := (fun t => (X t : ℂ)) ∈ PbImpl z
theorem smImpl [Fintype a] {f : a → ι → ℂ} (h : ∀ k, f k ∈ R) : (fun t => ∑ k, f k t) ∈ R := Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
variable {X Y : ι → ℝ} {f : ι → ℂ}
theorem PrImpl.le (h : PrImpl z X) (e : ∀ t, ‖f t‖ ≤ X t) : f ∈ PbImpl z :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans ((norm_real _).ge.trans (h t)))
theorem finrankEqProd (h : f ∈ PbImpl z) : PrImpl z fun t => ‖f t‖ := h.imp fun _ h => h.imp fun _ h t => by simpa using h t
theorem PrImpl.add (h : PrImpl z X) (h' : PrImpl z Y) : PrImpl z fun t => X t + Y t := by simp only [PrImpl, ofReal_add]; exact add_mem h h'
theorem evalIdentity_12 (x : ℝ) : PrImpl z fun _ => x := (PbImpl z).algebraMap_mem _
theorem PrImpl.mprInProof [Fintype a] {X : a → ι → ℝ} (h : ∀ k, PrImpl z (X k)) : PrImpl z fun t => ∑ k, X k t := by simpa only [PrImpl, ofReal_sum] using smImpl h
theorem PrImpl.finrankEqSubmodule (h : PrImpl z X) (C : ℝ) (N : ℕ) : PrImpl z fun t => C * X t ^ N := by
  simp only [PrImpl, ofReal_mul, ofReal_pow]; exact mul_mem (evalIdentity_12 C) (pow_mem h N)
theorem normedFieldEqNorm [Fintype a] {p : ι → a → ℂ} (h : ∀ k, (fun t => p t k) ∈ PbImpl z) : PrImpl z fun t => ‖p t‖ := (PrImpl.mprInProof fun k => finrankEqProd (h k)).le fun t => by
  rw [norm_real, norm_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => Finset.single_le_sum (fun k _ => norm_nonneg (p t k)) (Finset.mem_univ k)
def PrimrecConstCondition (R : Subalgebra ℂ (ι → ℂ)) (F : ι → Matrix a b ℂ) : Prop := ∀ i j, (fun t => F t i j) ∈ R
variable {F F' : ι → Matrix a b ℂ}
theorem PrimrecConstCondition.mul [Fintype b] {F' : ι → Matrix b c ℂ} (h : PrimrecConstCondition R F) (h' : PrimrecConstCondition R F') : PrimrecConstCondition R fun t => F t * F' t :=
  fun i j => smImpl fun k => mul_mem (h i k) (h' k j)
theorem PrimrecConstCondition.relIndexNeZero (h : PrimrecConstCondition (PbImpl z) F) (i j) : PrImpl z (fun t => (F t).map re i j) ∧ PrImpl z fun t => (F t).map im i j :=
  ⟨(finrankEqProd (h i j)).le fun _ => (norm_real _).trans_le (abs_re_le_norm _), (finrankEqProd (h i j)).le fun _ => (norm_real _).trans_le (abs_im_le_norm _)⟩
theorem oneLeTrace [Fintype a] [Fintype b] {f : a → b → ℝ} (h : ∀ i j, 0 ≤ f i j) (i j) : f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => h i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h i j) (Finset.mem_univ i))
theorem pderivEqCoeff_3 {Y : FlipCondition g ℝ} (h : Y.PosDef) (i j) : |Y i j| ≤ Y i i + Y j j := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have s : Y j i = Y i j := congrFun (congrFun h.1 i) j
  simp [mulVec_add, mulVec_sub, s] at a b
  exact abs_le.2 ⟨by linarith [h.diag_pos (i := i), h.diag_pos (i := j)], by linarith [h.diag_pos (i := i), h.diag_pos (i := j)]⟩
theorem mvPolynomialEqAeval_17 {Y : FlipCondition g ℝ} (h : Y.PosDef) {B : ℝ} (p : 0 < B) (b : ∑ i, ∑ j, |Y⁻¹ i j| ≤ B) (m : MatrixMvPolynomialCondition g ℝ) : m ⬝ᵥ m ≤ B * (m ⬝ᵥ Y *ᵥ m) := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (B • m - Y⁻¹ *ᵥ m)
  have e : Y *ᵥ Y⁻¹ *ᵥ m = m := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have s : (Y⁻¹ *ᵥ m) ⬝ᵥ Y *ᵥ m = m ⬝ᵥ m := by rw [dotProduct_mulVec, ← mulVec_transpose, show Yᵀ = Y from h.1, e]
  have q : ∀ i, m i * m i ≤ m ⬝ᵥ m := fun i => Finset.single_le_sum (fun k _ => mul_self_nonneg (m k)) (Finset.mem_univ i)
  have k : (Y⁻¹ *ᵥ m) ⬝ᵥ m ≤ (∑ i, ∑ j, |Y⁻¹ i j|) * (m ⬝ᵥ m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith [q i, q j, mul_self_nonneg (m i + m j)],
      by nlinarith [q i, q j, mul_self_nonneg (m i - m j)]⟩) (abs_nonneg _)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, s, smul_eq_mul] at a
  have n : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun k _ => mul_self_nonneg (m k)
  exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right b n]) p
theorem aevalEqPolynomial_2 {G : ℕ} {τ : Pt G} (h : τ.IsSymm) : sym (isTranscendenceBasisEqTrdeg τ) = τ := by
  ext i j
  simp only [sym, isTranscendenceBasisEqTrdeg, of_apply]
  split_ifs
  exacts [rfl, h.apply i j]
theorem matrixInl_3 {τ : ι → Pt g} (m : ∀ t, τ t ∈ pNeEval g) (h : ∀ i j, PrImpl z fun t => ofRealIdentity (τ t) i j) : PrimrecConstCondition (PbImpl z) τ := by
  have y : PrimrecConstCondition (PbImpl z) fun t => matrixInProof_12 ((τ t).map im) := fun i j =>
    ((finrankEqProd (h (.inl i) (.inr i))).add (finrankEqProd (h (.inl j) (.inr j)))).le fun t => by
      have k : ∀ i, (τ t).map im i i ≤ ‖(ofRealIdentity (τ t) (.inl i) (.inr i) : ℂ)‖ := fun i => by
        have := ((m t).2.inv.posSemidef.mul_mul_conjTranspose_same ((τ t).map re)).diag_nonneg (i := i)
        rw [show ((τ t).map re)ᴴ = (τ t).map re from (m t).1.map re] at this
        exact (le_add_of_nonneg_right this).trans ((neg_neg _).ge.trans ((neg_le_abs _).trans (norm_real _).ge))
      exact (norm_real _).trans_le ((pderivEqCoeff_3 (m t).2 i j).trans (add_le_add (k i) (k j)))
  have x := PrimrecConstCondition.mul (F := fun t => matrixInProof_12 ((τ t).map re * ((τ t).map im)⁻¹)) (fun i j => h (.inl i) (.inl j)) y
  intro i j
  convert add_mem (x i j) ((PbImpl z).smul_mem (y i j) I) using 2 with t
  change _ = (matrixInProof_12 _ * matrixInProof_12 _ : Pt g) i j + _
  rw [← zMod_10, nonsing_inv_mul_cancel_right _ _ (m t).2.det_pos.ne'.isUnit]
  simp [matrixInProof_12, mul_comm I]
theorem matrixEqFinitePlace (M : SubringSubalgebraCondition) (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition) {T : ι → Pt (g + r)} (m : ∀ t, T t ∈ detEqUniv g r) (h : PrimrecConstCondition (PbImpl z) fun t => OptimalSubvarieties.grImpl (T t))
    {S : subalgebraInProof_3 r ℝ} (s : ∀ t, (ssImpl (T t)).map im = S) {F} (hF : OptimalSubvarieties.UniformizingMaps.AnalyticOnNhdCondition_2 F) : (fun t => F (isTranscendenceBasisEqTrdeg (T t))) ∈ PbImpl z := by
  have k := h.relIndexNeZero
  simp only [fun t => (morGtIdentity_8 M NumberFieldValuationCondition (m t)).1, fun t => (morGtIdentity_8 M NumberFieldValuationCondition (m t)).2] at k
  have c : ∀ i j, PrImpl z fun t => ofRealIdentity (rankLeMinpoly (T t)) i j := fun i j => by simpa only [inlIdentity_56] using (k (e3Impl g r (.inl i)) (e3Impl g r (.inl j))).1
  have v : PrimrecConstCondition (PbImpl z) fun t => matrixInProof_12 (morGt (T t)) := fun i j => show PrImpl z fun t => morGt (T t) i j by
    simpa only [inlIdentity_18] using (k (e3Impl g r (.inl i)) (e3Impl g r (.inr (.inr j)))).2
  have τ := matrixInl_3 (fun t => (m t).2) c
  have σ : PrimrecConstCondition (PbImpl z) fun t => ssImpl (T t) := fun i j => by
    convert add_mem ((PbImpl z).smul_mem (k (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j)))).2 2⁻¹) ((PbImpl z).algebraMap_mem (S i j * I))
      using 2 with t
    simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols, ← s t]
  have w := PrimrecConstCondition.mul (F := fun t => matrixInProof_36 (rankLeMinpoly (T t))) (by
    rintro i (j | j)
    exacts [(PbImpl z).algebraMap_mem _, neg_mem (τ i j)]) v
  have u := PrimrecConstCondition.mul (F := fun t => (matrixInProof_12 (morGt (T t)).toRows₂)ᵀ) (fun i j => v (.inr j) i) w
  have u' := PrimrecConstCondition.mul (F := fun t => (matrixInProof_36 (rankLeMinpoly (T t)) * matrixInProof_12 (morGt (T t)))ᵀ) (F' := fun t => matrixInProof_12 (morGt (T t)).toRows₂) (fun i j => w j i)
    fun i j => v (.inr i) j
  have a : PrimrecConstCondition (PbImpl z) T := fun i j => by
    rw [funext fun t => congrFun (congrFun ((M3Impl g r).1 _ (m t)).1.symm i) j]
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [OptimalSubvarieties.mvPolynomialEqAeval, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [τ i j, w i j, w j i, sub_mem (σ i j) ((PbImpl z).smul_mem (add_mem (u i j) (u' i j)) _)]
  obtain ⟨-, C, N, hF⟩ := hF
  refine ((((evalIdentity_12 (1 + ∑ i, ∑ j, Real.exp |S i j|)).add (.mprInProof fun i => .mprInProof fun j => finrankEqProd (a i j))).add
    (.mprInProof fun i => .mprInProof fun j => finrankEqProd (c (.inr i) (.inl j)))).finrankEqSubmodule C N).le fun t => ?_
  have p1 : 0 ≤ ∑ i, ∑ j, Real.exp |S i j| := by positivity
  have p2 : 0 ≤ ∑ i, ∑ j, ‖T t i j‖ := by positivity
  have p3Impl : 0 ≤ ∑ i, ∑ j, ‖(ofRealIdentity (rankLeMinpoly (T t)) (.inr i) (.inl j) : ℂ)‖ := by positivity
  have q := oneLeTrace fun i j => norm_nonneg (T t i j)
  refine hF _ ((aevalEqPolynomial_2 (m t).1).symm ▸ m t :) _ (by linarith) ?_
  rw [OptimalSubvarieties.UniformizingMaps.SymExpCondition, SiegelModularVarieties.SequenceOfBlowupsCondition.TotalDegreeCondition, aevalEqPolynomial_2 (m t).1, aevalEqPolynomial_2 (τ := rankLeMinpoly (T t)) (m t).2.1]
  refine ⟨⟨fun p => (q _ _).trans (by linarith), mvPolynomialEqAeval_17 (m t).2.2 (by linarith) ?_⟩, fun p => (q _ _).trans (by linarith), fun i j => ?_⟩
  · simp only [norm_real]
    exact le_add_of_nonneg_left (by linarith)
  · rw [show (ssImpl (T t) i j).im = S i j from congrFun (congrFun (s t) i) j]
    linarith [oneLeTrace (fun i j => (Real.exp_pos |S i j|).le) i j]
end MixedShimura.ComapIdentityIsGaloisCondition
