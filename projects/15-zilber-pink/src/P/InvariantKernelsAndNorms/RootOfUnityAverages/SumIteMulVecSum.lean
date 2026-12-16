import P.PureShimuraVarieties.HermitianSymmetricDomains.MulVecSumNil
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetMatrix
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset
variable {n : ℕ} {L : LieLattice n} {y b v : Fin n → ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

theorem lieIff_5 : b ∈ Lie.pp L y ↔ PpImpl L y b := by
  rw [iffMatrixAddMulVec, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
theorem MatrixDecData.injectiveSumComp {κ : Type} [Fintype κ] (o : MatrixDecData L y e) (σ : κ ≃ ι) : MatrixDecData L y (e ∘ σ) :=
  ⟨fun i j => ⟨(o.mvPolynomialNeAeval _ _).1, fun d => (o.mvPolynomialNeAeval _ _).2 (σ.injective.ne d)⟩, fun i => by
    have := o.sumMemSubmodule_2 (σ i)
    rwa [← σ.sum_comp] at this, fun i => o.sl2 _⟩
theorem singleIdentity_93 [DecidableEq ι] (i : ι) : HsImpl L y e (Pi.single i 1) = fderivEqZero L y (e i) := by
  rw [HsImpl, sum_eq_single i (fun j _ d => by rw [Pi.single_eq_of_ne d, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
variable (h : y ∈ pts L) (o : MatrixDecData L y e)
include h o
theorem MatrixDecData.matrixIdentity_707 (i : ι) : ad L ℝ (fderivEqZero L y (e i)) *ᵥ matrixInProof_21 L y *ᵥ e i = -(matrixInProof_21 L y *ᵥ e i) :=
  ((mulVecSmulColIdentity h _).mulEqDiagonal_2 h ((o.coeffEqConstantCoeff i).trans (one_smul ℝ _).symm)).trans (neg_one_smul _ _)
theorem MatrixDecData.matrixEqZero_122 {i j : ι} (d : i ≠ j) : ad L ℝ (fderivEqZero L y (e i)) *ᵥ matrixInProof_21 L y *ᵥ e j = 0 :=
  ((mulVecSmulColIdentity h _).mulEqDiagonal_2 h ((o.coeffIdentity_3 d).trans (zero_smul ℝ _).symm)).trans (by rw [neg_zero, zero_smul])
theorem MatrixDecData.matrixIdentity_750 (i : ι) : ad L ℝ (fderivEqZero L y (e i)) *ᵥ y = e i - matrixInProof_21 L y *ᵥ e i := by
  classical
  have := o.canonicalHeights_2 h (Pi.single i 1)
  rw [singleIdentity_93, zero_smul, y0Impl, mulVec_sub, sub_eq_zero, mulVec_sum] at this
  rw [this, sum_eq_single i (fun j _ d => by rw [mulVec_add, o.coeffIdentity_3 d.symm, o.matrixEqZero_122 h d.symm, add_zero]) (by simp),
    mulVec_add, o.coeffEqConstantCoeff, o.matrixIdentity_707 h, sub_eq_add_neg]
theorem MatrixDecData.mulEqZ_4 {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) {m : ℝ} (k : ad L ℝ (HsImpl L y e ε) *ᵥ v = m • v) (d : v ≠ 0) :
    ∃ z : ℤ, 2 * m = z := by
  classical
  let u : ι → Fin n → ℝ := fun i => if ε i = 1 then e i else matrixInProof_21 L y *ᵥ e i
  let w : ι → Fin n → ℝ := fun i => if ε i = 1 then matrixInProof_21 L y *ᵥ e i else e i
  have disjointCen := disjoint_filter_filter_not univ univ fun i => ε i = 1
  refine (impRightDepLe (L := L) (e := ∑ i, u i) (f := ∑ i, w i) (k := -(2 : ℝ)⁻¹ • HsImpl L y e ε) ?_ ?_ ?_ ?_ ?_ d ?_).2.1
  · rw [sumIdentity_409 fun i j d => ?_, HsImpl, smul_sum]
    · refine sum_congr rfl fun i _ => ?_
      simp only [u, w, fderivEqZero]
      split_ifs with a
      · rw [a]; module
      · rw [(t i).resolve_left a, mulVecDotProductEq]; module
    · simp only [u, w]
      split_ifs
      exacts [(o.mvPolynomialNeAeval i j).2 d, (o.mvPolynomialNeAeval i j).1, by rw [← (matrixInProof_71 h.1).colIdentity, (o.mvPolynomialNeAeval i j).1, mulVec_zero],
        by rw [mulVecDotProductEq, (o.mvPolynomialNeAeval j i).2 d.symm, neg_zero]]
  · rw [matrixMapSmulEq, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w]
    split_ifs with a
    · rw [o.relIndexIdentity h, a]; module
    · rw [o.hasDerivAtGtMul, (t i).resolve_left a]; module
  · rw [sum_ite, add_comm]; exact o.aevalEqZero_2 h _ _ disjointCen.symm
  · rw [matrixMapSmulEq, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u]
    split_ifs with a
    · rw [o.hasDerivAtGtMul, a]; module
    · rw [o.relIndexIdentity h, (t i).resolve_left a]; module
  · rw [sum_ite]; exact o.aevalEqZero_2 h _ _ disjointCen
  · rw [matrixMapSmulEq, smul_mulVec, k]; module
theorem MatrixDecData.powEqZero_17 {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) : ad L ℝ (HsImpl L y e ε) * (ad L ℝ (HsImpl L y e ε) ^ 2 - 1) *
    ((4 : ℝ) • ad L ℝ (HsImpl L y e ε) ^ 2 - 1) = 0 := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) ((mulVecSumSumNegDistrib (e := e) h ε).sym h)
  have := c.ext (id * (id ^ 2 - 1) * ((4 : ℝ) • id ^ 2 - 1)) 0 fun m q => by
    obtain ⟨v, d, k⟩ := c.mulEqDiagonal_2 m q
    have t' : ∀ i, |ε i| ≤ 1 := fun i => by rcases t i with a | a <;> simp [a]
    obtain ⟨z, hz⟩ := o.mulEqZ_4 h t k d
    have z1Impl : z ≤ 2 := by exact_mod_cast (by linarith [o.le h ε zero_le_one t' k d] : (z : ℝ) ≤ 2)
    have z2Impl : -2 ≤ z := by exact_mod_cast (by linarith [o.oneLeFinrank h ε zero_le_one t' k d] : -2 ≤ (z : ℝ))
    show m * (m ^ 2 - 1) * (4 * m ^ 2 - 1) = 0
    rw [show m = z / 2 by linarith]
    interval_cases z <;> norm_num
  simpa only [map_mul, map_sub, map_pow, map_smul, map_one, map_zero, c.id] using this
omit h o

theorem lieInProof_9 : Lie.MatrixIsHomogeneousCondition := by
  intro n L y h b hb
  have p := lieIff_5.1 hb
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  obtain ⟨T, t1, o, t2⟩ := spec h p c
  replace o := o.injectiveSumComp T.equivFin.symm
  rw [← T.equivFin.symm.sum_comp] at t2
  have t3Impl := fun a => t1 _ (T.equivFin.symm a).2
  generalize hτ : (fun a => (T.equivFin.symm a).1) = τ
  replace hτ := congrFun hτ
  simp only [Function.comp_def, hτ] at o t2 t3Impl
  have he := fun a => c.mulVecMulVecSmulMulVecEq (τ a) y
  refine ⟨_, τ, fun a => fderivEqZero L y (c.E (τ a) *ᵥ y), ⟨t2, fun a => ⟨(t3Impl a).1, fun z => (t3Impl a).2 ?_, lieIff_5.2 (mulVecSmulColIdentity h _), ?_⟩,
    fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ⟨fun m a => ?_, fun m => ⟨hb, ?_⟩⟩, fun U s hU m a => ?_⟩
  · rw [← o.coeffEqConstantCoeff a, z, valueEqZero, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.matrixIdentity_750 h, mulVec_sub, o.coeffEqConstantCoeff, o.matrixIdentity_707 h, mulVec_sub, mulVec_neg, o.coeffEqConstantCoeff,
      o.matrixIdentity_707 h, neg_neg]
  · have := o.prodMemF h (Pi.single a 1) (Pi.single a' 1)
    rwa [singleIdentity_93, singleIdentity_93] at this
  · rw [Lie.colIdentity, Lie.colIdentity, o.matrixIdentity_750 h, mulVec_sub, o.coeffIdentity_3 d, o.matrixEqZero_122 h d, sub_self]
  · have := o.powEqZero_17 h (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [HsImpl, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := aPosInProof (matrixPosDef h) m.2 (a := 1 - τ a * τ a) (by
      rw [sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, sub_smul, one_smul]) (t3Impl a).2
    nlinarith [(t3Impl a).1]
  · have := c.pos (1 - id ^ 2) fun a q => by
      obtain ⟨v, d, k⟩ := c.mulEqDiagonal_2 a q
      replace k := (congrArg (ad L ℝ · *ᵥ v) t2).symm.trans k
      have n1 : ‖τ‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => (abs_of_pos (t3Impl i).1).trans_lt (m i)
      have k1Impl := o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      have k2Impl := o.oneLeFinrank h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      show 0 < 1 - a ^ 2
      nlinarith
    rwa [map_sub, map_one, map_pow, c.id] at this
  · have cm : c.E (τ a) * ad L ℝ b = ad L ℝ b * c.E (τ a) := by
      have := (Commute.all (fun x => by classical exact if x = τ a then (1 : ℝ) else 0) id).map c.F
      rwa [c.id] at this
    have e1 : c.E (τ a) *ᵥ y ∈ U := by
      rw [← U.smul_mem_iff (t3Impl a).1.ne', ← he, mulVec_mulVec, ← cm, ← mulVec_mulVec, mulVecDotProductEq]
      exact c.adjoinLeSubmodule (s b m) _ _ (neg_mem (hU b m))
    refine U.smul_mem _ (s _ e1 _ ?_)
    rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem e1 (U.smul_mem _ (hU _ (hU _ e1)))

end PureShimura.L
