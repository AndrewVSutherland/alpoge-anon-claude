module
public import P.SmallPlaneModels.FunctionFieldReduction.LinearIndependentIffLinearIndependent

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}

variable {ι : Type} {x : L} {y : ι → L}

theorem powGt_104 (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent cardFactorial⟮R.existsPresheafStalk x⟯ fun j => R.existsPresheafStalk (y j)) :
    R.UnivSupCondition_3 fun q : ℕ × ι => x ^ q.1 * y q.2 := by
  have hxo := powGt_40 (R := R) hx
  refine ⟨fun q => mul_mem (hxo.mem q.1) (hy q.2), ?_⟩
  have hg : LinearIndependent cardFactorial fun i : ℕ => AdjoinSimple.gen cardFactorial (R.existsPresheafStalk x) ^ i := by
    refine LinearIndependent.of_comp (cardFactorial⟮R.existsPresheafStalk x⟯.val.toLinearMap) ?_
    convert hxo.linearIndependent using 1
    ext i
    simp [powIdentity_31]
  convert linearIndependent_smul hg hli using 1
  ext q
  simp [huHcardIdentity_2 (hxo.mem q.1) (hy q.2), powIdentity_31, Algebra.smul_def]

private theorem aevalEqRange_9 (s : Finset ι) (c : ι → k[X]) {N : ℕ} (hN : ∀ j ∈ s, (c j).natDegree < N) :
    ∑ j ∈ s, aeval x (c j) * y j = ∑ q ∈ Finset.range N ×ˢ s, (c q.2).coeff q.1 • (x ^ q.1 * y q.2) := by
  rw [Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [aeval_eq_sum_range' (hN j hj), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _

private theorem natDegreeLtSup (s : Finset ι) (c : ι → k[X]) :
    ∀ j ∈ s, (c j).natDegree < s.sup (fun j => (c j).natDegree) + 1 :=
  fun _ hj => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (c j).natDegree) hj)

private theorem algebraMapLeAeval_4 (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent cardFactorial⟮R.existsPresheafStalk x⟯ fun j => R.existsPresheafStalk (y j)) (s : Finset ι) (c : ι → k[X]) {j : ι}
    (hj : j ∈ s) (i : ℕ) :
    R.valuationValueGroup (algebraMap k L ((c j).coeff i)) ≤ R.valuationValueGroup (∑ j ∈ s, aeval x (c j) * y j) := by
  have hN := natDegreeLtSup s c
  by_cases hi : i < s.sup (fun j => (c j).natDegree) + 1
  · rw [aevalEqRange_9 s c hN]
    exact (powGt_104 hx hy hli).algebraMapLeAeval _ (fun q => (c q.2).coeff q.1) (i := (i, j))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hj⟩)
  · rw [coeff_eq_zero_of_natDegree_lt ((hN j hj).trans_le (not_lt.mp hi)), map_zero, map_zero]
    exact zero_le

private theorem aevalEqAlgebraMap_70 (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent cardFactorial⟮R.existsPresheafStalk x⟯ fun j => R.existsPresheafStalk (y j)) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k[X]) :
    ∃ j ∈ s, ∃ i, R.valuationValueGroup (∑ j ∈ s, aeval x (c j) * y j) = R.valuationValueGroup (algebraMap k L ((c j).coeff i)) := by
  rw [aevalEqRange_9 s c (natDegreeLtSup s c)]
  obtain ⟨q, hq, e⟩ := (powGt_104 hx hy hli).sumEqAlgebraMap_4
    ((Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)).product hs) (fun q => (c q.2).coeff q.1)
  exact ⟨q.2, (Finset.mem_product.mp hq).2, q.1, e⟩

private theorem valueEqZero_1063 (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent cardFactorial⟮R.existsPresheafStalk x⟯ fun j => R.existsPresheafStalk (y j)) {s : Finset ι} {c : ι → k[X]}
    (h : ∑ j ∈ s, aeval x (c j) * y j = 0) {j : ι} (hj : j ∈ s) : c j = 0 := by
  ext i
  have := algebraMapLeAeval_4 hx hy hli s c hj i
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
  rw [coeff_zero]
  exact FaithfulSMul.algebraMap_injective k L (by rw [this, map_zero])

private theorem aevalDistinct_7 {g : L} (hg : g ∈ k⟮x⟯) :
    ∃ r q : k[X], aeval x q ≠ 0 ∧ g * aeval x q = aeval x r := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff (F := k) g).mp hg
  by_cases hq : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨r, q, hq, div_mul_cancel₀ _ hq⟩

theorem linearIndependentGtAlgebraMap_2 (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) (hy : ∀ j, y j ∈ R.W)
    (hli : LinearIndependent cardFactorial⟮R.existsPresheafStalk x⟯ fun j => R.existsPresheafStalk (y j)) : LinearIndependent k⟮x⟯ y := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg j hj => ?_
  choose r q hq hrq using fun l => aevalDistinct_7 (x := x) (g l).2
  have hQ : ∏ l ∈ s, aeval x (q l) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => hq l
  have key : ∀ l ∈ s, (g l : L) * ∏ m ∈ s, aeval x (q m) = aeval x (r l * ∏ m ∈ s.erase l, q m) := by
    intro l hl
    rw [← Finset.mul_prod_erase s _ hl, ← mul_assoc, hrq l, map_mul, map_prod]
  have hg' : ∑ l ∈ s, (g l : L) * y l = 0 := by simpa only [Algebra.smul_def, IntermediateField.algebraMap_apply] using hg
  have hsum : ∑ l ∈ s, aeval x (r l * ∏ m ∈ s.erase l, q m) * y l = 0 := by
    calc _ = ∑ l ∈ s, ((g l : L) * ∏ m ∈ s, aeval x (q m)) * y l :=
          Finset.sum_congr rfl fun l hl => by rw [← key l hl]
      _ = (∏ m ∈ s, aeval x (q m)) * ∑ l ∈ s, (g l : L) * y l := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [hg', mul_zero]
  have h0 : (g j : L) * ∏ m ∈ s, aeval x (q m) = 0 := by
    rw [key j hj, valueEqZero_1063 hx hy hli hsum hj, map_zero]
  exact_mod_cast (mul_eq_zero.mp h0).resolve_right hQ

theorem finrankBound_43 [submoduleInProof_4 k L] (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) :
    finrank cardFactorial⟮R.existsPresheafStalk x⟯ FrameCondition ≤ finrank k⟮x⟯ L := by
  have := finiteDimensionalInProof (transcendentalInProof (R := R) hx)
  let b := Basis.ofVectorSpace cardFactorial⟮R.existsPresheafStalk x⟯ FrameCondition
  choose y hy hyr using fun j => bIdentity_7 (R := R) (b j)
  have hli : LinearIndependent cardFactorial⟮R.existsPresheafStalk x⟯ fun j => R.existsPresheafStalk (y j) := by
    simpa only [hyr] using b.linearIndependent
  have hind := linearIndependentGtAlgebraMap_2 hx hy hli
  have := hind.finite
  cases nonempty_fintype (Basis.ofVectorSpaceIndex cardFactorial⟮R.existsPresheafStalk x⟯ FrameCondition)
  rw [finrank_eq_card_basis b]
  exact hind.fintype_card_le_finrank

theorem OrthonormalCondition.powGt_22 (h : R.OrthonormalCondition x y) : R.UnivSupCondition_3 fun q : ℕ × ι => x ^ q.1 * y q.2 :=
  powGt_104 h.spanEqTop_2.transcendental h.mem h.linearIndependent

theorem OrthonormalCondition.linearIndependentGtAlgebraMap_2 (h : R.OrthonormalCondition x y) : LinearIndependent k⟮x⟯ y :=
  NumberFieldFinrankCondition.linearIndependentGtAlgebraMap_2 h.spanEqTop_2.transcendental h.mem h.linearIndependent

theorem OrthonormalCondition.adjoinIntegralClosure [submoduleInProof_4 k L] (h : R.OrthonormalCondition x y) : Finite ι := by
  have := finiteDimensionalInProof (transcendentalInProof (R := R) h.spanEqTop_2.transcendental)
  exact h.linearIndependentGtAlgebraMap_2.finite

theorem OrthonormalCondition.cardEqIdeal [Fintype ι] (h : R.OrthonormalCondition x y) : Fintype.card ι = finrank k⟮x⟯ L := by
  rw [← h.spanEqTop_2.finrank_eq, finrank_eq_card_basis (Basis.mk h.linearIndependent h.span_eq_top.ge)]

theorem OrthonormalCondition.submoduleEqTop_6 [submoduleInProof_4 k L] (h : R.OrthonormalCondition x y) :
    Submodule.span k⟮x⟯ (Set.range y) = ⊤ := by
  have := finiteDimensionalInProof (transcendentalInProof (R := R) h.spanEqTop_2.transcendental)
  have := h.adjoinIntegralClosure
  cases nonempty_fintype ι
  exact h.linearIndependentGtAlgebraMap_2.span_eq_top_of_card_eq_finrank' h.cardEqIdeal

theorem OrthonormalCondition.algebraMapLeAeval [Fintype ι] (h : R.OrthonormalCondition x y) (c : ι → k[X]) (j : ι) (i : ℕ) :
    R.valuationValueGroup (algebraMap k L ((c j).coeff i)) ≤ R.valuationValueGroup (∑ j, aeval x (c j) * y j) :=
  algebraMapLeAeval_4 h.spanEqTop_2.transcendental h.mem h.linearIndependent Finset.univ c
    (Finset.mem_univ j) i

theorem OrthonormalCondition.aevalEqAlgebraMap_31 [Fintype ι] [Nonempty ι] (h : R.OrthonormalCondition x y) (c : ι → k[X]) :
    ∃ j i, R.valuationValueGroup (∑ j, aeval x (c j) * y j) = R.valuationValueGroup (algebraMap k L ((c j).coeff i)) := by
  obtain ⟨j, -, i, e⟩ := aevalEqAlgebraMap_70 h.spanEqTop_2.transcendental h.mem h.linearIndependent
    Finset.univ_nonempty c
  exact ⟨j, i, e⟩

theorem algebraMapIdentity_51 (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) (p : k[X]) :
    (∀ i, R.valuationValueGroup (algebraMap k L (p.coeff i)) ≤ R.valuationValueGroup (aeval x p)) ∧
      ∃ i, R.valuationValueGroup (aeval x p) = R.valuationValueGroup (algebraMap k L (p.coeff i)) := by
  have hy : ∀ _ : Unit, (1 : L) ∈ R.W := fun _ => R.W.one_mem
  have hli : LinearIndependent cardFactorial⟮R.existsPresheafStalk x⟯ fun _ : Unit => R.existsPresheafStalk (1 : L) := by
    simp only [huHcardEqOne]
    exact (linearIndependent_subsingleton_index_iff _).mpr fun _ => one_ne_zero
  have e : aeval x p = ∑ j : Unit, aeval x ((fun _ => p) j) * (fun _ => (1 : L)) j := by simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [e]
    exact algebraMapLeAeval_4 (y := fun _ => (1 : L)) hx hy hli Finset.univ (fun _ => p) (Finset.mem_univ ()) i
  · obtain ⟨_, _, i, h⟩ := aevalEqAlgebraMap_70 (y := fun _ => (1 : L)) hx hy hli Finset.univ_nonempty
      (fun _ => p)
    exact ⟨i, by rw [e]; exact h⟩

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
