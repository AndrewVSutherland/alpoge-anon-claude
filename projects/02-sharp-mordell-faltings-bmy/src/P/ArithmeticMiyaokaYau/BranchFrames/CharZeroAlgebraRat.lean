import P.ArithmeticMiyaokaYau.BranchFrames.FrameConst

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem charZeroAlgebraRat : BirationalLiftConditionCondition := by
  intro cl va fderivEqAdd re k K _ _ _ _ X s b hb z w hz φ hφ h0
  have := IrreducibleSubmoduleCondition.charZeroInProof (k := k) K
  have : CharZero k⟮X.x⟯ := algebraRat.charZero _
  obtain ⟨-, _, -, fin, -⟩ := va.cardIffValuationIdentity k K X s b hb
  obtain ⟨-, -, r1, r2⟩ := re k K X s b hb w φ hφ
  have hP : {y : PlaceImpl k K | ∃ j, ¬y.oneLeFinrank 0 (z j)}.Finite := by
    rw [Set.setOf_exists]
    refine Set.finite_iUnion fun j => ?_
    by_cases h : z j = 0
    · simp [h, PlaceImpl.oneLeFinrank]
    · exact (cl.ratFunc_4 k K _ h).subset fun y hy e => hy (.inr e.ge)
  let T : Finset k := hP.toFinset.image fun y => y.val X.x
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ (y : PlaceImpl k K) j, y.oneLeFinrank (-N) (z j) := by
    obtain ⟨N, hN⟩ := ((hP.prod (Set.finite_univ (α := Fin 2))).image fun t => (t.1.valuationIdentity (z t.2)).natAbs).bddAbove
    refine ⟨N, fun y j => ?_⟩
    by_cases h : y.oneLeFinrank 0 (z j)
    · exact y.leTransInProof (by omega) h
    · have : (y.valuationIdentity (z j)).natAbs ≤ N := hN ⟨(y, j), ⟨⟨j, h⟩, trivial⟩, rfl⟩
      exact .inr (by omega)
  let m : K := (∏ c ∈ T, (X.x - algebraMap k K c)) ^ N
  have hm (y : PlaceImpl k K) (hy : y.oneLeFinrank 0 X.x) (U : Finset k) :=
    SrcCompatAevalIffTgtData.inlMemInr cl U fun c _ => SrcCompatAevalIffTgtData.intermediateFieldGt cl ⟨hy, rfl⟩ (.const cl c)
  have off (y : PlaceImpl k K) (h : y.val X.x ∉ T) (j) : y.oneLeFinrank 0 (z j) :=
    by_contra fun h' => h (Finset.mem_image.mpr ⟨y, hP.mem_toFinset.mpr ⟨j, h'⟩, rfl⟩)
  have reg (y : PlaceImpl k K) (hy : y.oneLeFinrank 0 X.x) (j) : SrcCompatAevalIffTgtData y (z j * m) (y.val (z j * m)) := by
    refine ⟨?_, rfl⟩
    by_cases h : y.val X.x ∈ T
    · have := y.algebraMapInProof_3 cl.unfoldVAdd (cl.ratFunc_2 k K y _ hy) (hm y hy (T.erase (y.val X.x))).1
      rw [Finset.mul_prod_erase T (fun c => X.x - algebraMap k K c) h] at this
      simpa using y.algebraMapInProof_3 cl.unfoldVAdd (hN y j) (algebraMapSucc cl this N)
    · exact (SrcCompatAevalIffTgtData.mul cl ⟨off y h j, rfl⟩ ((hm y hy T).pow cl N)).1
  have mon (a a' : ℕ) : Algebra.trace k⟮X.x⟯ K (φ * endInProof_2 X b ^ w * ((z 0 * m) ^ a * (z 1 * m) ^ a')) = 0 := by
    have h1 (y : PlaceImpl k K) (hy : y.oneLeFinrank 0 X.x) :=
      (SrcCompatAevalIffTgtData.mul cl ⟨r1 y hy, rfl⟩ (((reg y hy 0).pow cl a).mul cl ((reg y hy 1).pow cl a'))).1
    rw [← (va.rangeNatDegree_6 k K X _ h1).1, Polynomial.eq_zero_of_infinite_isRoot (algebraicIndependentEqZero X _), map_zero]
    refine (((Set.infinite_range_of_injective (Nat.cast_injective (R := k))).diff (Set.finite_range b)).diff
      T.finite_toSet).mono ?_
    rintro _ ⟨⟨⟨n, rfl⟩, n1⟩, n2Impl⟩
    have h2 : ∑ y ∈ (fin n).toFinset, y.val φ * y.val (z 0) ^ a * y.val (z 1) ^ a' = 0 :=
      (finsum_mem_eq_finite_toFinset_sum _ (fin n)).symm.trans (h0 (n, a, a') n1)
    refine (fderivEqAdd k K X s b hb _ h1 n n1).trans ((finsum_mem_eq_finite_toFinset_sum _ (fin n)).trans ?_)
    rw [← mul_zero ((∏ i, (n - b i)) ^ w * ((∏ c ∈ T, ((n : k) - c)) ^ N) ^ (a + a')), ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hx := SrcCompatAevalIffTgtData.leTransZeroLeOne cl ((fin _).mem_toFinset.mp hy)
    have h3 (j) := SrcCompatAevalIffTgtData.mul cl ⟨off y (hx.2 ▸ n2Impl) j, rfl⟩ ((hm y hx.1 T).pow cl N)
    rw [((SrcCompatAevalIffTgtData.mul cl ⟨(r2 y hx.1 (hx.2 ▸ n1)).1, rfl⟩ ((hx.endInProof_2 cl b).pow cl w)).mul cl
      (((h3 0).pow cl a).mul cl ((h3 1).pow cl a'))).2, hx.2]
    ring
  have ne (c) : X.x - algebraMap k K c ≠ 0 := sub_ne_zero.mpr (algebraMapDistinct_3 X c)
  have m0 : m ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun c _ => ne c)
  have m1 : m ∈ k⟮X.x⟯ := pow_mem (prod_mem fun c _ => sub_mem (mem_adjoin_simple_self k X.x) (k⟮X.x⟯.algebraMap_mem c)) N
  have top (f : K) : f ∈ adjoin k⟮X.x⟯ {z 0 * m, z 1 * m} := by
    have : adjoin k (Set.range z) ≤ (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).restrictScalars k := by
      refine adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun j => ?_)
      rw [← mul_div_cancel_right₀ (z j) m0]
      refine (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).div_mem (subset_adjoin _ _ ?_)
        ((adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).algebraMap_mem ⟨m, m1⟩)
      fin_cases j <;> simp
    exact this (hz ▸ IntermediateField.mem_top)
  have : φ * endInProof_2 X b ^ w = 0 := (traceForm_nondegenerate k⟮X.x⟯ K).1 _ fun f => by
    have h1 : f ∈ Subalgebra.toSubmodule (adjoin k⟮X.x⟯ {z 0 * m, z 1 * m}).toSubalgebra := top f
    rw [adjoin_toSubalgebra_of_isAlgebraic fun x _ => Algebra.IsAlgebraic.isAlgebraic x, Algebra.adjoin_eq_span] at h1
    refine (Submodule.span_le (p := LinearMap.ker (Algebra.traceForm k⟮X.x⟯ K (φ * endInProof_2 X b ^ w)))).mpr ?_ h1
    intro g hg
    obtain ⟨a, a', rfl⟩ := (Submonoid.mem_closure_pair _ _ _).mp hg
    exact mon a a'
  exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ne _))

end Arithmetic.Parshin.DataImpl
