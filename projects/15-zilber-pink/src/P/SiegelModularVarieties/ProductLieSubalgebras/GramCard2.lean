import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.SubringAffineHeightCondition
import P.MumfordTateHeights.ThetaFunctions.ContainsSpecialLinearCardCondition
import P.SiegelModularVarieties.ProductLieSubalgebras.Matrix2
import P.SiegelModularVarieties.ProductLieSubalgebras.Matrix
import P.SiegelModularVarieties.ProductLieSubalgebras.RowCoordinates
import P.SiegelModularVarieties.ProductLieSubalgebras.GramCard
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearValuation
import P.SiegelModularVarieties.ProductLieSubalgebras.GLin
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.submonoidInProof_9
open Matrix OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
theorem cardProdCard (hC : OptimalSubvarieties.ContainsSpecialLinearCardCondition_32) : BinaryPolynomialTopCondition_2 := by
  intro m n _ _ R₀ hR₀ hd₀
  classical
  obtain ⟨e₁, k₁, he₁⟩ := hC (m × n) R₀ hR₀ (by rwa [Fintype.card_prod])
  set d := Fintype.card m * Fintype.card n with hd
  refine ⟨e₁ + 2 * d * d + 1, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 10) k₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 10 hd₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 10) hR₀ ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun N => ⟨?_, ?_⟩⟩
  · refine ⟨(Fintype.piFinset fun _ : Fin d => matrixInProof_525 (m := m) (n := n) N).image
      (fun f => Submodule.span ℚ (Set.range fun k => (f k).map (Int.cast : ℤ → ℚ))), ?_, ?_⟩
    · calc _ ≤ (Fintype.piFinset fun _ : Fin d => matrixInProof_525 (m := m) (n := n) N).card := Finset.card_image_le
        _ = (matrixInProof_525 (m := m) (n := n) N).card ^ d := by simp [Fintype.card_piFinset]
        _ ≤ ((N + 2) ^ (2 * d)) ^ d := by gcongr; exact matrixInProof_566 N
        _ = (N + 2) ^ (2 * d * d) := by rw [← pow_mul]
        _ ≤ (N + 2) ^ (e₁ + 2 * d * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · intro U hU
      let F := (matrixInProof_525 (m := m) (n := n) N).filter (fun B => B.map (Int.cast : ℤ → ℚ) ∈ U)
      let v : F → Matrix m n ℚ := fun B => B.1.map (Int.cast : ℤ → ℚ)
      have hSizeNonneg : U = Submodule.span ℚ (Set.range v) := by
        apply le_antisymm
        · refine hU.trans (Submodule.span_mono ?_)
          rintro A ⟨hA, B, hB, rfl⟩
          exact ⟨⟨B, Finset.mem_filter.2 ⟨matrixIff_31.2 hB, hA⟩⟩, rfl⟩
        · rw [Submodule.span_le]; rintro _ ⟨B, rfl⟩; exact (Finset.mem_filter.1 B.2).2
      obtain ⟨b, hbv, hbs, hbiImpl⟩ := exists_linearIndependent ℚ (Set.range v)
      have hbfin : b.Finite := (Set.finite_range v).subset hbv
      letI : Fintype b := hbfin.fintype
      let bs := b.toFinset
      have hfr : Module.finrank ℚ (Matrix m n ℚ) = d := by
        first
          | simp [hd, Module.finrank_matrix]
          | simp [hd, Module.finrank_pi, Module.finrank_fintype_fun_eq_card]
      have hcard : bs.card ≤ d := by
        rw [← hfr]
        first
          | exact (finrank_span_set_eq_card hbiImpl).symm.le.trans (Submodule.finrank_le _)
          | exact (finrank_span_set_eq_card (s := b) hbiImpl).symm.le.trans (Submodule.finrank_le _)
      let l := bs.toList
      have hl : l.length = bs.card := Finset.length_toList bs
      let lift : Matrix m n ℚ → Matrix m n ℤ := fun A => if h : ∃ B : F, v B = A then (Classical.choose h).1 else 0
      have hLiftEqBy : ∀ A, lift A ∈ matrixInProof_525 (m := m) (n := n) N := by
        intro A; simp only [lift]; split_ifs with h
        · exact (Finset.mem_filter.1 (Classical.choose h).2).1
        · exact matrixIff_31.2 (by simp)
      have hLiftCast : ∀ A ∈ b, (lift A).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h : ∃ B : F, v B = A := hbv hA
        simp only [lift, dif_pos h]; exact Classical.choose_spec h
      let f : Fin d → Matrix m n ℤ := fun k => if h : k.val < l.length then lift (l[k.val]'h) else 0
      have hByIdentity_138 : ∀ k, f k ∈ matrixInProof_525 (m := m) (n := n) N := by
        intro k; simp only [f]; split_ifs
        · exact hLiftEqBy _
        · exact matrixIff_31.2 (by simp)
      have hrange : ∀ k, (f k).map (Int.cast : ℤ → ℚ) = 0 ∨ (f k).map (Int.cast : ℤ → ℚ) ∈ b := by
        intro k; simp only [f]; split_ifs with h
        · right
          have hm : l[k.val]'h ∈ b := by
            have : l[k.val]'h ∈ bs := (Finset.mem_toList).1 (List.getElem_mem h)
            exact Set.mem_toFinset.1 this
          rw [hLiftCast _ hm]; exact hm
        · left; simp
      have hsurj : ∀ A ∈ b, ∃ k, (f k).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have extraInProof : A ∈ l := Finset.mem_toList.2 (Set.mem_toFinset.2 hA)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 extraInProof
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [f, dif_pos hi]
        exact hLiftCast _ hA
      refine Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 hByIdentity_138, ?_⟩
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        show (f k).map (Int.cast : ℤ → ℚ) ∈ U
        rcases hrange k with h0 | hb
        · rw [h0]; exact U.zero_mem
        · rw [hSizeNonneg, ← hbs]; exact Submodule.subset_span hb
      · rw [hSizeNonneg, ← hbs]; apply Submodule.span_mono
        intro A hA; obtain ⟨k, hk⟩ := hsurj A hA; exact ⟨k, hk⟩
  · intro U x hU hx
    let ι := {B : Matrix m n ℤ // B ∈ matrixInProof_525 (m := m) (n := n) N ∧ B.map (Int.cast : ℤ → ℚ) ∈ U}
    let A : ι → m × n → ℤ := fun B k => B.1 k.1 k.2
    obtain ⟨hkerImpl, -⟩ := he₁ ι N A (fun _ => 0) (fun i => ⟨by simp, fun k => (matrixIff_31.1 i.2.1) k.1 k.2⟩)
    have hq : U.mkQ x ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hx
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (Matrix m n ℚ ⧸ U), φ (U.mkQ x) ≠ 0 := by
      by_contra h; push_neg at h; exact hq ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
    let f : Module.Dual ℚ (Matrix m n ℚ) := φ.comp U.mkQ
    have hfU : ∀ y ∈ U, f y = 0 := by
      intro y hy
      simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hy, map_zero]
    let eisensteinSeriesUpperHalfPlane : m × n → ℚ := fun k => f (single k.1 k.2 1)
    have hyk : ∀ i, ∑ k, (A i k : ℚ) * eisensteinSeriesUpperHalfPlane k = 0 := by
      intro i
      have h := singleIdentity_91 f (i.1.map (Int.cast : ℤ → ℚ))
      simp only [Matrix.map_apply] at h
      rw [Fintype.sum_prod_type]
      simp only [A, eisensteinSeriesUpperHalfPlane]
      rw [← h]; exact hfU _ i.2.2
    have hspanImpl := hkerImpl eisensteinSeriesUpperHalfPlane hyk
    by_contra hno
    push_neg at hno
    have hvan : ∀ y ∈ Submodule.span ℚ {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e₁) ∧
        (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}, ∑ k, y k * x k.1 k.2 = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hzb, hzkImpl, rfl⟩ := hy
        let l : Matrix m n ℤ := fun a b => z (a, b)
        have hBd : SiegelModularVarieties.GaloisOrbitLemmas.Bd (((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1)) l := by
          intro a b
          have h1 : (|z (a, b)| : ℝ) ≤ ((N : ℝ) + 2) ^ e₁ := by exact_mod_cast hzb (a, b)
          have h2 : ((N : ℝ) + 2) ^ e₁ ≤ ((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1) :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by omega)
          simp only [l, Int.norm_eq_abs]; push_cast; linarith
        have hvSImpl : ∀ y ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧
            B.map (Int.cast : ℤ → ℚ) = A}, degreeOfEqMinpoly l y = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨hyU, B, hB, rfl⟩ := hy
            have h0 := hzkImpl ⟨B, matrixIff_31.2 hB, hyU⟩
            simp only [A] at h0
            have : degreeOfEqMinpoly l (B.map (Int.cast : ℤ → ℚ)) = ((∑ k, B k.1 k.2 * z k : ℤ) : ℚ) := by
              simp [degreeOfEqMinpoly, l, Fintype.sum_prod_type, mul_comm]
            rw [this, h0]; simp
          | zero => simp [degreeOfEqMinpoly]
          | add y₁ y₂ _ _ h₁ h₂ => rw [addIdentity_556, h₁, h₂, add_zero]
          | smul c y _ h => rw [surjectiveSymmApplyApplyEq, h, mul_zero]
        have hpx : degreeOfEqMinpoly l x = 0 := by
          by_contra hNeInProof
          obtain ⟨y, hy, hy'⟩ := hno l hBd hNeInProof
          exact hy' (hvSImpl y (hU hy))
        have hsum : ∑ k, (z k : ℚ) * x k.1 k.2 = degreeOfEqMinpoly l x := by simp [degreeOfEqMinpoly, l, Fintype.sum_prod_type]
        show ∑ k, (z k : ℚ) * x k.1 k.2 = 0
        rw [hsum]; exact hpx
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [show ∑ k, (y₁ + y₂) k * x k.1 k.2 = ∑ k, y₁ k * x k.1 k.2 + ∑ k, y₂ k * x k.1 k.2 by
          simp [add_mul, Finset.sum_add_distrib], h₁, h₂, add_zero]
      | smul c y _ h =>
        rw [show ∑ k, (c • y) k * x k.1 k.2 = c * ∑ k, y k * x k.1 k.2 by
          simp [Finset.mul_sum, mul_assoc], h, mul_zero]
    have h1 := hvan eisensteinSeriesUpperHalfPlane hspanImpl
    have hfx : f x = ∑ k, eisensteinSeriesUpperHalfPlane k * x k.1 k.2 := by
      rw [singleIdentity_91 f x, Fintype.sum_prod_type]; simp only [eisensteinSeriesUpperHalfPlane]; simp [mul_comm]
    apply hφ
    change f x = 0
    rw [hfx]; exact h1
end OptimalSubvarieties.submonoidInProof_9
end
section
namespace OptimalSubvarieties.submonoidInProof_9
open Matrix OptimalSubvarieties SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem subringMulIdentity (h1 : OptimalSubvarieties.SubringSubalgebraCondition) (h2 : OptimalSubvarieties.CharZeroSymplecticGroupCondition) : OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.SubringLieCondition_6 := by
  intro g r R₀ hF₀
  have hConjSmul := (h1 g r).1 ℚ
  have hmkImpl := (h1 g r).2.2.2
  obtain ⟨-, hConjSmul_3, hConjSmul_2⟩ := (h2 g r).1 ℚ
  have subringEqFromBlocks_2 : analyticAtIdentity (0 : ℚ) (0 : matrixSymplecticGroup g ℚ) (0 : subringInProof_9 g r ℚ) 0 = 0 := by
    have := (hConjSmul 0 0 1 0 0 0 0 0 0).1; simpa using this
  have mulIdentity_42 : ∀ (t c : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ), t • analyticAtIdentity c a v S = analyticAtIdentity (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (hConjSmul 0 c t 0 a 0 v 0 S).1; rw [subringEqFromBlocks_2, zero_add] at this; simpa using this
  have addIdentity_33 : ∀ (c c' : ℚ) (a a' : matrixSymplecticGroup g ℚ) (v v' : subringInProof_9 g r ℚ) (S S' : subalgebraInProof_3 r ℚ), analyticAtIdentity c a v S + analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (hConjSmul c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hF₀.s)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hF₀.factorialBound ?_)
    rw [hC]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 matrixInProof_20 L 𝔮 hG
    obtain ⟨hq0Impl, hNatDegreeBound, -, locInl, hCardIdentity_4, hTypeInProof_8, hSubsetAdjoinIdentity, hLowIff, hMatrixBound_2, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have inlInr : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have submoduleMatrix_8 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have hY0Impl : 0 ≤ Y := by positivity
    have hHahnSeriesIdentity : 1 ≤ Y := by nlinarith
    have hOneIdentity_12 : 2 ≤ Y := by nlinarith
    have hNLePow_3 : (N : ℤ) ≤ Y := by nlinarith
    have hPowBound_79 : (q : ℤ) ≤ N := by exact_mod_cast hNatDegreeBound
    have hConstantCoeffEqZero_2 : (0 : ℤ) < q := by exact_mod_cast hq0Impl
    have coreInProof_93 : 2 * (N : ℤ) ≤ Y := by nlinarith
    have hMulMemDep : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (idealMvPowerSeries_2 g) : ℤ) ≤ Y := by
      simp only [idealMvPowerSeries_2, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have hJImpl : SubmonoidCondition_8 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact matrixOneApply_2
    have hPowEqPowOne_4 : SubmonoidCondition_8 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (locInl i j).trans hNLePow_3
    have hPowEqPowOne_3 : SubmonoidCondition_8 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (hCardIdentity_4 i j).trans hNLePow_3
    have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq0Impl.ne'
    set b : subringInProof_9 g r ℚ := OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.algebraMapIdentity_5 q V₀ with hb
    set c : subalgebraInProof_3 r ℚ := OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.algebraMapIdentity_5 q S₀ with hc
    have hVbImpl : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.algebraMapIdentity_5, smul_smul, mul_inv_cancel₀ hqQ, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition.algebraMapIdentity_5, smul_smul, mul_inv_cancel₀ hqQ, one_smul]
    obtain ⟨-, hprodImpl, hconj⟩ := hConjSmul_2 1 (one_mem _) b c
    have hIsIntegralIdentity_6 : mulMembership 1 b c * mulMembership 1 (-b) (-c) = 1 := by
      rw [hprodImpl]; simp [bkImpl, hConjSmul_3]
    have hMulMembershipIdentity_2 : mulMembership 1 (-b) (-c) * mulMembership 1 b c = 1 := by
      obtain ⟨-, hEquivIdentity_3, -⟩ := hConjSmul_2 1 (one_mem _) (-b) (-c)
      rw [hEquivIdentity_3]; simp [bkImpl, hConjSmul_3]
    have hinv : (mulMembership 1 b c)⁻¹ = mulMembership 1 (-b) (-c) := Matrix.inv_eq_right_inv hIsIntegralIdentity_6
    have hφ : ∀ (t : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ), SubringIsHomogeneousOneData a → mulMembership 1 b c * analyticAtIdentity t a v S * (mulMembership 1 b c)⁻¹ =
        analyticAtIdentity t a (v - a * b + t • b) (S + bkImpl b v - (2 : ℚ)⁻¹ • bkImpl b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, hIsIntegralIdentity_6, Matrix.mul_one]
      simp
    have hmkT := (hmkImpl true 𝔥 matrixInProof_20 L hTypeInProof_8).1
    have hSMembership_6 : ∀ (t : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ), a ∈ 𝔥 → v ∈ matrixInProof_20 → S ∈ L →
        mulMembership 1 b c * analyticAtIdentity t a v S * (mulMembership 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha hvImpl hS
      exact (hSubsetAdjoinIdentity _).1 ((hmkT _).2 ⟨t, by simp, a, ha, v, hvImpl, S, hS, rfl⟩)
    have hbdImpl : ∀ {k : ℕ} (M : matrixSymplecticGroup (g + r) ℤ), k ≤ 8 → SubmonoidCondition_8 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (powBoundInProof_696 g r N hk)
    have hMulMembershipIdentity : ∀ P Q : matrixSymplecticGroup (g + r) ℚ, mulMembership 1 b c * (P + Q) * (mulMembership 1 b c)⁻¹ =
        mulMembership 1 b c * P * (mulMembership 1 b c)⁻¹ + mulMembership 1 b c * Q * (mulMembership 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : matrixSymplecticGroup (g + r) ℚ), mulMembership 1 b c * (t • P) * (mulMembership 1 b c)⁻¹ =
        t • (mulMembership 1 b c * P * (mulMembership 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have conjEqZero : mulMembership 1 b c * (0 : matrixSymplecticGroup (g + r) ℚ) * (mulMembership 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have eqvInProof_52 : mulMembership 1 b c * (mulMembership 1 (-b) (-c) * A * mulMembership 1 b c) * (mulMembership 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hIsIntegralIdentity_6, Matrix.one_mul, Matrix.mul_assoc, hIsIntegralIdentity_6, Matrix.mul_one]
    have hUnderIdentity : mulMembership 1 (-b) (-c) * A * mulMembership 1 b c ∈ mk true 𝔥 matrixInProof_20 L := (hSubsetAdjoinIdentity _).2 (by rw [eqvInProof_52]; exact hA)
    obtain ⟨t, -, a, ha, v, hvImpl, S, hS, hXe⟩ := (hmkT _).1 hUnderIdentity
    have hdec : analyticAtIdentity t a v S = t • analyticAtIdentity 1 0 0 0 + analyticAtIdentity 0 a 0 0 + analyticAtIdentity 0 0 v 0 + analyticAtIdentity 0 0 0 S := by
      rw [mulIdentity_42, addIdentity_33, addIdentity_33, addIdentity_33]; simp
    rw [← eqvInProof_52, hXe, hdec, hMulMembershipIdentity, hMulMembershipIdentity, hMulMembershipIdentity, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine submoduleSpanInProof_4 (q : ℚ) hqQ (hSMembership_6 1 0 0 0 𝔥.zero_mem matrixInProof_20.zero_mem L.zero_mem) (reindexFromBlocks_3 q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have hPowEqLeRfl : SubmonoidCondition_8 (Y ^ 2) ((2 : ℤ) • S₀) := powAddPowNonneg hY0Impl 2 (by rw [pow_one]; norm_num; linarith) hPowEqPowOne_3
        refine hbdImpl _ (show 3 ≤ 8 by norm_num) (powNonnegCard hY0Impl hMulMemDep ?_ (matrixInProof_551 (pow_nonneg hY0Impl 2)) (matrixPowLePowRight hHahnSeriesIdentity hPowEqPowOne_4 (by norm_num)) hPowEqLeRfl)
        rw [abs_of_pos hConstantCoeffEqZero_2]; nlinarith
      · rw [castIdentity_20, hφ 1 0 0 0 submonoidInProof_27, mulIdentity_42, hVbImpl, castIdentity_28, hSc]
        congr 1 <;> simp [bkImpl] <;> module
    ·
      refine tMembership_9 _ (fun a => mulMembership 1 b c * analyticAtIdentity 0 a 0 0 * (mulMembership 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (hLowIff ha)
      · beta_reduce; rw [subringEqFromBlocks_2]; exact conjEqZero
      · intro x y; beta_reduce; rw [← hMulMembershipIdentity, addIdentity_33]; simp
      · intro s x; beta_reduce; rw [← conj_smul, mulIdentity_42]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have hPowEqPowOne_5 : SubmonoidCondition_8 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans hNLePow_3
      refine submoduleSpanInProof_4 (2 * (q : ℚ) ^ 2) (by positivity) (hSMembership_6 0 _ 0 0 ha₀ matrixInProof_20.zero_mem L.zero_mem)
        (reindexFromBlocks_3 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-matrixInProof_325 V₀ (A₀ * V₀))) ?_ ?_
      · have hstrictImpl : SubmonoidCondition_8 (Y ^ 3) (A₀ * V₀) := matrixCard_7 hY0Impl hcard hPowEqPowOne_5 hPowEqPowOne_4
        have h1Impl : SubmonoidCondition_8 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := matrixPowLePowRight hHahnSeriesIdentity (powAddPowNonneg hY0Impl _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) hPowEqPowOne_5 : SubmonoidCondition_8 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : SubmonoidCondition_8 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := matrixAbsAddLe (matrixPowLePowRight hHahnSeriesIdentity (powAddPowNonneg hY0Impl _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) hstrictImpl : SubmonoidCondition_8 (Y ^ (1 + 3)) _) (by norm_num))
        have hPowEqHcard : SubmonoidCondition_8 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard (matrixAbsAddLe_2 hstrictImpl) hJImpl) hPowEqPowOne_4
        have hPowEqMatrixCard : SubmonoidCondition_8 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard (matrixAbsAddLe_2 hPowEqPowOne_4) hJImpl) hstrictImpl
        have h3Impl : SubmonoidCondition_8 (Y ^ 7) (-matrixInProof_325 V₀ (A₀ * V₀)) := matrixAbsAddLe (matrixPowSucc hOneIdentity_12 hPowEqHcard hPowEqMatrixCard)
        exact hbdImpl _ (show 8 ≤ 8 by norm_num) (powNonnegCard hY0Impl hMulMemDep (by simp; positivity) h1Impl h2' h3Impl)
      · rw [castIdentity_20, hφ 0 _ 0 0 (hTypeInProof_8.1 _ ha₀), mulIdentity_42, castIdentity_28, castIdentity_18, castIdentity_28, castIdentity_25, castIdentity_18,
          castIdentity_19, castIdentity_25, hVbImpl]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [mulIdentity_610, valueEqZero_73]; push_cast; module
    ·
      refine tMembership_9 _ (fun v => mulMembership 1 b c * analyticAtIdentity 0 0 v 0 * (mulMembership 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (hMatrixBound_2 hvImpl)
      · beta_reduce; rw [subringEqFromBlocks_2]; exact conjEqZero
      · intro x y; beta_reduce; rw [← hMulMembershipIdentity, addIdentity_33]; simp
      · intro s x; beta_reduce; rw [← conj_smul, mulIdentity_42]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have hPowEqPowOne_2 : SubmonoidCondition_8 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans hNLePow_3
      refine submoduleSpanInProof_4 (q : ℚ) hqQ (hSMembership_6 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (reindexFromBlocks_3 0 0 ((q : ℤ) • V₁) (matrixInProof_325 V₀ V₁)) ?_ ?_
      · have h1Impl : SubmonoidCondition_8 (Y ^ 5) ((q : ℤ) • V₁) := matrixPowLePowRight hHahnSeriesIdentity (powAddPowNonneg hY0Impl _ (by
          rw [pow_one, abs_of_pos hConstantCoeffEqZero_2]; linarith) hPowEqPowOne_2 : SubmonoidCondition_8 (Y ^ (1 + 1)) _) (by norm_num)
        have hPowEqHcard : SubmonoidCondition_8 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard (matrixAbsAddLe_2 hPowEqPowOne_2) hJImpl) hPowEqPowOne_4
        have hPowEqMatrixCard : SubmonoidCondition_8 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard (matrixAbsAddLe_2 hPowEqPowOne_4) hJImpl) hPowEqPowOne_2
        exact hbdImpl _ (show 6 ≤ 8 by norm_num) (powNonnegCard hY0Impl hMulMemDep (by simp; positivity) (matrixInProof_551 (pow_nonneg hY0Impl 5)) h1Impl
          (matrixPowSucc hOneIdentity_12 hPowEqHcard hPowEqMatrixCard))
      · rw [castIdentity_20, hφ 0 0 _ 0 submonoidInProof_27, mulIdentity_42, castIdentity_28, castIdentity_19, hVbImpl]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), mulIdentity_610]; simp [bkImpl]
    ·
      refine tMembership_9 _ (fun S => mulMembership 1 b c * analyticAtIdentity 0 0 0 S * (mulMembership 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [subringEqFromBlocks_2]; exact conjEqZero
      · intro x y; beta_reduce; rw [← hMulMembershipIdentity, addIdentity_33]; simp
      · intro s x; beta_reduce; rw [← conj_smul, mulIdentity_42]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have hPowEqPowOne_6 : SubmonoidCondition_8 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans hNLePow_3
      refine submoduleSpanInProof_4 1 one_ne_zero (hSMembership_6 0 0 0 _ 𝔥.zero_mem matrixInProof_20.zero_mem hS₁) (reindexFromBlocks_3 0 0 0 S₂) ?_ ?_
      · exact hbdImpl _ (show 2 ≤ 8 by norm_num) (powNonnegCard hY0Impl hMulMemDep (by rw [abs_zero]; exact pow_nonneg hY0Impl _) (matrixInProof_551 (pow_nonneg hY0Impl 1))
          (matrixInProof_551 (pow_nonneg hY0Impl 1)) hPowEqPowOne_6)
      · rw [castIdentity_20, hφ 0 0 0 _ submonoidInProof_27, one_smul]; simp [bkImpl]
  ·
    intro N γ 𝔮 lieInProof_139 hγ hIsLtIdentity hSubsetAdjoinIdentity hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have inlInr : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have submoduleMatrix_8 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have hY0Impl : 0 ≤ Y := by positivity
    have hNLePow_3 : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (idealMvPowerSeries_2 (g + r)) : ℤ) ≤ Y := by
      simp only [idealMvPowerSeries_2, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have hMDistinct : SubmonoidCondition_8 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans hNLePow_3
    have hSubmonoidConditionIdentity : SubmonoidCondition_8 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := hIsLtIdentity i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans hNLePow_3
    have hZImpl : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hZModIdentity_15 : derivationInProof γ⁻¹.1 * derivationInProof γ.1 = 1 := by
      rw [show derivationInProof γ⁻¹.1 * derivationInProof γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (castIdentity_25 _ _).symm, hZImpl]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have hZModIdentity_14 : derivationInProof γ.1 * derivationInProof γ⁻¹.1 = 1 := by
      rw [show derivationInProof γ.1 * derivationInProof γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (castIdentity_25 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (derivationInProof γ.1)⁻¹ = derivationInProof γ⁻¹.1 := Matrix.inv_eq_left_inv hZModIdentity_15
    intro A hA
    have hA' : derivationInProof γ.1 * A * (derivationInProof γ.1)⁻¹ ∈ lieInProof_139.toSubmodule := (hSubsetAdjoinIdentity A).1 hA
    have hback : derivationInProof γ⁻¹.1 * (derivationInProof γ.1 * A * (derivationInProof γ.1)⁻¹) * derivationInProof γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hZModIdentity_15, Matrix.one_mul, Matrix.mul_assoc, hZModIdentity_15, Matrix.mul_one]
    rw [← hback]
    refine tMembership_9 _ (fun X => derivationInProof γ⁻¹.1 * X * derivationInProof γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have matrixInProof_88 : SubmonoidCondition_8 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans hNLePow_3
      refine submoduleSpanInProof_4 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (hSubsetAdjoinIdentity _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hZModIdentity_14, Matrix.one_mul, Matrix.mul_assoc, hZModIdentity_14, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := matrixCard_7 hY0Impl hcard (matrixCard_7 hY0Impl hcard hSubmonoidConditionIdentity matrixInProof_88) hMDistinct i j
        exact hb.trans (powBoundInProof_696 g r N (by norm_num))
      · rw [one_smul, castIdentity_25, castIdentity_25]; rfl
end OptimalSubvarieties.submonoidInProof_9
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix SiegelModularVarieties
open SiegelModularVarieties.GaloisOrbitLemmas (Bd)
open OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition (matrixInProof_44 LieSubmoduleCondition_3 CharZeroIsAlgClosedCondition)
open OptimalSubvarieties.ThetaGaloisOrbits.G (matrixInProof_23 submoduleMatrixMembership vMembership_3 aMemU matrixIdentity_79 injectiveMatrix_2 matrixIdentity_96)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem factorialBoundCardProd (l1 : coefficientNormImpl) (e1 : ThetaFunctions.ContainsSpecialLinearCardCondition_28) : ExpLieCondition.SubringLieCondition_4 := by
  intro g r R₀ hF₀
  obtain ⟨c, k₁, e1⟩ := e1 (idealMvPowerSeries_2 g × Fin r) R₀ hF₀.factorialBound (by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  refine ⟨2 * c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 1) k₁)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hF₀.factorialBound ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun 𝔥 B τ X hX hLowIff hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ hLowIff.1
  have EEImpl : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [matrixEqMul_37, J_squared, matrixIdentity_773, one_kronecker_one]
  have matrixInProof_97 : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (castIdentity_13 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have hSubmoduleIdentity : ∀ (A : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℝ) x y,
      ThetaFunctions.subringIdentity (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [ThetaFunctions.subringIdentity, matrixInProof_97, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have q1Impl : (ofRealIdentity τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = matrixInProof_17 τ ⊗ₖ 1 := by
    rw [matrixIdentity_839, matrixEqMul_37, eq_neg_of_add_eq_zero_left a2]; rfl
  have q2Impl := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ submoduleInProof_2 𝔥, ∀ y ∈ submoduleMatrix_6 ℝ B, Y * y ∈ submoduleMatrix_6 ℝ B := fun Y hY y hy =>
    SiegelModularVarieties.InrInlCondition.submoduleIdentity_11 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : matrixSymplecticGroup g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact vMembership_3 ⟨⟨(matrixInProof_23 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (matrixIdentity_79 (K := ℝ) A b).subst (motive := (· ∈ submoduleMatrix_6 ℝ B)) (submoduleMatrixMembership (hB A hA b hb))) y hy)
  have keep' : ∀ Y ∈ submoduleInProof_2 𝔥, ∀ x ∈ (submoduleMatrix_6 ℝ B).comap (rowCoordinates g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (submoduleMatrix_6 ℝ B).comap (rowCoordinates g r ℝ).toLinearMap := fun Y hY x hx => by
    show rowCoordinates g r ℝ _ ∈ submoduleMatrix_6 ℝ B
    rw [rowCoordinatesIdentity]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, p3Impl, -, primrecGt⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (ofRealIdentity τ ⊗ₖ 1) ((submoduleMatrix_6 ℝ B).comap (rowCoordinates g r ℝ).toLinearMap) X
    ⟨by rw [matrixIdentity_839, J_transpose, matrixIdentity_773], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, EEImpl, neg_neg]),
      by rw [matrixEqMul_37, a1, matrixIdentity_773, one_kronecker_one], fun x y => by
        rw [hSubmoduleIdentity, hSubmoduleIdentity, q1Impl, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 q2Impl.1).eq, dotProduct_comm],
      fun x hx => by rw [ThetaFunctions.detIdentity, hSubmoduleIdentity, q1Impl]; simpa using q2Impl.dotProduct_mulVec_pos hx⟩
    ⟨EEImpl ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => vMembership_3 (rowCoordinates g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := colIdentityMemValuationSubring.cardIdentityEqSingle fun p : idealMvPowerSeries_2 g × Fin r => b p.1 p.2
      have e : ThetaFunctions.toSubmoduleInProof z = (F : ℝ) • (rowCoordinates g r ℝ).symm (matrixInProof_23 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (submoduleMatrixMembership (K := ℝ) hb)) _ hx) (keep' _ hLowIff.2.2)
  have cast : ∀ x : OptimalSubvarieties.subringInProof_9 g r ℚ, matrixInProof_23 ℝ (matrixInProof_44 (fun j k => of fun p q => P (p, j) (q, k)) x) =
      rowCoordinates g r ℝ (ThetaFunctions.matrixInProof_4 P *ᵥ (rowCoordinates g r ℝ).symm (matrixInProof_23 ℝ x)) := fun x => by
    rw [show x = rowCoordinates g r ℚ ((rowCoordinates g r ℚ).symm x) from rfl, matrixEqRowCoordinates]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => aMemU (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => injectiveMatrix_2 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (submoduleMatrixMembership (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (primrecGt _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (ThetaFunctions.matrixInProof_4 P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * ThetaFunctions.matrixInProof_4 P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← hSubmoduleIdentity, p3Impl, ThetaFunctions.subringIdentity, matrixInProof_97, mulVec_mulVec, dotProduct_comm]
  have s2 : (matrixInProof_23 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * matrixInProof_23 ℝ A ⊗ₖ 1) := by
    have := congrArg (matrixInProof_23 ℝ) (eq_neg_of_add_eq_zero_left (hLowIff.2.1 A hA))
    rw [← neg_mul, matrixIdentity_79, matrixIdentity_79, ← J_transpose, matrixInProof_23, matrixInProof_23, matrixInProof_23, transpose_map, transpose_map] at this
    rw [matrixIdentity_839, matrixEqMul_37, matrixEqMul_37, ← matrixIdentity_773, ← neg_mul, ← J_transpose, ← matrixIdentity_96 (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have s3Impl : ThetaFunctions.matrixInProof_4 P * (matrixInProof_23 ℝ A ⊗ₖ 1 * ThetaFunctions.matrixInProof_4 P) = matrixInProof_23 ℝ A ⊗ₖ 1 * ThetaFunctions.matrixInProof_4 P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (keep' _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have s4Impl := congrArg transpose s3Impl
  have cardGt := EEImpl ℝ
  simp only [transpose_mul] at s4Impl
  have synthInstanceCheckSynthOrder : matrixInProof_23 ℝ A ⊗ₖ 1 * ThetaFunctions.matrixInProof_4 P = ThetaFunctions.matrixInProof_4 P * matrixInProof_23 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize matrixInProof_23 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize ThetaFunctions.matrixInProof_4 P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(s4Impl * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [s3Impl] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + cardGt * (a * p) - cardGt * (p * a)
  refine injectiveMatrix_2 (K := ℝ) ?_
  rw [matrixIdentity_79, matrixIdentity_79]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := idealMvPowerSeries_2 g), Matrix.one_apply, ThetaFunctions.matrixInProof_4, -Fintype.sum_sum_type] using
    congrFun (congrFun synthInstanceCheckSynthOrder (p, j)) (q, k)
end OptimalSubvarieties.ThetaGaloisOrbits
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
theorem gramCard_4 (pos : MatrixPosDefCondition_3) (gram : ContainsSpecialLinearCardCondition_12) : ContainsSpecialLinearCardCondition_22 := by
  classical
  intro p _ R₀ hR₀ hd₀
  obtain ⟨c₀, k₁, hc₀⟩ := gram p R₀ hR₀ hd₀
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 1) k₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 1 hd₀)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => y (w j)) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    exact hb _ _ (hw j) a)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (powBoundInProof_142 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  refine or_iff_not_imp_left.2 fun hφ => ?_
  have ex : ∃ j : ℕ, ¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ) := by
    obtain ⟨γ, hγ⟩ := not_forall.1 hφ
    refine ⟨(φ (y γ)).natAbs, fun h => hγ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h γ) ?_)⟩
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hl.one_lt)
  obtain ⟨j, j1Impl, j2Impl⟩ : ∃ j : ℕ, (¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ)) ∧ ∀ γ, (l : ℤ) ^ j ∣ φ (y γ) := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases h : Nat.find ex with _ | j
    · simp
    · exact not_not.1 (Nat.find_min ex (m := j) (by omega))
  refine ⟨j, w, fun γ => le_trans ?_ (Nat.le_add_left _ _)⟩
  by_contra hγ
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  have isRelPrimeBind : ∀ (k : ℕ) (x : ℤ), (l : ℤ) ^ k ∣ Δ s * x → (l : ℤ) ^ k ∣ x := fun k x =>
    (Nat.prime_iff_prime_int.1 hl).pow_dvd_of_dvd_mul_left k fun h => hN ((Int.natCast_dvd_natCast.1 h).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
  have sp : ∀ ε, isAdicCompleteIdeal (y ε) ∈ Submodule.span ℚ (isAdicCompleteIdeal '' ((fun j => y (w j)) '' s)) := fun ε => by
    rw [Set.image_image]; exact hs s hcard.ge _
  obtain ⟨M, hM⟩ := hy γ
  let ψ : (p → ℤ) →+ ℤ := φ.comp (AddMonoidHom.id _ + 4 • M)
  have hψ : ∀ ε, ψ (y ε) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  refine j1Impl fun δ => isRelPrimeBind _ _ ?_
  have h4 := mDivisibility_2 ψ (m := (l : ℤ) ^ (j + 1)) ?_ (hΔ s _ (sp (γ⁻¹ * δ)))
  · rwa [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨γ', t, a1, a2⟩ := Set.mem_toFinset.1 (hsub hi)
  choose z hz using a1
  have e1 : y (γ * w i) = t • y γ' + (l : ℤ) • z := funext fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hz a]
  have e2 : isAdicCompleteIdeal z = (l : ℚ)⁻¹ • (isAdicCompleteIdeal (y (γ * w i)) - (t : ℚ) • isAdicCompleteIdeal (y γ')) := funext fun a => by
    have : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    simp only [isAdicCompleteIdeal, e1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have a3 := mDivisibility_2 φ (m := (l : ℤ) ^ j) (by rintro _ ⟨i, -, rfl⟩; exact j2Impl _)
    (hΔ s z (e2 ▸ Submodule.smul_mem _ _ (sub_mem (sp _) (Submodule.smul_mem _ _ (sp _)))))
  rw [map_zsmul, smul_eq_mul] at a3
  rw [hψ, e1, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, pow_succ']
  exact dvd_add (pow_succ' (l : ℤ) j ▸ a2.mul_left t) (mul_dvd_mul_left _ (isRelPrimeBind _ _ a3))
end OptimalSubvarieties.ThetaGaloisOrbits
end
