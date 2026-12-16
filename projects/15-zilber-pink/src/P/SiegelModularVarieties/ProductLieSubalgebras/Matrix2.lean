import P.SiegelModularVarieties.ProductLieSubalgebras.ToSubmoduleLam
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.submonoidInProof_9
open Matrix OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition

section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def matrixInProof_525 (N : ℕ) : Finset (Matrix m n ℤ) :=
  Fintype.piFinset fun _ : m => Fintype.piFinset fun _ : n => Finset.Icc (-(N : ℤ)) N

theorem matrixIff_31 {N : ℕ} {B : Matrix m n ℤ} : B ∈ matrixInProof_525 N ↔ ∀ i j, |B i j| ≤ N := by
  unfold matrixInProof_525
  constructor
  · intro h i j
    have h1 := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 h i) j
    exact abs_le.2 (Finset.mem_Icc.1 h1)
  · intro h
    exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (h i j))

theorem matrixInProof_566 (N : ℕ) : (matrixInProof_525 (m := m) (n := n) N).card ≤ (N + 2) ^ (2 * (Fintype.card m * Fintype.card n)) := by
  have h1 : (Finset.Icc (-(N : ℤ)) N).card ≤ (N + 2) ^ 2 := by
    rw [Int.card_Icc, show (N + 2) ^ 2 = N * N + 4 * N + 4 by ring]; omega
  calc (matrixInProof_525 (m := m) (n := n) N).card = ((Finset.Icc (-(N : ℤ)) N).card ^ Fintype.card n) ^ Fintype.card m := by
        unfold matrixInProof_525
        refine (Fintype.card_piFinset (fun _ : m => Fintype.piFinset fun _ : n => Finset.Icc (-(N : ℤ)) N)).trans ?_
        simp [Fintype.card_piFinset, Finset.prod_const]
    _ ≤ (((N + 2) ^ 2) ^ Fintype.card n) ^ Fintype.card m := by gcongr
    _ = (N + 2) ^ (2 * (Fintype.card m * Fintype.card n)) := by rw [← pow_mul, ← pow_mul]; ring_nf

theorem addIdentity_556 (l : Matrix m n ℤ) (x y : Matrix m n ℚ) : degreeOfEqMinpoly l (x + y) = degreeOfEqMinpoly l x + degreeOfEqMinpoly l y := by
  simp [degreeOfEqMinpoly, mul_add, Finset.sum_add_distrib]

theorem surjectiveSymmApplyApplyEq (l : Matrix m n ℤ) (c : ℚ) (x : Matrix m n ℚ) : degreeOfEqMinpoly l (c • x) = c * degreeOfEqMinpoly l x := by
  simp only [degreeOfEqMinpoly, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

theorem singleIdentity_91 (f : Module.Dual ℚ (Matrix m n ℚ)) (M : Matrix m n ℚ) :
    f M = ∑ i, ∑ j, M i j * f (single i j 1) := by
  classical
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (M i j) = M i j • single i j (1 : ℚ) by rw [Matrix.smul_single, smul_eq_mul, mul_one],
    map_smul, smul_eq_mul]

end

theorem cardLeTrans (hC : OptimalSubvarieties.SubmoduleSpanCondition_6) : BinaryPolynomialTopCondition := by
  intro m n _ _
  classical
  obtain ⟨e₁, he₁⟩ := hC (m × n)
  set d := Fintype.card m * Fintype.card n with hd
  refine ⟨e₁ + 2 * d * d + 1, fun N => ⟨?_, ?_⟩⟩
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
