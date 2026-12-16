module

public import P.ThetaIntegralModels.ThetaConstants.ScalarColumnImage

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PosDefIsUnitTheory.DependsOnMeasureCondition

open Matrix

theorem existsMatrixIsUnit {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U0Impl : Matrix (Fin g) (Fin g) ℤ, IsUnit U0Impl.det ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → eigenvaluesInProof U0Impl Y ≤ eigenvaluesInProof U Y := by
  obtain ⟨l, hl, hlowImpl⟩ := mulBoundInProof_166 hY
  set m0 := min l 1 with hm0
  have hLtMinIdentity_8 : 0 < m0 := lt_min hl one_pos
  have hMinLeRightIdentity_11 : m0 ≤ 1 := min_le_right _ _
  have hByIdentity_836 : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ i, m0 ≤ congr U Y i i := by
    intro U hU i
    rw [scalarColumnImageIdentity_7]
    have h1 := oneLeScalarColumnImage hU i
    have h2 := hlowImpl (scalarColumnImage U i)
    have h3 : m0 ≤ l := min_le_left _ _
    nlinarith
  set L := m0 ^ g with hL
  have hAbsPosIdentity : 0 < L := pow_pos hLtMinIdentity_8 g
  have key : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ j, congr U Y j j * L ≤ eigenvaluesInProof U Y := by
    intro U hU j
    rw [eigenvaluesInProof, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply mul_le_mul_of_nonneg_left _ (valuePos_60 hY hU j).le
    calc L = m0 ^ g := rfl
      _ ≤ m0 ^ (Finset.univ.erase j).card := by
        apply pow_le_pow_of_le_one hLtMinIdentity_8.le hMinLeRightIdentity_11
        calc (Finset.univ.erase j).card ≤ Finset.univ.card := Finset.card_erase_le
          _ = g := by simp
      _ = ∏ _i ∈ Finset.univ.erase j, m0 := (Finset.prod_const _).symm
      _ ≤ ∏ i ∈ Finset.univ.erase j, congr U Y i i :=
        Finset.prod_le_prod₀ (fun _ _ => hLtMinIdentity_8.le) (fun i _ => hByIdentity_836 U hU i)
  set K : ℤ := ⌈eigenvaluesInProof 1 Y / L / l⌉ with hK
  have bound : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → eigenvaluesInProof U Y ≤ eigenvaluesInProof 1 Y →
      ∀ k j, U k j ∈ Set.Icc (-K) K := by
    intro U hU hP k j
    have h1 : congr U Y j j ≤ eigenvaluesInProof 1 Y / L := by
      rw [le_div_iff₀ hAbsPosIdentity]; exact (key U hU j).trans hP
    have h2 : scalarColumnImage U j ⬝ᵥ scalarColumnImage U j ≤ eigenvaluesInProof 1 Y / L / l := by
      rw [le_div_iff₀ hl]
      have := hlowImpl (scalarColumnImage U j)
      rw [scalarColumnImageIdentity_7] at h1
      linarith
    have h3 : |(U k j : ℝ)| ≤ (K : ℝ) := by
      have a := powBoundInProof_282 (U k j)
      have b := scalarColumnImageBound_12 U j k
      have c := Int.le_ceil (eigenvaluesInProof 1 Y / L / l)
      simp only [scalarColumnImage] at b
      linarith
    have h4 : |U k j| ≤ K := by
      rw [← Int.cast_abs] at h3; exact_mod_cast h3
    exact abs_le.mp h4
  let S : Set (Matrix (Fin g) (Fin g) ℤ) := {U | IsUnit U.det ∧ eigenvaluesInProof U Y ≤ eigenvaluesInProof 1 Y}
  have hfin : S.Finite := by
    have prodMulDistribHprod : (Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Set.Icc (-K) K).Finite :=
      Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine prodMulDistribHprod.subset ?_
    intro U hU
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    intro k j
    exact bound U hU.1 hU.2 k j
  have hMatrixEqLeRfl : (1 : Matrix (Fin g) (Fin g) ℤ) ∈ S := ⟨by simp, le_rfl⟩
  obtain ⟨U0Impl, hU0Impl, hminImpl⟩ := Set.exists_min_image S (fun U => eigenvaluesInProof U Y) hfin ⟨1, hMatrixEqLeRfl⟩
  refine ⟨U0Impl, hU0Impl.1, fun U hU => ?_⟩
  by_cases h : eigenvaluesInProof U Y ≤ eigenvaluesInProof 1 Y
  · exact hminImpl U ⟨hU, h⟩
  · exact (hminImpl 1 hMatrixEqLeRfl).trans (le_of_not_ge h)

theorem mulBoundInProof_224 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (hminImpl : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → eigenvaluesInProof U Y ≤ eigenvaluesInProof V Y)
    (i j : Fin g) (hij : i ≠ j) : 2 * |congr U Y i j| ≤ congr U Y i i := by
  have step : ∀ s : ℤ, s ^ 2 = 1 → 0 ≤ 2 * (s : ℝ) * congr U Y i j + congr U Y i i := by
    intro s hs
    have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
    set V := updateCol U j (fun k => U k j + s • U k i) with hVdef
    have hV : IsUnit V.det := by
      rw [hVdef, det_updateCol_add_smul_self U hij.symm s]; exact hU
    have hScalarColumnImageIdentity : ∀ k, k ≠ j → scalarColumnImage V k = scalarColumnImage U k := by
      intro k hk; ext m; simp [hVdef, scalarColumnImage, updateCol_apply, hk]
    have hScalarColumnImageIdentity_2 : scalarColumnImage V j = scalarColumnImage U j + (s : ℝ) • scalarColumnImage U i := by
      ext m; simp [hVdef, scalarColumnImage, updateCol_apply]
    have hdiag : ∀ k, k ≠ j → congr V Y k k = congr U Y k k := by
      intro k hk; rw [scalarColumnImageIdentity_7, scalarColumnImageIdentity_7, hScalarColumnImageIdentity k hk]
    have hjj : congr V Y j j =
        congr U Y j j + 2 * (s : ℝ) * congr U Y i j + (s : ℝ) ^ 2 * congr U Y i i := by
      rw [scalarColumnImageIdentity_7, scalarColumnImageIdentity_7, scalarColumnImageIdentity_7, scalarColumnImageIdentity_7, hScalarColumnImageIdentity_2]
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [conjTransposeEqTransposeOfTrivialEq hY.1 (scalarColumnImage U j) (scalarColumnImage U i)]
      ring
    have hP := hminImpl V hV
    rw [eigenvaluesInProof, eigenvaluesInProof, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hP
    have hrestImpl : ∏ k ∈ Finset.univ.erase j, congr V Y k k = ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_congr rfl fun k hk => hdiag k (Finset.ne_of_mem_erase hk)
    rw [hrestImpl] at hP
    have hpos : 0 < ∏ k ∈ Finset.univ.erase j, congr U Y k k :=
      Finset.prod_pos fun k _ => valuePos_60 hY hU k
    have h1 := le_of_mul_le_mul_right hP hpos
    rw [hjj, hs'] at h1
    linarith
  have a := step 1 (by norm_num)
  have b := step (-1) (by norm_num)
  push_cast at a b
  rcases abs_cases (congr U Y i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem submatrixIdentity_22 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) (i j : Fin g) :
    congr (U.submatrix id σ) Y i j = congr U Y (σ i) (σ j) := by
  rw [scalarColumnImageIdentity_7, scalarColumnImageIdentity_7]
  rfl

theorem isUnitSubmatrix_3 {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (σ : Equiv.Perm (Fin g)) : IsUnit (U.submatrix id σ).det := by
  rw [det_permute']
  exact (Units.isUnit _).map (Int.castRingHom ℤ) |>.mul hU

theorem submatrixIdentity_30 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ)
    (σ : Equiv.Perm (Fin g)) : eigenvaluesInProof (U.submatrix id σ) Y = eigenvaluesInProof U Y := by
  simp only [eigenvaluesInProof, submatrixIdentity_22]
  exact Equiv.prod_comp σ (fun i => congr U Y i i)

end PosDefIsUnitTheory.DependsOnMeasureCondition
