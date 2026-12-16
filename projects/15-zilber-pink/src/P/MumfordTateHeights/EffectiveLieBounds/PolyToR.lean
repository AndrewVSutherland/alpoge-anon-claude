import P.MumfordTateHeights.EffectiveLieBounds.NatAddEqAddNatNatAdd
import P.MumfordTateHeights.EffectiveLieBounds.TupleSort
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaValueBounds (valuationLePow Ext)
open OptimalSubvarieties.PolynomialBounds (IBImpl aevalIdentity_14 matrixInProof_208 cardFactorial ofRealEqOne MvPolynomialTotalDegreeCondition_2 SmoothHypersurfacesImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem oneApplyCastInjectiveEq : derivationInProof (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [derivationInProof, J, Matrix.one_apply]
theorem matrixOneApply : IBImpl 1 (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp, oneApplyCastInjectiveEq⟩
theorem mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem fromBlocksEqNorm {A : matrixSymplecticGroup g ℚ} (h : A ∈ symplecticGroup (Fin g) ℚ) : A⁻¹ = -(J (Fin g) ℚ * Aᵀ * J (Fin g) ℚ) := by
  rw [SymplecticGroup.inv_eq_symplectic_inv A h, neg_mul, neg_mul]
section
variable {k m n : Type} {X Y D : ℕ} {A B : Matrix m n ℚ}
def Bd (X : ℕ) (A : Matrix m n ℚ) : Prop := ∀ i j, |A i j| ≤ X
theorem Bd.mul [Fintype m] {A : Matrix k m ℚ} (h : Bd X A) (h' : Bd Y B) : Bd (Fintype.card m * (X * Y)) (A * B) :=
  fun i j => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℚ) * Y) fun l _ => by
    rw [abs_mul]; exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by simp))
theorem matrixSmulApply_3 (h0 : 0 < D) (h : IBImpl X ((D : ℚ) • A)) : Bd X A := fun i j => by
  obtain ⟨z, h1, h2⟩ := PolynomialBounds.iffMatrixMono.1 h i j
  have h3 : |(z : ℚ)| ≤ X := by exact_mod_cast h1
  rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at h3
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h0)).trans h3
theorem matrixSmulApply_2 (h : IBImpl X ((D : ℚ) • A)) (h' : Bd Y A) : IBImpl (D * Y) ((D : ℚ) • A) := PolynomialBounds.iffMatrixMono.2 fun i j => by
  obtain ⟨z, -, h2⟩ := PolynomialBounds.iffMatrixMono.1 h i j
  refine ⟨z, ?_, h2⟩
  have : |(z : ℚ)| ≤ D * Y := by
    rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h' i j) (Nat.cast_nonneg _)
  exact_mod_cast this
end
theorem derivationInProof_15 {D : ℕ} {α : matrixSymplecticGroup g ℚ} (h : MvPolynomialIsHomogeneousCondition_2 D α) (A B : matrixSymplecticGroup g ℤ) : MvPolynomialIsHomogeneousCondition_2 D (derivationInProof A * α * derivationInProof B) :=
  let ⟨h0, Z, hZImpl⟩ := h
  ⟨h0, A * Z * B, (mulIdentity_12 _ _).trans (by rw [mulIdentity_12, show derivationInProof Z = _ from hZImpl, mul_smul_comm, smul_mul_assoc])⟩
theorem oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem polyMemSymplecticGroup (fr : MumfordTateBounds.Frame) (g : ℕ) : ∃ f, PolynomialBounds.Poly f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, MvPolynomialIsHomogeneousCondition_2 D α →
    ∃ γ : submoduleAddSubmonoid g, Bd (f D) (derivationInProof γ.1 * α) := by
  obtain ⟨c₀, c0, red⟩ := fr.frameInProof_46 g
  obtain ⟨c, hc, s4Impl⟩ := fr.mvPolynomialInProof_11 g c₀ c0
  refine ⟨_, (PolynomialBounds.Poly.const (Fintype.card (idealMvPowerSeries_2 g))).mul (((PolynomialBounds.Poly.const (Fintype.card (idealMvPowerSeries_2 g))).mul ((PolynomialBounds.Poly.const 1).mul
    (PolynomialBounds.Poly.idImpl.mul (PolynomialBounds.Poly.const ⌈c⁻¹⌉₊)))).mul (.const 1)), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : Pt g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : Pt g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : Pt g) ∈ pNeEval g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := derivationInProof_15 hD γ.1 1
  rw [oneIdentity_5, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize derivationInProof γ.1 * α = A at *
  obtain ⟨D0Impl, W, hW⟩ := derivationInProof_15 s2 (J _ ℤ) (J _ ℤ)
  rw [oneApplyCastInjectiveEq] at hW
  have tm : ∀ A B : matrixSymplecticGroup g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have e3Impl : matrixInProof_17 (castToBlocks A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [matrixInProof_17, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show ofRealIdentity (I • 1 : Pt g) = J _ ℝ by simp [ofRealIdentity, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact ThetaGaloisOrbits.G.matrixEqOne_14), fromBlocksEqNorm s1,
      ← show toR (J _ ℚ) = J _ ℝ from ThetaGaloisOrbits.G.matrixIdentity_96 g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, w1Impl, w2Impl, -⟩, -⟩ := s4Impl _ hγ
  have submoduleExpSym := fun x => ((fr.hL1Impl g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [e3Impl] at w2Impl submoduleExpSym
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have finValuation := matrixSmulApply_3 (D := 1) one_pos (by simpa using matrixOneApply (g := g))
  refine (finValuation.mul fun x y => ?_).mul finValuation
  have D1 : (0 : ℝ) < D := by exact_mod_cast D0Impl
  have e4 : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have b1Impl : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have e5 : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [e4, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (submoduleExpSym x)
    rw [e5] at this ⊢
    exact_mod_cast this
  have b2Impl := fun x => (le_mul_of_one_le_right hc.le (b1Impl x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w2Impl x x)) (sq_nonneg _)))
  have b3Impl : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (w2Impl x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (w1Impl (.inr i))).2 (b2Impl (.inr i))
    · exact (le_mul_inv_iff₀ (w1Impl (.inr i))).1 (b2Impl (.inl i))
  have b4Impl := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← e4] at b4Impl
  have pointSubmoduleLePow : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left b4Impl (sq_nonneg c)]) D1.le).2
  have phiInProof : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 pointSubmoduleLePow).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast phiInProof

theorem addBound_376 {x x' y : ℚ} {K : ℕ} (h : |(x : ℝ) + x'| ≤ 1 / 2) (h' : |y| ≤ K) : |x' + x - 2⁻¹ * y| ≤ (1 + K : ℕ) := by
  rw [← Rat.cast_add, ← Rat.cast_abs, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by simp, Rat.cast_le, abs_le] at h
  rw [abs_le] at h' ⊢
  push_cast
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem polyConst : ExtMatrixConditionCondition_4 := by
  rintro ⟨fr, -, -, ⟨m1, prodEqMul, -⟩, -⟩ g r
  obtain ⟨f, hf, H⟩ := polyMemSymplecticGroup fr g
  obtain ⟨e, he⟩ := PolynomialBounds.Poly.idImpl.mul ((hf.add (.const 1)).add (((PolynomialBounds.Poly.const (Fintype.card (idealMvPowerSeries_2 g))).mul
    ((PolynomialBounds.Poly.const (Fintype.card (idealMvPowerSeries_2 g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (idealMvPowerSeries_2 g) * (Fintype.card (idealMvPowerSeries_2 g) * (1 * 1) * 1)))))
  refine ⟨e, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((prodEqMul g r).1 ℚ).1 α).1 hα
  obtain ⟨D0Impl, X, x1, x2Impl⟩ := iffAndCongrRightUniv.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (iffAndCongrRightUniv.2 ⟨D0Impl, X, x1, ((iffMatrixSmul x1).1 x2Impl).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : OptimalSubvarieties.subringInProof_9 g r ℤ, Bd 1 (b'.map Int.cast + derivationInProof γ₀.1 * b) :=
    ⟨of fun i j => -round ((derivationInProof γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (prodEqMul g r).2.2.2 γ₀ b' _ ((hc.add ((PolynomialBounds.isSymmInProof_2 (m1 := m1) (v := b'.map Int.cast)
    (v' := derivationInProof γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, y0Impl, y⟩ := iffAndCongrRightUniv.1 (derivationInProof_15 hD γ.1 1)
  rw [oneIdentity_5, mul_one] at y
  rw [h3, (((prodEqMul g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨y1Impl, y2, hRLeY, maxInProof⟩ := (iffMatrixSmul y0Impl).1 y
  have finValuation := Bd.mul (A := _ᵀ) (fun i j => h2 j i) (matrixSmulApply_3 (D := 1) one_pos (by simpa using matrixOneApply (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine sMODIffPow.2 ⟨D, D0Impl, d1, (iffMatrixSmul d1).2 ⟨(matrixSmulApply_2 y1Impl h1).mono (le _ (by omega)), (matrixSmulApply_2 y2 h2).mono (le _ (by omega)),
    (matrixSmulApply_2 hRLeY fun i j => (abs_neg _).trans_le (finValuation.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (matrixSmulApply_2 maxInProof fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact addBound_376 (h4 i j) (finValuation.mul h2 i j)

theorem injectiveLeCard (modelInProof : DetMatrixCondition) {T T' : Pt (g + r)} (h : T ∈ detEqUniv g r) (h' : T' ∈ detEqUniv g r) (e : grImpl T = grImpl T') : T = T' := by
  have om : ∀ T T' : Pt (g + r), matrixInProof_36 T * matrixInProof_37 T' = T' - T := fun T T' => by
    rw [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
  have e1 : matrixInProof_36 T * vEqZero T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) = -I • (matrixInProof_36 T * vEqZero T) := by
    rw [vEqZero, mul_fromCols, om, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  have e2 : matrixInProof_36 T * grImpl T = -I • matrixInProof_36 T := by
    rw [grImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ (modelInProof g r _ h).1.isUnit]
  have e3Impl : grImpl T' * matrixInProof_37 T' = I • matrixInProof_37 T' := (((modelInProof g r _ h').2.1 _).2 rfl).1
  have e4 := Matrix.mul_assoc (matrixInProof_36 T) (grImpl T) (matrixInProof_37 T')
  rw [e2, e, e3Impl, Matrix.smul_mul, Matrix.mul_smul, om, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at e4
  exact (sub_eq_zero.1 (e4.resolve_left fun k => I_ne_zero (by linear_combination -k / 2))).symm
theorem mulIdentity_378 {R : Type} [CommRing R] (A B C D : matrixSymplecticGroup (g + r) R) : rootMultiplicityEqD A B * rootMultiplicityEqD C D = rootMultiplicityEqD (A * C) (B * D) := by
  simp only [rootMultiplicityEqD, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem addEqOne_11 {R : Type} [CommRing R] : rootMultiplicityEqD (1 : matrixSymplecticGroup (g + r) R) (1 : matrixSymplecticGroup (g + r) R) = 1 := by
  simp only [rootMultiplicityEqD, reindex_apply, fromBlocks_one, submatrix_one_equiv]
theorem matrixMapAddEq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : matrixSymplecticGroup (g + r) R) :
    (rootMultiplicityEqD A B).map φ = rootMultiplicityEqD (A.map φ) (B.map φ) := by
  rw [fromBlocksIdentity_8, fromBlocksIdentity_8, Matrix.map_add _ (map_add φ), mapMatrixIdentity_4, mapMatrixIdentity_4]
theorem lowMulOne {α α' : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) (h' : mapMatrixIdentity_2 α') : mapMatrixIdentity_2 (rootMultiplicityEqD α α') := by
  have q : ∀ {g r : ℕ} {A : matrixSymplecticGroup (g + r) ℚ}, (∀ j, A *ᵥ low ℚ g j = low ℚ g j) ↔ A * ThetaGaloisOrbits.G.atTopElim g r ℚ = ThetaGaloisOrbits.G.atTopElim g r ℚ := by
    intro g r A; simpa using ThetaGaloisOrbits.G.lowIffInl (A := A) (c := 1)
  have hJImpl : J (Fin ((g + g) + (r + r))) ℚ = rootMultiplicityEqD (J _ ℚ) (J _ ℚ) := by
    rw [← mul_one (J (Fin ((g + g) + (r + r))) ℚ), ← addEqOne_11, fromBlocksIdentity_8, fromBlocksIdentity_8, mul_add, tagEq (mulIdentity_137 _), tagEq (mulIdentity_137 _),
      mul_one]
  refine ⟨SymplecticGroup.mem_iff.2 ?_, q.2 ?_⟩
  · rw [hJImpl, show (rootMultiplicityEqD α α')ᵀ = rootMultiplicityEqD αᵀ α'ᵀ by rw [fromBlocksIdentity_8, fromBlocksIdentity_8, transpose_add, mvPolynomialInProof_158, mvPolynomialInProof_158], mulIdentity_378, mulIdentity_378,
      SymplecticGroup.mem_iff.1 h.1, SymplecticGroup.mem_iff.1 h'.1]
  · conv_rhs => rw [← one_mul (ThetaGaloisOrbits.G.atTopElim _ _ ℚ), ← addEqOne_11]
    simp only [fromBlocksIdentity_8, add_mul, xIdentity_30 (subalgebraInProof_84 _), q.1 h.2, q.1 h'.2, one_mul]
theorem mulMemMulVecMulVec_2 {α β : matrixSymplecticGroup (g + r) ℚ} (h : mapMatrixIdentity_2 α) (h' : mapMatrixIdentity_2 β) : mapMatrixIdentity_2 (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩

theorem polyConst_2 : ExtMatrixConditionCondition_6 := by
  rintro ⟨fr, -, -, ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof, -, modelInProof_3, -⟩, -⟩ hCardBound_3 hnfImpl g r
  obtain ⟨c, hnfImpl⟩ := hnfImpl (g + g) (r + r)
  have k := PolynomialBounds.Poly.const (Fintype.card (idealMvPowerSeries_2 ((g + g) + (r + r))))
  have p := (PolynomialBounds.Poly.idImpl.add (.const 2)).pow c
  obtain ⟨e, he⟩ := k.mul ((k.mul (p.mul .idImpl)).mul (k.mul ((k.mul ((PolynomialBounds.Poly.const 1).mul p)).mul (.const 1))))
  refine ⟨e, fun α α' D 𝔲 Y T T' h h' ⟨D0Impl, Z, hZImpl⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, n2Impl, ⟨δ, hδ, toNNRealSubmodule⟩, powBoundInProof_3⟩ => ?_⟩
  have hμ := lowMulOne h h'
  have hPoly_3 := PolynomialBounds.isUnitDet_6 hμ
  have submoduleInProof_74 : ∀ {A : matrixSymplecticGroup (g + r) ℚ}, mapMatrixIdentity_2 A → OptimalSubvarieties.toC A * (OptimalSubvarieties.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (PolynomialBounds.isUnitDet_6 h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ detEqUniv g r, ∀ T' ∈ detEqUniv g r, castToBlocks (rootMultiplicityEqD α α') (boundedDegreeMembership T T') = boundedDegreeMembership (castToBlocks α T) (castToBlocks α' T') :=
    fun T a T' a' => by
      obtain ⟨b1Impl, b2Impl, -⟩ := (modelInProof g r T a).2.2.2 α h
      obtain ⟨b3Impl, b4Impl, -⟩ := (modelInProof g r T' a').2.2.2 α' h'
      have c1 := ((hCardBound_3 g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((hCardBound_3 g r g r).1 _ _).1.2 ⟨b1Impl, b3Impl⟩
      obtain ⟨pointSubmoduleLePow, phiInProof, -⟩ := (modelInProof _ _ _ c1).2.2.2 _ hμ
      refine injectiveLeCard modelInProof pointSubmoduleLePow c2 ?_
      rw [phiInProof, ((hCardBound_3 g r g r).1 _ _).2.2 c1, ((hCardBound_3 g r g r).1 _ _).2.2 c2, b2Impl, b4Impl,
        show OptimalSubvarieties.toC (rootMultiplicityEqD α α') = rootMultiplicityEqD (OptimalSubvarieties.toC α) (OptimalSubvarieties.toC α') from matrixMapAddEq (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := rootMultiplicityEqD (OptimalSubvarieties.toC α)⁻¹ (OptimalSubvarieties.toC α')⁻¹) (by rw [mulIdentity_378, submoduleInProof_74 h, submoduleInProof_74 h', addEqOne_11]), mulIdentity_378, mulIdentity_378]
  obtain ⟨hT, hT'⟩ := ((hCardBound_3 g r g r).1 _ _).1.1 n2Impl.1
  obtain ⟨lieInProof_139, cjImpl⟩ := PolynomialBounds.existsExistsDerivationIsUnitNonsing hPoly_3 𝔮
  have totalDegreeIffEval : MvPolynomialIsHomogeneousCondition_2 D (rootMultiplicityEqD α α') := ⟨D0Impl, rootMultiplicityEqD Z Z', (matrixMapAddEq (Int.castRingHom ℚ) _ _).trans (by
    erw [hZImpl, hZ']; rw [fromBlocksIdentity_8, fromBlocksIdentity_8, algebraMapIdentity_30, algebraMapIdentity_30, smul_add])⟩
  have hν := mulMemMulVecMulVec_2 hμ ((prodEqMul _ _).2.2.1 _ (ThetaGaloisOrbits.G.baseVarInProof_3 hδ)).1
  obtain ⟨γ, hγ, smImpl⟩ := hnfImpl _ D hν (by simpa only [oneIdentity_5, one_mul] using derivationInProof_15 totalDegreeIffEval 1 δ⁻¹.1)
  obtain ⟨E, subalgebraInProof_4, -, ib⟩ := sMODIffPow.1 (smImpl.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨lieInProof_139, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((modelInProof_3 _ _ _ hμ).2.2.2 _ _ cjImpl).2.2 _ n2Impl.1).2.1 n2Impl,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← PolynomialBounds.mulEqA hPoly_3 A] at hA ⊢
    show PolynomialBounds.lieInProof_12 (rootMultiplicityEqD α α') ((rootMultiplicityEqD α α')⁻¹ * A * rootMultiplicityEqD α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (toNNRealSubmodule ((cjImpl _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show rootMultiplicityEqD α α' * A * (rootMultiplicityEqD α α')⁻¹ ∈ Submodule.span ℚ _
    have E1Impl : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 subalgebraInProof_4.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero E1Impl E1Impl)).1 (Submodule.subset_span ⟨lieInProof_139.smul_mem _ ((cjImpl A).1 a1), ?_⟩)
    obtain ⟨B', b1Impl, b2Impl⟩ := ((ib.mul (PolynomialBounds.IBImpl.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((matrixOneApply.mul ib.algebraicIndependentEqZero).mul matrixOneApply).existsCharZeroIsAlgClosed).mono (he (D + N))
    refine ⟨B', b1Impl, b2Impl.trans ?_⟩
    have hPoly := PolynomialBounds.isUnitDet_6 ((prodEqMul _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← fromBlocksEqNorm (mulMemMulVecMulVec_2 ((prodEqMul _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, PolynomialBounds.mulEqOne_9, PolynomialBounds.mulEqOne_9, inv_inv,
      ← PolynomialBounds.mulEqOne_9 δ]
    show _ = _ * ((E * E : ℚ) • (rootMultiplicityEqD α α' * A * (rootMultiplicityEqD α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ hPoly]
  · rw [← (((modelInProof_3 _ _ _ h).2.2.2 _ _ ((modelInProof_3 _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨b1Impl, -, b2Impl⟩ := (modelInProof g r T₁ h1).2.2.2 _ (modelInProof_3 _ _ _ h').1
    have b3Impl := b2Impl _ h'
    rw [mul_nonsing_inv _ (PolynomialBounds.isUnitDet_6 h'), ((fr.hL2 _).2.2.1 _).1] at b3Impl
    rw [b3Impl, ← (((modelInProof_3 _ _ _ h').2.2.2 _ _ ((modelInProof_3 _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, powBoundInProof_3 T₀ h0 _ b1Impl ?_, rfl⟩
    have b4Impl := (((modelInProof_3 _ _ _ (modelInProof_3 _ _ _ hμ).1).2.2.2 _ _ (PolynomialBounds.derivationInProof_5 hPoly_3 cjImpl)).2.2 _ ad.1).2.1 ad
    rwa [b3Impl, ← act _ h0.1 _ b1Impl, ← ((modelInProof _ _ _ (((hCardBound_3 g r g r).1 _ _).1.2 ⟨h0.1, b1Impl⟩)).2.2.2 _ hμ).2.2 _ (modelInProof_3 _ _ _ hμ).1,
      nonsing_inv_mul _ hPoly_3, ((fr.hL2 _).2.2.1 _).1] at b4Impl

end OptimalSubvarieties.EffectiveLieBounds
