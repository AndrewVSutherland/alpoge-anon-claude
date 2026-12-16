import P.MumfordTateHeights.EffectiveLieBounds.Submodule
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type}
theorem push {V : Type} [AddCommGroup V] [Module ℚ V] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : SubmoduleSpanCondition U N)
    (Ψ : Matrix m n ℚ →ₗ[ℚ] V) {s : Set V} (hs : ∀ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) → aevalIdentity_14 ℚ B ∈ U → Ψ (aevalIdentity_14 ℚ B) ∈ s) :
    ∀ A ∈ U, Ψ A ∈ Submodule.span ℚ s := fun _ hA => Submodule.span_le (p := (Submodule.span ℚ s).comap Ψ) |>.2
  (by rintro _ ⟨hB, B, h1, rfl⟩; exact Submodule.subset_span (hs B h1 hB)) (h hA)
theorem mulLeCard_9 [Fintype m] {A : Matrix k m ℤ} {B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ (Fintype.card m * (X * Y) : ℕ) := normBoundInProof_4 (h i) fun l => h' l j
theorem traceLeCard_4 [Fintype m] [Fintype n] {A B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) : |(Aᵀ * B).trace| ≤ (Fintype.card (m × n) * (X * Y) : ℕ) :=
  traceIdentity_9 A B ▸ normBoundInProof_4 (fun _ => h _ _) fun _ => h' _ _
theorem mulLeCard_10 [Fintype m] {A : Matrix k m ℝ} {B : Matrix m n ℝ} {X Y : ℝ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ Fintype.card m * (X * Y) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * Y) fun l _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))
def matrixInProof_275 : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ := (Algebra.linearMap ℚ ℝ).mapMatrix
theorem matrixIdentity_339 (x : Matrix m n ℚ) : matrixInProof_4 x = matrixInProof_275 x := rfl
theorem matrixIdentity_93 (c : ℚ) (x : Matrix m n ℚ) : matrixInProof_275 (c • x) = (c : ℝ) • matrixInProof_275 x := by rw [map_smul, Rat.cast_smul_eq_qsmul]
theorem matrixMemSubmoduleMatrix {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : matrixInProof_4 x ∈ submoduleMatrix_6 ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem nMembership {K V : Type} [Field K] [AddCommGroup V] [Module K V] {U : Submodule ℚ (Matrix m n ℚ)} (N : Submodule K V)
    (T : Matrix m n K →ₗ[K] V) (h : ∀ x ∈ U, T (x.map (Rat.cast : ℚ → K)) ∈ N) : ∀ x ∈ submoduleMatrix_6 K U, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem submoduleMatrixMembership_4 {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} (h : Y ∈ submoduleMatrix_6 ℂ U) (c : ℂ) : (c • Y).map re ∈ submoduleMatrix_6 ℝ U := by
  induction h using Submodule.span_induction generalizing c with
  | mem Y h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp [matrixInProof_4]) ((submoduleMatrix_6 ℝ U).smul_mem c.re (matrixMemSubmoduleMatrix hx))
  | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp) (submoduleMatrix_6 ℝ U).zero_mem
  | add x y _ _ hx hy =>
    exact Set.mem_of_eq_of_mem (by rw [smul_add]; rfl) ((submoduleMatrix_6 ℝ U).add_mem (hx c) (hy c))
  | smul a x _ hx => exact smul_smul c a x ▸ hx (c * a)
theorem mulBoundInProof_21 {A : Matrix m n ℚ} {B : Matrix m n ℤ} {q Y : ℕ} (h : matrixInProof_323 ℚ B = (q : ℚ) • A)
    (hA : ∀ i j, |matrixInProof_4 A i j| ≤ Y) (i j) : |B i j| ≤ (q * Y : ℕ) := by
  have h1 : (B i j : ℚ) = q * A i j := congrFun (congrFun h i) j
  have h0 : |(A i j : ℝ)| ≤ Y := hA i j
  have h2 : |A i j| ≤ Y := by exact_mod_cast h0
  have h3 : |(B i j : ℚ)| ≤ q * Y := by
    rw [h1, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  exact_mod_cast h3
end
theorem oneApplyAevalIdentityLe (i j) : |J (Fin g) ℤ i j| ≤ (1 : ℕ) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem aevalIdentityIdentity_22 (K : Type) [CommRing K] : aevalIdentity_14 K (J (Fin g) ℤ) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem oneApplyApplyIteEq_3 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (x y : subringInProof_9 g r K) :
    (bkImpl x y).map f = bkImpl (x.map f) (y.map f) := by
  have hJImpl : (J (Fin g) K).map f = J (Fin g) K' := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  simp only [bkImpl, Matrix.map_sub _ (map_sub f), Matrix.map_mul, hJImpl, transpose_map]
theorem matrixIdentity_221 (x y : subringInProof_9 g r ℚ) : matrixInProof_275 (bkImpl x y) = bkImpl (matrixInProof_275 x) (matrixInProof_275 y) := oneApplyApplyIteEq_3 (Rat.castHom ℝ) x y
theorem submoduleMatrixMembership_5 {B : Submodule ℚ (subringInProof_9 g r ℚ)} {L : Sub r} (h : ∀ v ∈ B, ∀ v' ∈ B, bkImpl v v' ∈ L) :
    ∀ x ∈ submoduleMatrix_6 ℝ B, ∀ y ∈ submoduleMatrix_6 ℝ B, bkImpl x y ∈ submoduleMatrix_6 ℝ L := fun x hx => nMembership _ (subringSubalgebra ℝ x) fun y hy =>
  nMembership _ ((subringSubalgebra ℝ).flip (matrixInProof_4 y)) (fun z hz => Set.mem_of_eq_of_mem (matrixIdentity_221 z y).symm (matrixMemSubmoduleMatrix (h z hz y hy))) x hx

theorem evalEqUniv_2 (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (s4Impl : mvPolynomialInProof_18) (cardGt : NumberFieldFinrankCondition_7) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (lieInProof_5 : IsSymmSubDepCondition)
    (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : submoduleAddSubmonoid g) b s N, s.IsSymm →
      numberFieldHeight (mulMembership (derivationInProof γ.1) b s) 𝔨 𝔪 → SubmoduleSpanCondition 𝔪.toSubmodule N → SubSubmoduleCondition 𝔨 T → MatrixIsSymmHermiteHermiteData c (rankLeMinpoly T) → submatrixIdentity_2 g r ∈ 𝔨.normalizer →
      SubmoduleSpanCondition (valuationBound_7 𝔨).toSubmodule (f N) ∧ SubmoduleSpanCondition (valuationEqOne_3 𝔨) (f N) ∧ SubmoduleSpanCondition (subInProof_7 𝔨) (f N) := by
  obtain ⟨c1, hc1, h4⟩ := s4Impl g c hc
  obtain ⟨c2, hc2Impl, h1⟩ := s1 (idealMvPowerSeries_2 g) c1 hc1
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  obtain ⟨tendstoGtAtTop, polynomialIff, hr0⟩ := polynomialIdentity s1 s3Impl cardGt (idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g) hc3
  obtain ⟨r1, inlEqA, hr1⟩ := polynomialIdentity s1 s3Impl cardGt (idealMvPowerSeries_2 g) (Fin r) hc3
  obtain ⟨pairIdentity, tLeFinrank, rEqZero⟩ := existsPoly (submoduleInProof_105 (g := g) (r := r) m1 ⊥ ⊤ ⊤)
  obtain ⟨f1, pf1Impl, hf1⟩ := existsPoly (submoduleInProof_105 (g := g) (r := r) m1 ⊥ ⊥ ⊤)
  obtain ⟨f2, pf2, hf2⟩ := existsPoly (submoduleInProof_105 (g := g) (r := r) m1 ⊥ ⊥ ⊥)
  have mvPolynomialInProof := tLeFinrank.comp (polyCardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)))
  have k1Impl := pf1Impl.comp (polyCardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)))
  have n0 := Poly.const (Fintype.card (idealMvPowerSeries_2 g))
  refine ⟨_, ((polynomialIff.comp ((Poly.const (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g))).mul
      ((n0.mul ((n0.mul ((Poly.const 1).mul mvPolynomialInProof)).mul (.const 1))).mul mvPolynomialInProof))).add
    (inlEqA.comp ((Poly.const (Fintype.card (idealMvPowerSeries_2 g × Fin r))).mul ((n0.mul ((Poly.const 1).mul k1Impl)).mul k1Impl)))).add
    (pf2.comp (polyCardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)))), fun 𝔨 𝔪 T γ b s N hs cjImpl hm hN hr hw => ?_⟩
  have hγ := ((l2Impl g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := lieInProof_5 g r T hN.1
  obtain ⟨t1, -, -, univPiFinset⟩ := a3 𝔨 hp hw
  obtain ⟨n1, n2Impl, -⟩ := (a2 _ _ _ t1).2.1 (univPiFinset hN).1
  have finsuppStrictBound := (h4 _ hr).1
  have w1Impl := (s3Impl _ Unit c1 _ _ hc1 finsuppStrictBound).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have w2Impl := (s3Impl _ Unit c2 _ _ hc2Impl (h1 _ _ finsuppStrictBound).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have submoduleExpSym := (s3Impl (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := cardFactorial_8 hm
  have i1Impl : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have j1Impl := SymplecticGroup.mem_iff'.1 γ.2
  have j2Impl := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : aevalIdentity_14 ℚ γ⁻¹.1 = (derivationInProof γ.1)⁻¹ := (mulEqOne_9 γ).symm
  refine ⟨wordInProof (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | aevalIdentity_14 ℚ z ∈ valuationBound_7 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ pairIdentity (cardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) N)} _
      w1Impl w2Impl (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    wordInProof (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | aevalIdentity_14 ℚ z ∈ valuationEqOne_3 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (cardFactorial (idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r)) N)} _
      w1Impl submoduleExpSym (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), wordInProof (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (cjImpl _).1 ((valuationBoundIff_2 m1 hp).1 hx)
    rw [mulMembershipEqAdd prodEqMul hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (rEqZero _ _ e) (mulRightLinearMap _ ℚ (derivationInProof γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (derivationInProof γ.1)⁻¹ ∘ₗ depInProof_5 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (submoduleIff_31 m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (derivationInProof γ.1)⁻¹ * depInProof_5 ℚ _ * derivationInProof γ.1
      rw [depEqA, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (submoduleIff_31 m1).1 hB'.2
      obtain ⟨v', S', b1Impl, -⟩ := pNeNatDegree_2 m1 prodEqMul hγ b hs hp cjImpl (e1.symm ▸ hB'.1 :)
      have e2 : aevalIdentity_14 ℚ (γ⁻¹.1 * depInProof_5 ℤ B * γ.1) = (derivationInProof γ.1)⁻¹ * depInProof_5 ℚ (aevalIdentity_14 ℚ B) * derivationInProof γ.1 := by
        rw [aevalIdentityIdentity_30, aevalIdentityIdentity_30, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, depEqA]
        exact (valuationBoundIff_2 m1 hp).2 (submoduleIdentity m1 hp hw b1Impl).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, i1Impl, Matrix.mul_one, ← Matrix.mul_assoc, i1Impl, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) j1Impl j2Impl]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact traceLeCard_4 (mulLeCard_9 (mulLeCard_9 oneApplyAevalIdentityLe hx.2) oneApplyAevalIdentityLe) hy.2
  · refine ⟨_, (addBound_3 g _ _ n1).1 _ (matrixMemSubmoduleMatrix hx), ?_⟩
    have e1 : (matrixInProof_17 (rankLeMinpoly T))⁻¹ = -(ofRealIdentity (rankLeMinpoly T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [matrixInProof_17, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (ofRealIdentity _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, matrixInProof_17, aevalIdentityIdentity_22]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (cjImpl _).1 ((iffSubmoduleSpanLe_2 m1).1 hx)
    rw [mulMembershipEqAdd_2 prodEqMul hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (derivationInProof γ.1)⁻¹ ∘ₗ submoduleZMod_9 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (submoduleIff_31 m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, submoduleZModEqV, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (submoduleIff_31 m1).1 hB'.2
      obtain ⟨v', S', b1Impl, -, b2Impl⟩ := pNeNatDegree_2 m1 prodEqMul hγ b hs hp cjImpl (e1.symm ▸ hB'.1 :)
      have e2 : aevalIdentity_14 ℚ (γ⁻¹.1 * submoduleZMod_9 ℤ B) = (derivationInProof γ.1)⁻¹ * submoduleZMod_9 ℚ (aevalIdentity_14 ℚ B) := by rw [aevalIdentityIdentity_30, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, submoduleZModEqV, ← (b2Impl rfl rfl).1]
        exact (submoduleIdentity m1 hp hw b1Impl).2.1
      · rw [← Matrix.mul_assoc, i1Impl, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, j1Impl]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact traceLeCard_4 (mulLeCard_9 oneApplyAevalIdentityLe hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (n2Impl x hx).1, ?_⟩
    rw [matrixInProof_17, aevalIdentityIdentity_22, aevalIdentity_14, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (cjImpl _).1 ((iffSubmoduleSpanLe m1).1 hx)
    rw [mulMembershipEqAdd_2 prodEqMul hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, valueEqZero_73, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (sIdentity_32 0 0 0 x).symm (push (hf2 _ _ e) (placeValuationIdentity ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (submoduleIff_31 m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (submoduleIff_31 m1).1 hB'.2
    obtain ⟨v', S', b1Impl, -, b2Impl⟩ := pNeNatDegree_2 m1 prodEqMul hγ b hs hp cjImpl (e1.symm ▸ hB'.1 :)
    refine ⟨?_, placeValuationIdentity ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, sIdentity_32, ← (b2Impl rfl rfl).2 rfl]
    exact (submoduleIdentity m1 hp hw b1Impl).2.2

end OptimalSubvarieties.PolynomialBounds
