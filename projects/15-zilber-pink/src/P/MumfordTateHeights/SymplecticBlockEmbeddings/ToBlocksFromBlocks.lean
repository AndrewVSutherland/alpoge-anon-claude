import P.MumfordTateHeights.SymplecticBlockEmbeddings.DvdIntroLeft
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J₀ J' : Matrix ι ι ℝ} {Θ carrierInProof : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ}

abbrev matrixFromBlocks (ι ρ : Type) := ι ⊕ (ρ ⊕ ρ)
abbrev M3Impl (ι ρ R : Type) := Matrix (matrixFromBlocks ι ρ) (matrixFromBlocks ι ρ) R
def OfFunCondition_2 {R : Type} [CommRing R] (ρ : Type) [DecidableEq ρ] (Ω : Matrix ι ι R) : M3Impl ι ρ R :=
  fromBlocks Ω 0 0 (fromBlocks 0 (-1) 1 0)
def MatrixDetCondition {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    M3Impl ι ρ R := fromBlocks a (fromCols 0 b) (fromRows q 0) (fromBlocks (k • 1) c 0 1)
abbrev powLtOne_2 {ι ρ R : Type} (x : ι → R) (t n : ρ → R) : matrixFromBlocks ι ρ → R := Sum.elim x (Sum.elim t n)
def SSImpl (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (v : Matrix ι ρ ℂ) (s : Matrix ρ ρ ℂ) (y : matrixFromBlocks ι ρ → ℂ) : ℂ :=
  L Ω (y ∘ .inl) Θ (v *ᵥ (-(y ∘ .inr ∘ .inr))) *
    ex ((-(y ∘ .inr ∘ .inr)) ⬝ᵥ (s *ᵥ (-(y ∘ .inr ∘ .inr)) + y ∘ .inr ∘ .inl) / 2)
omit [DecidableEq ρ] in
theorem addIdentity_405 (x : ι → ℂ) (t m : ρ → ℂ) :
    SSImpl Ω Θ v s (powLtOne_2 x t (-m)) = L Ω x Θ (v *ᵥ m) * ex (m ⬝ᵥ (s *ᵥ m + t) / 2) := by
  have : -((powLtOne_2 x t (-m)) ∘ Sum.inr ∘ Sum.inr) = m := neg_neg m
  rw [SSImpl, this]; rfl
theorem yIdentity_86 {ι ρ : Type} (y : matrixFromBlocks ι ρ → ℂ) : ∃ x t m, y = powLtOne_2 x t (-m) :=
  ⟨y ∘ .inl, y ∘ .inr ∘ .inl, -(y ∘ .inr ∘ .inr), by ext (i | i | i) <;> simp⟩
theorem addSubgroupIff_14 {ι ρ : Type} {c : ℂ} {x : ι → ℂ} {t m : ρ → ℂ} :
    c • powLtOne_2 x t (-m) ∈ addSubgroupInProof_5 (matrixFromBlocks ι ρ) ↔ c • x ∈ addSubgroupInProof_5 ι ∧ c • t ∈ addSubgroupInProof_5 ρ ∧ c • m ∈ addSubgroupInProof_5 ρ := by
  refine ⟨fun ⟨a, h⟩ => ⟨⟨a ∘ .inl, funext fun i => congrFun h (.inl i)⟩, ⟨a ∘ .inr ∘ .inl,
    funext fun i => congrFun h (.inr (.inl i))⟩, neg_mem_iff.1 ⟨a ∘ .inr ∘ .inr, funext fun i =>
      (congrFun h (.inr (.inr i))).trans (by simp)⟩⟩, fun ⟨⟨a, h⟩, ⟨b, h'⟩, h''⟩ => ?_⟩
  obtain ⟨d, h''⟩ := neg_mem h''
  refine ⟨powLtOne_2 a b d, ?_⟩
  ext (i | i | i)
  exacts [congrFun h i, congrFun h' i, (congrFun h'' i).trans (by simp)]
omit [DecidableEq ι] in
theorem addIdentity_1086 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) (x : ι → R) (t m : ρ → R) :
    MatrixDetCondition a b q k c *ᵥ powLtOne_2 x t (-m) = powLtOne_2 (a *ᵥ x - b *ᵥ m) (q *ᵥ x + k • t - c *ᵥ m) (-m) := by
  simp [MatrixDetCondition, fromBlocks_mulVec, smul_mulVec, mulVec_neg, sub_eq_add_neg, ← Sum.elim_add_add, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem oneApplyApplyIteEq_2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) (b : Matrix ι ρ R)
    (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    (MatrixDetCondition a b q k c).map f = MatrixDetCondition (a.map f) (b.map f) (q.map f) (f k) (c.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [MatrixDetCondition, one_apply, apply_ite f]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem oneApplyApplyIteEq_4 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) :
    (OfFunCondition_2 ρ a).map f = OfFunCondition_2 ρ (a.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [OfFunCondition_2, one_apply, apply_ite f]
theorem SubfieldWittVectorCondition.oneBound (F : SubfieldWittVectorCondition Ω) : SubfieldWittVectorCondition (OfFunCondition_2 ρ Ω) :=
  ⟨by simp [OfFunCondition_2, fromBlocks_transpose, F.equivPerm_3, fromBlocks_neg], by
    rw [← fromBlocks_one, ← fromBlocks_one (l := ρ), fromBlocks_neg, fromBlocks_neg]
    simp [OfFunCondition_2, fromBlocks_multiply, F.sq]⟩
theorem matrixEqSubringIdentity_6 (b : Matrix ι ρ ℂ) (a : Matrix ι ι ℂ) (m : ρ → ℂ) (x : ι → ℂ) :
    m ⬝ᵥ (bᵀ * matrixInProof_8 Ω * a) *ᵥ x = subringIdentity Ω (b *ᵥ m) (a *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, subringIdentity]
theorem matrixEqSubringIdentity_4 (F : SubfieldWittVectorCondition Ω) (a : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (k : ℂ) (c : Matrix ρ ρ ℂ) (x : ι → ℂ) (t m : ρ → ℂ) :
    SSImpl Ω Θ v s (MatrixDetCondition a b (-(bᵀ * matrixInProof_8 Ω * a)) k c *ᵥ powLtOne_2 x t (-m)) = L Ω (a *ᵥ x) Θ ((v - b) *ᵥ m) *
      (ex ((m ⬝ᵥ (s - c) *ᵥ m + subringIdentity Ω (b *ᵥ m) (v *ᵥ m)) / 2) * ex (k * (m ⬝ᵥ t) / 2)) := by
  rw [addIdentity_1086, addIdentity_405, subringIdentityIdentity_4, subringIdentityIdentity_4, sub_mulVec, sub_add_eq_add_sub, add_sub_assoc (v *ᵥ m), mul_right_comm, mul_right_comm _ (Θ _),
    ← addEqMul, ← addEqMul, ← addEqMul]
  congr 2
  have := F.specIdentity_2 (b *ᵥ m) (a *ᵥ x)
  simp only [neg_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, matrixEqSubringIdentity_6, dotProduct_smul, smul_eq_mul, sub_mulVec]
  simp only [subringIdentity, mulVec_sub, sub_dotProduct, dotProduct_sub] at this ⊢
  linear_combination (-1 / 2) * this
def ElimRowCondition {R : Type} [CommRing R] (U : M3Impl ι ρ R) : Prop := ∀ j, U (.inr (.inr j)) = Pi.single (.inr (.inr j)) 1
omit [Fintype ι] [Fintype ρ] in
theorem oneApplySingleApply {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) : ElimRowCondition (MatrixDetCondition a b q k c) := fun j => by
  ext (i | i | i) <;> simp [MatrixDetCondition, one_apply, Pi.single_apply, eq_comm]
theorem ElimRowCondition.inlIdentity {U : M3Impl ι ρ ℤ} (h : ElimRowCondition U) (y : matrixFromBlocks ι ρ → ℂ) (j : ρ) : (matrixInProof_8 U *ᵥ y) (.inr (.inr j)) = y (.inr (.inr j)) := by
  simp [mulVec, dotProduct, matrixIdentity_70, h j, Pi.single_apply]
theorem ElimRowCondition.mul {R : Type} [CommRing R] {U : M3Impl ι ρ R} (h : ElimRowCondition U) (V : M3Impl ι ρ R) (j : ρ) :
    (U * V) (.inr (.inr j)) = V (.inr (.inr j)) := by
  ext a; simp [mul_apply, h j, Pi.single_apply]
omit [Fintype ι] [Fintype ρ] in
theorem ElimRowCondition.map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {U : M3Impl ι ρ R} (h : ElimRowCondition U) : ElimRowCondition (U.map f) :=
  fun j => by ext a; simp [h j, Pi.single_apply, apply_ite f]
theorem addIdentity_1170 (D : BaseRedAlgebraMapOnFunData Ω χ J₀ Θ) {N : ℕ} {y w : matrixFromBlocks ι ρ → ℂ} (hy : (N : ℂ) • y ∈ addSubgroupInProof_5 _) (hw : w ∈ addSubgroupInProof_5 _)
    (h0 : ∀ j, ((2 * N : ℂ) • w) (.inr (.inr j)) = 0) : SSImpl Ω Θ v s (y + (2 * N : ℂ) • w) = SSImpl Ω Θ v s y := by
  obtain ⟨x, t, m, rfl⟩ := yIdentity_86 y
  obtain ⟨x', t', m', rfl⟩ := yIdentity_86 w
  rw [← one_smul ℂ (powLtOne_2 _ _ _), addSubgroupIff_14, one_smul, one_smul] at hw
  obtain ⟨a, -, c⟩ := addSubgroupIff_14.1 hy
  obtain ⟨n, hn⟩ := subringIdentityEqN 1 c hw.2.1
  have : powLtOne_2 x t (-m) + (2 * N : ℂ) • powLtOne_2 x' t' (-m') = powLtOne_2 (x + (2 * N : ℂ) • x') (t + (2 * N : ℂ) • t') (-m) := by
    ext (i | i | i)
    exacts [rfl, rfl, by rw [Pi.add_apply, h0, add_zero]; rfl]
  rw [this, addIdentity_405, addIdentity_405, D.addIdentity_450 a hw.1]
  congr 1; refine mulOneMulRightCancelEq n ?_
  simp only [subringIdentity, map_one, one_mulVec, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at hn ⊢
  linear_combination hn
theorem matrixIdentity_771 (D : BaseRedAlgebraMapOnFunData Ω χ J₀ Θ) {N K : ℕ} {X Y : M3Impl ι ρ ℤ} (hX : ElimRowCondition X) (hY : ElimRowCondition Y) (h : expSym K X Y) (hd : 2 * N ^ 2 ∣ K)
    {y : matrixFromBlocks ι ρ → ℂ} (hy : (N : ℂ) • y ∈ addSubgroupInProof_5 _) : SSImpl Ω Θ v s (matrixInProof_8 X *ᵥ y) = SSImpl Ω Θ v s (matrixInProof_8 Y *ᵥ y) := by
  obtain ⟨w, hw, e⟩ := h.matrixIdentity_175 hd hy
  rw [e, addIdentity_1170 D (matrixMemAddSubgroup Y hy) hw fun j => ?_]
  have := congrFun e (.inr (.inr j))
  rwa [Pi.add_apply, hX.inlIdentity, hY.inlIdentity, left_eq_add] at this
def matrixInProof_154 {ι ρ R : Type} (U : M3Impl ι ρ R) : Matrix ι ρ R := U.submatrix .inl (.inr ∘ .inr)
def matrixInProof_157 {ι ρ R : Type} (U : M3Impl ι ρ R) : Matrix ρ ρ R := U.submatrix (.inr ∘ .inl) (.inr ∘ .inr)
omit [DecidableEq ι] in
theorem fromBlocksIffAdd {R : Type} [CommRing R] (O a : Matrix ι ι R) (p b : Matrix ι ρ R) (q : Matrix ρ ι R) (t c : Matrix ρ ρ R)
    (k : R) : (fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1))ᵀ * OfFunCondition_2 ρ O *
      fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1) = k • OfFunCondition_2 ρ O ↔
    aᵀ * O * a = k • O ∧ (aᵀ * O * p = 0 ∧ aᵀ * O * b - qᵀ = 0) ∧ (pᵀ * O * a = 0 ∧ bᵀ * O * a + q = 0) ∧
      (pᵀ * O * p = 0 ∧ pᵀ * O * b - tᵀ = -(k • 1)) ∧ bᵀ * O * p + t = k • 1 ∧ bᵀ * O * b + (c - cᵀ) = 0 := by
  simp [← Matrix.ext_iff, OfFunCondition_2, mul_apply, one_apply, forall_and, sub_eq_add_neg, and_assoc, apply_ite (Neg.neg : R → R)]
  tauto
theorem existsNumberFieldFinrank {R : Type} [CommRing R] {O : Matrix ι ι R} (hO : O * O = -1) {U : M3Impl ι ρ R} (h : ElimRowCondition U) {k k' : R}
    (hk : k' * k = 1) (e : Uᵀ * OfFunCondition_2 ρ O * U = k • OfFunCondition_2 ρ O) :
    U = MatrixDetCondition U.toBlocks₁₁ (matrixInProof_154 U) (-((matrixInProof_154 U)ᵀ * O * U.toBlocks₁₁)) k (matrixInProof_157 U) ∧
      U.toBlocks₁₁ᵀ * O * U.toBlocks₁₁ = k • O ∧ matrixInProof_157 U - (matrixInProof_157 U)ᵀ = -((matrixInProof_154 U)ᵀ * O * matrixInProof_154 U) := by
  have h1 : U = fromBlocks U.toBlocks₁₁ (fromCols (U.submatrix .inl (.inr ∘ .inl)) (matrixInProof_154 U))
      (fromRows (U.submatrix (.inr ∘ .inl) .inl) 0) (fromBlocks (U.submatrix (.inr ∘ .inl) (.inr ∘ .inl)) (matrixInProof_157 U) 0 1) := by
    ext (i | i | i) (j | j | j) <;> first | rfl | simp [h i, one_apply, Pi.single_apply, eq_comm]
  rw [h1, fromBlocksIffAdd] at e
  obtain ⟨e1, ⟨e2, -⟩, ⟨-, e3Impl⟩, -, e4, e5⟩ := e
  have i1Impl : (U.toBlocks₁₁ * ((-k') • O)) * (U.toBlocks₁₁ᵀ * O) = 1 := mul_eq_one_comm.1 (by
    rw [← mul_assoc, e1, smul_mul_assoc, mul_smul_comm, hO, smul_smul]; simp [mul_comm k, hk])
  have p0 : U.submatrix .inl (.inr ∘ .inl) = 0 := by rw [← Matrix.one_mul (U.submatrix _ _), ← i1Impl, Matrix.mul_assoc, e2]; simp
  rw [p0, Matrix.mul_zero, zero_add] at e4
  refine ⟨?_, e1, eq_neg_of_add_eq_zero_right e5⟩
  rw [MatrixDetCondition, ← e4, ← p0, ← eq_neg_of_add_eq_zero_right e3Impl]; exact h1
theorem mulIdentity_523 {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K)) {m t : ρ → ℂ}
    (hm : (N : ℂ) • m ∈ addSubgroupInProof_5 ρ) (ht : (N : ℂ) • t ∈ addSubgroupInProof_5 ρ) : σ (ex (m ⬝ᵥ t / 2)) = ex (k * (m ⬝ᵥ t) / 2) := by
  obtain ⟨n, hn⟩ := subringIdentityEqN 1 hm ht
  obtain ⟨c, hc⟩ := hd
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hc' : (K : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [subringIdentityIdentity, subringIdentityIdentity_2, subringIdentity, map_one, one_mulVec] at hn
  have h1 : m ⬝ᵥ t / 2 = (n * c : ℤ) * (1 / K : ℂ) := by push_cast; field_simp; rw [hc', ← hn]; ring
  rw [mul_div_assoc, h1, mulIdentity_220 h]; congr 1; ring
theorem zModEqOne_25 {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : (k' : ZMod N) * k = 1 := by
  have := mulIdentity_220 h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  have := zModEqB hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
  push_cast at this; exact this.symm
theorem posOfMulPosRightHNEq_2 {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  convert mulIdentity_220 h e using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem idealIff_2 {a b : Type} {N : ℕ} {X Y : Matrix a b ℤ} :
    MatrixAddSubgroupCondition_5 N X Y ↔ X.map (Int.castRingHom (ZMod N)) = Y.map (Int.castRingHom (ZMod N)) := by
  simp only [MatrixAddSubgroupCondition_5, ← Matrix.ext_iff, map_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero, eq_intCast]
theorem matrixZModEqCastRingHom (N : ℕ) (X : Matrix ι ι ℤ) : matrixZMod N X = X.map (Int.castRingHom (ZMod N)) := rfl
theorem mulIdentity_581 {a b c d R : Type} [Fintype b] [Fintype c] [CommRing R] (f : ℤ →+* R) (X : Matrix b a ℤ) (Y : Matrix b c ℤ)
    (Z : Matrix c d ℤ) : (-(Xᵀ * Y * Z)).map f = -((X.map f)ᵀ * Y.map f * Z.map f) := by
  ext; simp [mul_apply]
def onePoint_2 (Ω a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) : M3Impl ι ρ ℤ := MatrixDetCondition a b (-(bᵀ * Ω * a)) k c
theorem matrixIdentity_527 (a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) :
    matrixInProof_8 (onePoint_2 Ω a b k c) = MatrixDetCondition (matrixInProof_8 a) (idealMvPolynomial b) (-((idealMvPolynomial b)ᵀ * matrixInProof_8 Ω * matrixInProof_8 a)) k (idealMvPolynomial c) :=
  (oneApplyApplyIteEq_2 (Int.castRingHom ℂ) _ _ _ _ _).trans (by rw [mulIdentity_581]; rfl)
theorem matrixIffSubringIdentity (F : SubfieldWittVectorCondition Ω) {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K))
    {a : Matrix ι ι ℤ} {b : Matrix ι ρ ℤ} {c : Matrix ρ ρ ℤ} {x : ι → ℂ} {t m : ρ → ℂ} (hm : (N : ℂ) • m ∈ addSubgroupInProof_5 ρ)
    (ht : (N : ℂ) • t ∈ addSubgroupInProof_5 ρ) : σ (SSImpl Ω Θ v s (powLtOne_2 x t (-m))) = κ * SSImpl Ω carrierInProof v' s' (matrixInProof_8 (onePoint_2 Ω a b k c) *ᵥ powLtOne_2 x t (-m)) ↔
      σ (L Ω x Θ (v *ᵥ m)) = κ * ex ((m ⬝ᵥ (s' - idealMvPolynomial c) *ᵥ m + subringIdentity Ω (idealMvPolynomial b *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)) *
        L Ω (matrixInProof_8 a *ᵥ x) carrierInProof ((v' - idealMvPolynomial b) *ᵥ m) := by
  rw [matrixIdentity_527, matrixEqSubringIdentity_4 F, addIdentity_405, dotProduct_add, add_div, addEqMul, map_mul, map_mul, mulIdentity_523 hK hd h hm ht, ← mul_assoc,
    ← mul_assoc _ (ex _), ← mul_assoc κ, mul_left_inj' (valueNeZero _), div_mul_eq_mul_div,
    eq_div_iff ((map_ne_zero σ).2 (valueNeZero _)), mul_assoc κ, mul_comm (ex _)]

structure subalgebraInProof_6 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ carrierInProof : (ι → ℂ) → ℂ) (v v' : Matrix ι ρ ℂ) (s s' : Matrix ρ ρ ℂ)
    (U : ℕ → M3Impl ι ρ ℤ) : Prop where
  am : MatrixExpSymHNData (OfFunCondition_2 ρ Ω) σ (SSImpl Ω Θ v s) (SSImpl Ω carrierInProof v' s') U
  row : ∀ N, ElimRowCondition (U N)
variable {U : ℕ → M3Impl ι ρ ℤ}
theorem subalgebraInProof_6.existsNumberFieldFinrank (M : subalgebraInProof_6 Ω σ Θ carrierInProof v v' s s' U) (F : SubfieldWittVectorCondition Ω) {K : ℕ} (hK : 0 < K) : ∃ k : ℤ, σ (ex (1 / K)) = ex (k / K) ∧
    expSym K (U K) (onePoint_2 Ω (U K).toBlocks₁₁ (matrixInProof_154 (U K)) k (matrixInProof_157 (U K))) ∧ expSym K ((U K).toBlocks₁₁ᵀ * Ω * (U K).toBlocks₁₁) (k • Ω) ∧
    MatrixAddSubgroupCondition_5 K (matrixInProof_157 (U K) - (matrixInProof_157 (U K))ᵀ) (-((matrixInProof_154 (U K))ᵀ * Ω * matrixInProof_154 (U K))) := by
  obtain ⟨k, h1, h2⟩ := M.am.mul K hK
  obtain ⟨k', h3⟩ := existsNeZeroNe σ.symm hK
  rw [subalgebraIffIdeal, map_mul, map_mul, matrixZModIdentity_24, matrixZModEqZMod, matrixZModEqCastRingHom K (OfFunCondition_2 _ _), oneApplyApplyIteEq_4] at h2
  obtain ⟨a, b, c⟩ := ThetaGaloisAction.existsNumberFieldFinrank (by rw [← matrixZModEqCastRingHom, ← map_mul, F.sq]; simp) ((M.row K).map _) (zModEqOne_25 hK h1 h3) h2
  refine ⟨k, h1, subalgebraIffIdeal.2 ?_, subalgebraIffIdeal.2 ?_, idealIff_2.2 ?_⟩
  · rw [onePoint_2, matrixZModEqCastRingHom K (MatrixDetCondition _ _ _ _ _), oneApplyApplyIteEq_2, mulIdentity_581]; exact a
  · rw [map_mul, map_mul, matrixZModEqZMod]; exact b
  · rw [mulIdentity_581, Matrix.map_sub _ (map_sub _)]; exact c
theorem subalgebraInProof_6.valGt (M : subalgebraInProof_6 Ω σ Θ carrierInProof v v' s s' U) (D' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) (V : Val σ (SSImpl Ω Θ v s) (SSImpl Ω carrierInProof v' s') U κ) :
    Val σ Θ carrierInProof (fun N => (U N).toBlocks₁₁) κ ∧ MatrixExpSymHNData Ω σ Θ carrierInProof (fun N => (U N).toBlocks₁₁) ∧
      SubmoduleValuationConditionCondition Ω σ Θ carrierInProof (fun N => (U N).toBlocks₁₁) κ v v' s s' (fun N => matrixInProof_154 (U N)) fun N => matrixInProof_157 (U N) := by
  have z : ∀ c : ℂ, c • (0 : ρ → ℂ) ∈ addSubgroupInProof_5 ρ := fun c => by simpa using zero_mem (addSubgroupInProof_5 ρ)
  have a : ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ x m, (N : ℂ) • x ∈ addSubgroupInProof_5 ι → (N : ℂ) • m ∈ addSubgroupInProof_5 ρ → _ := fun N K hK hd x m hx hm =>
    (matrixIffSubringIdentity D'.form hK hd (M.existsNumberFieldFinrank D'.form hK).choose_spec.1 hm (z _)).1 ((V.2 N K hK hd _ (addSubgroupIff_14.2 ⟨hx, z _, hm⟩)).trans
      (congrArg _ (matrixIdentity_771 D' (M.row K) (oneApplySingleApply _ _ _ _ _) (M.existsNumberFieldFinrank D'.form hK).choose_spec.2.1 hd (addSubgroupIff_14.2 ⟨hx, z _, hm⟩))))
  have b : Val σ Θ carrierInProof (fun N => (U N).toBlocks₁₁) κ := ⟨V.1, fun N K hK hd x hx => by
    simpa [subringIdentityIdentity_4, subringIdentityEqZero_2, oneIdentity] using a N K hK hd x 0 hx (z _)⟩
  have c : ∀ N N', 0 < N' → N ∣ N' → expSym N (U N).toBlocks₁₁ (U N').toBlocks₁₁ := fun N N' p q i j =>
    M.am.zModIdentity N N' p q (.inl i) (.inl j)
  exact ⟨b, ⟨c, fun K hK => let ⟨k, p, _, q, _⟩ := M.existsNumberFieldFinrank D'.form hK; ⟨k, p, q⟩, κ, b⟩, fun N K hK hd m hm x hx => by
    rw [a N K hK hd x m hx hm, D'.matrixIdentity_428 (c _ _ hK hd) dvd_rfl hx]⟩
theorem subalgebraGtOnePoint (h : MatrixExpSymHNData Ω σ Θ carrierInProof u) (D' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) (hκ : κ ≠ 0) {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}
    (zModIdentity : ∀ N N', 0 < N' → N ∣ N' → MatrixAddSubgroupCondition_5 N (B N) (B N') ∧ MatrixAddSubgroupCondition_5 N (C N) (C N'))
    (sk : ∀ N, 0 < N → MatrixAddSubgroupCondition_5 N (C N - (C N)ᵀ) (-((B N)ᵀ * Ω * B N))) (l : SubmoduleValuationConditionCondition Ω σ Θ carrierInProof u κ v v' s s' B C) :
    ∃ k : ℕ → ℤ, subalgebraInProof_6 Ω σ Θ carrierInProof v v' s s' fun N => onePoint_2 Ω (u N) (B N) (k N) (C N) := by
  choose! k h1 h2 using h.mul
  refine ⟨k, ⟨fun N N' a b => subalgebraIffIdeal.2 ?_, fun N hN => ⟨k N, h1 N hN, subalgebraIffIdeal.2 ?_⟩, κ, hκ, fun N K hK hd y hy => ?_⟩,
    fun N => oneApplySingleApply _ _ _ _ _⟩
  · have hN := Nat.pos_of_dvd_of_pos b a
    have e := zModEqB hN ((h1 N hN).symm.trans (posOfMulPosRightHNEq_2 a b (h1 N' a)))
    simp only [onePoint_2, matrixZModEqCastRingHom, oneApplyApplyIteEq_2, mulIdentity_581, idealIff_2.1 (zModIdentity N N' a b).1, idealIff_2.1 (zModIdentity N N' a b).2,
      idealIff_2.1 (h.zModIdentity N N' a b), eq_intCast, e]
  · have e1 := subalgebraIffIdeal.1 (h2 N hN)
    have e2 := idealIff_2.1 (sk N hN)
    have e3Impl : (matrixZMod N Ω)ᵀ = -matrixZMod N Ω := by rw [← matrixZModIdentity_24, D'.form.equivPerm_3, map_neg]
    rw [mulIdentity_581, Matrix.map_sub _ (map_sub _), transpose_map] at e2
    rw [map_mul, map_mul, matrixZModIdentity_24, matrixZModEqZMod] at e1 ⊢
    simp only [matrixZModEqCastRingHom] at e1 e3Impl
    simp only [onePoint_2, matrixZModEqCastRingHom, oneApplyApplyIteEq_2, oneApplyApplyIteEq_4, mulIdentity_581, eq_intCast]
    rw [MatrixDetCondition, fromBlocksIffAdd]
    generalize Int.castRingHom (ZMod N) = f at e1 e2 e3Impl ⊢
    simp [e1, e2, e3Impl, ← Matrix.mul_assoc]
  · obtain ⟨x, t, m, rfl⟩ := yIdentity_86 y
    obtain ⟨a, b, c⟩ := addSubgroupIff_14.1 hy
    have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    exact (matrixIffSubringIdentity D'.form hK hd (h1 K hK) c b).2 ((l N K hK hd m c).at h D' hN dvd_rfl hK hd a)
theorem subalgebraInProof_6.fderivIdentity (M : subalgebraInProof_6 Ω σ Θ carrierInProof v v' s s' U) (D' : BaseRedAlgebraMapOnFunData Ω χ' J' carrierInProof) :
    ∃ W, subalgebraInProof_6 Ω σ.symm carrierInProof Θ v' v s' s W ∧ ∀ N, 0 < N → matrixZMod N (W N) * matrixZMod N (U N) = 1 ∧ matrixZMod N (U N) * matrixZMod N (W N) = 1 := by
  have F := D'.form.oneBound (ρ := ρ)
  have : ∀ N, ∃ w, ElimRowCondition w ∧ (0 < N → matrixZMod N (U N) * matrixZMod N w = 1) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨_, M.row 0, by simp⟩
    obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := existsNeZeroNe σ.symm hN
    rw [subalgebraIffIdeal, map_mul, map_mul, matrixZModIdentity_24, matrixZModEqZMod] at hu
    have h1 : matrixZMod N (U N) * matrixZMod N ((-k') • (OfFunCondition_2 ρ Ω * ((U N)ᵀ * OfFunCondition_2 ρ Ω))) = 1 := mul_eq_one_comm.1 (by
      rw [matrixZModEqZMod, map_mul, map_mul, matrixZModIdentity_24, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, ← map_mul, F.sq, smul_smul]
      simp [zModEqOne_25 hN hk hk'])
    generalize (-k') • (OfFunCondition_2 ρ Ω * ((U N)ᵀ * OfFunCondition_2 ρ Ω)) = w at h1
    refine ⟨Matrix.of (powLtOne_2 (fun i => w (.inl i)) (fun i => w (.inr (.inl i))) fun j => Pi.single (.inr (.inr j)) 1),
      fun j => rfl, fun _ => Eq.trans (congrArg _ ?_) h1⟩
    ext (i | i | i) a
    exacts [rfl, rfl, by
      rw [← ((M.row N).map _).mul (matrixZMod N w) i, ← matrixZModEqCastRingHom, h1]; simp [matrixZModEqAlgebraMap, one_apply, Pi.single_apply, eq_comm]]
  choose w r hw using this
  have hw' := fun N hN => mul_eq_one_comm.1 (hw N hN)
  have cg : ∀ N, 0 < N → expSym N (U N * w N) 1 := fun N hN => subalgebraIffIdeal.2 (by simpa using hw N hN)
  obtain ⟨κ, hκ, hvImpl⟩ := M.am.val
  refine ⟨w, ⟨⟨fun N N' hN' hd => ?_, fun N hN => ?_, σ.symm κ⁻¹, by simpa using hκ, fun N N' hN' hd y hy => ?_⟩, r⟩,
    fun N hN => ⟨hw' N hN, hw N hN⟩⟩
  · have h2 := subalgebraIffIdeal.1 ((cg N' hN').actionInProof hd)
    rw [map_mul, map_one, ← subalgebraIffIdeal.1 (M.am.zModIdentity N N' hN' hd)] at h2
    rw [subalgebraIffIdeal, ← mul_one (matrixZMod N (w N)), ← h2, ← mul_assoc, hw' N (Nat.pos_of_dvd_of_pos hd hN'), one_mul]
  · obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := existsNeZeroNe σ.symm hN
    refine ⟨k', hk', ?_⟩
    rw [subalgebraIffIdeal, map_mul, map_mul, matrixZModIdentity_24, matrixZModEqZMod] at hu ⊢
    calc _ = (k' : ZMod N) • ((matrixZMod N (w N))ᵀ * ((k : ZMod N) • matrixZMod N (OfFunCondition_2 ρ Ω)) * matrixZMod N (w N)) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, zModEqOne_25 hN hk hk', one_smul]
      _ = (k' : ZMod N) • ((matrixZMod N (U N) * matrixZMod N (w N))ᵀ * matrixZMod N (OfFunCondition_2 ρ Ω) * (matrixZMod N (U N) * matrixZMod N (w N))) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hw N hN]; simp
  · have := hvImpl N N' hN' hd _ (matrixMemAddSubgroup (w N') hy)
    rw [mulVec_mulVec, ← map_mul, matrixIdentity_771 D' (fun j => ((M.row N').mul _ j).trans (r N' j))
      (fun j => by ext; simp [one_apply, Pi.single_apply, eq_comm]) (cg N' hN') hd hy, map_one, one_mulVec] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]
theorem matrixIdentity_820 (F : SubfieldWittVectorCondition Ω) {γ : Matrix ι ι ℂ} (hγ : γᵀ * matrixInProof_8 Ω * γ = matrixInProof_8 Ω) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ)
    (y : matrixFromBlocks ι ρ → ℂ) : SSImpl Ω Θ (γ * v + b) (s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * matrixInProof_8 Ω * b - bᵀ * matrixInProof_8 Ω * (γ * v))))
      (MatrixDetCondition γ b (-(bᵀ * matrixInProof_8 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * matrixInProof_8 Ω * b)) *ᵥ y) = SSImpl Ω (fun y => Θ (γ *ᵥ y)) v s y := by
  obtain ⟨x, t, m, rfl⟩ := yIdentity_86 y
  have d : ∀ p q : Matrix ι ρ ℂ, m ⬝ᵥ (pᵀ * matrixInProof_8 Ω * q) *ᵥ m = subringIdentity Ω (p *ᵥ m) (q *ᵥ m) := fun p q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, subringIdentity]
  rw [matrixEqSubringIdentity_4 F, addIdentity_405, mulVecAddStarIdentityGt hγ, add_sub_cancel_right, mulVec_mulVec, ← addEqMul]
  congr 2
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, d, subringIdentityIdentity_5, F.self,
    smul_eq_mul]
  linear_combination (1 / 4) * F.specIdentity_2 (b *ᵥ m) ((γ * v) *ᵥ m)

end SiegelModularVarieties.ThetaGaloisAction
