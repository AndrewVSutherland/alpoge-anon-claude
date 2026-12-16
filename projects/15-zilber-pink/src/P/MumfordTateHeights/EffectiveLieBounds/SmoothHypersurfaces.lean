import P.MumfordTateHeights.EffectiveLieBounds.PolyAdjugate
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.PolynomialBounds
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open scoped Kronecker
variable {k m n : Type}

abbrev aevalIdentity_14 (K : Type) [Ring K] (B : Matrix m n ℤ) : Matrix m n K := B.map (Int.cast : ℤ → K)
def IBImpl (X : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem aevalIdentityIdentity_30 (K : Type) [Ring K] [Fintype m] (A : Matrix k m ℤ) (B : Matrix m n ℤ) :
    aevalIdentity_14 K (A * B) = aevalIdentity_14 K A * aevalIdentity_14 K B := Matrix.map_mul (f := Int.castRingHom K)
def matrixInProof_323 (K : Type) [Ring K] : Matrix m n ℤ →ₗ[ℤ] Matrix m n K := (Int.castAddHom K).toIntLinearMap.mapMatrix
theorem aevalIdentityIdentity_33 (K : Type) [Field K] (B : Matrix m n ℤ) : (aevalIdentity_14 ℚ B).map (Rat.cast : ℚ → K) = aevalIdentity_14 K B := by
  ext i j
  exact Rat.cast_intCast _
theorem iffMatrixMono {X : ℕ} {A : Matrix m n ℚ} : IBImpl X A ↔ ∀ i j, ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = A i j := by
  refine ⟨fun ⟨B, h1, h2⟩ i j => ⟨B i j, h1 i j, congrFun (congrFun h2 i) j⟩, fun h => ?_⟩
  choose z h1 h2 using h
  exact ⟨of z, h1, Matrix.ext h2⟩
section
variable {X Y : ℕ} {A B : Matrix m n ℚ}
theorem IBImpl.mono (h : IBImpl X A) (hX : X ≤ Y) : IBImpl Y A :=
  h.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast hX), h.2⟩
theorem IBImpl.add : IBImpl X A → IBImpl Y B → IBImpl (X + Y) (A + B) := by
  rintro ⟨A, h, rfl⟩ ⟨B, h', rfl⟩
  exact ⟨A + B, fun i j => (abs_add_le _ _).trans (by push_cast; exact add_le_add (h i j) (h' i j)), (matrixInProof_323 ℚ).map_add _ _⟩
theorem IBImpl.existsCharZeroIsAlgClosed : IBImpl X A → IBImpl X (-A) := by
  rintro ⟨A, h, rfl⟩
  exact ⟨-A, fun i j => (abs_neg _).trans_le (h i j), (matrixInProof_323 ℚ).map_neg _⟩
theorem IBImpl.intermediateFieldGt (h : IBImpl X A) (h' : IBImpl Y B) : IBImpl (X + Y) (A - B) := sub_eq_add_neg A B ▸ h.add h'.existsCharZeroIsAlgClosed
theorem IBImpl.algebraicIndependentEqZero : IBImpl X A → IBImpl X Aᵀ := by
  rintro ⟨A, h, rfl⟩
  exact ⟨Aᵀ, fun i j => h j i, rfl⟩
theorem IBImpl.sub' {m' n' : Type} (e : m' → m) (f : n' → n) : IBImpl X A → IBImpl X (A.submatrix e f) := by
  rintro ⟨A, h, rfl⟩
  exact ⟨A.submatrix e f, fun i j => h _ _, rfl⟩
theorem IBImpl.mul [Fintype m] {A : Matrix k m ℚ} : IBImpl X A → IBImpl Y B → IBImpl (Fintype.card m * (X * Y)) (A * B) := by
  rintro ⟨A, h, rfl⟩ ⟨B, h', rfl⟩
  exact ⟨A * B, fun i j => normBoundInProof_4 (h i) fun l => h' l j, aevalIdentityIdentity_30 ℚ A B⟩
theorem IBImpl.smul (q : ℕ) : IBImpl X A → IBImpl (q * X) ((q : ℚ) • A) := by
  rintro ⟨A, h, rfl⟩
  refine ⟨(q : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (Nat.cast_nonneg _)
theorem matrixInProof_295 : IBImpl X (0 : Matrix m n ℚ) := iffMatrixMono.2 fun _ _ => ⟨0, by simp, by simp⟩
theorem matrixInProof_270 [DecidableEq n] : IBImpl 1 (1 : Matrix n n ℚ) := iffMatrixMono.2 fun i j =>
  ⟨if i = j then 1 else 0, by split_ifs <;> simp, by simp [one_apply]⟩
theorem singleInProof_9 [DecidableEq m] [DecidableEq n] (a : m) (b : n) : IBImpl 1 (single a b (1 : ℚ)) := iffMatrixMono.2 fun i j =>
  ⟨if a = i ∧ b = j then 1 else 0, by split_ifs <;> simp, by simp [single]⟩
theorem wordInProof {U : Submodule ℚ (Matrix m n ℚ)} (h : SubmoduleSpanCondition U X) (hX : X ≤ Y) : SubmoduleSpanCondition U Y :=
  h.trans (Submodule.span_mono fun _ hA => ⟨hA.1, IBImpl.mono hA.2 hX⟩)
end
theorem submoduleMatrixEqU (U : Submodule ℚ (Matrix m n ℚ)) : submoduleMatrix_6 ℚ U = U := by
  rw [submoduleMatrix_6, show (fun A : Matrix m n ℚ => A.map (Rat.cast : ℚ → ℚ)) = id from rfl, Set.image_id, Submodule.span_eq]
theorem submoduleMatrixSubmodule_2 (K : Type) [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {s : Set (Matrix m n ℚ)}
    (h : U ≤ Submodule.span ℚ s) (N : Submodule K (Matrix m n K)) (hs : ∀ x ∈ s, x.map (Rat.cast : ℚ → K) ∈ N) :
    submoduleMatrix_6 K U ≤ N := Submodule.span_le.2 (Set.image_subset_iff.2 fun _ hx =>
  Submodule.span_le (p := (N.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix) |>.2 hs (h hx))
def matrixInProof_208 (K : Type) [CommRing K] : Matrix m n K ≃ₗ[K] (m × n → K) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem aevalIdentityMemU {U : Submodule ℚ (Matrix m n ℚ)} {ι : Type} {A : ι → Matrix m n ℤ} (h : ∀ i, aevalIdentity_14 ℚ (A i) ∈ U)
    {z : m × n → ℤ} (hz : z ∈ Submodule.span ℤ (Set.range fun i => matrixInProof_208 ℤ (A i))) : aevalIdentity_14 ℚ ((matrixInProof_208 ℤ).symm z) ∈ U :=
  Submodule.span_le (p := (U.restrictScalars ℤ).comap (matrixInProof_323 ℚ ∘ₗ (matrixInProof_208 ℤ).symm.toLinearMap)) |>.2
    (Set.range_subset_iff.2 h) hz

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U W : Submodule ℚ (Matrix m n ℚ)} {N X : ℕ}
theorem evalIdentity_3 (hU : SubmoduleSpanCondition U N) : ∃ (h l : m × n → Matrix m n ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ k i j, |h k i j| ≤ cardFactorial (m × n) N ∧ |l k i j| ≤ cardFactorial (m × n) N) ∧ (∀ k, aevalIdentity_14 ℚ (h k) ∈ U) ∧
    ∀ (K : Type) [Field K] [CharZero K] (Y : Matrix m n K), (Y ∈ submoduleMatrix_6 K U → ∀ k, matrixInProof_208 K (aevalIdentity_14 K (l k)) ⬝ᵥ matrixInProof_208 K Y = 0) ∧
      ((∀ k, matrixInProof_208 K (aevalIdentity_14 K (l k)) ⬝ᵥ matrixInProof_208 K Y = 0) → (D : K) • Y = ∑ k, Y k.1 k.2 • aevalIdentity_14 K (h k)) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5⟩ := cardEqLinearMap (fun i : {B : Matrix m n ℤ // (∀ i j, |B i j| ≤ N) ∧ aevalIdentity_14 ℚ B ∈ U} =>
    matrixInProof_208 ℤ i.1) N fun i k => i.2.1 _ _
  refine ⟨fun k => (matrixInProof_208 ℤ).symm (H k), fun k => (matrixInProof_208 ℤ).symm ((D • 1 - H : Matrix (m × n) (m × n) ℤ) k), D, h1,
    fun k i j => h2 k (i, j), fun k => aevalIdentityMemU (fun i => i.2.2) (h5 k), fun K _ _ Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩
  · refine fun k => congrFun (LinearMap.mem_ker.1
      (submoduleMatrixSubmodule_2 K hU (LinearMap.ker ((aevalIdentity_14 K (D • 1 - H : Matrix (m × n) (m × n) ℤ)).mulVecLin ∘ₗ (matrixInProof_208 K).toLinearMap)) ?_ hY)) k
    rintro _ ⟨hx, B, hB, rfl⟩
    rw [aevalIdentityIdentity_33]
    refine (castInProof_35 K _ (matrixInProof_208 ℤ B)).symm.trans ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, h4 ⟨B, hB, hx⟩, sub_self]
    exact funext fun _ => Int.cast_zero
  · ext i j
    have h6Impl : ∑ k, (((D • 1 - H : Matrix (m × n) (m × n) ℤ) (i, j) k : ℤ) : K) * Y k.1 k.2 = 0 := hY (i, j)
    have h7 : ∀ k, H k (i, j) = H (i, j) k := fun k => congrFun (congrFun h3 (i, j)) k
    rw [Matrix.sum_apply]
    show (D : K) * Y i j = ∑ k, Y k.1 k.2 * ((H k (i, j) : ℤ) : K)
    simpa [Matrix.intCast_apply, sub_mul, sub_eq_zero, h7, mul_comm (Y _ _)] using h6Impl

theorem inlBound (hU : SubmoduleSpanCondition U N) {y : Matrix m n ℝ} (hy : y ∈ submoduleMatrix_6 ℝ U) : ∃ z : Matrix m n ℤ, aevalIdentity_14 ℚ z ∈ U ∧
    ∀ i j, |y i j - z i j| ≤ (Fintype.card (m × n) * cardFactorial (m × n) N : ℕ) := by
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := evalIdentity_3 hU
  have h5 := (h4 ℝ y).2 ((h4 ℝ y).1 hy)
  refine ⟨∑ k, ⌊y k.1 k.2 / D⌋ • h k, ?_, fun i j => ?_⟩
  · show matrixInProof_323 ℚ _ ∈ U
    rw [map_sum]
    exact U.sum_mem fun k _ => map_smul (matrixInProof_323 ℚ) _ (h k) ▸ U.smul_of_tower_mem _ (h3 k)
  · have h6Impl : y i j = ∑ k, y k.1 k.2 / D * h k i j := by
      have := congrFun (congrFun h5 i) j
      rw [Matrix.sum_apply] at this
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_div_iff (Int.cast_ne_zero.2 h1), mul_comm]
      exact this
    rw [h6Impl, Matrix.sum_apply, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (cardFactorial (m × n) N : ℝ)
      fun k _ => ?_).trans_eq (by simp))
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ← sub_mul, abs_mul, Int.self_sub_floor,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast (h2 k i j).1)

def SmoothHypersurfacesImpl (X : ℕ) (l : Matrix m n ℚ →ₗ[ℚ] ℚ) : Prop := IBImpl X (of fun i j => l (single i j 1))
def MvPolynomialTotalDegreeCondition_2 (U : Submodule ℚ (Matrix m n ℚ)) (X : ℕ) : Prop :=
  ∃ Λ : Set (Matrix m n ℚ →ₗ[ℚ] ℚ), (∀ l ∈ Λ, SmoothHypersurfacesImpl X l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ Λ, l x = 0
theorem matrixIdentity_1052 {K : Type} [Field K] (l : Matrix m n K →ₗ[K] K) (x : Matrix m n K) :
    l x = matrixInProof_208 K (of fun i j => l (single i j 1)) ⬝ᵥ matrixInProof_208 K x := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show _ = l (single i j 1) * x i j
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem SmoothHypersurfacesImpl.val {l : Matrix m n ℚ →ₗ[ℚ] ℚ} {A : Matrix m n ℚ} : SmoothHypersurfacesImpl X l → IBImpl N A →
    ∃ z : ℤ, |z| ≤ (Fintype.card (m × n) * (X * N) : ℕ) ∧ (z : ℚ) = l A := by
  rintro ⟨B, h, e⟩ ⟨A, h', rfl⟩
  refine ⟨matrixInProof_208 ℤ B ⬝ᵥ matrixInProof_208 ℤ A, normBoundInProof_4 (fun k => h _ _) fun k => h' _ _, ?_⟩
  rw [matrixIdentity_1052, ← e]
  exact RingHom.map_dotProduct (Int.castRingHom ℚ) _ _
theorem cardFactorial_8 (hU : SubmoduleSpanCondition U N) : MvPolynomialTotalDegreeCondition_2 U (cardFactorial (m × n) N) := by
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := evalIdentity_3 hU
  refine ⟨Set.range fun k => dotProductBilin ℚ ℚ (matrixInProof_208 ℚ (aevalIdentity_14 ℚ (l k))) ∘ₗ (matrixInProof_208 ℚ).toLinearMap, ?_, fun x => ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨l k, fun i j => (h2 k i j).2, Matrix.ext fun i j => ?_⟩
    have : matrixInProof_208 ℚ (single i j 1) = Pi.single (i, j) 1 := funext fun p => by
      show single i j (1 : ℚ) p.1 p.2 = _
      simp [single, Pi.single_apply, Prod.ext_iff, eq_comm]
    show _ = _ ⬝ᵥ matrixInProof_208 ℚ (single i j 1)
    rw [this, dotProduct_single, mul_one]
    rfl
  · rw [Set.forall_mem_range]
    refine ⟨fun hx => (h4 ℚ x).1 ((submoduleMatrixEqU U).symm ▸ hx), fun hx => ?_⟩
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), (h4 ℚ x).2 hx]
    exact U.sum_mem fun k _ => U.smul_mem _ (h3 k)
theorem cardFactorial_7 : MvPolynomialTotalDegreeCondition_2 U X → SubmoduleSpanCondition U (cardFactorial (m × n) X) := by
  rintro ⟨Λ, h1, h2⟩ x hx
  choose B hB hB' using fun l : Λ => h1 l.1 l.2
  obtain ⟨P, D, p1, p2, p3Impl, primrecGtPair⟩ := bindEqAdd (fun l => matrixInProof_208 ℤ (B l)) X fun l k => hB l _ _
  have e : ∀ (l : Λ) y, l.1 y = ofRealEqOne ℚ (matrixInProof_208 ℤ (B l)) ⬝ᵥ matrixInProof_208 ℚ y := fun l y => by rw [matrixIdentity_1052, ← hB' l]; rfl
  have h3 := congrArg (matrixInProof_208 ℚ).symm (primrecGtPair ℚ (matrixInProof_208 ℚ x) fun l => (e l x).symm.trans ((h2 x).1 hx l.1 l.2))
  rw [map_smul, LinearEquiv.symm_apply_apply, map_sum] at h3
  rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 p1), h3]
  refine Submodule.sum_mem _ fun k _ => map_smul (matrixInProof_208 ℚ).symm _ (ofRealEqOne ℚ (P k)) ▸ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(h2 _).2 fun l hl => ?_, (matrixInProof_208 ℤ).symm (P k), fun i j => p2 _ _, rfl⟩)
  refine (e ⟨l, hl⟩ _).trans ((RingHom.map_dotProduct (Int.castRingHom ℚ) _ (P k)).symm.trans ?_)
  rw [p3Impl, map_zero]
omit [Fintype m] [Fintype n] in
theorem MvPolynomialTotalDegreeCondition_2.degreeOfLeN : MvPolynomialTotalDegreeCondition_2 U N → MvPolynomialTotalDegreeCondition_2 W X → MvPolynomialTotalDegreeCondition_2 (U ⊓ W) (N + X) := fun ⟨Λ, h1, h2⟩ ⟨Λ', h1Impl, h2'⟩ =>
  ⟨Λ ∪ Λ', fun l hl => hl.elim (fun h => IBImpl.mono (h1 l h) (by omega)) fun h => IBImpl.mono (h1Impl l h) (by omega), fun x => by
    rw [Submodule.mem_inf, h2, h2', Set.forall_mem_union]⟩
omit [DecidableEq m] [DecidableEq n] in
theorem existsIsNoetherianNoetherian_2 (U : Submodule ℚ (Matrix m n ℚ)) : ∃ N, SubmoduleSpanCondition U N := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian U
  obtain ⟨⟨q, hq⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : s × m × n => p.1.1 p.2.1 p.2.2
  choose z hz using h1
  obtain ⟨N, hN⟩ := (Set.finite_range fun p => (z p).natAbs).bddAbove
  refine ⟨N, hs.ge.trans (Submodule.span_le.2 fun x hx => ?_)⟩
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 (nonZeroDivisors.ne_zero hq))]
  refine Submodule.subset_span ⟨U.smul_mem _ (hs ▸ Submodule.subset_span hx), iffMatrixMono.2 fun i j =>
    ⟨z (⟨x, hx⟩, i, j), ?_, by simpa using hz (⟨x, hx⟩, i, j)⟩⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast hN ⟨_, rfl⟩
theorem existsPoly (W : Submodule ℚ (Matrix m n ℚ)) : ∃ f, Poly f ∧ ∀ U N, MvPolynomialTotalDegreeCondition_2 U N → SubmoduleSpanCondition (U ⊓ W) (f N) :=
  let ⟨_, h⟩ := existsIsNoetherianNoetherian_2 W
  ⟨_, (polyCardFactorial _).comp (Poly.idImpl.add (.const _)), fun _ _ hU => cardFactorial_7 (hU.degreeOfLeN (cardFactorial_8 h))⟩
theorem existsPolyLieSubalgebra (n : Type) [Fintype n] [DecidableEq n] : ∃ f, Poly f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    SubmoduleSpanCondition 𝔪.toSubmodule N → MvPolynomialTotalDegreeCondition_2 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, (Poly.const (Fintype.card (n × n))).mul ((polyCardFactorial (n × n)).mul
    (((Poly.const (Fintype.card n)).mul ((Poly.const 1).mul .idImpl)).add
      ((Poly.const (Fintype.card n)).mul (Poly.idImpl.mul (.const 1))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := cardFactorial_8 h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, IBImpl N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact iffMatrixMono.2 fun i j => (h1 l hl).val (((singleInProof_9 i j).mul hy).intermediateFieldGt (hy.mul (singleInProof_9 i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)

omit [DecidableEq m] [DecidableEq n] in
theorem matrixIdentity_548 {K : Type} [CommRing K] (A : Matrix m m K) (B : Matrix n n K) (x : Matrix m n K) :
    (A ⊗ₖ Bᵀ) *ᵥ matrixInProof_208 K x = matrixInProof_208 K (A * x * B) := by
  funext p
  show ∑ q : m × n, A p.1 q.1 * B q.2 p.2 * x q.1 q.2 = ∑ j, (∑ i, A p.1 i * x i j) * B j p.2
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
omit [DecidableEq m] [DecidableEq n] in
theorem traceIdentity_9 {K : Type} [CommRing K] (x y : Matrix m n K) : matrixInProof_208 K x ⬝ᵥ matrixInProof_208 K y = (xᵀ * y).trace :=
  Fintype.sum_prod_type_right _

theorem polynomialIdentity (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (cardGt : NumberFieldFinrankCondition_7) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), submoduleInProof_3 c Q χ → submoduleInProof_3 c Q' χ' →
      (∀ x ∈ 𝒢, aevalIdentity_14 ℚ x ∈ U) → U ≤ Submodule.span ℚ (aevalIdentity_14 ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ submoduleMatrix_6 ℝ U, Q * matrixInProof_4 x * Q' = aevalIdentity_14 ℝ E * z * aevalIdentity_14 ℝ E') → SubmoduleSpanCondition U (f X) := by
  obtain ⟨C, hC⟩ := cardGt (m × n) (c ^ 2) (by positivity)
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, (Poly.const ⌈C⌉₊).mul ((((polyInProof_15 (m × n)).pow 2).mul (.const (Fintype.card (m × n)))).add (.const 1)),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 continuousLinearMapInProof subgroupInProof_2 => ?_⟩
  have hw := ((s3Impl m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrixInProof_208 ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := subgroupInProof_2 _ (g1 x.1 x.2)
      refine ⟨matrixInProof_208 ℝ z, submoduleMatrixSubmodule_2 ℝ g2 ((Submodule.span ℝ _).comap (matrixInProof_208 ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [aevalIdentityIdentity_33]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [matrixInProof_4, aevalIdentityIdentity_33] at e
        rw [← w'.1.eq, show matrixInProof_33 (E ⊗ₖ E'ᵀ) = aevalIdentity_14 ℝ E ⊗ₖ (aevalIdentity_14 ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          matrixIdentity_548, ← e]
        exact matrixIdentity_548 Q Q' (aevalIdentity_14 ℝ x.1))
    fun x y => by rw [matrixIdentity_548, traceIdentity_9]; exact continuousLinearMapInProof _ x.2 _ y.2
  have h8Impl := hC _ _ ((valuationLePow (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, matrixInProof_33, ← aevalIdentityIdentity_30]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h9Impl : (D : ℚ) • aevalIdentity_14 ℚ x = ∑ k, (x k.1 k.2 : ℚ) • aevalIdentity_14 ℚ ((matrixInProof_208 ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h9Impl]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨aevalIdentityMemU (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (h8Impl (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this

end OptimalSubvarieties.PolynomialBounds
