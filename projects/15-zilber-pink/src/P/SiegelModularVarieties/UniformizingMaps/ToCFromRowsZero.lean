import P.SiegelModularVarieties.UniformizingMaps.EntryLinearMapEntryLinearMapApply
import P.SiegelModularVarieties.UniformizingMaps.IsWeightedHomogeneousCondition
import P.SiegelModularVarieties.UniformizingMaps.MatrixIdentity
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K m n k : Type} [Field K] [CharZero K]
theorem tensorProductMemAdjoin {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} (h : Y ∈ submoduleMatrix_6 K U) :
    ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro l
    convert U.smul_mem (l 1) hA using 1
    ext i j
    change l ((A i j : ℚ) : K) = l 1 * A i j
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
  | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact U.zero_mem
  | add x y _ _ hx hy => intro l; rw [Matrix.map_add _ (map_add l)]; exact U.add_mem (hx l) (hy l)
  | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
theorem yMemW_2 [Fintype m] [Fintype n] (W : Submodule K (Matrix m n K)) (Y : Matrix m n K)
    (h : ∀ l : K →ₗ[ℚ] ℚ, (Y.map l).map (Rat.cast : ℚ → K) ∈ W) : Y ∈ W := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
      b i • (Y.map (b.coord i)).map (Rat.cast : ℚ → K) := by
    ext p q
    conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply]
    rw [Matrix.sum_apply, Finsupp.sum_of_support_subset (b.repr (Y p q))
      (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (p, q)))
      (fun i a => a • b i) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, mul_comm]; rfl
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (h _)
theorem mulIdentity_495 [Fintype n] (A : Matrix m n ℚ) (Y : Matrix n k K) (l : K →ₗ[ℚ] ℚ) :
    (A.map (Rat.cast : ℚ → K) * Y).map l = A * Y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem mulIdentity_508 [Fintype n] (Y : Matrix m n K) (A : Matrix n k ℚ) (l : K →ₗ[ℚ] ℚ) :
    (Y * A.map (Rat.cast : ℚ → K)).map l = Y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem castIdentity_3 [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) :
    (A * B).map (Rat.cast : ℚ → K) = A.map (Rat.cast : ℚ → K) * B.map (Rat.cast : ℚ → K) :=
  Matrix.map_mul (f := Rat.castHom K)
theorem castIdentity_4 (A B : Matrix m n ℚ) : (A - B).map (Rat.cast : ℚ → K) = A.map Rat.cast - B.map Rat.cast :=
  Matrix.map_sub _ Rat.cast_sub _ _
omit [CharZero K] in
theorem aevalIdentityIff {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) :
    A.map (Rat.cast : ℚ → K) ∈ submoduleMatrix_6 K U := Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] in
theorem submoduleMatrixLeW {U : Submodule ℚ (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ U, A.map (Rat.cast : ℚ → K) ∈ W) : submoduleMatrix_6 K U ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem wMembership_15 {s : Set (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ s, A.map (Rat.cast : ℚ → K) ∈ W) {A : Matrix m n ℚ} (hA : A ∈ Submodule.span ℚ s) :
    A.map (Rat.cast : ℚ → K) ∈ W :=
  (Submodule.span_le (p := (W.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix)).2 h hA
end
theorem matrixIffSubmoduleMatrix {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ}
    (h : Y ∈ submoduleMatrix_6 ℝ U) : matrixInProof_12 Y ∈ submoduleMatrix_6 ℂ U :=
  yMemW_2 _ _ fun l => aevalIdentityIff (tensorProductMemAdjoin h (l ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ)))
theorem matrixIdentity_25 {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : matrixInProof_12 (A * B) = matrixInProof_12 A * matrixInProof_12 B :=
  Matrix.map_mul (f := ofRealHom)
theorem matrixIdentity_98 {m n : Type} (A B : Matrix m n ℝ) : matrixInProof_12 (A - B) = matrixInProof_12 A - matrixInProof_12 B := Matrix.map_sub _ ofReal_sub _ _
theorem matrixEqCast_4 {m n : Type} (A : Matrix m n ℚ) : matrixInProof_12 (A.map Rat.cast) = A.map Rat.cast := by ext; simp [matrixInProof_12]
theorem qIdentity_11 : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, l q = q :=
  let ⟨l, hl⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective 
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  ⟨l, fun q => LinearMap.congr_fun hl q⟩

section
variable {R R' : Type} [Field R] [Field R']
theorem mulIdentity_788 {m : Type} (f : R →+ R') (x : Matrix m (idealMvPowerSeries_2 g) R) :
    (x * J (Fin g) R).map f = x.map f * J (Fin g) R' := by
  ext i (j | j) <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem mulIdentity_1281 {m : Type} (f : R →+ R') (x : Matrix (idealMvPowerSeries_2 g) m R) :
    (J (Fin g) R * x).map f = J (Fin g) R' * x.map f := by
  ext (i | i) j <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem mapMatrixIdentity_5 (f : R →+ R') {a : matrixSymplecticGroup g R} (h : SubringIsHomogeneousOneData a) : SubringIsHomogeneousOneData (a.map f) := by
  have h1 := congrArg (fun x : matrixSymplecticGroup g R => x.map f) (show aᵀ * J (Fin g) R + J (Fin g) R * a = 0 from h)
  simp only [Matrix.map_add _ (map_add f), mulIdentity_788, mulIdentity_1281, Matrix.map_zero _ (map_zero f)] at h1
  exact h1
theorem mulIdentitySurjectiveEq (f : R →+ R') (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : subalgebraInProof_3 r R) :
    (analyticAtIdentity c a v S).map f = analyticAtIdentity (f c) (a.map f) (v.map f) (S.map f) := by
  have h := mulIdentity_788 f vᵀ
  ext i j
  obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨j, rfl⟩ := (e3Impl g r).surjective j
  simp only [analyticAtIdentity, detEqFromCols, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, ← transpose_map, ← h]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [Matrix.one_apply, apply_ite f]
def submoduleInProof_150 (g : ℕ) (R : Type) [Field R] : Submodule R (matrixSymplecticGroup g R) where
  carrier := {a | SubringIsHomogeneousOneData a}
  zero_mem' := by simp [SubringIsHomogeneousOneData]
  add_mem' := fun {x y} (hx : SubringIsHomogeneousOneData x) (hy : SubringIsHomogeneousOneData y) => by
    change SubringIsHomogeneousOneData _
    unfold SubringIsHomogeneousOneData at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  smul_mem' := fun a x (hx : SubringIsHomogeneousOneData x) => by
    change SubringIsHomogeneousOneData _
    unfold SubringIsHomogeneousOneData at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
theorem filterUpwardsEventuallyGeAtTopGt : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g R) := (submoduleInProof_150 g R).zero_mem
theorem mulIdentity_834 {a : matrixSymplecticGroup g R} (h : SubringIsHomogeneousOneData a) (x y : subringInProof_9 g r R) : bkImpl (a * x) y = -bkImpl x (a * y) := by
  have h1 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left h
  simp only [bkImpl, transpose_mul, Matrix.mul_assoc _ aᵀ, h1, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel
theorem valueEqZero_73 (x : subringInProof_9 g r R) : bkImpl x 0 = 0 := (subringSubalgebra R x).map_zero
theorem valueEqZero_209 (x : subringInProof_9 g r R) : bkImpl 0 x = 0 := (subringSubalgebra R).map_zero₂ x
theorem subringEqZero : analyticAtIdentity (0 : R) (0 : matrixSymplecticGroup g R) (0 : subringInProof_9 g r R) 0 = 0 := by simp [analyticAtIdentity, detEqFromCols]
def subringSubalgebra_2 (m1 : SubringSubalgebraCondition) (R : Type) [Field R] : (R × matrixSymplecticGroup g R × subringInProof_9 g r R × subalgebraInProof_3 r R) →ₗ[R] matrixSymplecticGroup (g + r) R where
  toFun p := analyticAtIdentity p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := by
    simpa using ((m1 g r).1 R p.1 q.1 1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2).1.symm
  map_smul' t p := by simpa [subringEqZero] using ((m1 g r).1 R 0 p.1 t 0 p.2.1 0 p.2.2.1 0 p.2.2.2).1.symm
variable (m1 : SubringSubalgebraCondition) (c c' : R) (a a' : matrixSymplecticGroup g R) (v v' : subringInProof_9 g r R) (S S' : subalgebraInProof_3 r R)
include m1
theorem addIdentity_33 : analyticAtIdentity c a v S + analyticAtIdentity c' a' v' S' = analyticAtIdentity (c + c') (a + a') (v + v') (S + S') :=
  ((subringSubalgebra_2 m1 R).map_add (c, a, v, S) (c', a', v', S')).symm
theorem existsAevalCompAevalApply : analyticAtIdentity c a v S - analyticAtIdentity c' a' v' S' = analyticAtIdentity (c - c') (a - a') (v - v') (S - S') :=
  ((subringSubalgebra_2 m1 R).map_sub (c, a, v, S) (c', a', v', S')).symm
theorem mulIdentity_42 (t : R) : t • analyticAtIdentity c a v S = analyticAtIdentity (t * c) (t • a) (t • v) (t • S) :=
  ((subringSubalgebra_2 m1 R).map_smul t (c, a, v, S)).symm
theorem coeffMembershipEqB : coeffMembership (analyticAtIdentity c a v S) = a := ((m1 g r).1 R c c c a a v v S S).2.2.1
theorem isSymmInProof_2 : (bkImpl v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {c c' a a' v v' S S'}
theorem bIdentity_2 (h : analyticAtIdentity c a v S = analyticAtIdentity c' a' v' S') : a = a' ∧ v = v' ∧ S = S' :=
  (((m1 g r).1 R c c' c a a' v v' S S').2.1.1 h).2
theorem mulEqAdd_4 (h : SubringIsHomogeneousOneData a) (h' : SubringIsHomogeneousOneData a') : analyticAtIdentity c a v S * analyticAtIdentity c' a' v' S' - analyticAtIdentity c' a' v' S' * analyticAtIdentity c a v S =
    analyticAtIdentity 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (bkImpl v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem mulIdentity_430 (h : SubringIsHomogeneousOneData a) (h' : SubringIsHomogeneousOneData a') : analyticAtIdentity 0 a v S * analyticAtIdentity 0 a' v' S' - analyticAtIdentity 0 a' v' S' * analyticAtIdentity 0 a v S =
    analyticAtIdentity 0 (a * a' - a' * a) (a * v' - a' * v) (bkImpl v v') := by
  rw [mulEqAdd_4 m1 h h']; simp
end

theorem toCIdentity_4 (c : ℚ) (a : matrixSymplecticGroup g ℚ) (v : subringInProof_9 g r ℚ) (S : subalgebraInProof_3 r ℚ) :
    OptimalSubvarieties.toC (analyticAtIdentity c a v S) = analyticAtIdentity (c : ℂ) (OptimalSubvarieties.toC a) (v.map Rat.cast) (S.map Rat.cast) :=
  mulIdentitySurjectiveEq (Rat.castHom ℂ).toAddMonoidHom c a v S
theorem toCInProof_3 {a : matrixSymplecticGroup g ℚ} (h : SubringIsHomogeneousOneData a) : SubringIsHomogeneousOneData (OptimalSubvarieties.toC a) := mapMatrixIdentity_5 (Rat.castHom ℂ).toAddMonoidHom h
theorem integralBoundLeLinearMap {𝔩 : Lie g} (W : Submodule ℂ (matrixSymplecticGroup g ℂ)) (h : ∀ A ∈ 𝔩, OptimalSubvarieties.toC A ∈ W) : OptimalSubvarieties.integralBound 𝔩 ≤ W :=
  submoduleMatrixLeW (U := 𝔩.toSubmodule) W h
theorem toCMemIntegralBound_3 {𝔩 : Lie g} {A : matrixSymplecticGroup g ℚ} (h : A ∈ 𝔩) : OptimalSubvarieties.toC A ∈ OptimalSubvarieties.integralBound 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem integralBoundBound {𝔩 : Lie g} {Y : matrixSymplecticGroup g ℂ} (h : Y ∈ OptimalSubvarieties.integralBound 𝔩) (l : ℂ →ₗ[ℚ] ℚ) : Y.map l ∈ 𝔩 :=
  tensorProductMemAdjoin (U := 𝔩.toSubmodule) h l
theorem matrixMemIntegralBound_2 {𝔩 : Lie g} {Y : matrixSymplecticGroup g ℝ} (h : Y ∈ submoduleInProof_2 𝔩) : matrixInProof_12 Y ∈ OptimalSubvarieties.integralBound 𝔩 := matrixIffSubmoduleMatrix (U := 𝔩.toSubmodule) h
theorem toCIdentity (A B : matrixSymplecticGroup g ℚ) : OptimalSubvarieties.toC (A * B) = OptimalSubvarieties.toC A * OptimalSubvarieties.toC B := castIdentity_3 A B
theorem toCIdentity_3 (A B : matrixSymplecticGroup g ℚ) : OptimalSubvarieties.toC (A - B) = OptimalSubvarieties.toC A - OptimalSubvarieties.toC B := castIdentity_4 A B
theorem submoduleToC {𝔩 : Lie g} (h : SiegelModularVarieties.MatrixMatrixCondition 𝔩) {a : matrixSymplecticGroup g ℂ} (ha : a ∈ OptimalSubvarieties.integralBound 𝔩) : SubringIsHomogeneousOneData a :=
  integralBoundLeLinearMap (submoduleInProof_150 g ℂ) (fun A hA => toCInProof_3 (h A hA)) ha
theorem valueEqZero_49 {𝔩 : Lie g} {a z : matrixSymplecticGroup g ℂ} (ha : a ∈ OptimalSubvarieties.integralBound 𝔩) (hz : z ∈ OptimalSubvarieties.integralBound 𝔩) : a * z - z * a ∈ OptimalSubvarieties.integralBound 𝔩 := by
  refine integralBoundLeLinearMap ((OptimalSubvarieties.integralBound 𝔩).comap (LinearMap.mulRight ℂ z - LinearMap.mulLeft ℂ z)) (fun A hA => ?_) ha
  refine integralBoundLeLinearMap ((OptimalSubvarieties.integralBound 𝔩).comap (LinearMap.mulLeft ℂ (OptimalSubvarieties.toC A) - LinearMap.mulRight ℂ (OptimalSubvarieties.toC A)))
    (fun B hB => ?_) hz
  change OptimalSubvarieties.toC A * OptimalSubvarieties.toC B - OptimalSubvarieties.toC B * OptimalSubvarieties.toC A ∈ OptimalSubvarieties.integralBound 𝔩
  rw [← toCIdentity, ← toCIdentity, ← toCIdentity_3]
  exact toCMemIntegralBound_3 (𝔩.lie_mem hA hB)
def cenImpl {n K : Type} [Field K] [Fintype n] [DecidableEq n] (z : Matrix n n K) : Submodule K (Matrix n n K) :=
  LinearMap.ker (LinearMap.mulLeft K z - LinearMap.mulRight K z)
theorem cenIff {n K : Type} [Field K] [Fintype n] [DecidableEq n] {z a : Matrix n n K} :
    a ∈ cenImpl z ↔ z * a = a * z := LinearMap.mem_ker.trans sub_eq_zero

theorem matrixInProof_492 {τ : Pt g} (h : τ.IsSymm) : SubringIsHomogeneousOneData (matrixInProof_12 (ofRealIdentity τ)) := by
  refine mapMatrixIdentity_5 ofRealHom.toAddMonoidHom (a := ofRealIdentity τ) ?_
  have h1 : (τ.map re)ᵀ = τ.map re := (h.map re).eq
  have h2 : (τ.map im)ᵀ = τ.map im := (h.map im).eq
  have h3 : (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re)ᵀ = τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re := by
    simp only [transpose_add, transpose_mul, transpose_nonsing_inv, h1, h2, Matrix.mul_assoc]
  rw [SubringIsHomogeneousOneData, ofRealIdentity, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  generalize τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re = Z at h3 ⊢
  simp [transpose_nonsing_inv, h1, h2, h3]

theorem matrixEqZero_34 {G : ℕ} (T : Pt G) : matrixInProof_36 T * matrixInProof_37 T = 0 := by simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]
theorem iffMinpolyRootSet {T : Pt (g + r)} (h : (vEqZero T).det ≠ 0) (y : matrixSymplecticGroup (g + r) ℂ) :
    ev T y = 0 ↔ (grImpl T - I • 1) * y * (grImpl T + I • 1) = 0 := by
  have u : IsUnit (vEqZero T).det := isUnit_iff_ne_zero.2 h
  have f1 := Matrix.mul_nonsing_inv _ u
  have f2 := Matrix.nonsing_inv_mul _ u
  have hR : ∀ k : Pt (g + r), vEqZero T * fromRows k (0 : Pt (g + r)) = matrixInProof_37 T * k := fun k => by
    rw [vEqZero, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have e : ∀ (t : ℂ) (a b : Pt (g + r)), (grImpl T + t • (1 : matrixSymplecticGroup (g + r) ℂ)) * (vEqZero T * fromRows a b) =
      vEqZero T * fromRows ((I + t) • a) ((-I + t) • b) := fun t a b => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_smul, grImpl, Matrix.mul_assoc,
      ← Matrix.mul_assoc (vEqZero T)⁻¹, f2, Matrix.one_mul, Matrix.mul_assoc, fromBlocks_mul_fromRows, ← Matrix.mul_add]
    congr 1
    ext (i | i) j <;> simp [add_mul]
  have d : ∀ M : Matrix (idealMvPowerSeries_2 (g + r)) (Fin (g + r)) ℂ,
      M = vEqZero T * fromRows ((vEqZero T)⁻¹ * M).toRows₁ ((vEqZero T)⁻¹ * M).toRows₂ := fun M => by
    rw [fromRows_toRows, ← Matrix.mul_assoc, f1, Matrix.one_mul]
  have i2Impl : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
  rw [sub_eq_add_neg, ← neg_smul]
  change matrixInProof_36 T * y * matrixInProof_37 T = 0 ↔ _
  constructor
  · intro h0
    have h1 : y * matrixInProof_37 T = matrixInProof_37 T * (y * matrixInProof_37 T).toRows₂ := by
      rw [Matrix.mul_assoc] at h0
      generalize y * matrixInProof_37 T = M at h0 ⊢
      rw [← fromRows_toRows M, matrixInProof_36, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h0
      conv_lhs => rw [← fromRows_toRows M, h0]
      rw [matrixInProof_37, fromRows_mul, Matrix.one_mul]
    have h2 : (grImpl T + -I • (1 : matrixSymplecticGroup (g + r) ℂ)) * (y * matrixInProof_37 T) = 0 := by
      rw [h1, ← hR, e, add_neg_cancel, zero_smul, smul_zero, fromRows_zero, Matrix.mul_zero]
    have h3 : ∀ M : Matrix (idealMvPowerSeries_2 (g + r)) (Fin (g + r)) ℂ, 
        (grImpl T + -I • (1 : matrixSymplecticGroup (g + r) ℂ)) * y * (grImpl T + I • (1 : matrixSymplecticGroup (g + r) ℂ)) * M = 0 := fun M => by
      rw [Matrix.mul_assoc, d M, e, neg_add_cancel, zero_smul, hR, ← Matrix.mul_assoc, Matrix.mul_assoc _ y, h2,
        Matrix.zero_mul]
    generalize (grImpl T + -I • 1) * y * (grImpl T + I • 1) = X at h3 ⊢
    rw [← Matrix.mul_one X, ← fromCols_toCols (1 : matrixSymplecticGroup (g + r) ℂ), mul_fromCols, h3, h3, fromCols_zero]
  · intro h0
    have h1 := congrArg (fun X : matrixSymplecticGroup (g + r) ℂ => X * (vEqZero T * fromRows (1 : Pt (g + r)) (0 : Pt (g + r)))) h0
    simp only [Matrix.mul_assoc, e, smul_zero, Matrix.zero_mul] at h1
    rw [hR, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_eq_zero_iff_right i2Impl,
      d (y * matrixInProof_37 T), e] at h1
    have h2 := congrArg (fun X : Matrix (idealMvPowerSeries_2 (g + r)) (Fin (g + r)) ℂ => (vEqZero T)⁻¹ * X) h1
    simp only [← Matrix.mul_assoc (vEqZero T)⁻¹ (vEqZero T), f2, Matrix.one_mul, Matrix.mul_zero] at h2
    rw [← fromRows_zero, fromRows_ext_iff, ← neg_add, smul_eq_zero_iff_right (neg_ne_zero.2 i2Impl)] at h2
    rw [Matrix.mul_assoc, d (y * matrixInProof_37 T), h2.2, hR, ← Matrix.mul_assoc, matrixEqZero_34, Matrix.zero_mul]
theorem addEqZero_4 {T : Pt (g + r)} (h : (vEqZero T).det ≠ 0) : (grImpl T - I • 1) * (grImpl T + I • 1) = 0 := by
  have h1 := (iffMinpolyRootSet h 1).1 (by rw [ev, Matrix.mul_one]; exact matrixEqZero_34 T)
  rwa [Matrix.mul_one] at h1

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
