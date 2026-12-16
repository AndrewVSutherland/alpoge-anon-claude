import P.SiegelModularVarieties.ProductLieSubalgebras.NormalizerCondition
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.MbFour
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.HaveIAlgebraMap
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section span
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K] {m n k : Type}
abbrev matrixInProof_23 (K : Type) [Field K] (A : Matrix m n ℚ) : Matrix m n K := A.map (Rat.cast : ℚ → K)
omit [CharZero K] in
theorem uniformPoints_19 (l : K →ₗ[ℚ] ℚ) (q : ℚ) (y : K) : l ((q : K) * y) = q * l y := by
  rw [← eq_ratCast (algebraMap ℚ K) q, ← Algebra.smul_def, map_smul, smul_eq_mul]
omit [CharZero K] in
theorem toCEqMul_2 [Fintype n] (l : K →ₗ[ℚ] ℚ) (A : Matrix m n ℚ) (Y : Matrix n k K) : (matrixInProof_23 K A * Y).map l = A * Y.map l := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, uniformPoints_19]
omit [CharZero K] in
theorem toCEqMul [Fintype n] (l : K →ₗ[ℚ] ℚ) (Y : Matrix m n K) (A : Matrix n k ℚ) : (Y * matrixInProof_23 K A).map l = Y.map l * A := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (Y _ _), uniformPoints_19, mul_comm (A _ _)]
omit [CharZero K] in
theorem subIdentity_76 (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y - Z).map l = Y.map l - Z.map l := by ext; simp
omit [CharZero K] in
theorem addIdentity_474 (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y + Z).map l = Y.map l + Z.map l := by ext; simp
omit [CharZero K] in
theorem matrixIdentity_590 (l : K →ₗ[ℚ] ℚ) (c : K) (A : Matrix m n ℚ) : (c • matrixInProof_23 K A).map l = l c • A := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm c, uniformPoints_19, mul_comm (l c)]
omit [Algebra ℚ K] in
theorem matrixIdentity_79 [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) : matrixInProof_23 K (A * B) = matrixInProof_23 K A * matrixInProof_23 K B :=
  Matrix.map_mul (f := Rat.castHom K)
omit [Algebra ℚ K] in
theorem matrixIdentity_100 (A B : Matrix m n ℚ) : matrixInProof_23 K (A - B) = matrixInProof_23 K A - matrixInProof_23 K B := by ext; simp
omit [Algebra ℚ K] in
theorem matrixIdentity_179 (A B : Matrix m n ℚ) : matrixInProof_23 K (A + B) = matrixInProof_23 K A + matrixInProof_23 K B := by ext; simp
omit [Algebra ℚ K] in
theorem matrixIdentity_131 (c : ℚ) (A : Matrix m n ℚ) : matrixInProof_23 K (c • A) = (c : K) • matrixInProof_23 K A := by ext; simp
omit [Algebra ℚ K] in
theorem injectiveMatrix_2 {A B : Matrix m n ℚ} (h : matrixInProof_23 K A = matrixInProof_23 K B) : A = B := by
  ext i j; exact Rat.cast_injective (α := K) (congrFun (congrFun h i) j)
omit [CharZero K] [Algebra ℚ K] in
theorem matrixEqZero_18 : matrixInProof_23 K (0 : Matrix m n ℚ) = 0 := by ext; simp
omit [CharZero K] [Algebra ℚ K] in
theorem matrixEqOne_14 [DecidableEq n] : matrixInProof_23 K (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
omit [CharZero K] [Algebra ℚ K] in
theorem matrixIdentity_96 (G : ℕ) : matrixInProof_23 K (J (Fin G) ℚ) = J (Fin G) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → K)]
omit [CharZero K] [Algebra ℚ K] in
theorem matrixEqCastMatrix {G : ℕ} (γ : submoduleAddSubmonoid G) : matrixInProof_23 K (castMatrix ℚ γ) = castMatrix K γ := by ext; simp [castMatrix]
omit [CharZero K] [Algebra ℚ K] in
theorem submoduleMatrixMembership {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) : matrixInProof_23 K A ∈ submoduleMatrix_6 K U :=
  Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] [Algebra ℚ K] in
theorem vMembership_3 {W : Type} [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ U, f (matrixInProof_23 K A) ∈ V) : ∀ Y ∈ submoduleMatrix_6 K U, f Y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
omit [CharZero K] in
theorem submoduleMatrixIff [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ submoduleMatrix_6 K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      have := matrixIdentity_590 l 1 A
      rw [one_smul] at this
      exact this ▸ U.smul_mem _ hA
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ hx hy => intro l; rw [addIdentity_474]; exact add_mem (hx l) (hy l)
    | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
  · let b := Module.Basis.ofVectorSpace ℚ K
    have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
        b i • matrixInProof_23 K (Y.map (b.coord i)) := by
      ext a c
      conv_lhs => rw [← b.linearCombination_repr (Y a c), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (a, c))) _ (by simp)]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, eq_ratCast, mul_comm]; rfl
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (submoduleMatrixMembership (h _))
theorem oneIdentity_156 (K : Type) [Field K] [Algebra ℚ K] : ∃ l : K →ₗ[ℚ] ℚ, l 1 = 1 := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  exact ⟨l, by simpa using LinearMap.congr_fun hl 1⟩
omit [CharZero K] in
theorem aMemU [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : matrixInProof_23 K A ∈ submoduleMatrix_6 K U) :
    A ∈ U := by
  obtain ⟨l, hl⟩ := oneIdentity_156 K
  have e := matrixIdentity_590 l 1 A
  rw [one_smul, hl, one_smul] at e
  exact e ▸ submoduleMatrixIff.1 h l
omit [Algebra ℚ K] in
theorem submoduleMatrixMembership_2 [Fintype n] [DecidableEq n] {U V W : Submodule ℚ (Matrix n n ℚ)}
    (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ submoduleMatrix_6 K U, ∀ Z ∈ submoduleMatrix_6 K V, Y * Z - Z * Y ∈ submoduleMatrix_6 K W := fun Y hY Z hZImpl =>
  vMembership_3 (LinearMap.mulRight K Z - LinearMap.mulLeft K Z) _ (fun A hA =>
    vMembership_3 (LinearMap.mulLeft K (matrixInProof_23 K A) - LinearMap.mulRight K (matrixInProof_23 K A)) _ (fun B hB => by
      have := submoduleMatrixMembership (K := K) (h A hA B hB)
      rwa [matrixIdentity_100, matrixIdentity_79, matrixIdentity_79] at this) Z hZImpl) Y hY
omit [CharZero K] in
theorem matrixMatrixIdentityEq_3 {G : ℕ} (l : K →ₗ[ℚ] ℚ) (γ : submoduleAddSubmonoid G) (Y : matrixSymplecticGroup G K) : (castMatrixMatrix K γ Y).map l = castMatrixMatrix ℚ γ (Y.map l) := by
  rw [castMatrixMatrix, ← matrixEqCastMatrix (K := K) γ, ← matrixEqCastMatrix (K := K) γ⁻¹, toCEqMul, toCEqMul_2]; rfl
omit [Algebra ℚ K] in
theorem matrixIdentity_491 {G : ℕ} (γ : submoduleAddSubmonoid G) (A : matrixSymplecticGroup G ℚ) : matrixInProof_23 K (castMatrixMatrix ℚ γ A) = castMatrixMatrix K γ (matrixInProof_23 K A) := by
  rw [castMatrixMatrix, matrixIdentity_79, matrixIdentity_79, matrixEqCastMatrix, matrixEqCastMatrix]; rfl
end span
theorem matrixIffSubmoduleMatrix {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ} :
    matrixInProof_12 Y ∈ submoduleMatrix_6 ℂ U ↔ Y ∈ submoduleMatrix_6 ℝ U := by
  simp only [submoduleMatrixIff]
  exact ⟨fun h l => h (l ∘ₗ reLm.restrictScalars ℚ), fun h l => h (l ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩

def lieInProof_8 {G : ℕ} (P : matrixSymplecticGroup G ℚ → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (c : ℚ) a, P a → P (c • a))
    (hb : ∀ a b, P a → P b → P (a * b - b * a)) : Lie G where
  carrier := {a | P a}
  zero_mem' := h0
  add_mem' := ha _ _
  smul_mem' := hs
  lie_mem' := hb _ _
theorem wMembership {G : ℕ} {𝔩 : Lie G} {a b : matrixSymplecticGroup G ℚ} (h : a ∈ 𝔩) (k : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem h k
theorem normalizerIffMul_2 {G : ℕ} {𝔩 : Lie G} {a : matrixSymplecticGroup G ℚ} : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 :=
  LieSubalgebra.mem_normalizer_iff _ _
def mulEqDiagonal {G : ℕ} (A : matrixSymplecticGroup G ℚ) (𝔪 : Lie G) : Lie G := lieInProof_8 (fun y => y ∈ 𝔪 ∧ A * y - y * A ∈ 𝔪) (by simp)
  (fun a b h k => ⟨add_mem h.1 k.1, by convert add_mem h.2 k.2 using 1; noncomm_ring⟩)
  (fun c a h => ⟨𝔪.smul_mem c h.1, by convert 𝔪.smul_mem c h.2 using 1; simp [smul_sub]⟩)
  fun a b h k => ⟨wMembership h.1 k.1, by convert add_mem (wMembership h.2 k.1) (wMembership h.1 k.2) using 1; noncomm_ring⟩
theorem yMemSubmoduleMatrix {K : Type} [Field K] [Algebra ℚ K] {G : ℕ} {A : matrixSymplecticGroup G ℚ} {𝔪 : Lie G} {Y : matrixSymplecticGroup G K}
    (h : Y ∈ submoduleMatrix_6 K 𝔪.toSubmodule) (k : matrixInProof_23 K A * Y - Y * matrixInProof_23 K A ∈ submoduleMatrix_6 K 𝔪.toSubmodule) : Y ∈ submoduleMatrix_6 K (mulEqDiagonal A 𝔪).toSubmodule :=
  submoduleMatrixIff.2 fun l => ⟨submoduleMatrixIff.1 h l, by
    have := submoduleMatrixIff.1 k l
    rwa [subIdentity_76, toCEqMul_2, toCEqMul] at this⟩
section
variable {R : Type} [CommRing R] {G : ℕ}
theorem addIdentity_267 (γ : submoduleAddSubmonoid G) (x y : matrixSymplecticGroup G R) : castMatrixMatrix R γ (x + y) = castMatrixMatrix R γ x + castMatrixMatrix R γ y := by
  simp only [castMatrixMatrix]; noncomm_ring
theorem subIdentityMulIdentityEq (γ : submoduleAddSubmonoid G) (c : R) (x : matrixSymplecticGroup G R) : castMatrixMatrix R γ (c • x) = c • castMatrixMatrix R γ x := by simp [castMatrixMatrix]
theorem valueEqZero_325 (γ : submoduleAddSubmonoid G) : castMatrixMatrix R γ (0 : matrixSymplecticGroup G R) = 0 := by simp [castMatrixMatrix]
theorem mulIdentity_264 (γ : submoduleAddSubmonoid G) (x y : matrixSymplecticGroup G R) :
    castMatrixMatrix R γ (x * y - y * x) = castMatrixMatrix R γ x * castMatrixMatrix R γ y - castMatrixMatrix R γ y * castMatrixMatrix R γ x := by rw [subIdentity_25, mulIdentity_98, mulIdentity_98]
theorem addGt_39 {x y : matrixSymplecticGroup G R} (h : SubringIsHomogeneousOneData x) (k : SubringIsHomogeneousOneData y) : SubringIsHomogeneousOneData (x + y) := by
  simp only [SubringIsHomogeneousOneData, transpose_add] at h k ⊢
  linear_combination (norm := noncomm_ring) h + k
theorem smulNeZeroImpMem (c : R) {x : matrixSymplecticGroup G R} (h : SubringIsHomogeneousOneData x) : SubringIsHomogeneousOneData (c • x) := by
  simp only [SubringIsHomogeneousOneData, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at h ⊢
  rw [h, smul_zero]
theorem filterUpwardsEventuallyGeAtTopGt : SubringIsHomogeneousOneData (0 : matrixSymplecticGroup G R) := by simp [SubringIsHomogeneousOneData]
end
def lieInProof_12 {G : ℕ} {ι : Type} (σ : ι → submoduleAddSubmonoid G) (𝔩 : Lie G) : Lie G := lieInProof_8 (fun A => ∀ i, castMatrixMatrix ℚ (σ i) A ∈ 𝔩)
  (fun i => by rw [valueEqZero_325]; exact zero_mem _) (fun a b h k i => by rw [addIdentity_267]; exact add_mem (h i) (k i))
  (fun c a h i => by rw [subIdentityMulIdentityEq]; exact 𝔩.smul_mem c (h i)) fun a b h k i => by rw [mulIdentity_264]; exact wMembership (h i) (k i)
theorem factorialMat {G : ℕ} {α : submoduleAddSubmonoid G} {𝔩 lieInProof_138 : Lie G} (h : ∀ A, A ∈ 𝔩 ↔ castMatrixMatrix ℚ α A ∈ lieInProof_138) : SiegelModularVarieties.numberFieldHeight (derivationInProof α.1) 𝔩 lieInProof_138 := fun A => by
  rw [h A, show (derivationInProof α.1)⁻¹ = castMatrix ℚ α⁻¹ from castMatrixIdentity_2 α]; rfl
theorem existsDerivation {G : ℕ} (α : submoduleAddSubmonoid G) (𝔩 : Lie G) : ∃ lieInProof_138, SiegelModularVarieties.numberFieldHeight (derivationInProof α.1) 𝔩 lieInProof_138 :=
  ⟨lieInProof_12 (fun _ : Unit => α⁻¹) 𝔩, factorialMat fun A => ⟨fun h _ => by rwa [xIdentity_18], fun h => by
    have := h (); rwa [xIdentity_18] at this⟩⟩
theorem integralBoundIff_5 {G : ℕ} {α : submoduleAddSubmonoid G} {𝔩 lieInProof_138 : Lie G} (h : SiegelModularVarieties.numberFieldHeight (derivationInProof α.1) 𝔩 lieInProof_138) (Y : matrixSymplecticGroup G ℂ) :
    Y ∈ OptimalSubvarieties.integralBound 𝔩 ↔ castMatrixMatrix ℂ α Y ∈ OptimalSubvarieties.integralBound lieInProof_138 :=
  (submoduleMatrixIff (U := 𝔩.toSubmodule)).trans (.trans (forall_congr' fun l => by rw [matrixMatrixIdentityEq_3]; exact iffDerivationCastMatrix h _)
    (submoduleMatrixIff (U := lieInProof_138.toSubmodule)).symm)

section par
variable (g r) (R : Type) [CommRing R]
def ddImpl (i : Fin (g + r)) : R := Fin.addCases (motive := fun _ => R) (fun _ => 0) (fun _ => 1) i
def atTopElim : matrixSymplecticGroup (g + r) R := diagonal (Sum.elim (ddImpl g r R) 0)
def pp : matrixSymplecticGroup (g + r) R := diagonal (Sum.elim 0 (ddImpl g r R))
theorem detIdentity_31 (i : Fin (g + r)) : ddImpl g r R i * ddImpl g r R i = ddImpl g r R i := by
  induction i using Fin.addCases <;> simp [ddImpl]
theorem mulIdentity_408 : atTopElim g r R * atTopElim g r R = atTopElim g r R := by
  rw [atTopElim, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [detIdentity_31]
theorem interIdentity : pp g r R * pp g r R = pp g r R := by
  rw [pp, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [detIdentity_31]
theorem mulEqZero_26 : pp g r R * atTopElim g r R = 0 := by
  rw [pp, atTopElim, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem mulEqZero_36 : atTopElim g r R * pp g r R = 0 := by
  rw [pp, atTopElim, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem diagonalTransposeOneApplyEq_2 : (atTopElim g r R)ᵀ = atTopElim g r R := diagonal_transpose _
theorem diagonalTransposeOneApplyEq : (pp g r R)ᵀ = pp g r R := diagonal_transpose _
theorem toRIdentity_9 : J (Fin (g + r)) R * atTopElim g r R = pp g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [atTopElim, pp, J, one_apply]
  split_ifs with h <;> simp [h]
theorem addIdentity_467 : J (Fin (g + r)) R * pp g r R = atTopElim g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [atTopElim, pp, J, one_apply]
  split_ifs with h <;> simp [h]
variable {g r R}
theorem lowIffInl {A : matrixSymplecticGroup (g + r) R} {c : R} :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ A * atTopElim g r R = c • atTopElim g r R := by
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · ext a (b | b)
    · induction b using Fin.addCases with
      | left b => by_cases e : a = .inl (Fin.castAdd r b) <;> simp [atTopElim, ddImpl, diagonal_apply, e]
      | right b =>
        have := congrFun (h b) a
        by_cases e : a = .inl (Fin.natAdd g b) <;> simpa [atTopElim, ddImpl, low, diagonal_apply, e] using this
    · by_cases e : a = .inr b <;> simp [atTopElim, diagonal_apply, e]
  · ext a
    have := congrFun (congrFun h a) (.inl (Fin.natAdd g j))
    by_cases e : a = .inl (Fin.natAdd g j) <;> simpa [atTopElim, ddImpl, low, diagonal_apply, e] using this
def ConeCondition (c : R) (A : matrixSymplecticGroup (g + r) R) : Prop := SubringIsHomogeneousOneData A ∧ A * atTopElim g r R = c • atTopElim g r R
theorem ConeCondition.p {c : R} {A : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) : pp g r R * A = -(c • pp g r R) := by
  have h1 := h.1
  have h2 := congrArg transpose h.2
  have h3 := addIdentity_467 g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, transpose_smul, diagonalTransposeOneApplyEq_2] at h2
  have h5 : J (Fin (g + r)) R * (c • pp g r R) = (c • atTopElim g r R) * J (Fin (g + r)) R := by
    rw [mul_smul_comm, smul_mul_assoc, h3]
  unfold SubringIsHomogeneousOneData at h1
  generalize c • pp g r R = P at *
  generalize c • atTopElim g r R = Q at *
  generalize J (Fin (g + r)) R = j at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * A + P) - j * h3 * A - j * h5 - j * atTopElim g r R * h1 + j * h2 * j
theorem ConeCondition.intermediateFieldGt {c d : R} {A B : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) (k : ConeCondition d B) : ConeCondition (c - d) (A - B) :=
  ⟨transposeSubLinearCombination h.1 k.1, by rw [sub_mul, h.2, k.2, sub_smul]⟩
theorem ConeCondition.add {c d : R} {A B : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) (k : ConeCondition d B) : ConeCondition (c + d) (A + B) :=
  ⟨addGt_39 h.1 k.1, by rw [add_mul, h.2, k.2, add_smul]⟩
theorem ConeCondition.smul {c : R} {A : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) (d : R) : ConeCondition (d * c) (d • A) :=
  ⟨smulNeZeroImpMem d h.1, by rw [smul_mul_assoc, h.2, smul_smul]⟩
theorem ConeCondition.colIdentity {c d : R} {A B : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) (k : ConeCondition d B) : ConeCondition 0 (A * B - B * A) :=
  ⟨transposeSubTransposeMul h.1 k.1, by
    rw [sub_mul, mul_assoc, mul_assoc, h.2, k.2, mul_smul_comm, mul_smul_comm, h.2, k.2, smul_comm, sub_self, zero_smul]⟩
theorem coneCondition_4 : ConeCondition (0 : R) (0 : matrixSymplecticGroup (g + r) R) := ⟨filterUpwardsEventuallyGeAtTopGt, by simp⟩
theorem diagonalMapMapZeroEq_2 {S : Type} [CommRing S] (f : R →+* S) : (atTopElim g r R).map f = atTopElim g r S := by
  rw [atTopElim, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · induction i using Fin.addCases <;> simp [ddImpl]
  · simp
theorem idealBound_4 {S : Type} [CommRing S] (f : R →+* S) : (pp g r R).map f = pp g r S := by
  rw [pp, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · simp
  · induction i using Fin.addCases <;> simp [ddImpl]
theorem baseVarIffMul {γ : submoduleAddSubmonoid (g + r)} : baseVarInProof γ ↔ γ.1 * atTopElim g r ℤ = atTopElim g r ℤ := by
  have := lowIffInl (A := γ.1) (c := 1)
  simp only [one_smul] at this
  exact this
theorem castMatrixIdentity_4 {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) : castMatrix R γ * atTopElim g r R = atTopElim g r R := by
  have := congrArg (fun M : matrixSymplecticGroup (g + r) ℤ => M.map (Int.castRingHom R)) (baseVarIffMul.1 h)
  simp only [Matrix.map_mul, diagonalMapMapZeroEq_2] at this
  exact this
theorem baseVarInProof_5 {γ δ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) (k : baseVarInProof δ) : baseVarInProof (γ * δ) :=
  baseVarIffMul.2 (by rw [Submonoid.coe_mul, mul_assoc, baseVarIffMul.1 k, baseVarIffMul.1 h])
theorem baseVarInProof_3 {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) : baseVarInProof γ⁻¹ :=
  baseVarIffMul.2 (by linear_combination (norm := noncomm_ring) mulEqOne_33 γ * atTopElim g r ℤ - (γ⁻¹).1 * baseVarIffMul.1 h)
theorem baseVarInProof_6 : baseVarInProof (1 : submoduleAddSubmonoid (g + r)) := baseVarIffMul.2 (one_mul _)
theorem castMatrixIdentity_6 {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) : pp g r R * castMatrix R γ = pp g r R := by
  have h1 := castMatrixEqMatrix (R := R) γ
  have h2 := congrArg transpose (castMatrixIdentity_4 (R := R) h)
  have h3 := addIdentity_467 g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, diagonalTransposeOneApplyEq_2] at h2
  generalize J (Fin (g + r)) R = j at *
  generalize castMatrix R γ = a at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * a - pp g r R) - j * h3 * (a - 1) - j * atTopElim g r R * h1
    + j * h2 * j * a
theorem ConeCondition.AdImpl {c : R} {A : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) : ConeCondition c (castMatrixMatrix R γ A) :=
  ⟨transposeTransposeMul _ _ h.1, by rw [castMatrixMatrix, mul_assoc, castMatrixIdentity_4 (baseVarInProof_3 k), mul_assoc, h.2, mul_smul_comm, castMatrixIdentity_4 k]⟩
theorem coeffMembershipIdentity_3 (A B : matrixSymplecticGroup (g + r) R) : coeffMembership (A - B) = coeffMembership A - coeffMembership B := rfl
theorem coeffMembershipIdentity_11 (A B : matrixSymplecticGroup (g + r) R) : coeffMembership (A + B) = coeffMembership A + coeffMembership B := rfl
theorem coeffMembershipIdentity_10 (c : R) (A : matrixSymplecticGroup (g + r) R) : coeffMembership (c • A) = c • coeffMembership A := rfl
theorem coeffMembershipEqOne : coeffMembership (1 : matrixSymplecticGroup (g + r) R) = 1 :=
  submatrix_one _ (Function.Injective.sumMap (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _))
theorem coeffMembershipIdentity_7 {A B X Y : matrixSymplecticGroup (g + r) R} (h : A * atTopElim g r R = atTopElim g r R * X) (k : pp g r R * B = Y * pp g r R) :
    coeffMembership (A * B) = coeffMembership A * coeffMembership B := by
  ext a b
  have h1 : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (congrFun h (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)) (.inl (Fin.natAdd g j))
    rcases a with a | a <;> simpa [atTopElim, ddImpl] using this
  have h2 : ∀ j, B (.inr (Fin.natAdd g j)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b) = 0 := fun j => by
    have := congrFun (congrFun k (.inr (Fin.natAdd g j))) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b)
    rcases b with b | b <;> simpa [pp, ddImpl] using this
  simp [coeffMembership, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2]
theorem coeffMembershipIdentity_4 {c d : R} {A B : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) (k : ConeCondition d B) : coeffMembership (A * B) = coeffMembership A * coeffMembership B :=
  coeffMembershipIdentity_7 (X := c • 1) (Y := -(d • 1)) (by simp [h.2]) (by simp [k.p])
theorem aEqAdd_5 {c : R} {A : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) (k : coeffMembership A = 0) :
    A = A * pp g r R + atTopElim g r R * A - atTopElim g r R * A * pp g r R := by
  have e : (1 - pp g r R - atTopElim g r R) * A * (1 - pp g r R - atTopElim g r R) = 0 := by
    rw [pp, atTopElim, ← diagonal_one, diagonal_sub, diagonal_sub]
    ext (a | a) (b | b) <;> induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [ddImpl]
    exacts [congrFun (congrFun k (.inl _)) (.inl _), congrFun (congrFun k (.inl _)) (.inr _),
      congrFun (congrFun k (.inr _)) (.inl _), congrFun (congrFun k (.inr _)) (.inr _)]
  have a1 : atTopElim g r R * (A * atTopElim g r R) = A * atTopElim g r R := by rw [h.2, mul_smul_comm, mulIdentity_408]
  have a2 : pp g r R * (A * atTopElim g r R) = 0 := by rw [h.2, mul_smul_comm, mulEqZero_26, smul_zero]
  have a3 : pp g r R * A * pp g r R = pp g r R * A := by rw [h.p, neg_mul, smul_mul_assoc, interIdentity]
  linear_combination (norm := noncomm_ring) e - a1 - a2 - a3
theorem coeffMembershipIdentity_8 {c : R} {A : matrixSymplecticGroup (g + r) R} (h : ConeCondition c A) {γ : submoduleAddSubmonoid (g + r)} (k : baseVarInProof γ) {γ₀ : submoduleAddSubmonoid g} (e : γ₀.1 = coeffMembership γ.1) :
    coeffMembership (castMatrixMatrix R γ A) = castMatrixMatrix R γ₀ (coeffMembership A) := by
  have e1 : castMatrix R γ₀ = coeffMembership (castMatrix R γ) := by rw [castMatrix, e]; rfl
  have h1 : coeffMembership (castMatrixMatrix R γ A * castMatrix R γ) = coeffMembership (castMatrixMatrix R γ A) * castMatrix R γ₀ :=
    e1 ▸ coeffMembershipIdentity_7 (X := c • 1) (Y := 1) (by simp [(h.AdImpl k).2]) (by simp [castMatrixIdentity_6 k])
  have h2 : coeffMembership (castMatrix R γ * A) = castMatrix R γ₀ * coeffMembership A :=
    e1 ▸ coeffMembershipIdentity_7 (X := 1) (Y := -(c • 1)) (by simp [castMatrixIdentity_4 k]) (by simp [h.p])
  have h3 : castMatrixMatrix R γ A * castMatrix R γ = castMatrix R γ * A := by rw [castMatrixMatrix, mul_assoc, castMatrixEqOne_2, mul_one]
  rw [h3, h2] at h1
  generalize coeffMembership (castMatrixMatrix R γ A) = X at *
  rw [castMatrixMatrix, h1, mul_assoc, castMatrixEqOne_4, mul_one]
end par
theorem aevalIff_7 {A : matrixSymplecticGroup (g + r) ℚ} : LowLieCondition A ↔ ∃ c, ConeCondition c A := by simp only [LowLieCondition, ConeCondition, lowIffInl, exists_and_left]

end OptimalSubvarieties.ThetaGaloisOrbits.G
