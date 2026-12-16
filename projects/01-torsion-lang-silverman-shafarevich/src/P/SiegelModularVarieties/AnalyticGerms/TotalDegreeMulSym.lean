import P.SiegelModularVarieties.AnalyticGerms.OnePosMvPolynomial
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.C
open SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition SiegelModularVarieties.CountImpl SiegelModularVarieties.CountImpl.IsAlgebraicSubringCondition Matrix MvPolynomial Filter Topology
variable {g : ℕ}

def matrixInProof_16 (n : ℕ) (A : submoduleInProof_9 g → Matrix (countInProof g) (countInProof g) ℂ) : Prop :=
  ∀ i j, ∃ P : MvPolynomial (matrixInProof_34 g) ℂ, P.totalDegree ≤ n ∧ ∀ z, A z i j = eval z P

theorem matrixInProof_16.coeffEqSupport (n : ℕ) (A : Matrix (countInProof g) (countInProof g) ℂ) : matrixInProof_16 n fun _ : submoduleInProof_9 g => A := fun i j => ⟨C (A i j), by simp, by simp⟩

theorem matrixInProof_16.intermediateFieldGt {n : ℕ} {A B : submoduleInProof_9 g → Matrix (countInProof g) (countInProof g) ℂ} (h : matrixInProof_16 n A) (h' : matrixInProof_16 n B) : matrixInProof_16 n fun z => A z - B z :=
  fun i j => by
    obtain ⟨P, a, b⟩ := h i j
    obtain ⟨Q, c, d⟩ := h' i j
    exact ⟨P - Q, (totalDegree_sub _ _).trans (max_le a c), fun z => by simp [b, d]⟩

theorem matrixInProof_16.mul {n m : ℕ} {A B : submoduleInProof_9 g → Matrix (countInProof g) (countInProof g) ℂ} (h : matrixInProof_16 n A) (h' : matrixInProof_16 m B) :
    matrixInProof_16 (n + m) fun z => A z * B z := fun i j => by
  choose P a b using h i
  choose Q c d using fun k => h' k j
  exact ⟨∑ k, P k * Q k, totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (add_le_add (a k) (c k)),
    fun z => by simp [Matrix.mul_apply, b, d]⟩

theorem matrixGt_77 : matrixInProof_16 1 fun z : submoduleInProof_9 g => matrixInProof_45 (sym z) := by
  rintro (i | i) (j | j)
  exacts [⟨C ((1 : Pt g) i j), by simp, by simp [matrixInProof_45]⟩, ⟨-X (comapDistinct i j), by simp, by simp [matrixInProof_45, symEqComapDistinct]⟩,
    ⟨0, by simp, by simp [matrixInProof_45]⟩, ⟨0, by simp, by simp [matrixInProof_45]⟩]

theorem matrixInProof_16.aevalIdentity_8 {A Y B : submoduleInProof_9 g → Matrix (countInProof g) (countInProof g) ℂ} (h1 : matrixInProof_16 1 A) (h2 : matrixInProof_16 2 Y) (h3 : matrixInProof_16 1 B) (k : countInProof g × countInProof g) :
    ∃ c : countInProof_3 g → MvPolynomial (matrixInProof_34 g) ℂ, (∀ e, (c e).totalDegree ≤ 4) ∧
      ∀ d z, (A z * matrixInProof_174 d (Y z) * B z) k.1 k.2 = ∑ e, d e * eval z (c e) := by
  choose P a b using h1
  choose Q c d using h2
  choose R e f using h3
  refine ⟨fun u => P k.1 u.1.1 * Q u.2.1 u.2.2 * R u.1.2 k.2, fun u => (totalDegree_mul _ _).trans (add_le_add
    ((totalDegree_mul _ _).trans (add_le_add (a _ _) (c _ _))) (e _ _)), fun w z => ?_⟩
  have : ∀ i j, matrixInProof_174 w (Y z) i j = ∑ q : countInProof g × countInProof g, w ((i, j), q) * Y z q.1 q.2 := fun _ _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [Matrix.mul_apply, this, Finset.mul_sum, Finset.sum_mul, map_mul, ← b, ← d, ← f]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mvPolynomialIffMatrix : ∃ c : countInProof_3 g ⊕ countInProof_3 g ⊕ countInProof_3 g → countInProof_3 g → MvPolynomial (matrixInProof_34 g) ℂ, (∀ l e, (c l e).totalDegree ≤ 4) ∧
    ∀ d z, (∀ l, ∑ e, d e * eval z (c l e) = 0) ↔ intermediateFieldAlgebraicClosure (matrixInProof_174 d) (matrixInProof_45 (sym z)) := by
  have a1 := matrixGt_77 (g := g)
  have a2 := (matrixInProof_16.coeffEqSupport 1 1).intermediateFieldGt a1
  choose intermediateFieldFrame d0 h0 using fun k : countInProof_3 g => a1.aevalIdentity_8 ((matrixInProof_16.coeffEqSupport 2 (single k.1.1 k.1.2 1)).intermediateFieldGt
    ((a1.mul (matrixInProof_16.coeffEqSupport 0 (single k.1.1 k.1.2 1))).mul a2)) a2 k.2
  choose R1Impl d1 h1 using fun k : countInProof_3 g => a1.aevalIdentity_8 ((a2.mul (matrixInProof_16.coeffEqSupport 0 (single k.1.1 k.1.2 1))).mul a1) (matrixInProof_16.coeffEqSupport 1 1) k.2
  choose R2Impl d2 h2 using fun k : countInProof_3 g => (matrixInProof_16.coeffEqSupport 1 1).aevalIdentity_8 ((a2.mul (matrixInProof_16.coeffEqSupport 0 (single k.1.1 k.1.2 1))).mul a1) a2 k.2
  refine ⟨Sum.elim intermediateFieldFrame (Sum.elim R1Impl R2Impl), by rintro (l | l | l); exacts [d0 l, d1 l, d2 l], fun d z => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, ← h0, ← h1, ← h2, Matrix.mul_one, Matrix.one_mul]
  rw [mulIff_4 _ _ (matrixIdentity_532 _ _)]
  generalize matrixInProof_45 (sym z) = U
  refine ⟨fun h => locInProof_5 _ (fun Y Y' a b => ?_) (fun a Y b => ?_) (by simp) fun q =>
    ⟨Matrix.ext fun i j => h.1 (q, i, j), Matrix.ext fun i j => h.2.1 (q, i, j), Matrix.ext fun i j => h.2.2 (q, i, j)⟩,
    fun h => ⟨fun k => congrFun₂ (h _).1 _ _, fun k => congrFun₂ (h _).2.1 _ _, fun k => congrFun₂ (h _).2.2 _ _⟩⟩
  · rw [show Y + Y' - U * (Y + Y') * (1 - U) = (Y - U * Y * (1 - U)) + (Y' - U * Y' * (1 - U)) by noncomm_ring]
    simp only [map_add, mul_add, add_mul, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, add_zero, and_self]
  · simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, b.1, b.2.1, b.2.2, smul_zero, and_self]

end SiegelOptimalBounds.C
