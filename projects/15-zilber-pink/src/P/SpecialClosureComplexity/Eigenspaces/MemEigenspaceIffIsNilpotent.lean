import P.SpecialClosureComplexity.Eigenspaces.GeneralPosition
import P.SpecialClosureComplexity.Eigenspaces.IsNilpotentNegMemIff
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A.K
open Matrix PureShimura.L Module Polynomial
open PureShimura.SpecialClosureComplexity (adjoinFiniteDimensional wt rangeIdentity_2 inlEqMvPolynomial IsComplToBilinCondition isMaximalIffAlgebraMap)
open Algebra (adjoin)
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {A M N : FlipCondition n K} {ψ : K → K} {V W I : adjoinFiniteDimensional n K} {a b c s h u v w x y z : MatrixMvPolynomialCondition n K}
  {μ : K} {p q r : ℤ → Prop}

def castInProof_2 (A M : FlipCondition n K) (ψ : K → K) : Prop := ∀ μ v, A *ᵥ v = μ • v → M *ᵥ v = ψ μ • v
def matrixInProof_16 (A : FlipCondition n K) : Prop := ∀ W : adjoinFiniteDimensional n K, (∀ (μ : K) v, A *ᵥ v = μ • v → v ∈ W) → ∀ v, v ∈ W
theorem polynomialIdentity_3 (A : FlipCondition n K) (f : K[X]) : castInProof_2 A (aeval A f) fun μ => f.eval μ := fun μ v e => by
  have : ∀ k : ℕ, A ^ k *ᵥ v = μ ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  simp only [aeval_eq_sum_range, eval_eq_sum_range, sum_mulVec, smul_mulVec, this, Finset.sum_smul, mul_smul]
theorem specIffRange : μ ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem existsAdjoinCast (A : FlipCondition n K) (ψ : K → K) : ∃ M ∈ adjoin K {A}, castInProof_2 A M ψ := by
  classical
  refine ⟨_, aeval_mem_adjoin_singleton K A (p := Lagrange.interpolate A.finite_spectrum.toFinset id ψ), fun μ v e => ?_⟩
  obtain rfl | d := eq_or_ne v 0
  · simp
  exact (polynomialIdentity_3 A _ μ v e).trans (congrArg (· • v) (Lagrange.eval_interpolate_at_node ψ (Set.injOn_id _)
    ((Set.Finite.mem_toFinset _).2 (specIffRange.2 ⟨v, d, e⟩))))
theorem existsCast (m : M ∈ adjoin K {A}) : ∃ ψ, castInProof_2 A M ψ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, rfl⟩ := m
  exact ⟨_, polynomialIdentity_3 A f⟩
theorem matrixInProof_16.ext (d : matrixInProof_16 A) (e : ∀ (μ : K) v, A *ᵥ v = μ • v → M *ᵥ v = N *ᵥ v) : M = N :=
  ext_iff_mulVec.2 (d (LinearMap.eqLocus M.mulVecLin N.mulVecLin) e)
theorem matrixInProof_16.subringLinearMap (d : matrixInProof_16 A) (m : M ∈ adjoin K {A}) : matrixInProof_16 M := fun W e => (existsCast m).elim fun _ k => d W fun μ v f => e _ v (k μ v f)
theorem matrixInProof_16.zModIff (d : matrixInProof_16 A) (e : castInProof_2 A M ψ) : M ∈ adjoin K {A} := by
  obtain ⟨N, m, f⟩ := existsAdjoinCast A ψ
  rwa [d.ext fun μ v k => (e μ v k).trans (f μ v k).symm]
theorem adjoinLeSubmodule (m : M ∈ adjoin K {A}) (e : ∀ v ∈ W, A *ᵥ v ∈ W) : ∀ v ∈ W, M *ᵥ v ∈ W := by
  induction m using Algebra.adjoin_induction with
  | mem x k => rwa [show x = A from k]
  | algebraMap t => exact fun v k => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem t k
  | add _ _ _ _ f g => exact fun v k => by rw [add_mulVec]; exact add_mem (f v k) (g v k)
  | mul _ _ _ _ f g => exact fun v k => by rw [← mulVec_mulVec]; exact f _ (g v k)
theorem nMemAdjoin (m : M ∈ adjoin K {A}) (k : N ∈ adjoin K {M}) : N ∈ adjoin K {A} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 m) k
theorem matrixInProof_16.fderivIdentity (d : matrixInProof_16 A) (μ : K) : ∃ M ∈ adjoin K {A}, ∀ v, M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v := by
  obtain ⟨M, m, f⟩ := existsAdjoinCast A fun t => (t - μ)⁻¹
  refine ⟨M, m, d (LinearMap.eqLocus (M.mulVecLin ∘ₗ (A - μ • 1).mulVecLin ∘ₗ (A - μ • 1).mulVecLin) (A - μ • 1).mulVecLin)
    fun t v e => show M *ᵥ (A - μ • 1) *ᵥ (A - μ • 1) *ᵥ v = (A - μ • 1) *ᵥ v from ?_⟩
  have : (A - μ • 1) *ᵥ v = (t - μ) • v := by rw [sub_mulVec, smul_mulVec, one_mulVec, e, sub_smul]
  simp only [this, mulVec_smul, f t v e, smul_smul]
  rw [mul_self_mul_inv]
theorem matrixInProof_16.oneLtLog (d : matrixInProof_16 A) : ∃ M ∈ adjoin K {A}, ∀ v, A *ᵥ (v - M *ᵥ A *ᵥ v) = 0 ∧ M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := by
  obtain ⟨M, m, f⟩ := d.fderivIdentity 0
  have c : ∀ v, M *ᵥ A *ᵥ v = A *ᵥ M *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (.refl A)).eq]
  simp only [zero_smul, sub_zero] at f
  exact ⟨M, m, fun v => ⟨by rw [mulVec_sub, ← c, f, sub_self], c v⟩⟩
theorem matrixInProof_16.linearIndependentMemSubmodule (d : matrixInProof_16 A) : ∃ (m : ℕ) (e : Basis (Fin m) K (MatrixMvPolynomialCondition n K)) (t : Fin m → K), ∀ i, A *ᵥ e i = t i • e i := by
  have k : ⊤ ≤ Submodule.span K {v | ∃ μ : K, A *ᵥ v = μ • v} := fun v _ => d _ (fun μ v e => Submodule.subset_span (by exact ⟨μ, e⟩)) v
  have := FiniteDimensional.fintypeBasisIndex (Basis.ofSpan k)
  choose t ht using fun i => Basis.ofSpan_subset k ⟨(Fintype.equivFin _).symm i, rfl⟩
  exact ⟨_, (Basis.ofSpan k).reindex (Fintype.equivFin _), t, fun i => by rw [Basis.reindex_apply]; exact ht i⟩
theorem traceEqSum_4 {m : ℕ} (e : Basis (Fin m) K (MatrixMvPolynomialCondition n K)) {t : Fin m → K} (k : ∀ i, A *ᵥ e i = t i • e i) : A.trace = ∑ i, t i := by
  rw [← trace_toLin'_eq, LinearMap.trace_eq_matrix_trace K e]
  exact Finset.sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, k]
theorem isNilpotentIffCharpoly : IsNilpotent A ↔ A.charpoly = X ^ n :=
  ⟨fun k => by simpa [sub_eq_zero] using (isNilpotent_charpoly_sub_pow_of_isNilpotent k).eq_zero,
    fun k => ⟨n, by simpa [k] using A.aeval_self_charpoly⟩⟩
section
variable [IsAlgClosed K]
theorem nIdentity_9 (k : End.IsSemisimple (toLinAlgEquiv' A)) : matrixInProof_16 A := fun W e _ =>
  (k.iSup_eigenspace_eq_top.ge.trans (iSup_le fun μ v f => e μ v (End.mem_eigenspace_iff.1 f))) trivial
theorem matrixInProof_204 (k : (minpoly K A).Separable) : matrixInProof_16 A := nIdentity_9 (End.isSemisimple_of_squarefree_aeval_eq_zero k.squarefree (by
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]))
theorem vDistinct (e : ∀ v ∈ W, A *ᵥ v ∈ W) (m : w ∈ W) (d : w ≠ 0) : ∃ v ∈ W, v ≠ 0 ∧ ∃ μ : K, A *ᵥ v = μ • v := by
  have : Nontrivial W := ⟨⟨⟨w, m⟩, 0, fun k => d (congrArg Subtype.val k)⟩⟩
  obtain ⟨μ, k⟩ := End.exists_eigenvalue (A.mulVecLin.restrict e)
  obtain ⟨v, f⟩ := k.exists_hasEigenvector
  exact ⟨v, v.2, fun z => f.2 (Subtype.ext z), μ, congrArg Subtype.val f.apply_eq_smul⟩
end

variable (L) in
def evalFinrankIdentity : MatrixMvPolynomialCondition n K →ₗ[K] MatrixMvPolynomialCondition n K →ₗ[K] MatrixMvPolynomialCondition n K := LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y) (fun x y z => by rw [addIdentity_2, add_mulVec])
  (fun c x y => by rw [matrixMapSmulEq, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
variable (L) in
def subalgebraInProof_15 : MatrixMvPolynomialCondition n K →ₗ[K] MatrixMvPolynomialCondition n K →ₗ[K] K := LinearMap.mk₂ K (fun x y => x ⬝ᵥ isKillingDistinct L K *ᵥ y) (fun _ _ _ => add_dotProduct _ _ _)
  (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => by rw [mulVec_add, dotProduct_add]) fun _ _ _ => by rw [mulVec_smul, dotProduct_smul]
theorem mulIdentityNegZeroEq (x y : MatrixMvPolynomialCondition n K) : subalgebraInProof_15 L x y = subalgebraInProof_15 L y x := traceIdentityTraceMulCommEq x y
theorem mulIdentity_83 (x u v : MatrixMvPolynomialCondition n K) : subalgebraInProof_15 L (ad L K x *ᵥ u) v = -subalgebraInProof_15 L u (ad L K x *ᵥ v) := vecMulTransposeDotProductMulVecEq x u v
theorem valueEqZero_82 (e : ad L K x *ᵥ y = 0) : ad L K y *ᵥ x = 0 := by rw [mulVecDotProductEq, e, neg_zero]
theorem commuteInProof_25 (e : ad L K x *ᵥ y = 0) : Commute (ad L K x) (ad L K y) := sub_eq_zero.1 (by rw [← mulIdentity_3, e, valueEqZero])
theorem valueEqZero_214 (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K y)) : subalgebraInProof_15 L x y = 0 :=
  (traceIdentity x y).trans (isNilpotent_trace_of_isNilpotent ((commuteInProof_25 e).isNilpotent_mul_left k)).eq_zero
variable (L h p) in
def subgroupInProof_4 : adjoinFiniteDimensional n K := ⨆ i, ⨆ _ : p i, wt L h i
theorem vMemSubgroup_2 {i : ℤ} (k : p i) (e : ad L K h *ᵥ v = (i : K) • v) : v ∈ subgroupInProof_4 L h p :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem k (End.mem_eigenspace_iff.2 e))
theorem vMemW (W : adjoinFiniteDimensional n K) (e : ∀ i, p i → ∀ v, ad L K h *ᵥ v = (i : K) • v → v ∈ W) (m : v ∈ subgroupInProof_4 L h p) : v ∈ W :=
  (show subgroupInProof_4 L h p ≤ W from iSup_le fun i => iSup_le fun k v f => e i k v (End.mem_eigenspace_iff.1 f)) m
theorem vMemSubgroup_3 (e : ∀ i, p i → q i) (m : v ∈ subgroupInProof_4 L h p) : v ∈ subgroupInProof_4 L h q := vMemW (subgroupInProof_4 L h q) (fun i k _ f => vMemSubgroup_2 (e i k) f) m
theorem rangeIdentityIffSubgroup : v ∈ rangeIdentity_2 L h ↔ v ∈ subgroupInProof_4 L h fun _ => True := by
  rw [show rangeIdentity_2 L h = subgroupInProof_4 L h fun _ => True from iSup_congr fun i => (iSup_pos (f := fun _ : True => wt L h i) trivial).symm]
theorem subgroupGtTrue (f : rangeIdentity_2 L h = ⊤) (v : MatrixMvPolynomialCondition n K) : v ∈ subgroupInProof_4 L h fun _ => True := rangeIdentityIffSubgroup.1 (by rw [f]; trivial)
theorem endMemEigenspaceIffEq {k : ℤ} (e : ∀ i, p i → i = k) (m : v ∈ subgroupInProof_4 L h p) : ad L K h *ᵥ v = (k : K) • v :=
  End.mem_eigenspace_iff.1 (vMemW (wt L h k) (fun i t _ f => End.mem_eigenspace_iff.2 (by rw [← e i t]; exact f)) m)
theorem valueEqZero_461 (e : ∀ i, p i → i = 0) (m : v ∈ subgroupInProof_4 L h p) : ad L K h *ᵥ v = 0 := by simpa using endMemEigenspaceIffEq e m
theorem vMemSubgroup (k : p 0) (e : ad L K h *ᵥ v = 0) : v ∈ subgroupInProof_4 L h p := vMemSubgroup_2 k (by simpa using e)
theorem wMembership_27 {T : Type} [AddCommGroup T] [Module K T] (β : MatrixMvPolynomialCondition n K →ₗ[K] MatrixMvPolynomialCondition n K →ₗ[K] T) (W : Submodule K T) (e : ∀ i j x y, p i → q j →
    ad L K h *ᵥ x = (i : K) • x → ad L K h *ᵥ y = (j : K) • y → β x y ∈ W) (m : x ∈ subgroupInProof_4 L h p) (m' : y ∈ subgroupInProof_4 L h q) : β x y ∈ W :=
  vMemW (W.comap (β.flip y)) (fun i k x f => vMemW (W.comap (β x)) (fun j t y g => e i j x y k t f g) m') m
theorem subgroupMembership_7 (e : ∀ i j, p i → q j → r (i + j)) (m : x ∈ subgroupInProof_4 L h p) (m' : y ∈ subgroupInProof_4 L h q) : ad L K x *ᵥ y ∈ subgroupInProof_4 L h r :=
  wMembership_27 (evalFinrankIdentity L) _ (fun i j x y k t f g => vMemSubgroup_2 (e i j k t) (show ad L K h *ᵥ ad L K x *ᵥ y = _ • ad L K x *ᵥ y by
    rw [arithmeticEqMvPolynomial, f, g, matrixMapSmulEq, smul_mulVec, mulVec_smul, Int.cast_add, add_smul])) m m'
variable [CharZero K]
theorem valueEqZero_695 (e : ∀ i j, p i → q j → i + j ≠ 0) (m : x ∈ subgroupInProof_4 L h p) (m' : y ∈ subgroupInProof_4 L h q) : subalgebraInProof_15 L x y = 0 :=
  wMembership_27 (subalgebraInProof_15 L) ⊥ (fun i j x y k t f g => mul_left_cancel₀ (Int.cast_ne_zero.2 (e i j k t)) (by
    have := mulIdentity_83 (L := L) h x y
    rw [f, g, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
    push_cast; linear_combination this)) m m'
variable (L h p) in
theorem continuousLinearMapProj : ∃ M ∈ adjoin K {ad L K h}, ∀ q, ∀ v ∈ subgroupInProof_4 L h q,
    M *ᵥ v ∈ subgroupInProof_4 L h (fun i => q i ∧ p i) ∧ v - M *ᵥ v ∈ subgroupInProof_4 L h fun i => q i ∧ ¬ p i := by
  classical
  obtain ⟨M, m, f⟩ := existsAdjoinCast (ad L K h) fun μ => if ∃ i : ℤ, p i ∧ μ = i then 1 else 0
  refine ⟨M, m, fun q v => vMemW ((subgroupInProof_4 L h fun i => q i ∧ p i).comap M.mulVecLin ⊓ (subgroupInProof_4 L h fun i => q i ∧ ¬ p i).comap
    (.id - M.mulVecLin)) fun i k v e => ?_⟩
  simp only [Submodule.mem_inf, Submodule.mem_comap, mulVecLin_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [f _ v e]
  by_cases t : p i
  · simp only [if_pos (⟨i, t, rfl⟩ : ∃ j : ℤ, p j ∧ (i : K) = j), one_smul, sub_self]
    exact ⟨vMemSubgroup_2 ⟨k, t⟩ e, zero_mem _⟩
  · simp only [if_neg fun (⟨j, g, g'⟩ : ∃ j : ℤ, p j ∧ (i : K) = j) => t (Int.cast_injective g' ▸ g), zero_smul, sub_zero]
    exact ⟨zero_mem _, vMemSubgroup_2 ⟨k, t⟩ e⟩
theorem matrixInProof_78 (f : rangeIdentity_2 L h = ⊤) (nd : ∀ x ∈ V, (∀ y ∈ V, subalgebraInProof_15 L x y = 0) → x = 0) (e : ∀ v ∈ V, ad L K h *ᵥ v ∈ V) (m : z ∈ V)
    (k : ∀ y ∈ V, y ∈ subgroupInProof_4 L h (fun i => ¬ p (-i)) → subalgebraInProof_15 L z y = 0) : z ∈ subgroupInProof_4 L h p := by
  obtain ⟨M, m1, prodEqMul⟩ := continuousLinearMapProj L h p
  obtain ⟨N, n1, n2Impl⟩ := continuousLinearMapProj L h fun i => ¬ p (-i)
  obtain ⟨z1Impl, z2Impl⟩ := prodEqMul _ z (subgroupGtTrue f z)
  rw [sub_eq_zero.1 (nd _ (sub_mem m (adjoinLeSubmodule m1 e z m)) fun y t => ?_)]
  · exact vMemSubgroup_3 (fun _ => And.right) z1Impl
  obtain ⟨y1Impl, y2⟩ := n2Impl _ y (subgroupGtTrue f y)
  rw [← sub_add_cancel y (N *ᵥ y), map_add, valueEqZero_695 (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) z2Impl y2,
    map_sub, LinearMap.sub_apply, k _ (adjoinLeSubmodule n1 e y t) (vMemSubgroup_3 (fun _ => And.right) y1Impl),
    valueEqZero_695 (fun i j g g' o => g'.2 (by rw [neg_eq_of_add_eq_zero_left o]; exact g.2)) z1Impl y1Impl, sub_self, add_zero]
theorem eigenspaceEqBot {P : Type} [AddCommGroup P] [Module K P] [FiniteDimensional K P] (T : End K P) :
    ∃ k : ℕ, ∀ i : ℤ, k ≤ i.natAbs → T.eigenspace i = ⊥ := by
  obtain ⟨k, e⟩ := ((T.finite_hasEigenvalue.preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  exact ⟨k + 1, fun i t => by_contra fun g => by have := e ⟨i, End.hasEigenvalue_iff.2 g, rfl⟩; omega⟩
variable (L x y) in
def AtTopCondition : Prop := ∀ (m : ℕ) (ρ : MatrixMvPolynomialCondition n K →ₗ[K] FlipCondition m K), (∀ u v, ρ (Lie.colIdentity L K u v) = ρ u * ρ v - ρ v * ρ u) →
  (ρ x).charpoly = (ρ y).charpoly
omit [CharZero K] in
theorem AtTopCondition.trans (e : AtTopCondition L x y) (f : AtTopCondition L y z) : AtTopCondition L x z := fun m ρ k => (e m ρ k).trans (f m ρ k)
omit [CharZero K] in
theorem AtTopCondition.symm (e : AtTopCondition L x y) : AtTopCondition L y x := fun m ρ k => (e m ρ k).symm
omit [CharZero K] in
theorem AtTopCondition.ad (e : AtTopCondition L x y) : (ad L K x).charpoly = (ad L K y).charpoly := e n (matrixInProof_14 L K) mulIdentity_3
theorem submoduleInProof_312 (m : x ∈ subgroupInProof_4 L h (0 ≤ ·)) (m' : y - x ∈ subgroupInProof_4 L h (· > 0)) : AtTopCondition L y x := fun k ρ e => by
  obtain ⟨G, g1, g2, l, continuousLinearMapInProof⟩ : ∃ G : ℤ → Submodule K (FlipCondition k K), (∀ (i j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ G i) ∧
      (∀ i (W : Submodule K (FlipCondition k K)), (∀ (j : ℤ) X, i ≤ j → ρ h * X - X * ρ h = (j : K) • X → X ∈ W) → ∀ ⦃X⦄, X ∈ G i → X ∈ W) ∧
      ∃ l : ℕ, G l ≤ ⊥ := ⟨fun i => ⨆ j, ⨆ _ : i ≤ j, End.eigenspace (LinearMap.mulLeft K (ρ h) - LinearMap.mulRight K (ρ h)) j,
    fun i j X t f => Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem t (End.mem_eigenspace_iff.2 f)),
    fun i W t => SetLike.le_def.1 (iSup_le fun j => iSup_le fun f X g => t j X f (End.mem_eigenspace_iff.1 g)),
    (eigenspaceEqBot _).imp fun l t => iSup₂_le fun j f => (t j (by omega)).le⟩
  have subgroupInProof_2 : ∀ i j, ∀ X ∈ G i, ∀ Y ∈ G j, X * Y ∈ G (i + j) := fun i j X f Y g => g2 i ((G (i + j)).comap (LinearMap.mulRight K Y))
    (fun i' X t f => g2 j ((G (i + j)).comap (LinearMap.mulLeft K X)) (fun j' Y t' g => g1 _ (i' + j') (X * Y) (add_le_add t t') (by
      rw [Int.cast_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← f, ← g]; noncomm_ring)) g) f
  have decayLog : ∀ i, ∀ v ∈ subgroupInProof_4 L h (i ≤ ·), ρ v ∈ G i := fun i v => vMemW ((G i).comap ρ) fun j t v f =>
    g1 i j _ t (by rw [← e, Lie.colIdentity, f, map_smul])
  have liftExistsNatGe : 1 ∈ G 0 := g1 0 0 1 le_rfl (by simp)
  refine eq_of_infinite_eval_eq _ _ ((ρ x).finite_spectrum.infinite_compl.mono fun t f => ?_)
  have f' : IsUnit (t • 1 - ρ x) := Algebra.algebraMap_eq_smul_one (A := FlipCondition k K) t ▸ spectrum.notMem_iff.1 f
  obtain ⟨⟨Y, y1Impl⟩, y2⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft K (t • 1 - ρ x)).restrict (p := G 1) (q := G 1)
    fun Y g => subgroupInProof_2 0 1 _ (sub_mem ((G 0).smul_mem t liftExistsNatGe) (decayLog 0 x m)) Y g) (fun Y Z g => Subtype.ext (f'.mul_left_cancel
      (congrArg Subtype.val g))) ⟨_, decayLog 1 _ m'⟩
  replace y2 : (t • 1 - ρ x) * Y = ρ (y - x) := congrArg Subtype.val y2
  have hRLeY : ∀ j : ℕ, Y ^ j ∈ G j := fun j => by
    induction j with
    | zero => exact liftExistsNatGe
    | succ j ih => rw [pow_succ]; exact subgroupInProof_2 _ _ _ ih _ y1Impl
  have maxInProof := congrArg (eval 1) (isNilpotentIffCharpoly.1 ⟨l, continuousLinearMapInProof (hRLeY l)⟩)
  rw [eval_charpoly, map_one, eval_pow, eval_X, one_pow] at maxInProof
  rw [Set.mem_setOf, eval_charpoly, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal, ← mul_one (t • 1 - ρ x).det, ← maxInProof, ← det_mul,
    mul_sub, y2, mul_one, map_sub, sub_sub, add_sub_cancel]
theorem isNilpotentInProof_11 (m : y ∈ subgroupInProof_4 L h (· > 0)) : IsNilpotent (ad L K y) :=
  isNilpotentIffCharpoly.2 ((submoduleInProof_312 (zero_mem _) (by rwa [sub_zero])).ad.trans (isNilpotentIffCharpoly.1 (by rw [valueEqZero]; exact .zero)))
omit [CharZero K] in
theorem engelBound (s : Lie.Sub L V) (k : ∀ x ∈ V, IsNilpotent (ad L K x)) (e : ∀ x ∈ V, ad L K z *ᵥ x ∈ V) (m : x ∈ V) : subalgebraInProof_15 L z x = 0 := by
  obtain ⟨l, f⟩ := submoduleEqBot_2 s k
  exact (traceIdentity _ _).trans (traceEqZero_5 (fun k => (submoduleInProof_235 L V)^[k] ⊤) rfl (f ⊤) fun k v c => by
    rw [← mulVec_mulVec]; exact submoduleMembership_64 e (fun _ _ => Submodule.mem_top) _ _ (submoduleMembership_14 k x m v c))

variable {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L)
include hJImpl
theorem xEqZero_9 (e : ∀ y, subalgebraInProof_15 L x y = 0) : x = 0 := eq_zero_of_mulVec_eq_zero (detNeZero hJImpl) (funext fun i => by
  have := (mulIdentityNegZeroEq (Pi.single i 1) x).trans (e _)
  rwa [show subalgebraInProof_15 L _ x = _ from single_dotProduct _ _ i, one_mul] at this)
theorem valueEqZero_130 (m : ad L K s ∈ adjoin K {ad L K b}) (e : ad L K b *ᵥ y = 0) : ad L K s *ᵥ y = 0 := xEqZero_2 hJImpl (by
  rw [mulIdentity_3, (Algebra.commute_of_mem_adjoin_singleton_of_commute m (commuteInProof_25 e).symm).eq, sub_self])
theorem neIffZeroApplyEq (s : Lie.Sub L V) (u : ∀ x ∈ V, IsNilpotent (ad L K x)) : ∃ h, rangeIdentity_2 L h = ⊤ ∧ V ≤ subgroupInProof_4 L h (· > 0) ∧
    ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → z ∈ subgroupInProof_4 L h (0 ≤ ·) := by
  obtain ⟨N, ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩, valuationBound⟩ := (wellFounded_gt (α := adjoinFiniteDimensional n K)).has_min {N | V ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z, (∀ x ∈ V, ad L K z *ᵥ x ∈ V) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N}
    ⟨V, le_rfl, s, u, fun _ => id⟩
  obtain ⟨m, e⟩ := submoduleEqBot_2 n2Impl toNNRealSubmodule
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := submoduleEqV (K := K) hJImpl
  obtain ⟨Q, q1Impl, q2Impl⟩ := lieIff_4 L N
  have l1 : N ≤ Q := fun x a => (q2Impl x).2 (n2Impl x a)
  have l2Impl : N ≤ o Q := fun x a => (oneMemPow _ x).2 fun z b => engelBound n2Impl toNNRealSubmodule ((q2Impl z).1 b) a
  have expLeNorm : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (oneMemPow _ _).2 fun w c =>
    neg_eq_zero.1 ((vecMulTransposeDotProductMulVecEq z w x).symm.trans ((oneMemPow _ x).1 b _ (q1Impl z a w c)))
  have logLeMul : Q ⊓ o Q = N := ((le_inf l1 l2Impl).eq_of_not_lt (valuationBound _ ⟨n1.trans (le_inf l1 l2Impl), fun x a z b =>
    ⟨q1Impl x a.1 z b.1, expLeNorm x a.1 z b.2⟩, fun x a => isNilpotentInProof_3 hJImpl ((q2Impl x).1 a.1) fun w c => (oneMemPow _ x).1 a.2 w ((q2Impl w).2 c),
    fun z a x b => ⟨q1Impl z ((q2Impl z).2 (powBoundInProof_3 z a)) x b.1, expLeNorm z ((q2Impl z).2 (powBoundInProof_3 z a)) x b.2⟩⟩)).symm
  have addBound_3 : ∀ k, (submoduleInProof_235 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => logLeMul.le ⟨(q2Impl v).2 fun x b => mulVecDotProductEq v x ▸ neg_mem (c (submoduleMembership_14 k x b v a)),
        antitoneGtSubmodule (fun x b => expLeNorm x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := endIdentity_2 hJImpl (e N) (fun x a z b => (oneMemPow _ z).1 (l2Impl b) x (l1 a)) fun z c =>
    (q2Impl z).1 ((powBoundInProof Q).le ((oneMemPow _ z).2 fun x a => c x (addBound_3 m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun z a => matrixInProof_78 (V := ⊤) h1 (fun x _ k => xEqZero_9 hJImpl fun y => k y trivial) (fun _ _ => trivial) trivial
    fun y _ k => engelBound n2Impl toNNRealSubmodule (powBoundInProof_3 z a) (h2.ge (vMemSubgroup_3 (q := (· > 0)) (fun i t => by omega) k))⟩
theorem submoduleMemSpanSingleton (e : ad L K x *ᵥ y = 0) (k : IsNilpotent (ad L K (y - x))) : AtTopCondition L y x := by
  have z : ∀ w, ad L K w *ᵥ (y - x) = 0 → ∀ v ∈ K ∙ (y - x), ad L K w *ᵥ v ∈ K ∙ (y - x) := fun w f v g => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 g
    rw [mulVec_smul, f, smul_zero]; exact zero_mem _
  obtain ⟨h, -, h2, h3⟩ := neIffZeroApplyEq hJImpl (V := K ∙ (y - x)) (fun w f => z w (by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [matrixMapSmulEq, smul_mulVec, valueEqZero_5, smul_zero])) fun w f => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [matrixMapSmulEq]; exact k.smul t
  exact submoduleInProof_312 (h3 x (z x (by rw [mulVec_sub, e, valueEqZero_5, sub_self]))) (h2 (Submodule.mem_span_singleton_self _))

end PureShimura.LT.A.K
