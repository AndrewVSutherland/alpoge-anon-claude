import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3

set_option autoImplicit false
noncomputable section
open MvPolynomial
open scoped Matrix

namespace ProjectiveVarieties
namespace CardBallCondition

section ProjectiveVarietiesCondition_3
variable {R : Type} [CommRing R] {c : ℕ} {m : Type} [Fintype m]

theorem detSubmatrix_4 (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) :
    (P * Q).det = ∑ f : Fin c → m, (∏ i, P i (f i)) * (Q.submatrix f id).det := by
  have e : ∀ i, (P * Q) i = ∑ k, P i k • Q k := fun i => by
    funext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have s := (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap.map_sum
    (fun i k => P i k • Q k)
  have t : ∀ f : Fin c → m, (Matrix.detRowAlternating : (Fin c → R) [⋀^Fin c]→ₗ[R] R).toMultilinearMap
      (fun i => P i (f i) • Q (f i)) = (∏ i, P i (f i)) * (Q.submatrix f id).det := fun f => by
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  show Matrix.detRowAlternating (fun i => (P * Q) i) = _
  simp_rw [e]
  exact s.trans (Finset.sum_congr rfl fun f _ => t f)

theorem existsIsUnitEval (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (Q.submatrix f id).det ≠ 0 := by
  rw [detSubmatrix_4] at h
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact h (Finset.sum_eq_zero fun f _ => by rw [hc f, mul_zero])

theorem tendstoLeExp (P : Matrix (Fin c) m R) (Q : Matrix m (Fin c) R) (h : (P * Q).det ≠ 0) :
    ∃ f : Fin c → m, (P.submatrix id f).det ≠ 0 := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul] at h
  obtain ⟨f, hf⟩ := existsIsUnitEval _ _ h
  exact ⟨f, by rwa [← Matrix.det_transpose, Matrix.transpose_submatrix]⟩

end ProjectiveVarietiesCondition_3

section matrixFderiv
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

def matrixMvPolynomial {J : Type} (G : J → AddSubmonoidSubmoduleCarrier N A) : Matrix J (Fin N) k := Matrix.of fun j i => eval₂ φ x (pderiv i (G j))

theorem evalEqMatrix_4 {J : Type} (G : J → AddSubmonoidSubmoduleCarrier N A) {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (adjugateEqPerm G ι κ) = ((matrixMvPolynomial φ x G).submatrix ι κ).det := (eval₂Hom φ x).map_det _

theorem natDegreeNeEval {J T : Type} [Fintype T] (F : J → AddSubmonoidSubmoduleCarrier N A) (H : T → AddSubmonoidSubmoduleCarrier N A) (M : J → T → AddSubmonoidSubmoduleCarrier N A)
    (hF : ∀ j, F j = ∑ t, M j t * H t) (hH : ∀ t, eval₂ φ x (H t) = 0) (j : J) (i : Fin N) :
    eval₂ φ x (pderiv i (F j)) = ∑ t, eval₂ φ x (M j t) * eval₂ φ x (pderiv i (H t)) := by
  rw [hF j]
  simp only [map_sum, eval₂_sum, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, hH, zero_mul, add_zero]

theorem matrixInProof_74 {J : Type} [Fintype J] {G : J → AddSubmonoidSubmoduleCarrier N A} {f : AddSubmonoidSubmoduleCarrier N A} (hf : f ∈ gen G) :
    ∃ M : J → AddSubmonoidSubmoduleCarrier N A, f = ∑ j, M j * G j := by
  obtain ⟨M, e⟩ := (Submodule.mem_span_range_iff_exists_fun (AddSubmonoidSubmoduleCarrier N A)).1 hf
  exact ⟨M, by rw [← e]; simp only [smul_eq_mul]⟩

theorem sumMemGen {T : Type} [Fintype T] (G : T → AddSubmonoidSubmoduleCarrier N A) (M : T → AddSubmonoidSubmoduleCarrier N A) : ∑ t, M t * G t ∈ gen G :=
  Ideal.sum_mem _ fun t _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)

theorem mulMemI {J : Type} [Fintype J] {G : J → AddSubmonoidSubmoduleCarrier N A} {I : Ideal (AddSubmonoidSubmoduleCarrier N A)} {h : AddSubmonoidSubmoduleCarrier N A} (hh : ∀ j, h * G j ∈ I)
    {f : AddSubmonoidSubmoduleCarrier N A} (hf : f ∈ gen G) : h * f ∈ I := by
  obtain ⟨M, rfl⟩ := matrixInProof_74 hf
  rw [Finset.mul_sum]
  exact I.sum_mem fun j _ => by rw [mul_left_comm]; exact I.mul_mem_left _ (hh j)

theorem transfer {J J' : Type} [Fintype J'] {G : J → AddSubmonoidSubmoduleCarrier N A} {G' : J' → AddSubmonoidSubmoduleCarrier N A} (e : gen G = gen G')
    (o : subringInProof_3 (gen G) φ x) {c : ℕ} {ι : Fin c → J} {κ : Fin c → Fin N} (h : eval₂ φ x (adjugateEqPerm G ι κ) ≠ 0) :
    ∃ ι' : Fin c → J', eval₂ φ x (adjugateEqPerm G' ι' κ) ≠ 0 := by
  have m : ∀ t, G (ι t) ∈ gen G' := fun t => by rw [← e]; exact Ideal.subset_span ⟨ι t, rfl⟩
  choose M hM using fun t => matrixInProof_74 (m t)
  have v : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have q : (matrixMvPolynomial φ x G).submatrix ι κ = Matrix.of (fun t j => eval₂ φ x (M t j)) * (matrixMvPolynomial φ x G').submatrix id κ := by
    ext t i
    simp only [Matrix.submatrix_apply, matrixMvPolynomial, Matrix.of_apply, Matrix.mul_apply, id_eq]
    exact natDegreeNeEval φ x (G ∘ ι) G' M hM v t (κ i)
  rw [evalEqMatrix_4, q] at h
  obtain ⟨f, hf⟩ := existsIsUnitEval _ _ h
  exact ⟨f, by rwa [evalEqMatrix_4]⟩

end matrixFderiv

section One
variable {N : ℕ} {A : Type} [CommRing A]

theorem rankEqOne {J J' : Type} [Fintype J'] {G : J → AddSubmonoidSubmoduleCarrier N A} {G' : J' → AddSubmonoidSubmoduleCarrier N A} (e : gen G = gen G') {c : ℕ}
    (hr : ComplexCarrier c G) : ComplexCarrier c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ x o
  obtain ⟨ι', h'⟩ := transfer φ x e o hx
  exact ⟨ι', κ, h'⟩

theorem evalLeftNeZeroOfMul {J J' : Type} [Fintype J] [Fintype J'] {G : J → AddSubmonoidSubmoduleCarrier N A} {G' : J' → AddSubmonoidSubmoduleCarrier N A} (e : gen G = gen G')
    {c : ℕ} (hs : SubringGenCondition_2 c G) : SubringGenCondition_2 c G' := by
  intro k _ φ x o
  rw [← e] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ x o
  rw [eval₂_mul] at hx
  have hh : eval₂ φ x h ≠ 0 := left_ne_zero_of_mul hx
  obtain ⟨ι', hι'⟩ := transfer φ x e o (right_ne_zero_of_mul hx)
  have genInProof_25 : ∀ j, eval₂ φ x (G j) = 0 := fun j => o.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  have hEvalEqIdeal : ∀ j, eval₂ φ x (G' j) = 0 := fun j => o.2 _ (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  have hG' : ∀ j, h * G' j ∈ gen (G ∘ ι) := fun j => mulMemI hm (by rw [e]; exact Ideal.subset_span ⟨j, rfl⟩)
  choose B hB using fun j => matrixInProof_74 (hG' j)
  let matrixInProof_19 : Matrix (Fin c) (Fin c) (AddSubmonoidSubmoduleCarrier N A) := Matrix.of fun s t => B (ι' s) t
  have key : ∀ t, matrixInProof_19.det * G (ι t) ∈ gen (G' ∘ ι') := by
    intro t
    have h3 : matrixInProof_19 *ᵥ (fun u => G (ι u)) = fun s => h * G' (ι' s) := by
      funext s
      simp only [Matrix.mulVec, dotProduct, matrixInProof_19, Matrix.of_apply]
      exact (hB (ι' s)).symm
    have h1 : matrixInProof_19.adjugate *ᵥ (matrixInProof_19 *ᵥ fun u => G (ι u)) = matrixInProof_19.det • fun u => G (ι u) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      funext u
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [h3] at h1
    have h4 := congrFun h1 t
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h4
    rw [← h4]
    have := sumMemGen (G' ∘ ι') (fun s => matrixInProof_19.adjugate t s * h)
    simpa only [Function.comp_apply, mul_assoc] using this
  refine ⟨ι', κ, matrixInProof_19.det * h, fun j => ?_, ?_⟩
  · rw [mul_assoc, hB j, Finset.mul_sum]
    exact Ideal.sum_mem _ fun t _ => by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ (key t)
  · have dA : eval₂ φ x matrixInProof_19.det = (Matrix.of fun s t => eval₂ φ x (B (ι' s) t)).det := (eval₂Hom φ x).map_det matrixInProof_19
    have q : eval₂ φ x h • (matrixMvPolynomial φ x G').submatrix ι' κ =
        Matrix.of (fun s t => eval₂ φ x (B (ι' s) t)) * (matrixMvPolynomial φ x G).submatrix ι κ := by
      ext s i
      have l := natDegreeNeEval φ x (fun s => h * G' (ι' s)) (G ∘ ι) (fun s t => B (ι' s) t) (fun s => hB (ι' s))
        (fun t => genInProof_25 (ι t)) s (κ i)
      simp only [Function.comp_apply, Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, hEvalEqIdeal, zero_mul,
        add_zero] at l
      simpa only [Matrix.smul_apply, Matrix.submatrix_apply, matrixMvPolynomial, Matrix.of_apply, Matrix.mul_apply, smul_eq_mul]
        using l
    have d := congrArg Matrix.det q
    rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at d
    rw [evalEqMatrix_4] at hι'
    rw [eval₂_mul, eval₂_mul]
    refine mul_ne_zero (mul_ne_zero ?_ hh) ?_
    · intro z
      rw [dA] at z
      rw [z, zero_mul] at d
      exact mul_ne_zero (pow_ne_zero _ hh) hι' d
    · rwa [evalEqMatrix_4]

end One

section PhaseMapZeroEvenPhaseData
variable {N : ℕ} {A : Type} [CommRing A] {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k)

theorem evalIdentity_16 {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R)
    (F : MvPolynomial (Fin n) R) : eval y (SmoothHypersurfaces.subst M F) = eval (M *ᵥ y) F := by
  apply MvPolynomial.induction_on F
  · intro a
    simp [SmoothHypersurfaces.subst]
  · intro p q hp hq
    simp only [SmoothHypersurfaces.subst, map_add] at hp hq ⊢
    rw [hp, hq]
  · intro p i hp
    simp only [SmoothHypersurfaces.subst, map_mul, aeval_X] at hp ⊢
    rw [hp]
    simp [Matrix.mulVec, dotProduct]

theorem evalIdentity_317 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (h : AddSubmonoidSubmoduleCarrier N A) (g : GL (Fin N) A) :
    eval₂ φ x (SmoothHypersurfaces.subst g.val h) = eval₂ φ ((g.val.map φ) *ᵥ x) h := by
  rw [← eval_map, ((constantCoeffEqAdd N A h).2.2.2.2.2.1 k φ).1 g.val, evalIdentity_16, eval_map]

theorem differentialEqAevalAeval (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (G : AddSubmonoidSubmoduleCarrier N A) (g : GL (Fin N) A) (i : Fin N) :
    eval₂ φ x (pderiv i (SmoothHypersurfaces.subst g.val G)) =
      ∑ l, (g.val.map φ) l i * eval₂ φ ((g.val.map φ) *ᵥ x) (pderiv l G) := by
  rw [← eval_map, ← pderiv_map, ((constantCoeffEqAdd N A G).2.2.2.2.2.1 k φ).1 g.val,
    (constantCoeffEqAdd N k (map φ G)).2.2.2.2.2.2.2.1 (g.val.map φ) x i]
  simp only [pderiv_map, eval_map]

theorem genEqMove (mv : IdealMoveCondition) {J : Type} (G : J → AddSubmonoidSubmoduleCarrier N A) (g : GL (Fin N) A) :
    gen (fun j => SmoothHypersurfaces.subst g.val (G j)) = move g (gen G) := (mv N A (gen G) g).2.2.2.2.1 J G

theorem subringIff_13 (mv : IdealMoveCondition) {J : Type} (G : J → AddSubmonoidSubmoduleCarrier N A) (g : GL (Fin N) A) :
    subringInProof_3 (gen fun j => SmoothHypersurfaces.subst g.val (G j)) φ x ↔ subringInProof_3 (gen G) φ ((g.val.map φ) *ᵥ x) := by
  rw [genEqMove mv]
  exact ((mv N A (gen G) g).2.2.2.2.2.2.1 k φ x).1

theorem evalNeZero_30 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) {J : Type} {G : J → AddSubmonoidSubmoduleCarrier N A} (g : GL (Fin N) A) {c : ℕ} {ι : Fin c → J}
    {κ : Fin c → Fin N} (hx : eval₂ φ ((g.val.map φ) *ᵥ x) (adjugateEqPerm G ι κ) ≠ 0) :
    ∃ f : Fin c → Fin N, eval₂ φ x (adjugateEqPerm (fun j => SmoothHypersurfaces.subst g.val (G j)) ι f) ≠ 0 := by
  have hg : g.val.map φ * (g⁻¹).val.map φ = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ φ.map_zero φ.map_one]
  have q : (matrixMvPolynomial φ x fun j => SmoothHypersurfaces.subst g.val (G j)).submatrix ι id =
      (matrixMvPolynomial φ ((g.val.map φ) *ᵥ x) G).submatrix ι id * g.val.map φ := by
    ext t i
    simp only [Matrix.submatrix_apply, matrixMvPolynomial, Matrix.of_apply, Matrix.mul_apply, id_eq, differentialEqAevalAeval φ x constantCoeffEqAdd]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have r : (matrixMvPolynomial φ x fun j => SmoothHypersurfaces.subst g.val (G j)).submatrix ι id * ((g⁻¹).val.map φ).submatrix id κ =
      (matrixMvPolynomial φ ((g.val.map φ) *ᵥ x) G).submatrix ι κ := by
    have s : ∀ X : Matrix (Fin c) (Fin N) k,
        X * ((g⁻¹).val.map φ).submatrix id κ = (X * (g⁻¹).val.map φ).submatrix id κ := fun X => by
      ext a b
      rfl
    rw [s, q, Matrix.mul_assoc, hg, Matrix.mul_one]
    rfl
  rw [evalEqMatrix_4, ← r] at hx
  obtain ⟨f, hf⟩ := tendstoLeExp _ _ hx
  exact ⟨f, by rwa [evalEqMatrix_4]⟩

theorem smoothHypersurfacesGt_2 (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (mv : IdealMoveCondition) {J : Type} {G : J → AddSubmonoidSubmoduleCarrier N A} (g : GL (Fin N) A) {c : ℕ}
    (hr : ComplexCarrier c G) : ComplexCarrier c fun j => SmoothHypersurfaces.subst g.val (G j) := by
  intro k _ φ x o
  rw [subringIff_13 φ x mv] at o
  obtain ⟨ι, κ, hx⟩ := hr k φ _ o
  obtain ⟨f, hf⟩ := evalNeZero_30 φ x constantCoeffEqAdd g hx
  exact ⟨ι, f, hf⟩

theorem smoothHypersurfacesGt (constantCoeffEqAdd : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3) (mv : IdealMoveCondition) {J : Type} {G : J → AddSubmonoidSubmoduleCarrier N A} (g : GL (Fin N) A) {c : ℕ}
    (hs : SubringGenCondition_2 c G) : SubringGenCondition_2 c fun j => SmoothHypersurfaces.subst g.val (G j) := by
  intro k _ φ x o
  rw [subringIff_13 φ x mv] at o
  obtain ⟨ι, κ, h, hm, hx⟩ := hs k φ _ o
  rw [eval₂_mul] at hx
  obtain ⟨f, hf⟩ := evalNeZero_30 φ x constantCoeffEqAdd g (right_ne_zero_of_mul hx)
  refine ⟨ι, f, SmoothHypersurfaces.subst g.val h, fun j => ?_, ?_⟩
  · have e : gen ((fun j => SmoothHypersurfaces.subst g.val (G j)) ∘ ι) =
        (gen (G ∘ ι)).map (aeval fun i => ∑ j, C (g.val i j) * X j : AddSubmonoidSubmoduleCarrier N A →ₐ[A] AddSubmonoidSubmoduleCarrier N A) := by
      unfold gen
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [e]
    have := Ideal.mem_map_of_mem (aeval fun i => ∑ j, C (g.val i j) * X j : AddSubmonoidSubmoduleCarrier N A →ₐ[A] AddSubmonoidSubmoduleCarrier N A) (hm j)
    rwa [map_mul] at this
  · rw [eval₂_mul, evalIdentity_317 φ x constantCoeffEqAdd]
    exact mul_ne_zero (left_ne_zero_of_mul hx) hf

end PhaseMapZeroEvenPhaseData

end CardBallCondition

open CardBallCondition in
theorem smoothHypersurfaces_36 : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3 → SubringGenCondition → IdealMoveCondition → GenMoveCondition := by
  intro constantCoeffEqAdd _ mv N c A J J' _ _ _ G G' g e
  have e' : gen (fun j => SmoothHypersurfaces.subst g.val (G j)) = gen G' := (genEqMove mv G g).trans e.symm
  exact ⟨fun hr => rankEqOne e' (smoothHypersurfacesGt_2 constantCoeffEqAdd mv g hr), fun hs => evalLeftNeZeroOfMul e' (smoothHypersurfacesGt constantCoeffEqAdd mv g hs)⟩

end ProjectiveVarieties
