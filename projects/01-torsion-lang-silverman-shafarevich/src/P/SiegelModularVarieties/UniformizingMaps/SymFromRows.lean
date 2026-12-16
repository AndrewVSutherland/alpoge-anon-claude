import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv
import P.SiegelModularVarieties.UniformizingMaps.MatrixIdentity
import P.SiegelModularVarieties.UniformizingMaps.AnalyticAt
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

def comapDistinct (i j : Fin g) : matrixInProof_34 g := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem symEqComapDistinct (v : submoduleInProof_9 g) (i j : Fin g) : sym v i j = v (comapDistinct i j) := by
  unfold sym comapDistinct
  rw [of_apply]
  split_ifs <;> rfl
theorem comapDistinctIdentity_4 (i j : Fin g) : comapDistinct i j = comapDistinct j i := by
  unfold comapDistinct
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem symIdentity_13 (v : submoduleInProof_9 g) : (sym v)ᵀ = sym v := by
  ext i j
  rw [transpose_apply, symEqComapDistinct, symEqComapDistinct, comapDistinctIdentity_4]
theorem symEqV (v : submoduleInProof_9 g) : isTranscendenceBasisEqTrdeg (sym v) = v := by
  funext p
  unfold isTranscendenceBasisEqTrdeg
  rw [symEqComapDistinct, comapDistinct, dif_pos p.2]
theorem symIdentity_2 {A : Pt g} (h : Aᵀ = A) : sym (isTranscendenceBasisEqTrdeg A) = A := by
  ext i j
  unfold sym isTranscendenceBasisEqTrdeg
  rw [of_apply]
  split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem vEqW {v w : submoduleInProof_9 g} (h : sym v = sym w) : v = w := by rw [← symEqV v, h, symEqV]
def submoduleInProof_100 : submoduleInProof_9 g →ₗ[ℂ] Pt g where
  toFun := sym
  map_add' := fun v w => by ext i j; simp only [symEqComapDistinct, Pi.add_apply, Matrix.add_apply]
  map_smul' := fun c v => by ext i j; simp only [symEqComapDistinct, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
def submoduleInProof_306 : Pt g →ₗ[ℂ] submoduleInProof_9 g where
  toFun := isTranscendenceBasisEqTrdeg
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
theorem symEqSingle (a : Fin g) : sym (Pi.single (⟨(a, a), le_rfl⟩ : matrixInProof_34 g) (1 : ℂ)) = single a a 1 := by
  rw [← symIdentity_2 (A := single a a 1) (transpose_single a a 1)]
  congr 1
  funext p
  simp only [isTranscendenceBasisEqTrdeg, single, of_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]

theorem castMatrixEqMatrix (R : Type) [CommRing R] (γ : submoduleAddSubmonoid g) : (castMatrix R γ)ᵀ * Matrix.J (Fin g) R * castMatrix R γ = Matrix.J (Fin g) R := by
  have hJImpl : (Matrix.J (Fin g) ℤ).map (Int.castRingHom R) = Matrix.J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply]
  have := congrArg (fun A => A.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map, hJImpl] at this
  exact this

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem analyticAtGtSym {φ : E → submoduleInProof_9 g} {x : E} (h : AnalyticAt ℂ φ x) (i j : Fin g) :
    AnalyticAt ℂ (fun y => sym (φ y) i j) x := by
  simp only [symEqComapDistinct]
  exact analyticAt_pi_iff.1 h _
theorem matrixEqSym {φ : E → submoduleInProof_9 g} {x : E} (h : DifferentiableAt ℂ φ x) (z : E) :
    matrixInProof_35 ℂ (fun y => sym (φ y)) x z = sym (fderiv ℂ φ x z) := by
  ext i j
  simp only [matrixInProof_35, of_apply, symEqComapDistinct]
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt (comapDistinct i j)).fderiv]
  rfl
theorem matrixEqZero_21 {m n : Type} (A : Matrix m n ℂ) (x z : E) : matrixInProof_35 ℂ (fun _ => A) x z = 0 := by
  ext i j
  simp [matrixInProof_35]
theorem matrixEqFromRows_5 {m m' n : Type} (f : E → Matrix m n ℂ) (f' : E → Matrix m' n ℂ) (x z : E) :
    matrixInProof_35 ℂ (fun y => fromRows (f y) (f' y)) x z = fromRows (matrixInProof_35 ℂ f x z) (matrixInProof_35 ℂ f' x z) := by
  ext (i | i) j <;> rfl
theorem analyticAtGtFromRows {m m' n : Type} {f : E → Matrix m n ℂ} {f' : E → Matrix m' n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (h' : ∀ i j, AnalyticAt ℂ (fun y => f' y i j) x) :
    ∀ i j, AnalyticAt ℂ (fun y => fromRows (f y) (f' y) i j) x := by
  rintro (i | i) j
  exacts [h i j, h' i j]
theorem matrixIdentity_258 {l m n : Type} [Fintype m] (A : Matrix l m ℂ) {f : E → Matrix m n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (z : E) : matrixInProof_35 ℂ (fun y => A * f y) x z = A * matrixInProof_35 ℂ f x z := by
  rw [mulEqAdd_18 (f := fun _ => A) (fun _ _ => analyticAt_const) h, matrixEqZero_21, Matrix.zero_mul, zero_add]
theorem matrixIdentity_236 {m n κ : Type} [Fintype κ] (f : E → Matrix m n ℂ) (x : E) (t : κ → ℂ) (z : κ → E) :
    matrixInProof_35 ℂ f x (∑ p, t p • z p) = ∑ p, t p • matrixInProof_35 ℂ f x (z p) := by
  ext i j
  simp only [matrixInProof_35, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
end

theorem matrixEqSym_3 (v z : submoduleInProof_9 g) : matrixInProof_35 ℂ (fun y => sym y) v z = sym z := by
  have h1 := matrixEqSym (g := g) (differentiableAt_id (x := v)) z
  rw [fderiv_id] at h1
  exact h1

theorem analyticAtGtDen (γ : submoduleAddSubmonoid g) (v : submoduleInProof_9 g) (i j : Fin g) : AnalyticAt ℂ (fun y => den γ.1 (sym y) i j) v :=
  (analyticAtGtMul (f := fun _ => (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) (fun _ _ => analyticAt_const)
    (analyticAtGtSym analyticAt_id) i j).add analyticAt_const

theorem fromRowsEqMul_4 (τ a b : Pt g) : (fromRows τ (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ * fromRows a b = a - τᵀ * b := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]

theorem denSym_2 : MatrixSubmoduleCondition_8 := by
  intro _ exactsSubmoduleIdentity g γ v z hd
  have logHeightLeFinrank : ∀ᶠ y in 𝓝 v, (den γ.1 (sym y)).det ≠ 0 := (analyticAtGtDet_3 (analyticAtGtDen γ v)).continuousAt.eventually_ne hd
  obtain ⟨han, -, hP, -⟩ := (exactsSubmoduleIdentity g v).2 γ hd
  have h1 := matrixIdentity_84 (𝕜 := ℂ) (logHeightLeFinrank.mono fun y hy => ((exactsSubmoduleIdentity g y).2 γ hy).2.2.1) z
  rw [matrixIdentity_258 (f := fun y => fromRows (sym y) (1 : Pt g)) _
      (analyticAtGtFromRows (f' := fun _ => 1) (analyticAtGtSym analyticAt_id) fun _ _ => analyticAt_const),
    mulEqAdd_18 (f := fun y => fromRows (sym (submoduleInProof_13 γ y)) (1 : Pt g))
      (analyticAtGtFromRows (f' := fun _ => 1) (analyticAtGtSym han) fun _ _ => analyticAt_const) (analyticAtGtDen γ v),
    matrixEqFromRows_5, matrixEqFromRows_5, matrixEqZero_21, matrixEqSym han.differentiableAt, matrixEqSym_3] at h1
  have h2 := congrArg (fun A => (castMatrix ℂ γ * fromRows (sym v) (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ * A) h1
  conv_rhs at h2 => rw [hP]
  have h3 : ∀ A : Matrix (nonUnitalSubalgebra g) (Fin g) ℂ, (castMatrix ℂ γ * fromRows (sym v) (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ *
      (castMatrix ℂ γ * A) = (fromRows (sym v) (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ * A := fun A => by
    conv_rhs => rw [← castMatrixEqMatrix ℂ γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  have h4 : ∀ (P A : Matrix (nonUnitalSubalgebra g) (Fin g) ℂ) (j k : Pt g), (P * j)ᵀ * Matrix.J (Fin g) ℂ * (A * k) =
      jᵀ * (Pᵀ * Matrix.J (Fin g) ℂ * A) * k := fun P A j k => by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [h3, Matrix.mul_add, h4, h4, fromRowsEqMul_4, fromRowsEqMul_4, fromRowsEqMul_4, symIdentity_13, symIdentity_13] at h2
  simpa using h2.symm

section
variable {X : Type} (𝓜 : Subalgebra ℂ (X → ℂ))
def SumMemSumFnCondition {m n : Type} (f : X → Matrix m n ℂ) : Prop := ∀ i j, (fun v => f v i j) ∈ 𝓜
variable {𝓜}
theorem sumMembership_14 {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∑ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.sum_mem (t := s) fun k _ => h k
  rwa [Finset.sum_fn] at this
theorem prodMembership_8 {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∏ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.prod_mem (t := s) fun k _ => h k
  rwa [Finset.prod_fn] at this
theorem algebraMapMemConstMem (c : ℂ) : (fun _ => c) ∈ 𝓜 := 𝓜.algebraMap_mem c
theorem SumMemSumFnCondition.const {m n : Type} (A : Matrix m n ℂ) : SumMemSumFnCondition 𝓜 fun _ => A := fun _ _ => algebraMapMemConstMem _
theorem SumMemSumFnCondition.mul {l m n : Type} [Fintype m] {f : X → Matrix l m ℂ} {f' : X → Matrix m n ℂ} (h : SumMemSumFnCondition 𝓜 f)
    (h' : SumMemSumFnCondition 𝓜 f') : SumMemSumFnCondition 𝓜 fun v => f v * f' v := fun i j =>
  sumMembership_14 Finset.univ fun k => 𝓜.mul_mem (h i k) (h' k j)
theorem SumMemSumFnCondition.algebraicIndependentEqZero {m n : Type} {f : X → Matrix m n ℂ} (h : SumMemSumFnCondition 𝓜 f) : SumMemSumFnCondition 𝓜 fun v => (f v)ᵀ := fun i j => h j i
theorem SumMemSumFnCondition.smul {m n : Type} {f : X → Matrix m n ℂ} {c : X → ℂ} (hc : c ∈ 𝓜) (h : SumMemSumFnCondition 𝓜 f) :
    SumMemSumFnCondition 𝓜 fun v => c v • f v := fun i j => 𝓜.mul_mem hc (h i j)
theorem SumMemSumFnCondition.det {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : SumMemSumFnCondition 𝓜 f) :
    (fun v => (f v).det) ∈ 𝓜 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact sumMembership_14 _ fun σ => 𝓜.mul_mem (algebraMapMemConstMem _) (prodMembership_8 _ fun i => h (σ i) i)
theorem SumMemSumFnCondition.countableLeIntermediateField {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : SumMemSumFnCondition 𝓜 f) :
    SumMemSumFnCondition 𝓜 fun v => (f v).adjugate := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine SumMemSumFnCondition.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases hh : a = j
  · subst hh
    simp only [Matrix.updateRow_self]
    exact algebraMapMemConstMem _
  · simp only [Matrix.updateRow_ne hh]
    exact h a b
theorem SumMemSumFnCondition.fderivIdentity {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : SumMemSumFnCondition 𝓜 f)
    (hd : (fun v => (f v).det⁻¹) ∈ 𝓜) : SumMemSumFnCondition 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.countableLeIntermediateField.smul hd
end

end SiegelModularVarieties.SequenceOfBlowupsCondition
