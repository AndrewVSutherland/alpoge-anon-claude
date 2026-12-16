import P.SiegelModularVarieties.LieNormalizers.LieNormalizer

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LieSubmoduleSubmoduleCondition
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def ev (T : Pt G) : matrixSymplecticGroup G ℂ →ₗ[ℂ] Pt G where
  toFun A := matrixInProof_36 T * A * matrixInProof_37 T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem integralBoundIdentity_3 (𝔩 : Lie G) (T : Pt G) : evalEqCoeff 𝔩 T = (integralBound 𝔩).map (ev T) := by
  rw [integralBound, Submodule.map_span, Set.image_image]; rfl

theorem toCMemIntegralBound {𝔩 : Lie G} {A : matrixSymplecticGroup G ℚ} (h : A ∈ 𝔩) : toC A ∈ integralBound 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem mulMemU {𝔩 : Lie G} {U : Submodule ℂ (matrixSymplecticGroup G ℂ)} {X : matrixSymplecticGroup G ℂ} (h : ∀ A ∈ 𝔩, X * toC A - toC A * X ∈ U)
    {Y : matrixSymplecticGroup G ℂ} (hY : Y ∈ integralBound 𝔩) : X * Y - Y * X ∈ U :=
  (Submodule.span_le (p := U.comap (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X))).2
    (by rintro _ ⟨A, hA, rfl⟩; exact h A hA) hY

theorem toCMemIntegralBound_6 {𝔩 : Lie G} {A : matrixSymplecticGroup G ℚ} (hA : A ∈ 𝔩) {Y : matrixSymplecticGroup G ℂ} (hY : Y ∈ integralBound 𝔩) :
    toC A * Y - Y * toC A ∈ integralBound 𝔩 := mulMemU (fun B hB => by
  have e : toC (A * B - B * A) = toC A * toC B - toC B * toC A := by ext i j; simp [toC, mul_apply]
  exact e ▸ toCMemIntegralBound (𝔩.lie_mem hA hB)) hY

theorem aMembership_61 {𝔩 : Lie G} {A : matrixSymplecticGroup G ℚ} (h : toC A ∈ integralBound 𝔩) : A ∈ 𝔩 := by
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have e : ∀ (z : ℂ) (B : matrixSymplecticGroup G ℚ), (z • toC B).map f = f z • B := fun z B => by
    ext i j
    show f (z * (B i j : ℂ)) = f z * B i j
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ Y ∈ integralBound 𝔩, ∀ z : ℂ, (z • Y).map f ∈ 𝔩 := fun Y hY => by
    induction hY using Submodule.span_induction with
    | mem _ h => obtain ⟨B, hB, rfl⟩ := h; exact fun z => e z B ▸ 𝔩.smul_mem _ hB
    | zero => exact fun z => by rw [smul_zero, Matrix.map_zero _ (map_zero f)]; exact zero_mem _
    | add _ _ _ _ h1 h2 => exact fun z => by rw [smul_add, Matrix.map_add _ (map_add f)]; exact add_mem (h1 z) (h2 z)
    | smul a _ _ h1 => exact fun z => by rw [smul_smul]; exact h1 _
  have := key _ h 1
  rwa [e, show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, one_smul] at this

def degreeOfEqMinpoly (X A : matrixSymplecticGroup G ℂ) : matrixSymplecticGroup G ℂ :=
  I • (X * A - A * X) - (2 : ℂ)⁻¹ • (X * (X * A - A * X) - (X * A - A * X) * X)

theorem stepMembershipMem {𝔩 : Lie (g + r)} {T : Pt (g + r)} (h : SubSubmoduleCondition 𝔩 T) {Y : matrixSymplecticGroup (g + r) ℂ} (hY : Y ∈ integralBound 𝔩) :
    degreeOfEqMinpoly (grImpl T) Y ∈ integralBound 𝔩 :=
  sub_mem (Submodule.smul_mem _ _ (mulMemU h.2.2 hY)) (Submodule.smul_mem _ _ (mulMemU h.2.2 (mulMemU h.2.2 hY)))

theorem fieldIdentity {T : Pt G} {Q : Matrix (idealMvPowerSeries_2 G) (Fin G) ℂ} (h : (fromCols (matrixInProof_37 T) Q).det ≠ 0) {X : matrixSymplecticGroup G ℂ}
    (hX : X = fromCols (matrixInProof_37 T) Q * fromBlocks (I • 1) 0 0 (-I • 1) * (fromCols (matrixInProof_37 T) Q)⁻¹) :
    ∃ (U : Matrix (idealMvPowerSeries_2 G) (Fin G) ℂ) (V : Matrix (Fin G) (idealMvPowerSeries_2 G) ℂ), matrixInProof_36 T * U = 1 ∧ V * matrixInProof_37 T = 1 ∧
      ∀ A, degreeOfEqMinpoly X A = (4 : ℂ) • (U * ev T A * V) := by
  have h1 := mul_nonsing_inv _ h.isUnit
  have h2 := nonsing_inv_mul _ h.isUnit
  rw [← fromRows_toRows (fromCols (matrixInProof_37 T) Q)⁻¹] at h1 h2 hX
  generalize (fromCols (matrixInProof_37 T) Q)⁻¹.toRows₁ = V, (fromCols (matrixInProof_37 T) Q)⁻¹.toRows₂ = W at h1 h2 hX
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at h2
  rw [fromCols_mul_fromBlocks] at hX
  rw [fromCols_mul_fromRows] at h1 hX
  have h0 : matrixInProof_36 T * matrixInProof_37 T = 0 := by simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]
  have h3 : matrixInProof_36 T * Q * W = matrixInProof_36 T := by
    simpa [Matrix.mul_add, ← Matrix.mul_assoc, h0] using congrArg (matrixInProof_36 T * ·) h1
  obtain ⟨Z, h4⟩ : ∃ Z : Pt G, matrixInProof_36 T * Q * Z = 1 := ⟨W * fromRows (1 : Pt G) (0 : Pt G), by
    rw [← Matrix.mul_assoc, h3]; simp [matrixInProof_36, fromCols_mul_fromRows]⟩
  have h5 : Z * matrixInProof_36 T = W := by
    rw [← h3, ← Matrix.mul_assoc, mul_eq_one_comm.1 h4, Matrix.one_mul]
  refine ⟨Q * Z, V, by rw [← Matrix.mul_assoc, h4], h2.1, fun A => ?_⟩
  have h6Impl : Q * Z * ev T A * V = Q * W * A * (matrixInProof_37 T * V) := by
    rw [← h5]
    show _ * (matrixInProof_36 T * A * matrixInProof_37 T) * _ = _
    simp only [Matrix.mul_assoc]
  have h7 : matrixInProof_37 T * V * (matrixInProof_37 T * V) = matrixInProof_37 T * V := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h2.1, Matrix.one_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at hX
  rw [h6Impl]
  rw [eq_sub_of_add_eq' h1] at hX ⊢
  generalize matrixInProof_37 T * V = P at hX h7 ⊢
  have h8Impl : ∀ B, P * (P * B) = P * B := fun B => by rw [← mul_assoc, h7]
  simp only [degreeOfEqMinpoly, hX, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    mul_assoc, h7, h8Impl]
  match_scalars <;> (ring_nf; try simp only [I_sq]; try ring)

theorem subringEqFromBlocks_2 (R : Type) [Field R] (S : subalgebraInProof_3 r R) : analyticAtIdentity 0 0 (0 : subringInProof_9 g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [analyticAtIdentity, detEqFromCols, e3Impl]

theorem mulIdentity_1454 (c : ℂ) (a : matrixSymplecticGroup g ℂ) (v : subringInProof_9 g r ℂ) (s S : subalgebraInProof_3 r ℂ) :
    analyticAtIdentity c a v s * analyticAtIdentity 0 0 0 S = -c • analyticAtIdentity 0 0 0 S ∧ analyticAtIdentity 0 0 0 S * analyticAtIdentity c a v s = c • analyticAtIdentity 0 0 0 S := by
  simp only [analyticAtIdentity, detEqFromCols, reindex_apply, submatrix_mul_equiv]
  constructor <;> ext i j <;> obtain ⟨i | i | i, rfl⟩ := (e3Impl g r).surjective i <;>
    obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j <;>
    simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows]

theorem continuousAtInProof_2 {T : Pt (g + r)} (h : (vEqZero T).det ≠ 0) : ContinuousAt grImpl T := by
  have h0 : ∀ a b, Continuous fun T : Pt (g + r) => matrixInProof_37 T a b := by
    rintro (a | a) b
    exacts [continuous_id.matrix_elem a b, continuous_const]
  have h1 : Continuous (vEqZero : Pt (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact h0 a b
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) b <;> simp only [vEqZero, fromCols_apply_inr, of_apply,
        Fin.addCases_left, Fin.addCases_right]
      exacts [(h0 _ _).star, continuous_const]
  exact (h1.continuousAt.mul continuousAt_const).mul ((continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)).comp h1.continuousAt)

theorem modelFieldIdentity (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_4 : LieSubmoduleSubmoduleCondition_7) : LieSubmoduleSubmoduleCondition_4 := by
  intro g r 𝔩 T h
  obtain ⟨D, Φ, Ξ, C⟩ := modelInProof_4 g r 𝔩 T h
  obtain ⟨U, V, hU, hV, hp⟩ := fieldIdentity (modelInProof g r T h.1).1 (X := grImpl T) rfl
  refine ⟨⟨h.1, by simp⟩, fun T' h' => ⟨⟨h'.1, h.2.1, fun A hA => ?_⟩, Set.ext fun T'' => and_congr_right fun _ =>
    ⟨fun e => by simpa using add_mem e h'.2, fun e => by simpa using sub_mem e h'.2⟩, ?_⟩,
    fun T' h1 h2 => ⟨h1, ?_⟩, fun 𝔨 hk => ?_, fun S hS => aMembership_61 ?_⟩
  · convert sub_mem (h.2.2 A hA) (toCMemIntegralBound_6 hA h'.2) using 1
    noncomm_ring
  · obtain ⟨w, hw, rfl⟩ := C.op.2.2.2.2.superset h'
    let f : (Fin (minpolyIdentity 𝔩 T) → ℂ) →ₗ[ℂ] Pt (g + r) := (fderiv ℂ (fun w i j => Φ w i j) w).toLinearMap
    have e : evalEqCoeff 𝔩 (Φ w) = LinearMap.range f :=
      Submodule.ext fun Δ => ((C.tan w hw).2 Δ).trans (exists_congr fun _ => eq_comm)
    show Module.finrank ℂ (evalEqCoeff 𝔩 (Φ w)) = _
    rw [e, LinearMap.finrank_range_of_inj (f := f) (C.tan w hw).1, Module.finrank_fin_fun]
  · exact (integralBound 𝔩).closed_of_finiteDimensional.closure_subset
      (((continuousAtInProof_2 (modelInProof g r T' h1).1).sub continuousAt_const).continuousWithinAt.mem_closure h2 fun _ e => e.2)
  · have e1 : integralBound (𝔩 ⊓ 𝔨) = integralBound 𝔩 ⊓ integralBound 𝔨 := by rw [← sInf_pair, (sizeInProof g r).1, iInf_pair]
    have e2 : evalEqCoeff (𝔩 ⊓ 𝔨) T = evalEqCoeff 𝔩 T ⊓ evalEqCoeff 𝔨    T := by
      simp only [integralBoundIdentity_3, e1]
      refine le_antisymm (Submodule.map_inf_le               _) ?_
      rintro _ ⟨⟨a, ha, rfl⟩, b, hb, e⟩
      refine ⟨(4 : ℂ)⁻¹ • degreeOfEqMinpoly (grImpl T) a, Submodule.smul_mem _ _ ⟨stepMembershipMem h ha, by rw [hp, ← e, ← hp]; exact stepMembershipMem hk hb⟩, ?_⟩
      rw [hp, inv_smul_smul₀ (by norm_num : (4               : ℂ) ≠ 0)]
      show matrixInProof_36 T * (_ : matrixSymplecticGroup (g + r) ℂ) * matrixInProof_37 T   = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,            hU, Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_one]
    refine ⟨⟨h.1, fun A hA => h.2.1 A hA.1, fun              A hA => e1.ge ⟨h.2.2 A hA.1, hk.2.2 A hA.2⟩⟩,
      Set.ext fun T' => ⟨fun a => ⟨⟨a.1, (e1.le              a.2).1⟩, a.1, (e1.le a.2).2⟩, fun a => ⟨a.1.1, e1.ge ⟨a.1.2, a.2.2⟩⟩⟩,
      e2, ?_, fun hn => ?_⟩
    · obtain ⟨W, a1, a2, -⟩ := C.sub 𝔨 hk
      rw [← a1, ← C.op.2.2.2.2]
      refine ⟨fun a => ?_, fun a => ?_⟩
      · rw [W.eq_top_of_nonempty_interior' ⟨0,               mem_interior.2 ⟨D, fun w hw => (a2 w hw).1 (a ⟨w, hw, rfl⟩), C.op.1,
          C.op.2.2.1⟩⟩, finrank_top, Module.finrank_fin_fun]
      · rintro _ ⟨w, hw, rfl⟩
        rw [a2 w hw, Submodule.eq_top_of_finrank_eq          (W.finrank_le.antisymm ((Module.finrank_fin_fun ℂ).trans_le a))]
        trivial
    · let 𝔪 : Lie (g + r) := { 𝔩.toSubmodule ⊔               𝔨.toSubmodule with
        lie_mem' := fun {x y} hx hy => by
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1  hx
          obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1  hy
          refine Submodule.mem_sup.2 ⟨_, add_mem             (add_mem (𝔩.lie_mem ha hc) ((𝔩.mem_normalizer_iff' d).1 (hn hd) a ha))
            ((𝔩.mem_normalizer_iff b).1 (hn hb)              c hc), _, 𝔨.lie_mem hb hd, ?_⟩
          rw [add_lie, lie_add, lie_add, add_assoc]          }
      have e3Impl : integralBound (𝔩 ⊔ 𝔨) = integralBound 𝔩 ⊔ integralBound 𝔨 := by
        refine le_antisymm (Submodule.span_le.2              ?_) (sup_le (Submodule.span_mono (Set.image_mono
          (le_sup_left : 𝔩 ≤ 𝔩 ⊔ 𝔨))) (Submodule.span_mono   (Set.image_mono (le_sup_right : 𝔨 ≤ 𝔩 ⊔ 𝔨))))
        rintro _ ⟨A, hA, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1    ((sup_le (fun _ => Submodule.mem_sup_left)
          (fun _ => Submodule.mem_sup_right) :               𝔩 ⊔ 𝔨 ≤ 𝔪) hA)
        exact Submodule.mem_sup.2 ⟨_, toCMemIntegralBound ha,            _, toCMemIntegralBound hb, by ext i j; simp [toC]⟩
      obtain ⟨𝔭, hP, -⟩ := (sizeInProof g r).2.1
      refine ⟨⟨h.1, fun A hA => (hP A).1 ((sup_le            (fun B hB => (hP B).2 (h.2.1 B hB))
        (fun B hB => (hP B).2 (hk.2.1 B hB)) :               𝔩 ⊔ 𝔨 ≤ 𝔭) hA), fun A hA => ?_⟩, ?_⟩
      · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1      (e3Impl.le (toCMemIntegralBound hA))
        exact e3Impl.ge (Submodule.mem_sup.2 ⟨_, mulMemU    h.2.2 ha, _, mulMemU hk.2.2 hb, by rw [← e]; noncomm_ring⟩)
      · show Module.finrank ℂ (evalEqCoeff _ T) + Module.finrank ℂ (evalEqCoeff _ T) = _
        rw [e2, integralBoundIdentity_3, e3Impl, Submodule.map_sup,         ← integralBoundIdentity_3, ← integralBoundIdentity_3]
        exact Submodule.finrank_sup_add_finrank_inf_eq       _ _
  · obtain ⟨a, ha, e⟩ := (integralBoundIdentity_3 𝔩 T).le hS
    have e1 : toC (analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℚ) S) = analyticAtIdentity 0 0 0 (matrixInProof_12 (matrixInProof_4 S)) := by
      rw [subringEqFromBlocks_2, subringEqFromBlocks_2]
      ext (i | i) (j | j) <;> obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;> simp [toC, matrixInProof_12, matrixInProof_4]
    have e2 : ev T (analyticAtIdentity 0 0 0 (matrixInProof_12 (matrixInProof_4 S))) = distBound_6 g (matrixInProof_12 (matrixInProof_4 S)) := by
      show matrixInProof_36 T * (_ : matrixSymplecticGroup (g + r) ℂ) * matrixInProof_37 T = _
      simp [subringEqFromBlocks_2, matrixInProof_36, matrixInProof_37, distBound_6, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    have e3Impl := Submodule.smul_mem _ (4 : ℂ)⁻¹ (stepMembershipMem h ha)
    rw [hp, e, ← e2, ← hp, (modelInProof g r T h.1).2.2.1] at e3Impl
    simp only [degreeOfEqMinpoly, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mulIdentity_1454] at e3Impl
    convert e3Impl using 1
    rw [e1]
    match_scalars
    ring_nf
    simp only [I_sq]
    ring

end OptimalSubvarieties.LieSubmoduleSubmoduleCondition
