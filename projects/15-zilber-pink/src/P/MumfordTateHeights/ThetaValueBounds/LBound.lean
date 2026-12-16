import P.MumfordTateHeights.ThetaValueBounds.Ext
import P.MumfordTateHeights.ThetaFunctions.CardMembershipHcomap

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open ThetaFunctions (subringIdentity detIdentity toSubmoduleInProof addSubmonoidInProof Std subalgebraEnd_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι] in
theorem mulVecDotProductEq_15 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (j : κ) :
    (fun i => (valuationLePow κ A *ᵥ x) (i, j)) = A *ᵥ fun i => x (i, j) := by
  ext i
  simp [valuationLePow, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [DecidableEq ι] in
theorem subringIdentityIdentity_13 (E : Matrix ι ι ℤ) (x y : ι × κ → ℝ) :
    subringIdentity (valuationLePow κ E) x y = ∑ j, subringIdentity E (fun i => x (i, j)) fun i => y (i, j) := by
  have : (valuationLePow κ E).map (Int.cast : ℤ → ℝ) = valuationLePow κ (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [subringIdentity, this, ← mulVecDotProductEq_15, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem mulIdentity_562 {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : valuationLePow κ A * valuationLePow κ A = -1 := by
  rw [valuationLePow, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)
theorem addSubmonoidInProof_4 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : addSubmonoidInProof E J) : addSubmonoidInProof (valuationLePow κ E) (valuationLePow κ J) where
  equivPerm_3 := by
    rw [valuationLePow, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.equivPerm_3)
  aevalIdentity := by
    rw [valuationLePow, det_blockDiagonal, Finset.prod_const]
    exact h.aevalIdentity.pow _
  sq := mulIdentity_562 h.sq
  sym x y := by simp only [subringIdentityIdentity_13, mulVecDotProductEq_15, h.sym fun i => x (i, _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    simp only [detIdentity, subringIdentityIdentity_13, mulVecDotProductEq_15]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (fun i => x (i, l)) 0
    exacts [by simp [e, subringIdentity], (h.pos _ e).le]
theorem stdInProof_5 {E : Matrix ι ι ℤ} (h : Std E) : Std (valuationLePow κ E) := ⟨mulIdentity_562 h.1, fun p q => by
  rw [valuationLePow, blockDiagonal_apply]
  split_ifs
  exacts [h.2 _ _, by simp]⟩
end

theorem submoduleMatrixEqU {K m n : Type} [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ}
    (h : x.map (Rat.cast : ℚ → K) ∈ submoduleMatrix_6 K U) : x ∈ U := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  have e : ∀ (f : K →ₗ[ℚ] ℚ) (x : Matrix m n ℚ), (x.map (Rat.cast : ℚ → K)).map f = f 1 • x := fun f x =>
    Matrix.ext fun i j => by rw [map_apply, map_apply, ← Rat.smul_one_eq_cast, map_smul]; exact mul_comm _ _
  have : ∀ y ∈ submoduleMatrix_6 K U, ∀ f : K →ₗ[ℚ] ℚ, y.map f ∈ U := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact fun f => e f x ▸ U.smul_mem _ hx
    | zero => exact fun f => Matrix.map_zero f (map_zero f) ▸ U.zero_mem
    | add a b _ _ p q => exact fun f => Matrix.map_add f (map_add f) a b ▸ U.add_mem (p f) (q f)
    | smul c a _ p => exact fun f => p (f ∘ₗ LinearMap.mulLeft ℚ c)
  simpa only [e, hf, one_smul] using this _ h f

theorem submoduleMatrixMembership (K : Type) {m n : Type} [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ submoduleMatrix_6 K U := Submodule.subset_span ⟨x, h, rfl⟩

variable {g r : ℕ}
theorem mulIdentity_4 {l m n : Type} [Fintype m] (x : Matrix l m ℚ) (y : Matrix m n ℚ) : matrixInProof_4 (x * y) = matrixInProof_4 x * matrixInProof_4 y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

theorem starIdentity_10 (logLeMul : ModelSequenceOfBlowupsCondition) {τ : Pt g} (h : τ ∈ pNeEval g) {U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)}
    (st : ∀ a ∈ SiegelModularVarieties.subDep τ, ∀ w ∈ U, a * w ∈ U) : ∀ w ∈ U, ofRealIdentity τ * matrixInProof_4 w ∈ submoduleMatrix_6 ℝ U := fun w hw =>
  (Submodule.span_le (p := (submoduleMatrix_6 ℝ U).comap (mulRightLinearMap _ ℝ (matrixInProof_4 w)))).2 (by
    rintro _ ⟨a, ha, rfl⟩
    change matrixInProof_4 a * matrixInProof_4 w ∈ submoduleMatrix_6 ℝ U
    rw [← mulIdentity_4]
    exact submoduleMatrixMembership ℝ (st a ha w hw)) ((logLeMul g).2.2.2.2 τ h).1.2.2

theorem uBound (f : Frame) {τ : Pt g} (h : τ ∈ pNeEval g) {v} {v₀ v₁ : OptimalSubvarieties.subringInProof_9 g r ℚ} {U U₁ : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} (m : SubDepMatrixCondition τ v v₀ U)
    (st : ∀ a ∈ SiegelModularVarieties.subDep τ, ∀ w ∈ U₁, a * w ∈ U₁) (hvImpl : v + matrixInProof_4 v₁ ∈ submoduleMatrix_6 ℝ U₁) : U ≤ U₁ := by
  have d := jSquaredOneApply f.hL1Impl f.frameInProof_26 (inrLeCard f.hL1Impl) g
  let c : OptimalSubvarieties.subringInProof_9 g r ℝ →ₗ[ℝ] idealMvPowerSeries_2 g × Fin r → ℝ := ⟨⟨fun x p => x p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ := Finite.exists_le fun p : _ × _ => |valuationLePow (Fin r) (-ofRealIdentity τ) p.1 p.2|
  obtain ⟨P, p1, p2, -, primrecGtPair, -⟩ := (ThetaFunctions.expIdentity_5 _).choose_spec _ _ ((submoduleMatrix_6 ℝ U₁).map c) X (addSubmonoidInProof_4 (d.2 τ h).1.mNePolynomial) (stdInProof_5 d.1)
    (fun i j => hX (i, j)) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, z, e0, hz⟩ := ThetaFunctions.aevalIdentity_34 (of fun p _ : idealMvPowerSeries_2 g × Fin r => y p.1 p.2)
      refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
        ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (submoduleMatrixMembership ℝ hy)), fun p => z p p, funext fun p => ?_⟩)
      change (e : ℝ) * (y p.1 p.2 : ℝ) = (z p p : ℝ)
      exact_mod_cast (Matrix.ext_iff.2 hz p p : (e : ℚ) * y p.1 p.2 = z p p)))) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨-ofRealIdentity τ * x, ?_, funext fun p => (congrFun (mulVecDotProductEq_15 (-ofRealIdentity τ) (c x) p.2) p.1).symm⟩
      refine (Submodule.span_le (p := (submoduleMatrix_6 ℝ U₁).comap (mulLeftLinearMap _ ℝ (-ofRealIdentity τ)))).2 ?_ hx
      rintro _ ⟨w, hw, rfl⟩
      change -ofRealIdentity τ * matrixInProof_4 w ∈ submoduleMatrix_6 ℝ U₁
      rw [Matrix.neg_mul]
      exact neg_mem (starIdentity_10 f.frameInProof_5 h st w hw))
  have k : ∀ x, ThetaFunctions.matrixInProof_4 (1 - P) *ᵥ x = x - ThetaFunctions.matrixInProof_4 P *ᵥ x := fun x => by
    rw [show ThetaFunctions.matrixInProof_4 (1 - P) = 1 - ThetaFunctions.matrixInProof_4 P from (map_sub ThetaFunctions.matrixInProof_82 _ _).trans (by rw [map_one]; rfl), sub_mulVec, one_mulVec]
  have cm : (1 - P) ∈ subalgebraEnd_2 (valuationLePow (Fin r) (-ofRealIdentity τ)) := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show _ * ThetaFunctions.matrixInProof_4 P = _ from primrecGtPair]
  have z := (k _).trans (sub_eq_zero.2 (p2 _ (Submodule.mem_map_of_mem hvImpl)).symm)
  generalize 1 - P = Q at k cm z
  intro w hw
  obtain ⟨y, hy, e⟩ := p1 (c (matrixInProof_4 w))
  suffices H : ThetaFunctions.matrixInProof_4 Q *ᵥ c (matrixInProof_4 w) = 0 by
    obtain rfl : y = matrixInProof_4 w := Matrix.ext fun i j => congrFun (e.trans (sub_eq_zero.1 ((k _).symm.trans H)).symm) (i, j)
    exact submoduleMatrixEqU (K := ℝ) hy
  clear hy e p1 p2 primrecGtPair k hX d f h st hvImpl
  ext ⟨a, b⟩
  have := congrFun (m.2.2 (fun j => of fun i' i => Q (i', b) (i, j)) (fun j => Matrix.ext fun i' i => by
    simpa [valuationLePow, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, ThetaFunctions.matrixInProof_4, -Fintype.sum_sum_type] using
      Matrix.ext_iff.2 cm (i', b) (i, j)) ⟨fun i => -∑ p, Q (i, b) p * v₁ p.1 p.2, funext fun i => by
    have := congrFun z (i, b)
    simp only [mulVec, dotProduct, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_eq_zero_iff_eq_neg,
      Pi.zero_apply] at this
    rw [Fintype.sum_prod_type_right] at this
    rw [Finset.sum_apply]
    push_cast
    exact this⟩ w hw) a
  rw [Finset.sum_apply] at this
  change ∑ p, (Q (a, b) p : ℝ) * (w p.1 p.2 : ℝ) = 0
  rw [Fintype.sum_prod_type_right]
  exact_mod_cast this

theorem matrixMemSubmoduleMatrix_5 {L : Sub r} {x : subalgebraInProof_3 r ℝ} (h : x ∈ submoduleMatrix_6 ℝ L) : matrixInProof_12 x ∈ submoduleMatrix_6 ℂ L :=
  (Submodule.span_le (p := ((submoduleMatrix_6 ℂ L).restrictScalars ℝ).comap ofRealCLM.toLinearMap.mapMatrix)).2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact submoduleMatrixMembership ℂ hy) h

theorem matrixMemSubmoduleMatrix_2 {U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} {L : Sub r} {v} (h : ∀ w ∈ U, bkImpl v w ∈ L) {x} (hx : x ∈ submoduleMatrix_6 ℝ U) :
    bkImpl (matrixInProof_4 v) x ∈ submoduleMatrix_6 ℝ L := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have j : J (Fin g) ℝ = matrixInProof_4 (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [matrixInProof_4, J, one_apply] <;> split_ifs <;> simp
    convert submoduleMatrixMembership ℝ (h w hw)
    rw [bkImpl, bkImpl, Matrix.map_sub _ Rat.cast_sub, j]
    change _ = matrixInProof_4 _ - matrixInProof_4 _
    rw [mulIdentity_4, mulIdentity_4, mulIdentity_4, mulIdentity_4]
    rfl
  | zero => simp [bkImpl]
  | add a b _ _ p q =>
    convert add_mem p q using 1
    simp only [bkImpl, transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  | smul c a _ p =>
    convert Submodule.smul_mem _ c p using 1
    simp only [bkImpl, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem lBound_16 {s : Pt r} {U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} {s₀ L} (m : IsSymmMatrixCondition_5 s U s₀ L) {s₁ : subalgebraInProof_3 r ℚ} {L₁ : Sub r}
    (subIsSymm : ∀ S ∈ L₁, S.IsSymm) (b : ∀ w ∈ U, ∀ w' ∈ U, bkImpl w w' ∈ L₁) (hs : s + matrixInProof_12 (matrixInProof_4 s₁) ∈ submoduleMatrix_6 ℂ L₁) : L ≤ L₁ := by
  refine fun S hS => (ThetaFunctions.matrixEqU_2 L₁).le fun y hy => ?_
  obtain ⟨e, z, e0, hz⟩ := ThetaFunctions.aevalIdentity_34 y
  have t : ∀ Y : subalgebraInProof_3 r ℚ, Y.IsSymm → ((z + zᵀ).map Int.cast * Y).trace = (2 * e) * (y * Y).trace := fun Y h => by
    change (ThetaFunctions.isAlgebraicIff _ * Y).trace = _
    rw [ThetaFunctions.addIdentity_75, add_mul, trace_add, ← trace_transpose (ThetaFunctions.isAlgebraicIff zᵀ * Y), transpose_mul, h.eq, trace_mul_comm Y,
      show (ThetaFunctions.isAlgebraicIff zᵀ)ᵀ = ThetaFunctions.isAlgebraicIff z from rfl, ← hz, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have o : ∀ Y ∈ L₁, ((z + zᵀ).map Int.cast * Y).trace = 0 := fun Y h => by rw [t Y (subIsSymm Y h), hy Y h, mul_zero]
  have c : ∀ Y : subalgebraInProof_3 r ℚ, ((z + zᵀ).map (Int.cast : ℤ → ℂ) * matrixInProof_12 (matrixInProof_4 Y)).trace = (((z + zᵀ).map Int.cast * Y).trace : ℚ) :=
    fun Y => by simp [Matrix.trace, mul_apply, matrixInProof_12, matrixInProof_4]
  have := m.2.2.2.2 (z + zᵀ) ⟨isSymm_add_transpose_self z, fun w hw w' hw' => o _ (b w hw w' hw')⟩ ⟨-_, by
    rw [Rat.cast_neg, ← c s₁, ← add_eq_zero_iff_eq_neg, ← trace_add, ← mul_add]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ _))).2 ?_ hs
    rintro _ ⟨Y, hY, rfl⟩
    exact (c Y).trans (by rw [o Y hY, Rat.cast_zero])⟩ S hS
  rw [t S (m.2.1 S hS), trace_mul_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end OptimalSubvarieties.ThetaValueBounds
