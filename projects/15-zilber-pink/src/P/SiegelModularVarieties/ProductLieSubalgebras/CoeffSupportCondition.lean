import P.SiegelModularVarieties.ProductLieSubalgebras.EvalIffAeval
import P.SiegelModularVarieties.ProductLieSubalgebras.CardEqMatrix
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.G
open Matrix Complex SiegelModularVarieties Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd Dv FamImpl kroneckerMapCast_2 kroneckerMapCast spanInsert submoduleInProof_67 Dd mulAutConj valuationStrictBound ArithmeticSubmoduleMatrixCondition SubGenBotBotMemCases)
open SiegelModularVarieties.GaloisOrbitLemmas.G hiding detNeAlgebraMap sMemEval
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K : Type} [Field K] [CharZero K] {m n k : Type} [Fintype n]
def matrixInProof_89 (A : Matrix m n K) : Matrix n k K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => A * Y, Matrix.mul_add A⟩, fun c Y => Matrix.mul_smul A c Y⟩
def matrixInProof_60 (B : Matrix n k K) : Matrix m n K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => Y * B, fun X Y => Matrix.add_mul X Y B⟩, fun c Y => Matrix.smul_mul c Y B⟩
theorem submoduleMatrixMembership_3 {U : Submodule ℚ (Matrix m n ℚ)} {V : Submodule ℚ (Matrix n k ℚ)} {W : Submodule ℚ (Matrix m k ℚ)}
    (h : ∀ A ∈ U, ∀ b ∈ V, A * b ∈ W) : ∀ Y ∈ submoduleMatrix_6 K U, ∀ z ∈ submoduleMatrix_6 K V, Y * z ∈ submoduleMatrix_6 K W := fun Y hY z hz =>
  vMembership_3 (matrixInProof_60 z) _ (fun A hA => vMembership_3 (matrixInProof_89 (matrixInProof_23 K A)) _ (fun b hb => by
    have := submoduleMatrixMembership (K := K) (h A hA b hb)
    rwa [matrixIdentity_79] at this) z hz) Y hY
theorem matrixEqTrace_5 (A : Matrix n n ℚ) : (matrixInProof_23 K A).trace = (A.trace : ℚ) := by simp [trace]
omit [Fintype n] in
theorem matrixMemV {W : Type} [AddCommGroup W] [Module K W] {s : Set (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ s, f (matrixInProof_23 K A) ∈ V) : ∀ A ∈ Submodule.span ℚ s, f (matrixInProof_23 K A) ∈ V := fun A hA => by
  induction hA using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [matrixEqZero_18, map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [matrixIdentity_179, map_add]; exact add_mem a b
  | smul c x _ a => rw [matrixIdentity_131, map_smul]; exact V.smul_mem _ a
theorem xEqZero_49 [Fintype k] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : Matrix n k ℝ} (h : (xᵀ * Q * x).trace = 0) : x = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same x).trace_eq_zero_iff.1 h
  ext i j
  by_contra h0
  have p := hQ.dotProduct_mulVec_pos (x := fun i => x i j) fun e => h0 (congrFun e i)
  rw [Matrix.mul_assoc] at this
  exact p.ne' (congrFun (congrFun this j) j)
end
theorem submoduleMembership_28 {U V W : Lie g} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ submoduleInProof_2 U, ∀ Z ∈ submoduleInProof_2 V, Y * Z - Z * Y ∈ submoduleInProof_2 W :=
  submoduleMatrixMembership_2 (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
section
variable (l1 : coefficientNormImpl) {τ : Pt g} {κ : Type} [Fintype κ]
include l1
theorem mulEqZero (hτ : τ ∈ pNeEval g) {W : Submodule ℚ (Matrix (idealMvPowerSeries_2 g) κ ℚ)} (hW : ∀ w ∈ W, ofRealIdentity τ * matrixInProof_23 ℝ w ∈ submoduleMatrix_6 ℝ W) {x}
    (hx : x ∈ W) (h : ∀ w ∈ W, (xᵀ * J (Fin g) ℚ * w).trace = 0) : x = 0 := by
  have : ((matrixInProof_23 ℝ x)ᵀ * J (Fin g) ℝ * (ofRealIdentity τ * matrixInProof_23 ℝ x)).trace = 0 :=
    vMembership_3 (traceLinearMap κ ℝ ℝ ∘ₗ matrixInProof_89 ((matrixInProof_23 ℝ x)ᵀ * J (Fin g) ℝ)) ⊥ (fun w hw => by
      have := matrixEqTrace_5 (K := ℝ) (xᵀ * J (Fin g) ℚ * w)
      rw [h w hw, matrixIdentity_79, matrixIdentity_79, matrixIdentity_96, Rat.cast_zero] at this
      exact this) _ (hW x hx)
  refine injectiveMatrix_2 (K := ℝ) ((xEqZero_49 ((l1 g).1 τ hτ).2.2.1 ?_).trans matrixEqZero_18.symm)
  rw [matrixInProof_17, Matrix.mul_neg, Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
theorem mulEqSubring {𝒰 : Lie g} (hn : SiegelModularVarieties.SubSubmoduleCondition 𝒰 τ) {B : Submodule ℚ (Matrix (idealMvPowerSeries_2 g) κ ℚ)} (h1 : ∀ x ∈ 𝒰, ∀ b ∈ B, x * b ∈ B)
    (h2 : ∀ w ∈ B, ofRealIdentity τ * matrixInProof_23 ℝ w ∈ submoduleMatrix_6 ℝ B) : ∀ b ∈ B, ∃ b₁ ∈ Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w},
      ∀ x ∈ 𝒰, x * (b - b₁) = 0 := fun b hb => by
  set W := Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w}
  have le : W ≤ B := Submodule.span_le.2 (by rintro _ ⟨x, hx, w, hw, rfl⟩; exact h1 x hx w hw)
  have m := submoduleMatrixMembership_3 (K := ℝ) (U := 𝒰.toSubmodule) (V := B) (W := W) fun x hx w hw => Submodule.subset_span ⟨x, hx, w, hw, rfl⟩
  have hW : ∀ w ∈ W, ofRealIdentity τ * matrixInProof_23 ℝ w ∈ submoduleMatrix_6 ℝ W := matrixMemV (matrixInProof_89 (ofRealIdentity τ)) _ (by
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have := add_mem (m _ (hn.2.2 x hx) _ (submoduleMatrixMembership hw)) (m _ (submoduleMatrixMembership hx) _ (h2 w hw))
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc] at this
    change ofRealIdentity τ * (matrixInProof_23 ℝ x * matrixInProof_23 ℝ w) - matrixInProof_23 ℝ x * (ofRealIdentity τ * matrixInProof_23 ℝ w) + matrixInProof_23 ℝ x * (ofRealIdentity τ * matrixInProof_23 ℝ w) ∈ submoduleMatrix_6 ℝ W at this
    rw [sub_add_cancel] at this
    rw [matrixIdentity_79]; exact this)
  let FInProof : LinearMap.BilinForm ℚ (Matrix (idealMvPowerSeries_2 g) κ ℚ) := LinearMap.mk₂ ℚ (fun b b' => (bᵀ * J (Fin g) ℚ * b').trace)
    (fun _ _ _ => by simp [Matrix.add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add])
    fun _ _ _ => by simp
  have ratFuncEqTop : FInProof.IsRefl := fun x y h => by
    change (yᵀ * J (Fin g) ℚ * x).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
      trace_neg, neg_eq_zero, ← Matrix.mul_assoc]
    exact h
  have co := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := W) ratFuncEqTop).2 (Submodule.disjoint_def.2 fun x hx ho =>
    mulEqZero l1 hn.1 hW hx fun w hw => ratFuncEqTop _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 ho w hw))
  obtain ⟨b₁, k1Impl, b₂, k2Impl, rfl⟩ := Submodule.mem_sup.1 (co.sup_eq_top ▸ Submodule.mem_top (x := b))
  refine ⟨b₁, k1Impl, fun x hx => mulEqZero l1 hn.1 h2 (h1 x hx _ (sub_mem hb (le k1Impl))) fun w hw => ?_⟩
  have : (b₂ᵀ * J (Fin g) ℚ * (x * w)).trace = 0 :=
    ratFuncEqTop _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 k2Impl _ (Submodule.subset_span ⟨x, hx, w, hw, rfl⟩))
  rw [add_sub_cancel_left, transpose_mul, Matrix.mul_assoc b₂ᵀ, eq_neg_of_add_eq_zero_left (hn.2.1 x hx), Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
end
structure CoeffSupportCondition (𝒰 : Lie g) (ε : matrixSymplecticGroup g ℚ) : Prop where
  idem : ε * ε = ε
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  unit : ∀ y ∈ submoduleInProof_2 𝒰, matrixInProof_23 ℝ ε * y = y
  kill : ∀ (κ : Type) (b : Matrix (idealMvPowerSeries_2 g) κ ℝ), (∀ x ∈ 𝒰, matrixInProof_23 ℝ x * b = 0) → matrixInProof_23 ℝ ε * b = 0
  comm : ∀ A : matrixSymplecticGroup g ℚ, (∀ y ∈ submoduleInProof_2 𝒰, matrixInProof_23 ℝ A * y - y * matrixInProof_23 ℝ A ∈ submoduleInProof_2 𝒰) → A * ε = ε * A
theorem inlEqOne (l1 : coefficientNormImpl) {τ : Pt g} {𝒰 : Lie g} (hn : SiegelModularVarieties.SubSubmoduleCondition 𝒰 τ) : ∃ ε, CoeffSupportCondition 𝒰 ε := by
  obtain ⟨ε, e1, e2⟩ := mulEqSubring l1 hn (κ := idealMvPowerSeries_2 g) (B := ⊤) (fun _ _ _ _ => trivial) (fun _ _ => submoduleMatrixIff.2 fun _ => trivial) 1 trivial
  have hLe_87 : ∀ (κ : Type) (Y : Matrix κ (idealMvPowerSeries_2 g) ℝ), (∀ x ∈ 𝒰, Y * matrixInProof_23 ℝ x = 0) → Y * matrixInProof_23 ℝ ε = 0 := fun κ Y h =>
    matrixMemV (matrixInProof_89 Y) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change Y * matrixInProof_23 ℝ (x * w) = 0
      rw [matrixIdentity_79, ← Matrix.mul_assoc, h x hx, Matrix.zero_mul]) ε e1
  have hJImpl := J_squared (Fin g) ℚ
  have a1 : ∀ x ∈ 𝒰, (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * x = 0 := fun x hx => by
    have := congrArg transpose (e2 x hx)
    have s := hn.2.1 x hx
    rw [transpose_mul, transpose_sub, transpose_one, transpose_zero] at this
    unfold SubringIsHomogeneousOneData at s
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ - (1 - εᵀ) * s
  have a2 : (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * ε = 0 := injectiveMatrix_2 (K := ℝ) (by
    rw [matrixIdentity_79, matrixEqZero_18]; exact hLe_87 _ _ fun x hx => by rw [← matrixIdentity_79, a1 x hx, matrixEqZero_18])
  have adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε := by
    have := congrArg transpose a2
    rw [transpose_mul, transpose_sub, transpose_mul, transpose_transpose, J_transpose, transpose_zero] at this
    linear_combination (norm := noncomm_ring) a2 + this
  have u1 : ∀ y ∈ submoduleInProof_2 𝒰, (1 - matrixInProof_23 ℝ ε) * y = 0 := uMembership_3 (LinearMap.mulLeft ℝ _) ⊥ fun x hx => by
    change _ * matrixInProof_23 ℝ x = 0
    rw [← matrixEqOne_14, ← matrixIdentity_100, ← matrixIdentity_79, ← matrixEqZero_18]; congr 1
    linear_combination (norm := noncomm_ring) J (Fin g) ℚ * a1 x hx - J (Fin g) ℚ * adj * x + hJImpl * (1 - ε) * x
  have primrecGtUnpair : ∀ y ∈ submoduleInProof_2 𝒰, y * (1 - matrixInProof_23 ℝ ε) = 0 := uMembership_3 (LinearMap.mulRight ℝ _) ⊥ fun x hx => by
    change matrixInProof_23 ℝ x * _ = 0
    rw [← matrixEqOne_14, ← matrixIdentity_100, ← matrixIdentity_79, e2 x hx, matrixEqZero_18]
  have realInProof_67 : ∀ (κ : Type) (b : Matrix (idealMvPowerSeries_2 g) κ ℝ), (∀ x ∈ 𝒰, matrixInProof_23 ℝ x * b = 0) → matrixInProof_23 ℝ ε * b = 0 := fun κ b h => by
    have := hLe_87 κ (bᵀ * J (Fin g) ℝ) fun x hx => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (matrixInProof_631 (K := ℝ) (hn.2.1 x hx)), Matrix.mul_neg, ← Matrix.mul_assoc,
        ← transpose_mul, h x hx]; simp
    rw [Matrix.mul_assoc, ← matrixIdentity_96, ← matrixIdentity_79, ← adj, matrixIdentity_79, matrixIdentity_96, ← Matrix.mul_assoc] at this
    have k := congrArg (· * J (Fin g) ℝ) this
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at k
    rw [← transpose_eq_zero, transpose_mul]; exact k
  refine ⟨ε, ?_, adj, fun y hy => ?_, realInProof_67, fun A h => injectiveMatrix_2 (K := ℝ) ?_⟩
  · linear_combination (norm := noncomm_ring) J (Fin g) ℚ * adj * ε - J (Fin g) ℚ * a2 + hJImpl * (ε * ε - ε)
  · linear_combination (norm := noncomm_ring) -u1 y hy
  · have b1Impl := hLe_87 _ ((1 - matrixInProof_23 ℝ ε) * matrixInProof_23 ℝ A) fun x hx => by
      have m : matrixInProof_23 ℝ x ∈ submoduleInProof_2 𝒰 := toRMemSubmodule_2 hx
      linear_combination (norm := noncomm_ring) u1 _ (h _ m) + u1 _ m * matrixInProof_23 ℝ A
    have b2Impl := realInProof_67 _ (matrixInProof_23 ℝ A * (1 - matrixInProof_23 ℝ ε)) fun x hx => by
      have m : matrixInProof_23 ℝ x ∈ submoduleInProof_2 𝒰 := toRMemSubmodule_2 hx
      linear_combination (norm := noncomm_ring) matrixInProof_23 ℝ A * primrecGtUnpair _ m - primrecGtUnpair _ (h _ m)
    rw [matrixIdentity_79, matrixIdentity_79]
    linear_combination (norm := noncomm_ring) b1Impl - b2Impl

theorem zIdentity_24 (l1 : coefficientNormImpl) {τ : Pt g} (hτ : τ ∈ pNeEval g) {z : matrixSymplecticGroup g ℝ} (h : z * ofRealIdentity τ = ofRealIdentity τ * z) :
    (zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace ≤ 0 ∧ ((zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace = 0 → z = 0) := by
  by_cases h0 : z = 0
  · simp [h0]
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := tracePos a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have hJImpl := J_squared (Fin g) ℝ
  rw [Matrix.inv_eq_right_inv (B := -(ofRealIdentity τ * J (Fin g) ℝ)) (by
    unfold matrixInProof_17; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - hJImpl), transpose_transpose,
    show zᵀ * matrixInProof_17 τ * z * -(ofRealIdentity τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold matrixInProof_17
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * ofRealIdentity τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this
  exact ⟨by linarith, fun e => by linarith⟩
theorem traceIdentity_37 (x : matrixSymplecticGroup g ℝ) : (J (Fin g) ℝ * x * J (Fin g) ℝ).trace = -x.trace := by
  rw [trace_mul_comm, ← mul_assoc, J_squared]; simp
theorem oneLtLog (l1 : coefficientNormImpl) (addBound_3 : LieSubmoduleCondition) {𝔩 : Lie g} {τ : Pt g} (hn : SiegelModularVarieties.SubSubmoduleCondition 𝔩 τ) {X : matrixSymplecticGroup g ℝ}
    (h : ∀ Y ∈ submoduleInProof_2 𝔩, X * Y - Y * X ∈ submoduleInProof_2 𝔩) : ∃ z, X - z ∈ submoduleInProof_2 𝔩 ∧ (∀ Y ∈ submoduleInProof_2 𝔩, z * Y = Y * z ∧ (z * Y).trace = 0) ∧
      (ofRealIdentity τ * X + X * ofRealIdentity τ = 0 → ofRealIdentity τ * z + z * ofRealIdentity τ = 0) := by
  obtain ⟨-, a2, ⟨N, a3⟩, a4Impl, -, ackBound_3⟩ := addBound_3 g 𝔩 τ hn
  obtain ⟨v, hp⟩ := (a4Impl N).1 a3
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := ackBound_3 N v hp
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  generalize eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) = e at *
  have m := (submoduleInProof_2 𝔩).smul_mem (N : ℝ)⁻¹ (b1Impl X)
  have colIdentity := submoduleMembership_28 (U := 𝔩) fun _ a _ b => wMembership a b
  have o : ∀ Y ∈ submoduleInProof_2 𝔩, ((X - (N : ℝ)⁻¹ • e X) * Y).trace = 0 := fun Y hY => by
    rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, b3Impl, b2Impl Y hY, mul_smul_comm, trace_smul, smul_smul,
      inv_mul_cancel₀ hN, one_smul, sub_self]
  refine ⟨X - (N : ℝ)⁻¹ • e X, by rwa [sub_sub_cancel], fun Y hY => ⟨sub_eq_zero.1 (a2 _ ?_ fun Z hZImpl => ?_), o Y hY⟩,
    fun k => ?_⟩
  · convert sub_mem (h Y hY) (colIdentity _ m Y hY) using 1
    generalize (N : ℝ)⁻¹ • e X = X'
    noncomm_ring
  · rw [← o _ (colIdentity Y hY Z hZImpl)]
    generalize X - (N : ℝ)⁻¹ • e X = z
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm Y, mul_assoc]
  · have s := ((l1 g).1 τ hn.1).1
    have e1 : ofRealIdentity τ * ((2⁻¹ : ℝ) • (X * ofRealIdentity τ)) - (2⁻¹ : ℝ) • (X * ofRealIdentity τ) * ofRealIdentity τ = X := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, show ofRealIdentity τ * (X * ofRealIdentity τ) - X * ofRealIdentity τ * ofRealIdentity τ = X + X by
        linear_combination (norm := noncomm_ring) k * ofRealIdentity τ - 2 * X * s]
      module
    have e2 := b4Impl ((2⁻¹ : ℝ) • (X * ofRealIdentity τ))
    rw [e1] at e2
    have e3Impl : ofRealIdentity τ * e X + e X * ofRealIdentity τ = 0 := by
      rw [e2]
      generalize e ((2⁻¹ : ℝ) • (X * ofRealIdentity τ)) = y
      linear_combination (norm := noncomm_ring) s * y - y * s
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_add_sub_comm, ← smul_add, k, e3Impl]; simp
theorem submoduleSubmoduleIdentity {𝔪 : Lie g} {τ : Pt g} (h : SiegelModularVarieties.IntegralIdentityLogCondition 𝔪 τ) : SiegelModularVarieties.SubSubmoduleCondition 𝔪 τ :=
  ⟨h.1, h.2.1, fun _ hA => submoduleMembership_28 (fun _ a _ b => wMembership a b) _ h.2.2 _ (toRMemSubmodule_2 hA)⟩
theorem xIdentity_63 (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) {𝔪 : Lie g} {τ : Pt g} (h : SiegelModularVarieties.IntegralIdentityLogCondition 𝔪 τ) {x : matrixSymplecticGroup g ℚ} (x1 : SubringIsHomogeneousOneData x)
    (x2Impl : x * x = 0) (powBoundInProof_2 : x ∈ 𝔪.normalizer) : x ∈ 𝔪 := by
  obtain ⟨z, z1Impl, z2Impl, -⟩ := oneLtLog l1 addBound_3 (submoduleSubmoduleIdentity h) (submoduleMembership_28 (fun _ a => normalizerIffMul_2.1 a) (matrixInProof_23 ℝ x) (toRMemSubmodule_2 powBoundInProof_2))
  have s := transposeSubLinearCombination (matrixInProof_631 (K := ℝ) x1) (submoduleInProof_147 logLeMul h.2.1 z1Impl)
  rw [sub_sub_cancel] at s
  have powBoundInProof_8 : matrixInProof_23 ℝ x * matrixInProof_23 ℝ x = 0 := by rw [← matrixIdentity_79, x2Impl, matrixEqZero_18]
  obtain ⟨c1, c2⟩ := z2Impl _ z1Impl
  have t : (z * matrixInProof_23 ℝ x).trace = 0 := (isNilpotent_trace_of_isNilpotent ⟨2, by
    linear_combination (norm := noncomm_ring) z * z * powBoundInProof_8 - z * c1 * matrixInProof_23 ℝ x⟩).eq_zero
  rw [mul_sub, trace_sub, t, zero_sub] at c2
  have := (zIdentity_24 l1 h.1 (z2Impl _ h.2.2).1).2 (by
    rw [eq_neg_of_add_eq_zero_left s, neg_mul, neg_mul, trace_neg, mul_assoc (J (Fin g) ℝ) z z, traceIdentity_37, c2, neg_zero])
  rw [this, sub_zero] at z1Impl
  exact aMemU (U := 𝔪.toSubmodule) z1Impl
theorem idealEqLog (logLeMul : ModelSequenceOfBlowupsCondition) {τ : Pt g} (hτ : τ ∈ pNeEval g) {A : matrixSymplecticGroup g ℚ} (h : matrixInProof_23 ℝ A * ofRealIdentity τ - ofRealIdentity τ * matrixInProof_23 ℝ A ∈ submoduleInProof_2 (SiegelModularVarieties.subDep τ)) :
    A ∈ (SiegelModularVarieties.subDep τ).normalizer := normalizerIffMul_2.2 fun _ hb =>
  (((logLeMul g).2.2.2.2 τ hτ).2 (mulEqDiagonal A (SiegelModularVarieties.subDep τ)) (yMemSubmoduleMatrix ((logLeMul g).2.2.2.2 τ hτ).1.2.2 h) hb).2
theorem yMemSubmodule_5 {𝔪 : Lie g} {j Y : matrixSymplecticGroup g ℝ} (s : j * j = -1) (hj : j ∈ submoduleInProof_2 𝔪) (a : j * Y + Y * j = 0)
    (h : Y * j - j * Y ∈ submoduleInProof_2 𝔪) : Y ∈ submoduleInProof_2 𝔪 := by
  refine ((submoduleInProof_2 𝔪).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert submoduleMembership_28 (fun _ a _ b => wMembership a b) _ hj _ h using 1
  linear_combination (norm := noncomm_ring) s * Y + 3 * Y * s - 2 * a * j
theorem trdegBound_3 {A : matrixSymplecticGroup g ℝ} (h : A + A = 0) : A = 0 := by
  rw [← two_smul ℝ] at h; simpa using h
theorem normLePadicAlgCl (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) {𝒰 : Lie g} {τ : Pt g} (hn : SiegelModularVarieties.SubSubmoduleCondition 𝒰 τ) {Y x : matrixSymplecticGroup g ℝ}
    (a : ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0) (c : ∀ y ∈ submoduleInProof_2 𝒰, Y * y = y * Y) (hx : x ∈ submoduleInProof_2 𝒰) (x2Impl : x * x = 0) : x * Y = 0 := by
  obtain ⟨s, -, a3, -⟩ := (l1 g).1 τ hn.1
  have m := (addBound_3 g 𝒰 τ hn).1 x hx
  have c1 := c _ hx
  have c2 := c _ (add_mem hx m)
  have c3Impl := c _ (submoduleMembership_17 hn.2.2 x hx)
  have flipCondition := submoduleInProof_147 logLeMul hn.2.1 (sub_mem hx m)
  unfold SubringIsHomogeneousOneData at flipCondition
  have p0 : (x + ofRealIdentity τ * x * ofRealIdentity τ) * Y = 0 := trdegBound_3 (by
    generalize ofRealIdentity τ = j at *
    linear_combination (norm := noncomm_ring) j * c3Impl - c2 + s * x * Y - a * (j * x - x * j) + Y * s * x)
  have mulEqAdd : (x - ofRealIdentity τ * x * ofRealIdentity τ) * ofRealIdentity τ = ofRealIdentity τ * (x - ofRealIdentity τ * x * ofRealIdentity τ) := by
    linear_combination (norm := noncomm_ring) s * x * ofRealIdentity τ - ofRealIdentity τ * x * s
  have kkImpl : (x - ofRealIdentity τ * x * ofRealIdentity τ) * (x - ofRealIdentity τ * x * ofRealIdentity τ) * Y = 0 := by
    generalize ofRealIdentity τ * x * ofRealIdentity τ = u at *
    linear_combination (norm := noncomm_ring) 4 * x2Impl * Y - (x - u) * p0 - 2 * p0 * x + 2 * (x + u) * c1
  have mvPolynomialInProof : (x - ofRealIdentity τ * x * ofRealIdentity τ) * Y = 0 := xEqZero_49 a3 (by
    generalize x - ofRealIdentity τ * x * ofRealIdentity τ = k at *
    rw [← trace_zero (idealMvPowerSeries_2 g) ℝ, transpose_mul, matrixInProof_17]; congr 1
    linear_combination (norm := noncomm_ring) Yᵀ * J (Fin g) ℝ * mulEqAdd * k * Y + Yᵀ * J (Fin g) ℝ * ofRealIdentity τ * kkImpl
      - Yᵀ * flipCondition * ofRealIdentity τ * k * Y)
  exact trdegBound_3 (by linear_combination (norm := noncomm_ring) p0 + mvPolynomialInProof)

end OptimalSubvarieties.ThetaGaloisOrbits.G
