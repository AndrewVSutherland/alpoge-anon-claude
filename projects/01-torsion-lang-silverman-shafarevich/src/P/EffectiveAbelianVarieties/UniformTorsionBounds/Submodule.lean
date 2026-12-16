import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie
import P.MumfordTateHeights.ThetaFunctions.CardMatrix
import P.MumfordTateHeights.ThetaFunctions.MvPolynomial

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SubalgebraEndMatrixCondition
open Matrix
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity)
open SiegelOptimalBounds (ContainsSpecialLinearImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem singleIdentity_12 {κ : Type} [DecidableEq κ] : adjoinEqA ℝ (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrixEqZero_162 {α β : Type} : adjoinEqA ℝ (0 : Matrix α β ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem fromBlocksIdentity_13 {α β γ δ : Type} (A : Matrix α γ ℤ) (B : Matrix α δ ℤ) (C : Matrix β γ ℤ)
    (D : Matrix β δ ℤ) : adjoinEqA ℝ (fromBlocks A B C D) = fromBlocks (adjoinEqA ℝ A) (adjoinEqA ℝ B) (adjoinEqA ℝ C) (adjoinEqA ℝ D) :=
  fromBlocks_map _ _ _ _ _

theorem fromBlocksIdentity_39 {ι κ : Type} (A A' : Matrix ι ι ℤ) (B B' : Matrix ι κ ℤ) (C C' : Matrix κ ι ℤ) (D D' : Matrix κ κ ℤ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem fromBlocksEqTrace_2 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem subgroupIffMul {ι : Type} [Fintype ι] [DecidableEq ι] (L : EvenAevalIdentityValuationData Unit ι) (x : Matrix ι ι ℤ) :
    x ∈ Hom L L (⊥ : Subgroup Unit) ↔ adjoinEqA ℝ x * L.j = L.j * adjoinEqA ℝ x := by
  show (adjoinEqA ℝ x * L.j = L.j * adjoinEqA ℝ x ∧ ∀ s ∈ (⊥ : Subgroup Unit), adjoinEqA subringZMod x * L.ρ s = L.ρ s * adjoinEqA subringZMod x) ↔ _
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun s _ => ?_⟩⟩
  rw [Subsingleton.elim s 1, map_one, Matrix.mul_one, Matrix.one_mul]

theorem traceIdentity_76 {ι : Type} [Fintype ι] [DecidableEq ι] (L : EvenAevalIdentityValuationData Unit ι) (N : ℕ) : Proj (Hom L L ⊥) N ↔ (0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y,
    adjoinEqA ℝ y * L.j = L.j * adjoinEqA ℝ y ∧ ∀ z, adjoinEqA ℝ z * L.j = L.j * adjoinEqA ℝ z → ((N • x - y) * z).trace = 0) := by
  simp only [Proj, subgroupIffMul]

theorem mulIdentity_1541 {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * -C = -C * A) : A * C = C * A := by
  rwa [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h

theorem mulIdentity_1055 {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * C = C * A) : A * -C = -C * A := by
  rw [Matrix.mul_neg, Matrix.neg_mul, h]

theorem traceEqZero_21 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j : Matrix ι ι ℝ} {M : Matrix κ κ ℝ} (a : Matrix κ ι ℤ) (b : Matrix ι κ ℤ)
    (hba : b * a = 1) (ha : adjoinEqA ℝ a * j = M * adjoinEqA ℝ a) (hb : adjoinEqA ℝ b * M = j * adjoinEqA ℝ b) {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, adjoinEqA ℝ y * M = M * adjoinEqA ℝ y ∧
      ∀ z, adjoinEqA ℝ z * M = M * adjoinEqA ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y, adjoinEqA ℝ y * j = j * adjoinEqA ℝ y ∧
      ∀ z, adjoinEqA ℝ z * j = j * adjoinEqA ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨y, hy, hyz⟩ := h.2 (a * x * b)
  refine ⟨b * y * a, ?_, fun z hz => ?_⟩
  · simp only [mulIdentity_14]
    calc adjoinEqA ℝ b * adjoinEqA ℝ y * adjoinEqA ℝ a * j = adjoinEqA ℝ b * (adjoinEqA ℝ y * M) * adjoinEqA ℝ a := by
          rw [Matrix.mul_assoc _ (adjoinEqA ℝ a), ha]; simp only [Matrix.mul_assoc]
      _ = adjoinEqA ℝ b * M * adjoinEqA ℝ y * adjoinEqA ℝ a := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = j * (adjoinEqA ℝ b * adjoinEqA ℝ y * adjoinEqA ℝ a) := by rw [hb]; simp only [Matrix.mul_assoc]
  · have hw : adjoinEqA ℝ (a * z * b) * M = M * adjoinEqA ℝ (a * z * b) := by
      simp only [mulIdentity_14]
      calc adjoinEqA ℝ a * adjoinEqA ℝ z * adjoinEqA ℝ b * M = adjoinEqA ℝ a * (adjoinEqA ℝ z * j) * adjoinEqA ℝ b := by
            rw [Matrix.mul_assoc _ (adjoinEqA ℝ b), hb]; simp only [Matrix.mul_assoc]
        _ = adjoinEqA ℝ a * j * adjoinEqA ℝ z * adjoinEqA ℝ b := by rw [hz]; simp only [Matrix.mul_assoc]
        _ = M * (adjoinEqA ℝ a * adjoinEqA ℝ z * adjoinEqA ℝ b) := by rw [ha]; simp only [Matrix.mul_assoc]
    have e1 : (a * x * b * (a * z * b)).trace = (x * z).trace := by
      rw [show a * x * b * (a * z * b) = a * (x * (b * a) * z * b) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hba, Matrix.mul_one, Matrix.mul_assoc (x * z) b a,
        Matrix.mul_assoc x z (b * a), hba, Matrix.mul_one]
    have e2 : (y * (a * z * b)).trace = (b * y * a * z).trace := by
      rw [show y * (a * z * b) = y * a * z * b by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show b * (y * a * z) = b * y * a * z by simp only [Matrix.mul_assoc]]
    have key : ((N • (a * x * b) - y) * (a * z * b)).trace = ((N • x - b * y * a) * z).trace := by
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, e1, e2]
    rw [← key]; exact hyz _ hw

theorem traceEqZero_15 {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, adjoinEqA ℝ y * M = M * adjoinEqA ℝ y ∧
      ∀ z, adjoinEqA ℝ z * M = M * adjoinEqA ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ, ∃ y, adjoinEqA ℝ y * fromBlocks M 0 0 M = fromBlocks M 0 0 M * adjoinEqA ℝ y ∧
      ∀ z, adjoinEqA ℝ z * fromBlocks M 0 0 M = fromBlocks M 0 0 M * adjoinEqA ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  choose f hf1 hf2 using h.2
  obtain ⟨x1, x2Impl, powBoundInProof_2, powBoundInProof_8, rfl⟩ : ∃ a b c d, x = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks x).symm⟩
  refine ⟨fromBlocks (f x1) (f x2Impl) (f powBoundInProof_2) (f powBoundInProof_8), ?_, fun z hz => ?_⟩
  · simp only [fromBlocksIdentity_13, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hf1]
  · obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, rfl⟩ : ∃ a b c d, z = fromBlocks a b c d :=
      ⟨_, _, _, _, (fromBlocks_toBlocks z).symm⟩
    simp only [fromBlocksIdentity_13, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [fromBlocks_smul, fromBlocksIdentity_39, fromBlocks_multiply, fromBlocksEqTrace_2, Matrix.trace_add, Matrix.trace_add,
      hf2 _ _ h1, hf2 _ _ h2, hf2 _ _ h3, hf2 _ _ h4]
    simp


theorem submoduleIffMul {h : ℕ} (S : Set (matrixSymplecticGroup h ℚ)) (x : matrixSymplecticGroup h ℚ) :
    x ∈ ThetaFunctions.matrixInProof_96 S ((⊥ : Submodule ℚ (matrixSymplecticGroup h ℚ)) : Set (matrixSymplecticGroup h ℚ)) ↔ ∀ y ∈ S, x * y = y * x := by
  simp only [ThetaFunctions.matrixInProof_96, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero]

def submoduleInProof_543 {h : ℕ} (S : Set (matrixSymplecticGroup h ℚ)) : Submodule ℚ (matrixSymplecticGroup h ℚ) where
  carrier := ThetaFunctions.matrixInProof_96 S ((⊥ : Submodule ℚ (matrixSymplecticGroup h ℚ)) : Set (matrixSymplecticGroup h ℚ))
  add_mem' {x x'} hx hx' := (submoduleIffMul S _).2 fun y hy => by
    rw [Matrix.add_mul, Matrix.mul_add, (submoduleIffMul S x).1 hx y hy, (submoduleIffMul S x').1 hx' y hy]
  zero_mem' := (submoduleIffMul S _).2 fun y _ => by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c x hx := (submoduleIffMul S _).2 fun y hy => by
    rw [Matrix.smul_mul, Matrix.mul_smul, (submoduleIffMul S x).1 hx y hy]

theorem submoduleBound {h : ℕ} {a b : SiegelModularVarieties.Lie h} (hle : a ≤ b) : SiegelModularVarieties.submoduleInProof_2 a ≤ SiegelModularVarieties.submoduleInProof_2 b := by
  unfold SiegelModularVarieties.submoduleInProof_2 SiegelModularVarieties.submoduleInProof_81
  exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 hle))

theorem submoduleIffToR_5 {h : ℕ} {τ : Pt h} (hτ : τ ∈ pNeEval h) (x : matrixSymplecticGroup h ℚ) :
    x ∈ submoduleInProof_543 (SiegelModularVarieties.subDep τ : Set (matrixSymplecticGroup h ℚ)) ↔ SiegelModularVarieties.toR x * ofRealIdentity τ = ofRealIdentity τ * SiegelModularVarieties.toR x := by
  obtain ⟨-, -, -, hcen, hmt⟩ := SiegelModularVarieties.submoduleIdentityLie h
  obtain ⟨𝔷, hFromBlocks, hFromBlocks_2⟩ := hcen {x}
  obtain ⟨hadm, hminImpl⟩ := hmt τ hτ
  refine ⟨fun hx => ?_, fun hx => (submoduleIffMul _ x).2 fun y hy => ?_⟩
  · have hle : SiegelModularVarieties.subDep τ ≤ 𝔷 := fun y hy => (hFromBlocks y).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact ((submoduleIffMul _ x).1 hx y hy).symm
    exact ((hFromBlocks_2 (ofRealIdentity τ)).1 (submoduleBound hle hadm.2.2) x (Set.mem_singleton x)).symm
  · have hcx : ofRealIdentity τ ∈ SiegelModularVarieties.submoduleInProof_2 𝔷 := (hFromBlocks_2 (ofRealIdentity τ)).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact hx.symm
    exact ((hFromBlocks y).1 (hminImpl 𝔷 hcx hy) x (Set.mem_singleton x)).symm

theorem sizeInProof_2 {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set (Matrix ι ι ℚ)} {A B : ℝ}
    (h : ThetaFunctions.MatrixDerivationCondition U A) (hAB : A ≤ B) : ThetaFunctions.MatrixDerivationCondition U B := by
  intro x hx
  refine Submodule.span_mono ?_ (h hx)
  rintro y ⟨hy, z, hz, hb⟩
  exact ⟨hy, z, hz, fun i k => (hb i k).trans hAB⟩

theorem toRIdentity_17 {h : ℕ} (z : matrixSymplecticGroup h ℤ) : SiegelModularVarieties.toR (ThetaFunctions.isAlgebraicIff z) = adjoinEqA ℝ z := by
  ext i k; simp [SiegelModularVarieties.toR, ThetaFunctions.isAlgebraicIff]

theorem toRCast {h : ℕ} (z : matrixSymplecticGroup h ℤ) : SiegelModularVarieties.toR (SiegelModularVarieties.derivationInProof z) = adjoinEqA ℝ z := by
  ext i k; simp [SiegelModularVarieties.toR, SiegelModularVarieties.derivationInProof]

theorem subIdentity_283 {h : ℕ} (N : ℕ) (x B : matrixSymplecticGroup h ℤ) :
    ThetaFunctions.isAlgebraicIff (N • x - B) = (N : ℚ) • ThetaFunctions.isAlgebraicIff x - ThetaFunctions.isAlgebraicIff B := by
  ext i k
  simp only [ThetaFunctions.isAlgebraicIff, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp

theorem matrixIdentity_1032 {h : ℕ} : (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ) = -Matrix.J (Fin h) ℝ := by
  rw [Matrix.map_neg _ Int.cast_neg, Matrix.J, Matrix.J, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem torsionPointsGtMatrix {h : ℕ} {τ : Pt h} (hτ : τ ∈ pNeEval h) :
    TorsionPoints.IsAlgebraicInlIdentityCondition (fun _ => (1 : subringZMod)) (EvenAevalIdentityValuationData.stabInProof_5 (-ofRealIdentity τ)) (-Matrix.J (Fin h) ℤ) := by
  obtain ⟨hsq, hspImpl, hpos, -⟩ := (SiegelModularVarieties.coefficientNormInProof_2 h).1 τ hτ
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · show -ofRealIdentity τ * -ofRealIdentity τ = -1
    rw [neg_mul_neg]; exact hsq
  · rw [Matrix.transpose_neg, Matrix.J_transpose]
  · show ((-ofRealIdentity τ)ᵀ * (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ)).PosDef
    have e : (ofRealIdentity τ)ᵀ * Matrix.J (Fin h) ℝ = SiegelModularVarieties.matrixInProof_17 τ := by
      rw [SiegelModularVarieties.matrixInProof_17]; exact eq_neg_of_add_eq_zero_left hspImpl
    rw [matrixIdentity_1032, Matrix.transpose_neg, neg_mul_neg, e]; exact hpos
  · simp [EvenAevalIdentityValuationData.stabInProof_5]

theorem submoduleInProof_674 {h : ℕ} {τ : Pt h} (adj : OneTraceCondition) (hτ : τ ∈ pNeEval h) :
    ThetaFunctions.TraceMatrixCondition (submoduleInProof_543 (SiegelModularVarieties.subDep τ : Set (matrixSymplecticGroup h ℚ)) : Set (matrixSymplecticGroup h ℚ)) := by
  intro x hx hYIdentity_2
  obtain ⟨m, B, hm, hB⟩ := ThetaFunctions.Z.evalIff x
  have hAdjIdentity_2 := (adj Unit (idealMvPowerSeries_2 h) (EvenAevalIdentityValuationData.stabInProof_5 (-ofRealIdentity τ)) (fun _ => 1) (-Matrix.J (Fin h) ℤ) ⊥ (torsionPointsGtMatrix hτ)).2
  have hxc := (submoduleIffToR_5 hτ x).1 hx
  have hBBound_8 : adjoinEqA ℝ B = (m : ℝ) • SiegelModularVarieties.toR x := by
    rw [← toRIdentity_17, hB]; ext i k; simp [SiegelModularVarieties.toR]
  have hMatrixBound_2 : B ∈ Hom (EvenAevalIdentityValuationData.stabInProof_5 (-ofRealIdentity τ)) (EvenAevalIdentityValuationData.stabInProof_5 (-ofRealIdentity τ)) ⊥ := by
    rw [subgroupIffMul]
    show adjoinEqA ℝ B * -ofRealIdentity τ = -ofRealIdentity τ * adjoinEqA ℝ B
    rw [hBBound_8, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, hxc]
  have hunitInProof_5 : ∀ z ∈ Hom (EvenAevalIdentityValuationData.stabInProof_5 (-ofRealIdentity τ)) (EvenAevalIdentityValuationData.stabInProof_5 (-ofRealIdentity τ)) ⊥, (B * z).trace = 0 := by
    intro z hz
    rw [subgroupIffMul] at hz
    have hz' : ThetaFunctions.isAlgebraicIff z ∈ submoduleInProof_543 (SiegelModularVarieties.subDep τ : Set (matrixSymplecticGroup h ℚ)) :=
      (submoduleIffToR_5 hτ _).2 (by rw [toRIdentity_17]; exact mulIdentity_1541 hz)
    have : (((B * z).trace : ℤ) : ℚ) = 0 := by
      rw [← ThetaFunctions.Z.traceIdentity_16, hB, Matrix.smul_mul, Matrix.trace_smul, hYIdentity_2 _ hz', smul_zero]
    exact_mod_cast this
  have hB0 := hAdjIdentity_2 B hMatrixBound_2 hunitInProof_5
  subst hB0
  have h0 : (m : ℚ) • x = 0 := by rw [← hB]; ext i k; simp [ThetaFunctions.isAlgebraicIff]
  exact (smul_eq_zero.1 h0).resolve_left hm

theorem arithmeticActionInProof_22 {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {τ : Pt h} {j : Matrix ι ι ℝ}
    (hτ : τ ∈ pNeEval h) (hf : MatrixOverCondition j τ) (γ : SiegelModularVarieties.submoduleAddSubmonoid h) : MatrixOverCondition j (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) := by
  obtain ⟨a, b, hba, ha, hb⟩ := hf
  obtain ⟨hact, hspImpl, -, hα⟩ := SiegelModularVarieties.zmultiplesInProof h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : adjoinEqA ℝ (γ⁻¹).1 * adjoinEqA ℝ γ.1 = 1 := by rw [← mulIdentity_14, h1, singleIdentity_12]
  have hMulIdentity_64 : ∀ {μ : Type} (Y : Matrix (idealMvPowerSeries_2 h) μ ℝ), adjoinEqA ℝ (γ⁻¹).1 * (adjoinEqA ℝ γ.1 * Y) = Y := by
    intro μ Y; rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]
  have hcx : ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) = adjoinEqA ℝ γ.1 * ofRealIdentity τ * adjoinEqA ℝ (γ⁻¹).1 := by
    have := ((hα _ (hspImpl γ).1).2 τ hτ).2.1
    rw [← hact] at this
    rw [this, toRCast, Matrix.inv_eq_left_inv hgi]
  refine ⟨γ.1 * a, b * (γ⁻¹).1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ⁻¹).1, h1, Matrix.one_mul, hba]
  · rw [mulIdentity_14, Matrix.mul_assoc, ha, hcx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hMulIdentity_64]
  · calc adjoinEqA ℝ (b * (γ⁻¹).1) * -ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) = -(adjoinEqA ℝ b * (ofRealIdentity τ * adjoinEqA ℝ (γ⁻¹).1)) := by
          rw [mulIdentity_14, hcx]; simp only [Matrix.mul_neg, Matrix.mul_assoc, hMulIdentity_64]
      _ = adjoinEqA ℝ b * -ofRealIdentity τ * adjoinEqA ℝ (γ⁻¹).1 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = j * adjoinEqA ℝ (b * (γ⁻¹).1) := by rw [hb, mulIdentity_14, Matrix.mul_assoc]

theorem sMemEval {h R X : ℕ} {τ : Pt h} (adj : OneTraceCondition) (num : PrimrecPrimrecRelCondition_2) (hR : ContainsSpecialLinearImpl R) (h4 : 4 * h ≤ R)
    (hτ : τ ∈ pNeEval h) (hc : TorsionPoints.Core τ X) : ∃ N ≤ finrankEqSubmodule 4 R X, (0 < N ∧ ∀ x : Matrix (idealMvPowerSeries_2 h) (idealMvPowerSeries_2 h) ℤ, ∃ y,
      adjoinEqA ℝ y * -ofRealIdentity τ = -ofRealIdentity τ * adjoinEqA ℝ y ∧
        ∀ z, adjoinEqA ℝ z * -ofRealIdentity τ = -ofRealIdentity τ * adjoinEqA ℝ z → ((N • x - y) * z).trace = 0) := by
  have hcard : Fintype.card (idealMvPowerSeries_2 h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have key := submoduleIffToR_5 hτ
  have hsmImpl : ThetaFunctions.MatrixDerivationCondition (submoduleInProof_543 (SiegelModularVarieties.subDep τ : Set (matrixSymplecticGroup h ℚ)) : Set (matrixSymplecticGroup h ℚ)) (finrankEqSubmodule 2 R X : ℝ) := by
    obtain ⟨c2, hc2Impl, H2⟩ := ThetaFunctions.Z.cardMatrix_2 ThetaFunctions.residueIffSub (idealMvPowerSeries_2 h) R hR hcard
    have hbot : ThetaFunctions.MatrixDerivationCondition ((⊥ : Submodule ℚ (matrixSymplecticGroup h ℚ)) : Set (matrixSymplecticGroup h ℚ)) (X : ℝ) := by
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    have h2 := ((H2 X (Nat.cast_nonneg X)).2.2 (SiegelModularVarieties.subDep τ).toSubmodule ⊥ hc.2 hbot).2.2
    refine sizeInProof_2 h2 ?_
    have : (X + 2) ^ c2 ≤ finrankEqSubmodule 2 R X := by
      show (X + 2) ^ c2 ≤ (X + 2) ^ SiegelOptimalBounds.E 2 R
      exact Nat.pow_le_pow_right (by omega) hc2Impl
    exact_mod_cast this
  have hnd := submoduleInProof_674 adj hτ
  obtain ⟨c1, hc1, H1⟩ := ThetaFunctions.Z.submoduleExistsFunFinFinrankSpanEq (idealMvPowerSeries_2 h) R hR hcard
  obtain ⟨N, hD, hNle⟩ :=
    (H1 (submoduleInProof_543 (SiegelModularVarieties.subDep τ : Set (matrixSymplecticGroup h ℚ))) (finrankEqSubmodule 2 R X : ℝ) (Nat.cast_nonneg _) hsmImpl).2 hnd
  have hN : N ≤ finrankEqSubmodule 4 R X := by
    have h0 : (finrankEqSubmodule 2 R X + 2) ^ c1 ≤ finrankEqSubmodule 1 R (finrankEqSubmodule 2 R X) := by
      show (finrankEqSubmodule 2 R X + 2) ^ c1 ≤ (finrankEqSubmodule 2 R X + 2) ^ SiegelOptimalBounds.E 1 R
      exact Nat.pow_le_pow_right (by omega) hc1
    have h1 : (N : ℝ) ≤ (finrankEqSubmodule 1 R (finrankEqSubmodule 2 R X) : ℝ) := hNle.trans (by exact_mod_cast h0)
    have h1Impl : N ≤ finrankEqSubmodule 1 R (finrankEqSubmodule 2 R X) := by exact_mod_cast h1
    exact h1Impl.trans (num.1 1 2 4 R (finrankEqSubmodule 2 R X) X hR (by norm_num) (by norm_num) le_rfl)
  refine ⟨N, hN, hD.1, fun x => ?_⟩
  obtain ⟨B, hB, matrixInProof_88⟩ := hD.2 x
  refine ⟨B, mulIdentity_1055 (by rw [← toRIdentity_17]; exact (key _).1 hB), fun z hz => ?_⟩
  have hz' : ThetaFunctions.isAlgebraicIff z ∈ submoduleInProof_543 (SiegelModularVarieties.subDep τ : Set (matrixSymplecticGroup h ℚ)) :=
    (key _).2 (by rw [toRIdentity_17]; exact mulIdentity_1541 hz)
  have : ((((N • x - B) * z).trace : ℤ) : ℚ) = 0 := by
    rw [← ThetaFunctions.Z.traceIdentity_16, subIdentity_283]; exact matrixInProof_88 _ hz'
  exact_mod_cast this

end TorsionPoints.P.SubalgebraEndMatrixCondition

open Matrix TorsionPoints TorsionPoints.P.SubalgebraEndMatrixCondition
open SiegelModularVarieties (ofRealIdentity)

theorem TorsionPoints.P.continuousLinearMapProj (adj : TorsionPoints.OneTraceCondition) (num : TorsionPoints.PrimrecPrimrecRelCondition_2) : TorsionPoints.MatrixContainsSpecialLinearCondition := by
  intro ι _ _ h R X τ j hR h4 hfac hτ
  refine ⟨fun γ => arithmeticActionInProof_22 hτ hfac γ, fun hc => ?_⟩
  obtain ⟨N, hN, hP⟩ := sMemEval adj num hR h4 hτ hc
  obtain ⟨a, b, hba, ha, hb⟩ := hfac
  have hb' : -(adjoinEqA ℝ b * ofRealIdentity τ) = j * adjoinEqA ℝ b := by rw [← Matrix.mul_neg]; exact hb
  refine ⟨N, hN, (traceIdentity_76 _ N).2 (traceEqZero_21 a b hba ha hb hP), (traceIdentity_76 _ N).2 ?_⟩
  exact traceEqZero_21 (j := fromBlocks j 0 0 (-ofRealIdentity τ)) (M := fromBlocks (-ofRealIdentity τ) 0 0 (-ofRealIdentity τ))
    (fromBlocks a 0 0 1) (fromBlocks b 0 0 1) (by simp [fromBlocks_multiply, hba])
    (by rw [fromBlocksIdentity_13]; simp [fromBlocks_multiply, ha])
    (by rw [fromBlocksIdentity_13]; simp [fromBlocks_multiply, hb]) (traceEqZero_15 hP)
