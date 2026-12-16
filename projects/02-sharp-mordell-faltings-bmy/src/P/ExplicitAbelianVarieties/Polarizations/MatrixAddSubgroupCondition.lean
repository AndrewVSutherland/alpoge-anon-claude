import P.ExplicitAbelianVarieties.TorsionGaloisAction.PrimeAlgebraicNumbersCondition
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.Matrix
import P.ExplicitAbelianVarieties.ThetaConstants.AddSubgroupDifferentiableData

section

open ExplicitBounds.DimCondition ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

def subringMatrix (j : Matrix κ κ ℝ) : Subring (Matrix κ κ ℤ) :=
  (Subring.centralizer {j}).comap (Int.castRingHom ℝ).mapMatrix

structure MatrixSquareAlternatingBlockData (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  square : j * j = -1
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  hMulIdentity_2 : IsUnit E.det

noncomputable def traceInProof_2 (E T : Matrix κ κ ℤ) : ℤ := (T * (E⁻¹ * Tᵀ * E)).trace

def MatrixSubringMatrixCondition (j : Matrix κ κ ℝ) (N : ℕ) : Prop :=
  ∀ F : Fin (N + 1) → Matrix κ κ ℤ, (∀ i, MatrixSquareAlternatingBlockData j (F i)) →
  ∃ a b, a ≠ b ∧ ∃ U ∈ subringMatrix j, Uᵀ * F a * U = F b

def SubringMatrixAddSubgroupCondition (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (t : ℕ) : Prop :=
  ∀ T ∈ subringMatrix j, ∃ n : ℕ, n ≠ 0 ∧
  n • T ∈ AddSubgroup.closure {S | S ∈ subringMatrix j ∧ traceInProof_2 E S ≤ t}

def MatrixPosSemidefCondition_2 (j : Matrix κ κ ℝ) (e : Matrix κ κ ℤ) (k : ℕ) : Prop :=
  ∃ G : Matrix κ κ ℤ, Gᵀ = -G ∧ G * e = G ∧
  (jᵀ * G.map ((↑) : ℤ → ℝ)).PosSemidef ∧ ∀ (x : κ → ℝ) (y : κ → ℤ), G.map (↑) *ᵥ x = (↑) ∘ y →
    ∃ z : κ → ℤ, k • e.map (↑) *ᵥ x = (↑) ∘ z

def ComputableMatrixCondition : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
  Fintype.card κ ≤ t → MatrixSquareAlternatingBlockData j E → SubringMatrixAddSubgroupCondition j E t → ∀ e ∈ subringMatrix j, e * e = e →
    MatrixPosSemidefCondition_2 j e (H t).factorial

abbrev matrixInProof_84 (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols Ω 1

def BijectiveCondition (P : Matrix (Fin g) κ ℂ) (j : Matrix κ κ ℝ) : Prop :=
  P * j.map ((↑) : ℝ → ℂ) = Complex.I • P ∧ Function.Bijective fun x : κ → ℝ => P *ᵥ fun i =>
    (x i : ℂ)

def MatrixDetCondition_5 (Λ : AddSubgroup (Fin g → ℂ)) (k : ℕ) : Prop :=
  ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, IsSymmPosDefCondition Ω ∧
  N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ addSubgroupInProof_3 Ω) ∧ ∀ z ∈ addSubgroupInProof_3 Ω, k • N *ᵥ z ∈ Λ

def MatrixAddSubgroupCondition {h : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin h) (Fin h) ℂ) : Prop :=
  IsSymmPosDefCondition Ω ∧
  ∃ (N : Matrix (Fin h) (Fin g) ℂ) (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧
    (∀ z ∈ addSubgroupInProof_3 Ω, Q *ᵥ z ∈ Λ) ∧ ∀ z, z ∈ Λ ↔ N *ᵥ z ∈ addSubgroupInProof_3 Ω

end ExplicitAbelianVarieties

end

section

open ExplicitBounds ExplicitBounds.AbelianVarietyImpl ExplicitBounds.DimCondition ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions ExplicitBounds.BotLtDvdMulTheory
namespace ExplicitAbelianVarieties

open Matrix Module NumberField

theorem existsSubfieldMatrix {K M : intermediateFieldAlgebraicClosure_2} [NumberField K] [NumberField M] {A : IrredInlCondition K}
    {e ε g l h}
    {X : AddMonoidEndSubmoduleAltData M e ε (Fin g)} {π : ExplicitBoundsCarrier (Fin g) →+ AlgebraMapCarrier A}
      {W : Matrix (Fin h) (Fin h) ℂ} {φ : Fin 8 → _}
    (z : IsAlgClosedValuationPrimesCondition.MatrixIsoLowQuotientAddGroupData X π W φ l) :
      ∃ ψ : Fin 4 × Fin 8 → _, IsAlgClosedValuationPrimesCondition.MatrixIsoLowQuotientAddGroupData X π (matrixInProof_220 W) ψ l ∧ ∀ γ,
      IsAlgClosedValuationPrimesCondition.SubmoduleCondition_41 ε π φ γ → IsAlgClosedValuationPrimesCondition.SubmoduleCondition_41 ε π ψ γ := by
  let q := finProdFinEquivEquiv h
  have rr : ∀ a, toFunMapAdd_3 q.symm (toFunMapAdd_3 q a) = a := aIdentity_29 q.symm
  have l₁ : MatrixCondition_23 (matrixInProof_220 W) (blockDiagonal' fun _ : Fin 4 =>
    W) (toFunMapAdd_3 q.symm) := by
    simpa [matrixInProof_220, q] using IsAlgClosedValuationPrimesCondition.submatrixInProof_3 q.symm (matrixInProof_220 W)
  have mem : ∀ a ∈ submoduleInProof_55 _, ∀ k,
    linearMapFunLeft k (toFunMapAdd_3 q.symm a) ∈ submoduleInProof_55 _ :=
    fun a o => submoduleIff_28.1 (submoduleMembership_34 q.symm o)
  refine ⟨fun x => φ x.2 ∘ₗ linearMapFunLeft x.1 ∘ₗ toFunMapAdd_3 q.symm,
    ⟨z.factorialBoundIdentity, submatrixInProof_4 q (blockDiagonalInProof_3 fun _ => z.sg),
    ⟨fun x => linearMapCompApply_2
    (linearMapCompApply_2 l₁ (blockDiagonalInProof_4 x.1)) (z.iso.lin x.2), fun a b => ?_,
      z.iso.3, fun x a o => z.iso.4 _ _ (mem a o _)⟩,
    fun x => ?_, fun a o => ?_, fun a o x => z.up _ (mem a o _) _⟩, fun γ ⟨f, c, c0, k⟩ =>
      ⟨f, c, c0, fun N U d u => ?_⟩⟩
  · rw [Fintype.sum_prod_type, ← compEquivDotProductCompEquivEq q.symm a b,
      sumIdentity_74]
    exact Finset.sum_congr rfl fun k _ => z.iso.2 _ _
  · choose a ha using fun k => z.gEqInl fun i => x (k, i)
    exact ⟨toFunMapAdd_3 q (explicitBounds_34 a), fun y =>
      (congrArg (fun b => φ y.2 (linearMapFunLeft y.1 b)) (rr _)).trans (ha y.1 y.2)⟩
  · simpa only [aIdentity_29] using submoduleMembership_34 q
      (submoduleIff_28.2 fun k =>
      z.low (linearMapFunLeft k (toFunMapAdd_3 q.symm a)) fun i => o (k, i))
  obtain ⟨U', u₁, lamSubmodule⟩ := k N U d u
  refine ⟨toFunMapAdd_3 q ∘ₗ linearMapProdMap (fun _ => U') ∘ₗ toFunMapAdd_3 q.symm, fun x a => ?_,
    fun a o => ?_⟩
  · simp only [LinearMap.comp_apply, rr, explicitBoundsEq_2, u₁]
  · have := submoduleMembership_34 q ((submoduleIff_28 (a := linearMapProdMap (fun _ =>
      U') (toFunMapAdd_3 q.symm a) - toFunMapAdd_3 q.symm a)).2 fun k => by
      rw [map_sub, explicitBoundsEq_2]
      exact lamSubmodule _ (by simpa only [map_nsmul] using mem _ o k))
    rwa [map_sub, aIdentity_29] at this

theorem natAbsLeFactorial {a b : ℤ} {d n τ : ℕ} {s : ℝ} (h : d ≤ n ∧
    a.natAbs ≤ n) (hs : s ≤ d * n.factorial)
    (k : Real.log |(b : ℝ)| ≤ τ * (s + Real.log |(a : ℝ)| + 1)) :
      b.natAbs ≤ 3 ^ (τ * (n * n.factorial + n + 1)) := by
  have d₁ : Real.log |(a : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h.2)
  have d₂ : (d : ℝ) ≤ n := Nat.cast_le.2 h.1
  have := Real.le_exp_of_log_le (k.trans (show _ ≤ ((τ * (n * n.factorial + n + 1) : ℕ) : ℝ) by
    push_cast
    gcongr
    exact hs.trans (by gcongr)))
  rw [← Real.exp_one_pow, ← Int.cast_abs, ← Nat.cast_natAbs] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _)

end ExplicitAbelianVarieties

end
