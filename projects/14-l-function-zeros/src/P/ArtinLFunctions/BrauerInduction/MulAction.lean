module

public import P.ArtinLFunctions.BrauerInduction.NontrivialSubmoduleCondition
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace ArtinLSeries.ISupIInfMaxGenEigenspaceEqTopOfTheory

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (τ : Representation ℂ H W)

theorem endIsSemisimple_6 (g : H) : Module.End.IsSemisimple (τ g) := by
  have hn : ((orderOf g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree ?_
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, ← map_pow,
    pow_orderOf_eq_one, map_one, sub_self]

variable (A : Subgroup H)

noncomputable def mulEqDiagonal_2 (χ : A → ℂ) : Submodule ℂ W :=
  ⨅ a : A, Module.End.eigenspace (τ a) (χ a)

theorem iffSubmoduleMemIInf_5 {χ : A → ℂ} {v : W} : v ∈ mulEqDiagonal_2 τ A χ ↔ ∀ a : A, τ a v = χ a • v := by
  simp [mulEqDiagonal_2, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem endIdentity (χ : A → ℂ) :
    mulEqDiagonal_2 τ A χ = ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) :=
  iInf_congr fun a =>
    ((endIsSemisimple_6 τ a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).symm

variable {A}

theorem commuteInProof_54 (hasCompactSupportInProof_5 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (a b : A) :
    Commute (τ a) (τ b) := by
  show τ a * τ b = τ b * τ a
  rw [← map_mul, ← map_mul, hasCompactSupportInProof_5 _ a.2 _ b.2]

theorem iSupIndepInProof (hasCompactSupportInProof_5 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : iSupIndep (mulEqDiagonal_2 τ A) := by
  rw [show mulEqDiagonal_2 τ A = fun χ => ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) from
    funext (endIdentity τ A)]
  exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : A => τ a)
    fun a b φ => Module.End.mapsTo_maxGenEigenspace_of_comm (commuteInProof_54 τ hasCompactSupportInProof_5 b a) φ

theorem topIdentity_67 (hasCompactSupportInProof_5 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : ⨆ χ, mulEqDiagonal_2 τ A χ = ⊤ := by
  simp_rw [endIdentity]
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun a : A => τ a) (fun a b _ => commuteInProof_54 τ hasCompactSupportInProof_5 a b)
    fun a => Module.End.iSup_maxGenEigenspace_eq_top _

variable (hA : A.Normal)

def conjMem (g : H) (χ : A → ℂ) : A → ℂ :=
  fun a => χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩

theorem conjMemIdentity (χ : A → ℂ) : conjMem hA 1 χ = χ :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (1 : H)⁻¹ * (a : H) * 1 = a
    group))

theorem conjMemIdentity_2 (g h : H) (χ : A → ℂ) :
    conjMem hA (g * h) χ = conjMem hA g (conjMem hA h χ) :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (g * h)⁻¹ * (a : H) * (g * h) = h⁻¹ * (g⁻¹ * a * g) * h
    group))

theorem conjMemMembership (g : H) (χ : A → ℂ) :
    ∀ v ∈ mulEqDiagonal_2 τ A χ, τ g v ∈ mulEqDiagonal_2 τ A (conjMem hA g χ) := by
  intro v hvImpl
  rw [iffSubmoduleMemIInf_5] at hvImpl ⊢
  intro a
  have h1 : τ (g⁻¹ * a * g) v = χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩ • v :=
    hvImpl ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩
  have h2 : τ a (τ g v) = τ g (τ (g⁻¹ * a * g) v) := by
    show (τ a * τ g) v = (τ g * τ (g⁻¹ * a * g)) v
    rw [← map_mul, ← map_mul, show g * (g⁻¹ * (a : H) * g) = a * g by group]
  exact h2.trans ((congrArg (τ g) h1).trans (map_smul (τ g) _ v))

theorem conjMemNeBot (g : H) {χ : A → ℂ} (hχ : mulEqDiagonal_2 τ A χ ≠ ⊥) :
    mulEqDiagonal_2 τ A (conjMem hA g χ) ≠ ⊥ := by
  obtain ⟨v, hvImpl, hv0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  refine (Submodule.ne_bot_iff _).mpr ⟨τ g v, conjMemMembership τ hA g χ v hvImpl, fun h => hv0Impl ?_⟩
  have : τ g⁻¹ (τ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← this, h, map_zero]

noncomputable def mulActionInProof : MulAction H {χ : A → ℂ // mulEqDiagonal_2 τ A χ ≠ ⊥} where
  smul g χ := ⟨conjMem hA g χ.1, conjMemNeBot τ hA g χ.2⟩
  one_smul χ := Subtype.ext (conjMemIdentity hA χ.1)
  mul_smul g h χ := Subtype.ext (conjMemIdentity_2 hA g h χ.1)

end ArtinLSeries.ISupIInfMaxGenEigenspaceEqTopOfTheory
