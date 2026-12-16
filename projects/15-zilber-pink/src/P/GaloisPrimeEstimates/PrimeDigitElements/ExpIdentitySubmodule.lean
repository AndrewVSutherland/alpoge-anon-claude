module
public import P.GaloisPrimeEstimates.PrimeDigitElements.MemIooReprSumSelf
public import P.GaloisPrimeEstimates.PrimeDigitElements.SmallBound
public import P.GaloisPrimeEstimates.ModulusChanges.IndepLeCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace FinSumFinEquivSymmApplyNatAddFinTheory
open CardIooValMkTheory
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

def resultantIffRoots (intermediateFieldInProof_8 : ℕ) : Fin G.n ⊕ Fin 1 → ℕ := Sum.elim (fun k => G.submoduleInProof_18 k) (fun _ => intermediateFieldInProof_8)

instance instNeZeroIntermediateField (intermediateFieldInProof_8 : ℕ) [NeZero intermediateFieldInProof_8] (α : Fin G.n ⊕ Fin 1) : NeZero (resultantIffRoots G intermediateFieldInProof_8 α) := by
  rcases α with k | _
  · exact G.instNeZeroSubmodule k
  · exact (inferInstance : NeZero intermediateFieldInProof_8)

def encodeBound {intermediateFieldInProof_8 : ℕ} (T : MixedSampleSpace → expIdentity D intermediateFieldInProof_8) : (α : Fin G.n ⊕ Fin 1) → MixedSampleSpace → expIdentity D (resultantIffRoots G intermediateFieldInProof_8 α)
  | Sum.inl k => G.X k
  | Sum.inr _ => T

def sizeZMod {intermediateFieldInProof_8 : ℕ} (T : MixedSampleSpace → expIdentity D intermediateFieldInProof_8) (j : ℕ) : MixedSampleSpace → 𝓞 L :=
  if j < G.n then fun ω => lieLeNorm b (G.X j ω) else fun ω => lieLeNorm b (T ω)

def expIdentitySubmodule_5 (intermediateFieldInProof_8 : ℕ) : ((k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) × expIdentity D intermediateFieldInProof_8 →+
    ((α : Fin G.n ⊕ Fin 1) → expIdentity D (resultantIffRoots G intermediateFieldInProof_8 α)) where
  toFun p α := match α with
    | Sum.inl k => p.1 k
    | Sum.inr _ => p.2
  map_zero' := by funext α; rcases α with k | _ <;> rfl
  map_add' x y := by funext α; rcases α with k | _ <;> rfl

theorem surjectiveIntermediateField (intermediateFieldInProof_8 : ℕ) : Function.Surjective (expIdentitySubmodule_5 G intermediateFieldInProof_8) := by
  intro f
  refine ⟨(fun k => f (Sum.inl k), f (Sum.inr 0)), ?_⟩
  funext α
  rcases α with k | i
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

theorem encodeBoundGt {intermediateFieldInProof_8 : ℕ} [NeZero intermediateFieldInProof_8] (T : MixedSampleSpace → expIdentity D intermediateFieldInProof_8)
    (hT : IsUniformLocal fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) :
    IsUniformLocal fun ω α => encodeBound G T α ω := by
  have h := IsUniformLocal.comp hT (cardEqFintypeCardCardSubtype (expIdentitySubmodule_5 G intermediateFieldInProof_8) (surjectiveIntermediateField G intermediateFieldInProof_8))
  have e : (fun ω α => encodeBound G T α ω) = (expIdentitySubmodule_5 G intermediateFieldInProof_8) ∘ (fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) := by
    funext ω α
    rcases α with k | _ <;> rfl
  rw [e]
  exact h

def expIdentitySubmodule_2 : ((k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) × expIdentity D G.B₀ × expIdentity D G.MatrixTraceCondition × (Fin G.N → expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀) →+
    ((k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) × expIdentity D G.B₀ where
  toFun p := (p.1, p.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def expIdentitySubmodule_4 : ((k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) × expIdentity D G.B₀ × expIdentity D G.MatrixTraceCondition × (Fin G.N → expIdentity D G.MatrixTraceCondition × expIdentity D G.B₀) →+
    ((k : Fin G.n) → expIdentity D (G.submoduleInProof_18 k)) × expIdentity D G.MatrixTraceCondition where
  toFun p := (p.1, p.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem valuationIdentityGt_3 : IsUniformLocal fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
  IsUniformLocal.comp G.valuationIdentity_2 (cardEqFintypeCardCardSubtype (expIdentitySubmodule_2 G) (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩))

theorem valuationIdentityGt_2 : IsUniformLocal fun ω => ((fun k : Fin G.n => G.X k ω), G.R ω) :=
  IsUniformLocal.comp G.valuationIdentity_2 (cardEqFintypeCardCardSubtype (expIdentitySubmodule_4 G) (by rintro ⟨x, z⟩; exact ⟨(x, 0, z, 0), rfl⟩))

theorem submoduleBound_18 (k : ℕ) : G.B₀ ≤ G.submoduleInProof_18 k := Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem expIdentityLeCard_6 {intermediateFieldInProof_8 : ℕ} [NeZero intermediateFieldInProof_8] (T : MixedSampleSpace → expIdentity D intermediateFieldInProof_8)
    (hT : IsUniformLocal fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) (m : ℕ) [NeZero m] (hmBImpl : m ≤ G.B₀)
    (hMLeIntermediateField : m ≤ intermediateFieldInProof_8) :
    ∃ F : MixedSampleSpace → (Fin (G.n + 1) → expIdentity D m), IsUniformLocal F ∧ ∀ j : Fin (G.n + 1),
      eventProbability (fun ω => F ω j ≠ expIdentity_2 b m (sizeZMod G T j ω)) ≤
        if (j : ℕ) < G.n then (Fintype.card D : ℝ) * m / G.B₀ else (Fintype.card D : ℝ) * m / intermediateFieldInProof_8 := by
  have hX := encodeBoundGt G T hT
  have hm : ∀ α, m ≤ resultantIffRoots G intermediateFieldInProof_8 α := by
    rintro (k | _)
    · exact le_trans hmBImpl (submoduleBound_18 G k)
    · exact hMLeIntermediateField
  obtain ⟨F', Q, hu, -, he⟩ := indepLeCard (fun _ => b) hX (AbsSubLeExpectEqSumDivCardTheory.locGtC ()) (AbsSubLeExpectEqSumDivCardTheory.indepGt hX.1) hm
  beta_reduce at he
  let e : ((α : Fin G.n ⊕ Fin 1) → expIdentity D m × (D → Fin (resultantIffRoots G intermediateFieldInProof_8 α / m))) ≃
      ((Fin G.n ⊕ Fin 1) → expIdentity D m) × ((α : Fin G.n ⊕ Fin 1) → (D → Fin (resultantIffRoots G intermediateFieldInProof_8 α / m))) :=
    { toFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      invFun := fun p α => (p.1 α, p.2 α)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF' : IsUniformLocal fun o α => F' α o :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o α => Q α o) (ExportDependsOnTheory.submoduleIndep hu e)
  have hmodImpl : ∀ α, eventProbability (fun o => F' α o ≠ expIdentity_2 b m (lieLeNorm b (encodeBound G T α o))) ≤
      Fintype.card D * (m : ℝ) / resultantIffRoots G intermediateFieldInProof_8 α := by
    intro α
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) (he α)
    intro o hNeInProof heq
    apply hNeInProof
    rw [heq, expIdentityIdentity, expIdentityEqZero_2, add_zero, zModIdentity_2]
  refine ⟨fun ω j => F' (finSumFinEquiv.symm j) ω,
    ExportDependsOnTheory.submoduleIndep hF' (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)), ?_⟩
  rintro ⟨j, hj⟩
  simp only [Fin.val_mk]
  by_cases hjn : j < G.n
  · have hs : finSumFinEquiv.symm (⟨j, hj⟩ : Fin (G.n + 1)) = Sum.inl ⟨j, hjn⟩ :=
      finSumFinEquiv_symm_apply_castAdd (⟨j, hjn⟩ : Fin G.n)
    have hl : sizeZMod G T j = fun ω => lieLeNorm b (encodeBound G T (Sum.inl ⟨j, hjn⟩) ω) := by
      unfold sizeZMod
      rw [ite_eq_left hjn]
      rfl
    rw [ite_eq_left hjn, hs, hl]
    refine le_trans (hmodImpl _) (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast G.valuePos_25) ?_)
    exact_mod_cast submoduleBound_18 G j
  · obtain rfl : j = G.n := by omega
    have hs : finSumFinEquiv.symm (⟨G.n, hj⟩ : Fin (G.n + 1)) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    have hl : sizeZMod G T G.n = fun ω => lieLeNorm b (encodeBound G T (Sum.inr 0) ω) := by
      unfold sizeZMod
      rw [ite_eq_right (lt_irrefl _)]
      rfl
    rw [ite_eq_right (lt_irrefl _), hs, hl]
    exact hmodImpl _

theorem sumEqAdd_2 (n : ℕ) (A B : ℝ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < n then A else B) = n * A + B := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

end FinSumFinEquivSymmApplyNatAddFinTheory
end ZeroFreeHalfPlane.Field
