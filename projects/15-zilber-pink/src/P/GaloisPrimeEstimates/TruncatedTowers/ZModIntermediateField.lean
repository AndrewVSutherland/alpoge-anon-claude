module
public import P.BoxTileEstimates.PrimePowerDigitExpansions.SmallBound
public import P.GaloisReductionEstimates.UniformModularVariables.ZModLeSum

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

def submoduleInProof_527 {intermediateFieldInProof_8 : ℕ} (T : MixedSampleSpace → ZMod intermediateFieldInProof_8) (j : ℕ) : MixedSampleSpace → ℤ := if j < L.n then lieLeNorm (L.X j) else lieLeNorm T

def submoduleZMod_110 : MixedSampleSpace → ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) :=
  fun ω k => L.X k ω

def submoduleZMod_105 : MixedSampleSpace → ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
    (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) :=
  fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.unpairPair j ω, L.ZcImpl j ω))

theorem submoduleZModIndep : IsUniformLocal L.submoduleZMod_110 ∧ IsUniformLocal L.submoduleZMod_105 ∧ Indep L.submoduleZMod_110 L.submoduleZMod_105 :=
  indepIff.mp L.valuationIdentity_2

theorem zeroHomInProof {j : ℕ} (hj : j < L.n) : IsUniformLocal (L.X j) :=
  ((iffCardSubmoduleIndep (E := fun k : Fin L.n => L.X k)).mp L.submoduleZModIndep.1).1 ⟨j, hj⟩

theorem unpairPair_5 : IsUniformLocal L.Z :=
  ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω => (L.R ω, fun j : Fin L.N => (L.unpairPair j ω, L.ZcImpl j ω))) L.submoduleZModIndep.2.1

theorem unpairPair_6 : IsUniformLocal L.R :=
  ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω => fun j : Fin L.N => (L.unpairPair j ω, L.ZcImpl j ω))
    (ExportDependsOnTheory.submoduleHASubmodule (E := L.Z) L.submoduleZModIndep.2.1)

theorem submoduleZMod_107 : IsUniformLocal (pairVariables L.submoduleZMod_110 L.Z) :=
  indepIff.mpr ⟨L.submoduleZModIndep.1, L.unpairPair_5,
    L.submoduleZModIndep.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩

theorem submoduleZMod_123 : IsUniformLocal (pairVariables L.submoduleZMod_110 L.R) :=
  indepIff.mpr ⟨L.submoduleZModIndep.1, L.unpairPair_6,
    L.submoduleZModIndep.2.2.mono (fun _ _ h => h) (fun ω ω' h => congrArg (fun p => p.2.1) h)⟩

def zModIntermediateField {intermediateFieldInProof_8 : ℕ} (j : ℕ) (hj : j < L.n) :
    ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod intermediateFieldInProof_8 →+
      ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - j - 1) + L.b₀)) ×
        (((k : {k : Fin L.n // j < (k : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k.1 - 1) + L.b₀))) ×
          ZMod intermediateFieldInProof_8) where
  toFun p := (p.1 ⟨j, hj⟩, (fun k => p.1 k.1, p.2))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surjectiveIntermediateField_2 {intermediateFieldInProof_8 : ℕ} (j : ℕ) (hj : j < L.n) :
    Function.Surjective (L.zModIntermediateField (intermediateFieldInProof_8 := intermediateFieldInProof_8) j hj) := by
  rintro ⟨a, f, t⟩
  refine ⟨(Function.update (fun k : Fin L.n => if h : j < (k : ℕ) then f ⟨k, h⟩ else 0) ⟨j, hj⟩ a, t), ?_⟩
  simp only [zModIntermediateField, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self, Prod.mk.injEq, true_and,
    and_true]
  funext k
  have hk : k.1 ≠ ⟨j, hj⟩ := fun h => by have := k.2; rw [h] at this; simp at this
  rw [Function.update_of_ne hk, dif_pos k.2]

theorem indepSubmodule {intermediateFieldInProof_8 : ℕ} [NeZero intermediateFieldInProof_8] (T : MixedSampleSpace → ZMod intermediateFieldInProof_8) (hT : IsUniformLocal (pairVariables L.submoduleZMod_110 T)) {j : ℕ}
    (hj : j < L.n + 1) : Indep (L.submoduleInProof_527 T j) (submoduleInProof_330 (L.n + 1) (L.submoduleInProof_527 T) (j + 1)) := by
  by_cases hjn : j < L.n
  · have hU := IsUniformLocal.comp hT (cardEqFintypeCardCardSubtype (L.zModIntermediateField j hjn) (L.surjectiveIntermediateField_2 j hjn))
    have hI := (indepIff.mp hU).2.2
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [submoduleInProof_527, if_pos hjn, lieLeNorm]
      simp only [Function.comp, zModIntermediateField, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pairVariables, submoduleZMod_110] at h
      rw [h]
    · simp only [Function.comp, zModIntermediateField, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pairVariables, submoduleZMod_110,
        Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      funext i
      simp only [submoduleInProof_330, submoduleInProof_527]
      by_cases hlt : j + 1 + (i : ℕ) < L.n
      · rw [if_pos hlt]
        have := congrFun h1 ⟨⟨j + 1 + i, hlt⟩, by simp only; omega⟩
        simp only at this
        simp only [lieLeNorm]
        rw [this]
      · rw [if_neg hlt]
        simp only [lieLeNorm, h2]
  · have hloc : Loc (L.submoduleInProof_527 T j) := by
      simp only [submoduleInProof_527, if_neg hjn]
      exact Loc.comp (ExportDependsOnTheory.submoduleHASubmodule hT).1 (fun x : ZMod intermediateFieldInProof_8 => ((x.val : ℕ) : ℤ))
    exact (AbsSubLeExpectEqSumDivCardTheory.indepGt hloc).mono (fun _ _ h => h)
      (fun ω ω' _ => funext fun i => absurd i.isLt (by omega))

theorem factorialBoundIdentity_7 : L.factorialBound L.n = lieLeNorm L.Z := by
  simp [factorialBound, submoduleInProof_125]

theorem smallEqTop_2 (top : MixedSampleSpace → ℤ) : L.small top L.n = top := by
  simp [small, submoduleInProof_124]

theorem submoduleBound_80 (k : ℕ) : (L.B₀ : ℝ) ≤ L.submoduleInProof_18 k := by
  have h1 : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  exact_mod_cast Nat.pow_le_pow_right h1 (by omega)

theorem powPosPosLt : (0 : ℝ) < L.B₀ := by
  exact_mod_cast pow_pos L.q₀.2.pos _

theorem expIdentityLeCard {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : MixedSampleSpace → (Fin (L.n + 1) → ZMod m), IsUniformLocal E ∧
      eventProbability (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ submoduleInProof_2 m (L.submoduleInProof_84 k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := zModLeSum L.n k m hk (L.s : ℤ) 1 (L.submoduleInProof_527 L.Z) (L.submoduleInProof_84 k)
    (fun j => if j < L.n then (m : ℝ) / L.submoduleInProof_18 j else (m : ℝ) / L.B₀) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.submoduleInProof_18 j, inferInstance, L.X j, L.zeroHomInProof hjn, by simp [submoduleInProof_527, hjn], by simp [hjn]⟩
      · exact ⟨L.B₀, inferInstance, L.Z, L.unpairPair_5, by simp [submoduleInProof_527, hjn], by simp [hjn]⟩)
    (fun j hj => L.indepSubmodule L.Z L.submoduleZMod_107 hj)
    (fun j hj => by simp [submoduleInProof_84, submoduleInProof_527, hj, show j < L.n by omega])
    (fun hknImpl => by simp [submoduleInProof_84, submoduleInProof_527, show ¬ L.n < k by omega, factorialBoundIdentity_7])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (AbsSubLeExpectEqSumDivCardTheory.propextSubmoduleEq fun ω => ?_)) (L.factorialBoundLeCard hjn)
      have e1 : L.submoduleInProof_84 k j = L.factorialBound j := by simp [submoduleInProof_84, show ¬ j < k by omega]
      have e2 : L.submoduleInProof_527 L.Z j = lieLeNorm (L.X j) := by simp [submoduleInProof_527, hjn]
      have e3Impl : (if j + 1 = L.n then (1 : ℤ) * L.submoduleInProof_84 k L.n ω else L.submoduleInProof_84 k (j + 1) ω) =
          L.factorialBound (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, one_mul, h1]
          simp [submoduleInProof_84, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [submoduleInProof_84, show ¬ j + 1 < k by omega]
      rw [e1, e2, e3Impl])
  refine ⟨E, squarefreeInProof_10, le_trans hOneLeMul_5 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hε : ∀ j ∈ (Finset.univ : Finset (Fin (L.n + 1))),
      (if (j : ℕ) < L.n then (m : ℝ) / L.submoduleInProof_18 j else (m : ℝ) / L.B₀) ≤ m / L.B₀ := by
    intro j _
    split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) L.powPosPosLt (L.submoduleBound_80 j)
    · exact le_rfl
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  rw [h1, h2]
  have hX : (0 : ℝ) ≤ ((L.n : ℝ) + 1) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hu]

theorem expIdentityLeCard_2 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k ≤ L.n) (m : ℕ) [NeZero m] :
    ∃ E : MixedSampleSpace → (Fin (L.n + 1) → ZMod m), IsUniformLocal E ∧
      eventProbability (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ submoduleInProof_2 m (L.submoduleInProof_97 c k j) ω) ≤
        2 * ((L.n : ℝ) + 1) * m / L.B₀ + 2 * m / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u := by
  have hu : (0 : ℝ) ≤ 1 / (L.u : ℝ) := by positivity
  obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := zModLeSum L.n k m hk (L.q₀ : ℤ) c (L.submoduleInProof_527 L.R) (L.submoduleInProof_97 c k)
    (fun j => if j < L.n then (m : ℝ) / L.submoduleInProof_18 j else (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) hu
    (fun j hj => by
      by_cases hjn : j < L.n
      · exact ⟨L.submoduleInProof_18 j, inferInstance, L.X j, L.zeroHomInProof hjn, by simp [submoduleInProof_527, hjn], by simp [hjn]⟩
      · exact ⟨(L.q₀ : ℕ) ^ L.b₁, inferInstance, L.R, L.unpairPair_6, by simp [submoduleInProof_527, hjn],
          by simp [hjn]⟩)
    (fun j hj => L.indepSubmodule L.R L.submoduleZMod_123 hj)
    (fun j hj => by simp [submoduleInProof_97, submoduleInProof_527, hj, show j < L.n by omega])
    (fun hknImpl => by simp [submoduleInProof_97, submoduleInProof_527, show ¬ L.n < k by omega])
    (fun j hkj hjn => by
      refine le_trans (le_of_eq (AbsSubLeExpectEqSumDivCardTheory.propextSubmoduleEq fun ω => ?_)) (L.smallBound_2 hc hjn)
      have e1 : L.submoduleInProof_97 c k j = L.small (L.submoduleInProof_73 c) j := by
        simp [submoduleInProof_97, show ¬ j < k by omega, show j ≠ L.n by omega]
      have e2 : L.submoduleInProof_527 L.R j = lieLeNorm (L.X j) := by simp [submoduleInProof_527, hjn]
      have e3Impl : (if j + 1 = L.n then c * L.submoduleInProof_97 c k L.n ω else L.submoduleInProof_97 c k (j + 1) ω) =
          L.small (L.submoduleInProof_73 c) (j + 1) ω := by
        by_cases h1 : j + 1 = L.n
        · rw [if_pos h1, h1, smallEqTop_2]
          simp [submoduleInProof_97, submoduleInProof_73, show ¬ L.n < k by omega]
        · rw [if_neg h1]
          simp [submoduleInProof_97, show ¬ j + 1 < k by omega, h1]
      rw [e1, e2, e3Impl])
  refine ⟨E, squarefreeInProof_10, le_trans hOneLeMul_5 ?_⟩
  have hB : (0 : ℝ) ≤ m / L.B₀ := by positivity
  have hR : (0 : ℝ) ≤ (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false]
  have hε : ∀ i ∈ (Finset.univ : Finset (Fin L.n)), (m : ℝ) / L.submoduleInProof_18 i ≤ m / L.B₀ := fun i _ =>
    div_le_div_of_nonneg_left (by positivity) L.powPosPosLt (L.submoduleBound_80 i)
  have hs := Finset.sum_le_card_nsmul _ _ _ hε
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h1 : 2 * ((L.n : ℝ) + 1) * m / L.B₀ = 2 * ((L.n + 1) * (m / L.B₀)) := by ring
  have h2 : ((L.n : ℝ) + 1) / L.u = (L.n + 1) * (1 / L.u) := by ring
  have h3 : 2 * (m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ = 2 * ((m : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by ring
  rw [h1, h2, h3]
  have hX : (0 : ℝ) ≤ (L.n : ℝ) * (m / L.B₀) := mul_nonneg (by positivity) hB
  linarith [hs, hX, hB, hR, hu]
end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
