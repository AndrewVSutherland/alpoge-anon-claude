import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.ValuationLamCondition
open Matrix
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem singleIdentity_12 (R : Type) [Ring R] : adjoinEqA R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem mulIff_20 {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ adjoinEqA ℝ a * L.j = L'.j * adjoinEqA ℝ a ∧ ∀ s ∈ Δ, adjoinEqA subringZMod a * L.ρ s = L'.ρ s * adjoinEqA subringZMod a := Iff.rfl

theorem mulMemL {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} {L'' : EvenAevalIdentityValuationData Γ μ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L L' Δ) (hb : b ∈ Hom L' L'' Δ) : b * a ∈ Hom L L'' Δ := by
  rw [mulIff_20] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [mulIdentity_14, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [mulIdentity_14, Matrix.mul_assoc, ha.2 s hs, ← Matrix.mul_assoc, hb.2 s hs, Matrix.mul_assoc]

theorem submonoidEndEqTop_2 {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := mulIff_20.2 ⟨(mulIff_20.1 ha).1, fun s _ => (mulIff_20.1 ha).2 s (Subgroup.mem_top s)⟩

def subringMatrix_4 (L : EvenAevalIdentityValuationData Γ ι) (Δ : Subgroup Γ) : Subring (Matrix ι ι ℤ) where
  carrier := {a | a ∈ Hom L L Δ}
  mul_mem' {a b} ha hb := mulMemL (L := L) (L' := L) (L'' := L) hb ha
  one_mem' := mulIff_20.2 ⟨by rw [singleIdentity_12, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [singleIdentity_12, Matrix.one_mul, Matrix.mul_one]⟩
  add_mem' ha hb := (Hom L L Δ).add_mem ha hb
  zero_mem' := (Hom L L Δ).zero_mem
  neg_mem' ha := (Hom L L Δ).neg_mem ha

theorem subringMatrixIff_3 {L : EvenAevalIdentityValuationData Γ ι} {Δ : Subgroup Γ} {a : Matrix ι ι ℤ} : a ∈ subringMatrix_4 L Δ ↔ a ∈ Hom L L Δ := Iff.rfl

theorem sizeInProof_2 {X Y : ℕ} {S : Set (Matrix κ ι ℤ)} (h : Small X S) (hXY : X ≤ Y) : Small Y S := by
  unfold Small at h ⊢
  refine fun a ha => AddSubgroup.closure_mono (h := {b ∈ S | ∀ i j, |b i j| ≤ (X : ℤ)})
    (k := {b ∈ S | ∀ i j, |b i j| ≤ (Y : ℤ)}) ?_ (h ha)
  intro b hb
  exact ⟨hb.1, fun i j => (hb.2 i j).trans (by exact_mod_cast hXY)⟩

theorem orderInProof_32 {X Y : ℕ} {O : Subring (Matrix ι ι ℤ)} (h : Order X O) (hXY : X ≤ Y) : Order Y O := by
  obtain ⟨h1, r, b, h0, h2⟩ := h
  exact ⟨sizeInProof_2 h1 hXY, r, b, h0, h2.trans (by exact_mod_cast hXY)⟩

theorem factorialBound_21 {R n : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (hn : n ≤ R) : (n + 1).factorial ≤ SiegelOptimalBounds.E 1 R :=
  SiegelOptimalBounds.integralBoundEqMin hR ((SiegelOptimalBounds.Le.primrecGtFactorial (SiegelOptimalBounds.Le.add (SiegelOptimalBounds.Le.subInProof_2 (j := 0) hn) SiegelOptimalBounds.Le.ackBound)).mono)

theorem rangeEqIdeal (h1 : IsSaturatedAddSubmonoidCondition) (h2 : OneTraceCondition) (h3 : SubmoduleIsHomogeneousCondition) (h4 : MatrixAddSubgroupCondition_2) (h5 : SubsemiringDepCondition) (h6Impl : PrimrecPrimrecRelCondition_2) : BasisIntermediateFieldCondition := by
  intro Γ ι _ _ _ L R X χ Δ hR hn fMembership hfull
  obtain ⟨γ, L₁, E, w, hγ, hγ', hinv, hw⟩ := h3 Γ ι L χ fMembership
  have hiso : CardSubringZModCondition L₁ L := ⟨rfl, γ.1, hγ, 1, one_pos, γ⁻¹.1, by rw [one_smul]; exact γ.inv_mul⟩
  obtain ⟨N, hN, hP⟩ := hfull L₁ hiso
  have hadj := (h2 Γ ι L₁ χ E Δ hinv).1
  have hc : (0 : ℝ) < 1 / ((card ι + 1).factorial : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have hc' : (1 / ((card ι + 1).factorial : ℝ))⁻¹ ≤ (SiegelOptimalBounds.E 1 R : ℝ) := by
    rw [one_div, inv_inv]; exact Nat.cast_le.2 (factorialBound_21 hR hn)
  have hS := h4 ι (SiegelOptimalBounds.E 1 R) N (1 / ((card ι + 1).factorial : ℝ)) _ w (Hom L₁ L₁ Δ) (hR.E 1) (SiegelOptimalBounds.cardLeMinpoly 1 hn)
    hc hc' hw hadj hP
  rw [(h6Impl.2.1 12 R N hR).2.1] at hS
  have hO := h5 ι R _ _ (subringMatrix_4 L₁ Δ) hR hn hinv.2.1.2 hadj hS
  refine ⟨γ, subringMatrix_4 L₁ Δ, orderInProof_32 hO ?_, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · refine h6Impl.1 2 13 16 R _ X hR (by norm_num) (by norm_num) ?_
    unfold finrankEqSubmodule
    exact Nat.pow_le_pow_left (by omega) _
  · intro m a hm ha
    exact (h1 Γ ι ι L₁ L₁).1 Δ m a hm ha
  · exact mulMemL (submonoidEndEqTop_2 hγ') (mulMemL (subringMatrixIff_3.1 ha) (submonoidEndEqTop_2 hγ))
  · have h := mulMemL (submonoidEndEqTop_2 hγ) (mulMemL ha (submonoidEndEqTop_2 hγ'))
    rw [show γ⁻¹.1 * (γ.1 * a * γ⁻¹.1) * γ.1 = a by
      simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]] at h
    exact subringMatrixIff_3.2 h

end TorsionPoints.P.ValuationLamCondition

theorem TorsionPoints.P.valuationIdentity (h1 : TorsionPoints.IsSaturatedAddSubmonoidCondition) (h2 : TorsionPoints.OneTraceCondition) (h3 : TorsionPoints.SubmoduleIsHomogeneousCondition) (h4 : TorsionPoints.MatrixAddSubgroupCondition_2) (h5 : TorsionPoints.SubsemiringDepCondition) (h6Impl : TorsionPoints.PrimrecPrimrecRelCondition_2) : TorsionPoints.BasisIntermediateFieldCondition :=
  TorsionPoints.P.ValuationLamCondition.rangeEqIdeal h1 h2 h3 h4 h5 h6Impl
