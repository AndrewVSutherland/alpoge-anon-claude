module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.RingHomSurjectiveSurjInvEqTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def submoduleExpIdentity_22 (E : LocalResolutionData L) {ι κ : Type} (detEqFromCols : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → MixedSampleSpace → expIdentity E.w.D q)
    (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') (k₁ : κ) : MixedSampleSpace → expIdentity E.w.D (E.P ^ r) :=
  fun o => E.finrankBound r (Xb (detEqFromCols k₁)) o + E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o

def zModExpIdentity (E : LocalResolutionData L) {ι κ : Type} (detEqFromCols : κ → ι) (r : ℕ) {q q' : ℕ} (X : κ → MixedSampleSpace → expIdentity E.w.D q)
    (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') (k₁ : κ) :
    MixedSampleSpace → (κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k₁} → expIdentity E.w.D (E.P ^ r)) :=
  fun o => (fun k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o, fun b => E.finrankBound r (Xb b.1) o)

theorem sizeZMod (E : LocalResolutionData L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (detEqFromCols : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q)
    (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') (infinitePlaceInProof : ℕ) (hF : E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb) (r : ℕ)
    (hr : E.P ^ r ∣ q') (realInProof_42 : (r : ℝ) ≤ E.Z ^ 3) (k₁ : κ) :
    IsUniformLocal (pairVariables (submoduleExpIdentity_22 E detEqFromCols r X Xb k₁) (zModExpIdentity E detEqFromCols r X Xb k₁)) ∧
      eventProbability (fun o => E.finrankBound r (X k₁) o ≠ submoduleExpIdentity_22 E detEqFromCols r X Xb k₁ o) ≤ E.sc.τ / 32 ∧
      entropyFiltration E.w.W (pairVariables (submoduleExpIdentity_22 E detEqFromCols r X Xb k₁) (zModExpIdentity E detEqFromCols r X Xb k₁)) = E.submoduleInProof_159 detEqFromCols (E.P ^ r) X Xb ∧
      Loc (E.finrankBound r (X k₁)) ∧
      Real.log (Fintype.card (expIdentity E.w.D (E.P ^ r))) ≤ E.Z ^ 4 ∧
      Real.log (Fintype.card ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ detEqFromCols k₁} → expIdentity E.w.D (E.P ^ r)))) ≤
        2 * E.Z ^ (infinitePlaceInProof + 4) := by
  classical
  have hV := ArtinLSeries.IsGaloisProdCongrTheory.liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF
  set b₀ := detEqFromCols k₁ with hb₀
  have hρ : ∀ {n : ℕ} (x : expIdentity E.w.D n) (j : E.w.D),
      ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) x) j = (((x j).val : ℤ) : ZMod (E.P ^ r)) := by
    intro n x j
    show (((E.w.linearIndependentMemSubmodule 1).repr (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) x) j : ℤ) : ZMod (E.P ^ r)) = _
    rw [ZeroFreeHalfPlane.Field.lieLeNorm, Module.Basis.repr_sum_self]
  let φ : expIdentity E.w.D q' →+ expIdentity E.w.D (E.P ^ r) :=
    AddMonoidHom.compLeft (ZMod.castHom hr (ZMod (E.P ^ r))).toAddMonoidHom E.w.D
  have hφ : ∀ x : expIdentity E.w.D q', ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) x) = φ x := by
    intro x
    funext j
    rw [hρ]
    show (((x j).val : ℤ) : ZMod (E.P ^ r)) = ZMod.castHom hr (ZMod (E.P ^ r)) (x j)
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
  have hCardEqMulLeMulLeft : Function.Surjective φ := by
    intro z
    have hs := ZMod.ringHom_surjective (ZMod.castHom hr (ZMod (E.P ^ r)))
    refine ⟨fun j => Classical.choose (hs (z j)), funext fun j => ?_⟩
    exact Classical.choose_spec (hs (z j))
  let h : (ι → expIdentity E.w.D q') × (κ → expIdentity E.w.D q) →+
      expIdentity E.w.D (E.P ^ r) × ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ b₀} → expIdentity E.w.D (E.P ^ r))) :=
    { toFun := fun z => (ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (z.1 b₀)),
        (z.2, fun b => ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (z.1 b.1))))
      map_zero' := by
        simp only [hφ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero] <;> rfl
      map_add' := by
        intro z z'
        simp only [hφ, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Prod.mk_add_mk] <;> rfl }
  have hsh : Function.Surjective h := by
    rintro ⟨e, a, w⟩
    let g := Function.surjInv hCardEqMulLeMulLeft
    let submoduleInProof_41 : ι → expIdentity E.w.D q' := fun b => if hb : b = b₀ then g e else g (w ⟨b, hb⟩)
    refine ⟨(submoduleInProof_41, a), ?_⟩
    show (ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (submoduleInProof_41 b₀)),
        (a, fun b => ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (submoduleInProof_41 b.1)))) = (e, a, w)
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (submoduleInProof_41 b₀)) = e
      rw [hφ]
      simp only [submoduleInProof_41, dif_pos rfl]
      exact Function.surjInv_eq hCardEqMulLeMulLeft e
    · funext b
      show ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (submoduleInProof_41 b.1)) = w b
      rw [hφ]
      simp only [submoduleInProof_41, dif_neg b.2]
      exact Function.surjInv_eq hCardEqMulLeMulLeft _
  let c : (κ → expIdentity E.w.D q) → expIdentity E.w.D (E.P ^ r) := fun a =>
    ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (a k₁))
  let g2 : expIdentity E.w.D (E.P ^ r) × ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ b₀} → expIdentity E.w.D (E.P ^ r))) ≃
      expIdentity E.w.D (E.P ^ r) × ((κ → expIdentity E.w.D q) × ({b : ι // b ≠ b₀} → expIdentity E.w.D (E.P ^ r))) :=
    { toFun := fun z => (z.1 + c z.2.1, z.2)
      invFun := fun z => (z.1 - c z.2.1, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel _ _) rfl }
  have extInProof := IsUniformLocal.comp hV.1 (cardEqFintypeCardCardSubtype h hsh)
  have hU2Impl := submoduleIndep extInProof g2
  have pairInProof_27 : pairVariables (submoduleExpIdentity_22 E detEqFromCols r X Xb k₁) (zModExpIdentity E detEqFromCols r X Xb k₁) =
      fun o => g2 (h ((fun b => Xb b o), fun k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o)) := rfl
  have hBoundedDegreeIdentity : IsUniformLocal (X k₁) := (iffCardSubmoduleIndep.1 (submoduleSubmoduleHA hF.2.2.1)).1 k₁
  have hLogLeS : ∀ (n : ℕ) [NeZero n], Real.log (Fintype.card (expIdentity E.w.D n)) = Fintype.card E.w.D * Real.log n := by
    intro n _
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, ZMod.card]
  have hValueNonneg_101 : 0 ≤ Real.log (E.P : ℝ) := Real.log_natCast_nonneg _
  have hCardEqBy_153 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hZ0 : 0 < E.Z := by linarith [E.hZBound]
    rw [← Real.log_pow]
    have hP0 : (0 : ℝ) < E.P := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) E.mBound)
    refine (Real.log_le_log (pow_pos hP0 _) E.pow_le).trans ?_
    exact (Real.log_le_sub_one_of_pos hZ0).trans (by linarith)
  have hMap_7 : Real.log (Fintype.card (expIdentity E.w.D (E.P ^ r))) ≤ E.Z ^ 4 := by
    rw [hLogLeS, Nat.cast_pow, Real.log_pow]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc (Fintype.card E.w.D : ℝ) * (r * Real.log (E.P : ℝ)) = r * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ E.Z ^ 3 * E.Z := mul_le_mul realInProof_42 hCardEqBy_153 (mul_nonneg (Nat.cast_nonneg _) hValueNonneg_101)
          (pow_nonneg (by linarith [E.hZBound]) 3)
      _ = E.Z ^ 4 := by ring
  refine ⟨by rw [pairInProof_27]; exact hU2Impl, (hV.2 k₁).2.2 r, ?_, hBoundedDegreeIdentity.1.comp (fun x => ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) x)), hMap_7, ?_⟩
  ·
    unfold LocalResolutionData.submoduleInProof_159
    apply leAntisymmSetoidBoundEq
    · intro o o' he
      have hb := congrArg Prod.fst he
      have ha := congrArg Prod.snd he
      refine Prod.ext ?_ (Prod.ext ha ?_)
      · have h1 : E.finrankBound r (Xb b₀) o = E.finrankBound r (Xb b₀) o' := congrFun hb b₀
        have h2 : E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o = E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o' :=
          congrArg (fun z => ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) z)) (congrFun ha k₁)
        show E.finrankBound r (Xb b₀) o + E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o =
          E.finrankBound r (Xb b₀) o' + E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o'
        rw [h1, h2]
      · funext b
        exact congrFun hb b.1
    · intro o o' he
      have hE := congrArg Prod.fst he
      have hA := congrArg (fun z => z.2.1) he
      have hR := congrArg (fun z => z.2.2) he
      refine Prod.ext (funext fun b => ?_) hA
      by_cases hb : b = b₀
      · subst hb
        have h2 : E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o = E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o' :=
          congrArg (fun z => ZeroFreeHalfPlane.Field.expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) z)) (congrFun hA k₁)
        have hEImpl : E.finrankBound r (Xb b₀) o + E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o =
            E.finrankBound r (Xb b₀) o' + E.finrankBound r (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) o' := hE
        rw [h2] at hEImpl
        exact add_right_cancel hEImpl
      · exact congrFun hR ⟨b, hb⟩
  ·
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Fintype.card_fun (α := κ) (β := expIdentity E.w.D q),
      Fintype.card_fun (α := {b : ι // b ≠ b₀}) (β := expIdentity E.w.D (E.P ^ r)), Nat.cast_pow, Nat.cast_pow,
      Real.log_pow, Real.log_pow]
    have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
    have hq : (Fintype.card κ : ℝ) * Real.log (Fintype.card (expIdentity E.w.D q)) ≤ E.Z ^ infinitePlaceInProof := by
      rw [hLogLeS]
      have := hF.2.2.2.2.2.1
      unfold LocalResolutionData.cardLog at this
      linarith [mul_assoc (Fintype.card κ : ℝ) (Fintype.card E.w.D) (Real.log q)]
    have hsub : (Fintype.card {b : ι // b ≠ b₀} : ℝ) ≤ E.Z ^ infinitePlaceInProof :=
      (Nat.cast_le.2 (Fintype.card_subtype_le _)).trans hF.2.2.2.1
    have hs : (Fintype.card {b : ι // b ≠ b₀} : ℝ) * Real.log (Fintype.card (expIdentity E.w.D (E.P ^ r))) ≤
        E.Z ^ (infinitePlaceInProof + 4) := by
      rw [pow_add]
      exact mul_le_mul hsub hMap_7 (Real.log_natCast_nonneg _) (by positivity)
    have h4 : E.Z ^ infinitePlaceInProof ≤ E.Z ^ (infinitePlaceInProof + 4) := pow_le_pow_right₀ hZ1 (by omega)
    linarith

end ArtinLSeries.RingHomSurjectiveSurjInvEqTheory

end
