module

public import P.GaloisPrimeEstimates.GaloisConjugateShifts.ArtinLSeries
public import P.GaloisReductionEstimates.RationalPointHeights.SubmoduleZMod
public import P.GaloisPrimeEstimates.GaloisConjugateShifts.Matrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace HggLtOfLtOfEqTheory

open ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory.ChooseMulChooseLeChooseTheory

def algebraicIndependentAlgebraic (q₁ m : ℕ) (a : ZMod q₁) (t : ZMod m) : ZMod (q₁ * m) := ((a.val + q₁ * t.val : ℕ) : ZMod (q₁ * m))

theorem addIdentity_297 (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : ZMod q₁) (t : ZMod m) :
    (algebraicIndependentAlgebraic q₁ m a t).val = a.val + q₁ * t.val := by
  unfold algebraicIndependentAlgebraic
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have ha := ZMod.val_lt a
  have ht := ZMod.val_lt t
  calc a.val + q₁ * t.val < q₁ + q₁ * t.val := by omega
    _ = q₁ * (t.val + 1) := by ring
    _ ≤ q₁ * m := Nat.mul_le_mul_left _ ht

def submoduleZMod_83 (q₁ m : ℕ) [NeZero q₁] [NeZero m] : ZMod q₁ × ZMod m ≃ ZMod (q₁ * m) where
  toFun p := algebraicIndependentAlgebraic q₁ m p.1 p.2
  invFun z := ((z.val : ZMod q₁), ((z.val / q₁ : ℕ) : ZMod m))
  left_inv p := by
    obtain ⟨a, t⟩ := p
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [addIdentity_297]
    refine Prod.ext ?_ ?_
    · simp
    · simp only
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add, ZMod.natCast_zmod_val]
  right_inv z := by
    apply ZMod.val_injective
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [addIdentity_297, ZMod.val_natCast]
    have hz := ZMod.val_lt z
    have hd : z.val / q₁ < m := (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_eq hz (Nat.mul_comm q₁ m))
    rw [Nat.mod_eq_of_lt hd, Nat.mod_add_div]

def zMod_239 (J : Type) (q₁ m : ℕ) [NeZero q₁] [NeZero m] :
    (J → ZMod q₁) × (J → ZMod m) ≃ (J → ZMod (q₁ * m)) where
  toFun p := fun j => algebraicIndependentAlgebraic q₁ m (p.1 j) (p.2 j)
  invFun z := (fun j => ((submoduleZMod_83 q₁ m).symm (z j)).1, fun j => ((submoduleZMod_83 q₁ m).symm (z j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg Prod.fst ((submoduleZMod_83 q₁ m).symm_apply_apply (p.1 j, p.2 j))
    · exact congrArg Prod.snd ((submoduleZMod_83 q₁ m).symm_apply_apply (p.1 j, p.2 j))
  right_inv z := funext fun j => (submoduleZMod_83 q₁ m).apply_symm_apply (z j)

theorem artinLSeriesEqT {J : Type} (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : J → ZMod q₁) (t : J → ZMod m) :
    ArtinLSeries.GaloisConjugateShifts.submoduleZMod_39 q₁ m (fun j => algebraicIndependentAlgebraic q₁ m (a j) (t j)) = t := by
  funext j
  have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  simp only [ArtinLSeries.GaloisConjugateShifts.submoduleZMod_39, addIdentity_297]
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt (a j)), zero_add, ZMod.natCast_zmod_val]

def zMod_255 {J : Type} [Fintype J] [DecidableEq J] (q : ℕ) (g g' : Matrix J J ℤ) (h : g * g' = 1)
    (h' : g' * g = 1) : (J → ZMod q) ≃ (J → ZMod q) where
  toFun v := (g'.map (Int.cast : ℤ → ZMod q)).mulVec v
  invFun v := (g.map (Int.cast : ℤ → ZMod q)).mulVec v
  left_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h
    rw [map_mul, map_one] at e
    change (g.map (Int.cast : ℤ → ZMod q) * g'.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  right_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h'
    rw [map_mul, map_one] at e
    change (g'.map (Int.cast : ℤ → ZMod q) * g.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

theorem filterLeFrame {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L)
    {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
    (X : Fin (r + 1) × ν → MixedSampleSpace → expIdentity D q₁) (T : MixedSampleSpace → Fin (r + 1) × ν → expIdentity D m)
    (hU : IsUniformLocal (pairVariables (fun o x => X x o) T)) :
    ∃ (Z : ν × Fin (r + 1) → MixedSampleSpace → expIdentity D (q₁ * m))
      (c : (Fin (r + 1) × ν → expIdentity D m) → Fin (r + 1) × ν → 𝓞 L),
      IsUniformLocal (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
      eventProbability (fun o => ∃ x : Fin (r + 1) × ν,
        ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * lieLeNorm b (Z (x.2, l) o) ≠
          lieLeNorm b (X x o) + (q₁ : 𝓞 L) * lieLeNorm b (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
        ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D) * matrixInProof_671 b ϖ ^ r / m := by
  classical
  let g := matrixInProof_532 b ϖ r ν
  let g' := matrixInProof_532 b (-ϖ) r ν
  have hgg : g * g' = 1 := matrixEqOne_62 b ϖ r ν
  have hgg' : g' * g = 1 := by
    have := matrixEqOne_62 b (-ϖ) r ν
    rwa [neg_neg] at this
  let Y : MixedSampleSpace → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o j => algebraicIndependentAlgebraic q₁ m (X j.1 o j.2) (T o j.1 j.2)
  have hY : IsUniformLocal Y := by
    have := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hU
      ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm).trans (zMod_239 _ q₁ m))
    exact this
  let submoduleZMod_13 : MixedSampleSpace → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o => (g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o)
  have hCons : IsUniformLocal submoduleZMod_13 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hY (zMod_255 (q₁ * m) g g' hgg hgg')
  let Z : ν × Fin (r + 1) → MixedSampleSpace → expIdentity D (q₁ * m) := fun y o e => submoduleZMod_13 o ((y.2, y.1), e)
  have hZImpl : IsUniformLocal (fun o (y : ν × Fin (r + 1)) => Z y o) := by
    have := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hCons
      ((Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl D)) (Equiv.refl _)).trans
        (Equiv.curry _ _ _))
    exact this
  have hunit : IsUnit (g'.map (Int.cast : ℤ → ZMod (q₁ * m))) := by
    have e := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg
    have e' := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg'
    rw [map_mul, map_one] at e e'
    exact ⟨⟨_, _, e', e⟩, rfl⟩
  have hH : ∀ j, ∑ k, ((|g' j k| : ℤ) : ℝ) ≤ matrixInProof_671 b ϖ ^ r := fun j => by
    have := matrixBound_206 b (-ϖ) r ν j
    rwa [matrixIdentity_821] at this
  obtain ⟨addBound_2, hct⟩ := ArtinLSeries.GaloisConjugateShifts.qLeCard q₁ m g' hunit (matrixInProof_671 b ϖ ^ r) hH hY
  let c : (Fin (r + 1) × ν → expIdentity D m) → Fin (r + 1) × ν → 𝓞 L := fun t x =>
    ∑ d, (g.mulVec (addBound_2 fun j => t j.1 j.2)) (x, d) • b d
  refine ⟨Z, c, hZImpl, ?_⟩
  have hcard : (Fintype.card ((Fin (r + 1) × ν) × D) : ℝ) =
      (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by
    rw [Fintype.card_prod (Fin (r + 1) × ν) D]
    push_cast
    ring
  refine le_trans (measureReal_mono ?_) (hcard ▸ hct)
  intro o ho
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro hgood
  obtain ⟨x, hx⟩ := ho
  apply hx
  have hAddBound_17 : ArtinLSeries.GaloisConjugateShifts.submoduleZMod_39 q₁ m (Y o) = fun j => T o j.1 j.2 := artinLSeriesEqT q₁ m _ _
  rw [hAddBound_17] at hgood
  have hlift := ArtinLSeries.GaloisConjugateShifts.zModEqMulVec_2 (q₁ * m) g' (Y o)
  have periodPair : g.mulVec (ArtinLSeries.GaloisConjugateShifts.artinLSeries_25 (submoduleZMod_13 o)) =
      ArtinLSeries.GaloisConjugateShifts.artinLSeries_25 (Y o) - ((q₁ * m : ℕ) : ℤ) • g.mulVec (addBound_2 fun j => T o j.1 j.2) := by
    change g.mulVec (ArtinLSeries.GaloisConjugateShifts.artinLSeries_25 ((g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o))) = _
    rw [hlift, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec, hgood]
  have hsum := matrixEqSum_22 b ϖ r ν (ArtinLSeries.GaloisConjugateShifts.artinLSeries_25 (submoduleZMod_13 o)) x
  have hL : ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
      lieLeNorm b (Z (x.2, l) o) = ∑ d, (g.mulVec (ArtinLSeries.GaloisConjugateShifts.artinLSeries_25 (submoduleZMod_13 o))) (x, d) • b d := hsum.symm
  rw [hL, periodPair]
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, ArtinLSeries.GaloisConjugateShifts.artinLSeries_25, Y, addIdentity_297]
  congr 1
  · simp only [ZeroFreeHalfPlane.Field.lieLeNorm, Nat.cast_add, Nat.cast_mul, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]
  · simp only [c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, mul_smul, zsmul_eq_mul, Int.cast_natCast]

theorem oneBound_488 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) :
    1 ≤ matrixInProof_671 b ϖ := by
  unfold matrixInProof_671
  have : (0 : ℝ) ≤ ∑ d, ∑ e, ((|matrixInProof_347 b ϖ d e| : ℤ) : ℝ) :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => by exact_mod_cast abs_nonneg _
  linarith

end HggLtOfLtOfEqTheory

theorem derivationIdentity (w₀ : PairMemDomUpperData L) (ϖ : 𝓞 L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : PairMemDomUpperData L, w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
      (X : Fin (r + 1) × ν → MixedSampleSpace → expIdentity w.D q₁) (T : MixedSampleSpace → Fin (r + 1) × ν → expIdentity w.D m),
      IsUniformLocal (pairVariables (fun o x => X x o) T) →
      ∃ (Z : ν × Fin (r + 1) → MixedSampleSpace → expIdentity w.D (q₁ * m))
        (c : (Fin (r + 1) × ν → expIdentity w.D m) → Fin (r + 1) × ν → 𝓞 L),
        IsUniformLocal (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
        eventProbability (fun o => ∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.submoduleInProof_5 1 (Z (x.2, l)) o ≠
            w.submoduleInProof_5 1 (X x) o + (q₁ : 𝓞 L) * lieLeNorm (w.linearIndependentMemSubmodule 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
          ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card w.D) * C ^ r / m := by
  refine ⟨ChooseMulChooseLeChooseTheory.matrixInProof_671 (w₀.linearIndependentMemSubmodule 1) ϖ, HggLtOfLtOfEqTheory.oneBound_488 _ _, ?_⟩
  intro w hw ν _ _ r q₁ m _ _ X T hU
  have hC : ChooseMulChooseLeChooseTheory.matrixInProof_671 (w.linearIndependentMemSubmodule 1) ϖ = ChooseMulChooseLeChooseTheory.matrixInProof_671 (w₀.linearIndependentMemSubmodule 1) ϖ :=
    congrArg (fun h : ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData L => ChooseMulChooseLeChooseTheory.matrixInProof_671 (h.linearIndependentMemSubmodule 1) ϖ) hw
  rw [← hC]
  exact HggLtOfLtOfEqTheory.filterLeFrame (w.linearIndependentMemSubmodule 1) ϖ X T hU

end ArtinLSeries.GaloisConjugateShifts.IsGaloisNatCastZmodValTheory
