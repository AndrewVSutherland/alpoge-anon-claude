module

public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.GaloisReductionEstimates.RationalPointHeights.BijectiveCast

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts

open ArithmeticProofFramework.ResidueGeometry

variable {J : Type} [Fintype J] [DecidableEq J]

def artinLSeries_25 {q : ℕ} (Z : J → ZMod q) : J → ℤ := fun j => ((Z j).val : ℤ)

def mulVecCast (q : ℕ) (g : Matrix J J ℤ) (Z : J → ZMod q) : J → ℤ :=
  fun j => ((g.mulVec (artinLSeries_25 Z)) j - artinLSeries_25 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j) / (q : ℤ)

def zModQ (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod q'' := fun j => ((Z j).val : ZMod q'')

def submoduleZMod_39 (q'' m : ℕ) (Z : J → ZMod (q'' * m)) : J → ZMod m := fun j => (((Z j).val / q'' : ℕ) : ZMod m)

theorem zModEqMulVec_2 (q : ℕ) [NeZero q] (g : Matrix J J ℤ) (Z : J → ZMod q) :
    artinLSeries_25 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) = g.mulVec (artinLSeries_25 Z) - (q : ℤ) • mulVecCast q g Z := by
  funext j
  have hd : (q : ℤ) ∣ (g.mulVec (artinLSeries_25 Z)) j - artinLSeries_25 ((g.map (Int.cast : ℤ → ZMod q)).mulVec Z) j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [artinLSeries_25, Matrix.mulVec, dotProduct, Matrix.map_apply]
  simp only [mulVecCast, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' hd]
  ring

theorem qIdentity_33 (q'' m : ℕ) [NeZero q''] [NeZero m] (Z : J → ZMod (q'' * m)) :
    artinLSeries_25 Z = artinLSeries_25 (zModQ q'' m Z) + (q'' : ℤ) • artinLSeries_25 (submoduleZMod_39 q'' m Z) := by
  funext j
  simp only [artinLSeries_25, zModQ, submoduleZMod_39, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hvImpl := (Z j).val_lt
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hvImpl)]
  exact_mod_cast (Nat.mod_add_div _ _).symm

theorem qGtSubmoduleZMod (q'' m : ℕ) [NeZero q''] [NeZero m] {Z : MixedSampleSpace → J → ZMod (q'' * m)} (hZImpl : IsUniformLocal Z) :
    IsUniformLocal (pairVariables (fun ω => zModQ q'' m (Z ω)) fun ω => submoduleZMod_39 q'' m (Z ω)) := by
  classical
  have hinj : Function.Injective (fun z : J → ZMod (q'' * m) => (zModQ q'' m z, submoduleZMod_39 q'' m z)) := by
    intro z z' h
    simp only [Prod.mk.injEq] at h
    have hl := qIdentity_33 q'' m z
    have hl' := qIdentity_33 q'' m z'
    rw [h.1, h.2, ← hl'] at hl
    funext j
    have := congrFun hl j
    simp only [artinLSeries_25, Nat.cast_inj] at this
    exact ZMod.val_injective _ this
  have hbij : Function.Bijective (fun z : J → ZMod (q'' * m) => (zModQ q'' m z, submoduleZMod_39 q'' m z)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp [ZMod.card, mul_pow]
  exact SurjectiveIffBijectiveFilterOrTheory.equivOfBijective_2 hZImpl hbij

theorem qEqMulVec (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ) (Z : J → ZMod (q'' * m)) (j : J)
    (hfarImpl : ¬ (((g.map (Int.cast : ℤ → ZMod m)).mulVec (submoduleZMod_39 q'' m Z) j).val < ∑ k, (g j k).natAbs ∨
      m ≤ ((g.map (Int.cast : ℤ → ZMod m)).mulVec (submoduleZMod_39 q'' m Z) j).val + ∑ k, (g j k).natAbs)) :
    mulVecCast (q'' * m) g Z j = (g.mulVec (artinLSeries_25 (submoduleZMod_39 q'' m Z))) j / (m : ℤ) := by
  set x := (g.map (Int.cast : ℤ → ZMod m)).mulVec (submoduleZMod_39 q'' m Z) j with hxdef
  set S : ℕ := ∑ k, (g j k).natAbs with hSdef
  set A : ℤ := (g.mulVec (artinLSeries_25 (zModQ q'' m Z))) j with hAEqAdd
  set B : ℤ := (g.mulVec (artinLSeries_25 (submoduleZMod_39 q'' m Z))) j with hBdefImpl
  have hq : (0 : ℤ) < q'' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q'')
  have hm : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : ((x.val : ℕ) : ℤ) = B % m := by
    rw [← ZMod.val_intCast]
    congr 2
    simp [hxdef, hBdefImpl, Matrix.mulVec, dotProduct, artinLSeries_25, Matrix.map_apply]
  have hS : ((S : ℕ) : ℤ) = ∑ k, |g j k| := by
    simp [hSdef]
  have hA : |A| ≤ (S : ℤ) * q'' := by
    calc |A| ≤ ∑ k, |g j k * ((zModQ q'' m Z k).val : ℤ)| := by
          simp only [hAEqAdd, Matrix.mulVec, dotProduct, artinLSeries_25]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |g j k| * (q'' : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h0 := (zModQ q'' m Z k).val_lt
          have h1 : |((zModQ q'' m Z k).val : ℤ)| ≤ q'' := by
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast h0.le
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (S : ℤ) * q'' := by rw [← Finset.sum_mul, hS]
  have hAlgebraMapIdentity_15 : S ≤ x.val ∧ x.val + S < m := by omega
  have h1 : (S : ℤ) ≤ B % m := by rw [← hx]; exact_mod_cast hAlgebraMapIdentity_15.1
  have h2 : B % m + S < m := by rw [← hx]; exact_mod_cast hAlgebraMapIdentity_15.2
  have hL : g.mulVec (artinLSeries_25 Z) j = A + (q'' : ℤ) * B := by
    rw [qIdentity_33 q'' m Z, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [hAEqAdd, hBdefImpl]
  have hc := congrFun (zModEqMulVec_2 (q'' * m) g Z) j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc
  have hR0Impl : (0 : ℤ) ≤ artinLSeries_25 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j := by
    simp only [artinLSeries_25]
    exact Int.natCast_nonneg _
  have hR1 : artinLSeries_25 ((g.map (Int.cast : ℤ → ZMod (q'' * m))).mulVec Z) j < ((q'' * m : ℕ) : ℤ) := by
    simp only [artinLSeries_25]
    exact_mod_cast ZMod.val_lt _
  have hqm : (0 : ℤ) < ((q'' * m : ℕ) : ℤ) := by push_cast; positivity
  have redInProof_15 : mulVecCast (q'' * m) g Z j = g.mulVec (artinLSeries_25 Z) j / ((q'' * m : ℕ) : ℤ) := by
    set c := mulVecCast (q'' * m) g Z j
    have k1Impl : c * ((q'' * m : ℕ) : ℤ) ≤ g.mulVec (artinLSeries_25 Z) j := by linarith
    have k2Impl : g.mulVec (artinLSeries_25 Z) j < (c + 1) * ((q'' * m : ℕ) : ℤ) := by linarith
    have e1 := (Int.le_ediv_iff_mul_le hqm).mpr k1Impl
    have e2 := (Int.ediv_lt_iff_lt_mul hqm).mpr k2Impl
    exact le_antisymm e1 (Int.lt_add_one_iff.mp e2)
  rw [redInProof_15, hL]
  push_cast
  exact SurjectiveIffBijectiveFilterOrTheory.addIdentity_615 hq hm hA h1 h2

theorem qLeCard (q'' m : ℕ) [NeZero q''] [NeZero m] (g : Matrix J J ℤ)
    (hg : IsUnit (g.map (Int.cast : ℤ → ZMod (q'' * m)))) (H : ℝ) (hH : ∀ j, ∑ k, ((|g j k| : ℤ) : ℝ) ≤ H)
    {Z : MixedSampleSpace → J → ZMod (q'' * m)} (hZImpl : IsUniformLocal Z) :
    ∃ c : (J → ZMod m) → J → ℤ,
      eventProbability (fun ω => mulVecCast (q'' * m) g (Z ω) ≠ c (submoduleZMod_39 q'' m (Z ω))) ≤ 4 * Fintype.card J * H / m := by
  classical
  set idealIdentity := g.map (Int.cast : ℤ → ZMod m) with hgm
  let S : J → ℕ := fun j => ∑ k, (g j k).natAbs
  let supportLeLog : J → Finset (ZMod m) := fun j =>
    Finset.univ.filter (fun x => x.val < S j ∨ m ≤ x.val + S j)
  refine ⟨fun h j => (g.mulVec (artinLSeries_25 h)) j / (m : ℤ), ?_⟩
  have hY : IsUniformLocal (fun ω => idealIdentity.mulVec (submoduleZMod_39 q'' m (Z ω))) :=
    SurjectiveIffBijectiveFilterOrTheory.equivOfBijective_2 (ExportDependsOnTheory.submoduleHASubmodule (qGtSubmoduleZMod q'' m hZImpl))
      (SurjectiveIffBijectiveFilterOrTheory.bijectiveCast q'' m g hg)
  have key : ∀ ω, mulVecCast (q'' * m) g (Z ω) ≠ (fun j => (g.mulVec (artinLSeries_25 (submoduleZMod_39 q'' m (Z ω)))) j / (m : ℤ)) →
      ∃ j, idealIdentity.mulVec (submoduleZMod_39 q'' m (Z ω)) j ∈ supportLeLog j := by
    intro ω hNeInProof
    by_contra hallImpl
    push Not at hallImpl
    apply hNeInProof
    funext j
    have := hallImpl j
    simp only [supportLeLog, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact qEqMulVec q'' m g (Z ω) j this
  have hcard : ∀ j, ((supportLeLog j).card : ℝ) ≤ 4 * H := by
    intro j
    have h1 : (supportLeLog j).card ≤ 2 * S j := SurjectiveIffBijectiveFilterOrTheory.univLeMul_2 m (S j)
    have h2 : (S j : ℝ) ≤ H := by
      have := hH j
      simpa [S, Nat.cast_sum, Nat.cast_natAbs] using this
    have h3 : ((supportLeLog j).card : ℝ) ≤ 2 * (S j : ℝ) := by exact_mod_cast h1
    have h4 : (0 : ℝ) ≤ S j := Nat.cast_nonneg _
    linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  calc eventProbability (fun ω => mulVecCast (q'' * m) g (Z ω) ≠ (fun h j => (g.mulVec (artinLSeries_25 h)) j / (m : ℤ)) (submoduleZMod_39 q'' m (Z ω)))
      ≤ eventProbability (fun ω => ∃ j, idealIdentity.mulVec (submoduleZMod_39 q'' m (Z ω)) j ∈ supportLeLog j) := SurjectiveIffBijectiveFilterOrTheory.unfoldMeasureRealMonoLe key
    _ ≤ ∑ j, eventProbability (fun ω => idealIdentity.mulVec (submoduleZMod_39 q'' m (Z ω)) j ∈ supportLeLog j) := SurjectiveIffBijectiveFilterOrTheory.sumBound_3 _
    _ = ∑ j, ((supportLeLog j).card : ℝ) / m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [SurjectiveIffBijectiveFilterOrTheory.cardIdentity_41 (SurjectiveIffBijectiveFilterOrTheory.coordGt hY j) (supportLeLog j), ZMod.card]
    _ ≤ ∑ _j : J, 4 * H / m := Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hcard j) hm.le
    _ = 4 * Fintype.card J * H / m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ArtinLSeries.GaloisConjugateShifts
