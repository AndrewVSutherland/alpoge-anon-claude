module
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem univLeAdd_5 {q m : ℕ} [NeZero q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c).card ≤ q / m + 1 := by
  classical
  have hinj : Set.InjOn (fun u : ZMod q => u.val / m)
      ↑(Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c) := by
    intro u hu u' hu' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
    push_cast at hu hu'
    have hm : u.val % m = u'.val % m := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hu.trans hu'.symm)
    apply ZMod.val_injective
    simp only at h
    rw [← Nat.div_add_mod u.val m, ← Nat.div_add_mod u'.val m, hm, h]
  calc _ ≤ (Finset.range (q / m + 1)).card := by
        refine Finset.card_le_card_of_injOn _ ?_ hinj
        intro u _
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt u).le)
    _ = q / m + 1 := Finset.card_range _

theorem zModBound_28 {q m : ℕ} [NeZero q] [NeZero m] (g : ZMod m → ℝ) (h0 : ∀ c, 0 ≤ g c)
    (h1 : ∀ c, g c ≤ 1) : (𝔼 u : ZMod q, g ((u.val : ℤ) : ZMod m)) ≤ (𝔼 c : ZMod m, g c) + (m : ℝ) / q := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.card_univ, ZMod.card,
    ZMod.card]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hSLeUniv : ∑ u : ZMod q, g ((u.val : ℤ) : ZMod m) = ∑ c : ZMod m,
      ((Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c).card : ℝ) * g c := by
    rw [← Finset.sum_fiberwise Finset.univ (fun u : ZMod q => ((u.val : ℤ) : ZMod m))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.1 hu).2]), Finset.sum_const, nsmul_eq_mul]
  have hbound : ∀ c : ZMod m,
      ((Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c).card : ℝ) ≤ (q : ℝ) / m + 1 := by
    intro c
    have h := univLeAdd_5 (q := q) (m := m) c
    have h2 : ((q / m : ℕ) : ℝ) ≤ (q : ℝ) / m := Nat.cast_div_le
    calc _ ≤ ((q / m + 1 : ℕ) : ℝ) := by exact_mod_cast h
      _ ≤ _ := by push_cast; linarith
  have hsum : ∑ c : ZMod m, ((Finset.univ.filter fun u : ZMod q => ((u.val : ℤ) : ZMod m) = c).card : ℝ) * g c
      ≤ ((q : ℝ) / m + 1) * ∑ c : ZMod m, g c := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hbound c) (h0 c)
  have hg : ∑ c : ZMod m, g c ≤ m := by
    calc _ ≤ ∑ _c : ZMod m, (1 : ℝ) := Finset.sum_le_sum fun c _ => h1 c
      _ = m := by simp [ZMod.card]
  have hg0 : 0 ≤ ∑ c : ZMod m, g c := Finset.sum_nonneg fun c _ => h0 c
  rw [hSLeUniv, div_le_iff₀ hq,
    show ((∑ c : ZMod m, g c) / m + (m : ℝ) / q) * q = (q : ℝ) / m * ∑ c : ZMod m, g c + m by field_simp]
  nlinarith

theorem existsSubmoduleZMod {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m] {Z : MixedSampleSpace → ZMod q} {U : MixedSampleSpace → ZMod q'}
    (h : IsUniformLocal (pairVariables Z U)) : ∃ E : MixedSampleSpace → ZMod m, ZModCondition_2 ((m : ℝ) / q') E (lieLeNorm U) ∧ Indep E Z := by
  obtain ⟨hZImpl, hU, hZU⟩ := indepIff.1 h
  have hV : Loc (submoduleInProof_2 m (lieLeNorm U)) := by
    have := AbsSubLeExpectEqSumDivCardTheory.locGt hU.1 (AbsSubLeExpectEqSumDivCardTheory.locGtC ()) (fun u (_ : Unit) => ((u.val : ℤ) : ZMod m))
    exact this
  obtain ⟨E, hE, hEZ, hpr⟩ := AbsSubLeExpectEqSumDivCardTheory.disjointIdentity (Γ := ZMod m) hZImpl.1 hV (τ := (m : ℝ) / q') (by
    intro A
    have e1 : eventProbability (fun ω => (Z ω, submoduleInProof_2 m (lieLeNorm U) ω) ∈ A) =
        𝔼 u : ZMod q', eventProbability (fun ω => (Z ω, ((u.val : ℤ) : ZMod m)) ∈ A) :=
      AbsSubLeExpectEqSumDivCardTheory.sumIdentityLocGtGt hU hZU.symm (fun z u => (z, ((u.val : ℤ) : ZMod m)) ∈ A)
    rw [e1]
    exact zModBound_28 (fun c => eventProbability fun ω => (Z ω, c) ∈ A) (fun c => AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 _) (fun c => AbsSubLeExpectEqSumDivCardTheory.oneBound_8 _))
  exact ⟨E, ⟨hE, hpr⟩, hEZ⟩

end ZeroFreeHalfPlane
