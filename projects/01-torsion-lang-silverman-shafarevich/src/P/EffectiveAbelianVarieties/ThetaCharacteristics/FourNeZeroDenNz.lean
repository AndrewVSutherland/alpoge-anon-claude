import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module

noncomputable section
namespace ThetaConstants.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : ZmultiplesCarrier n → k}
open ChartsAndUniformization.AddSubAssocZsmulOneTheory

theorem addEqPow_14 (h : EvenSubmoduleCardZmultiplesData 2 E θ) (a : ZmultiplesCarrier n) {l} (hl : l ∈ submoduleInProof_19 n) :
    subIffIdeal 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + subIsSymm a l)) • subIffIdeal 4 E θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * linearMapFstAdd _ (natDegreeEqEval b) l = z := by
    obtain ⟨w, rfl⟩ := isIntegralIff_2.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, isIntegralIdentity_2 four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← smulSndEq, subIsSymm, isIntegralInProof, dotProduct]⟩
  rw [Pi.smul_apply, subIffIdeal, subIffIdeal, smul_add, add_right_comm, h.mapsToIdentity _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)), ← mulEqOne_22 h z, ← h.add,
    ← hz]
  congr 2
  simp only [smulSndEq, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem den (a : ZmultiplesCarrier n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ submoduleInProof_19 n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _), NatCastPosMemZmultiplesIffTheory.zModIff.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end ThetaConstants.K

namespace ThetaConstants.repEqZero

variable {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

theorem mulIdentity_133 {n : Type} [Fintype n] [DecidableEq n] {L : snocLast} [NumberField L] (Y : Ab L e ε n) {τ : DualCondition L}
    (f : quotientAddGroupMkSurjective Y.Φ τ (2 * 4 ^ 2)) {a a' : ZmultiplesCarrier n} (u : Y.Φ τ a = a') :
    ∃ c : AlgebraicNumbers, ∀ b, τ.1 (ChartsAndUniformization.subIffIdeal 4 ε Y.θ a b) = c * ChartsAndUniformization.subIffIdeal 4 ε Y.θ a' b := by
  have h := Y.avImpl.matrixInProof_21 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, lamSubmodule, u₃⟩ := subMemSubmodule_5 Y.avImpl τ (N := 2 * 4 ^ 2 * m) (by positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ submoduleInProof_19 n := submoduleMembership_29 (dvd_mul_left _ _) hm
  have w := K.addEqPow_14 h a' (QuotientAddGroup.eq_iff_sub_mem.1 ((lamSubmodule a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := addIdentity_110 h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • natDegreeEqEval b ∈ submoduleInProof_19 n := submoduleMembership_29 ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ submoduleInProof_19 n := smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [ChartsAndUniformization.subIffIdeal, ChartsAndUniformization.subIffIdeal, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.mapsToIdentity _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (ε (subIsSymm (natDegreeEqEval b) _)), ← y₃, ← h.add]
  congr 2
  simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_add, LinearMap.add_apply]
  linear_combination AddSubAssocZsmulOneTheory.dotProductCommEq_3 y (4 • U a)

end ThetaConstants.repEqZero
