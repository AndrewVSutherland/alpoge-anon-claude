module
public import P.EllipticGaloisImages.FrameGaloisAction.MatrixGroupsUpperHalfPlane
import P.EllipticGaloisImages.WeierstrassPFunction.ToAffinePoint
import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma latticeIffZMod_2 (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private lemma elimCexpIff_2 (p : ℕ) [NeZero p] (τ : ℍ) (v : Fin 2 → ZMod p)
    (m n : ℤ) : elimCexp p v τ - ((m : ℂ) - n * τ) / p ∈ (periodPair_3 τ).lattice ↔
      v 0 = m ∧ v 1 = n := by
  have e : elimCexp p v τ - ((m : ℂ) - n * τ) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * (periodPair_3 τ).ω₁ +
        (((n - ((v 1).val : ℤ)) : ℤ) : ℂ) * (periodPair_3 τ).ω₂) / p := by
    simp only [elimCexp, periodPair_3]
    push_cast
    ring
  rw [e, latticeIffZMod_2]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

theorem zModEqElimCexp {W' : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ} (τ : ℍ)
    (p : ℕ) [Fact p.Prime] (hΛ : CorollariesCondition_2 W' Λ) (hc : c ≠ 0)
    (hLatticeIff : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPair_3 τ).lattice, z = c * ω) :
    ∃ e : (Fin 2 → ZMod p) →+ W'.toAffine.Point, InjectiveRangeCondition_3 W' p e ∧
      ∀ v, e v = toAffinePoint_3 W' Λ (c * elimCexp p v τ) := by
  have hF := derivWeierstrassPDerivWeierstrass
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hPowLeJ_6 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmul : ∀ ω, c * ω ∈ Λ.lattice ↔ ω ∈ (periodPair_3 τ).lattice := fun ω ↦
    ⟨fun h ↦ by
      obtain ⟨ω', hScIdentity_4, e⟩ := (hLatticeIff _).mp h
      rwa [mul_left_cancel₀ hc e],
    fun h ↦ (hLatticeIff _).mpr ⟨ω, h, rfl⟩⟩
  have heq : ∀ a b, a - b ∈ Λ.lattice → toAffinePoint_3 W' Λ a = toAffinePoint_3 W' Λ b := by
    intro a b h
    rw [← sub_add_cancel a b, add_comm, addIdentity_42 hF hΛ,
      (latticeIff_2 hF hΛ _).mpr h, add_zero]
  let e : (Fin 2 → ZMod p) →+ W'.toAffine.Point :=
    AddMonoidHom.mk' (fun v ↦ toAffinePoint_3 W' Λ (c * elimCexp p v τ)) fun v w ↦ by
      rw [← addIdentity_42 hF hΛ]
      apply heq
      rw [← mul_add, ← mul_sub, hmul]
      have hsum : elimCexp p v τ + elimCexp p w τ =
          ((((v 0).val + (w 0).val : ℤ) : ℂ) - (((v 1).val + (w 1).val : ℤ) : ℂ) * τ) / p := by
        simp only [elimCexp]
        push_cast
        ring
      rw [hsum, elimCexpIff_2]
      simp
  refine ⟨e, ⟨(injective_iff_map_eq_zero e).mpr fun v hvImpl ↦ ?_, fun T hT ↦ ?_⟩, fun v ↦ rfl⟩
  · have h := (hmul _).mp ((latticeIff_2 hF hΛ _).mp hvImpl)
    have h0 := (elimCexpIff_2 p τ v 0 0).mp (by simpa using h)
    funext i
    fin_cases i
    · simpa using h0.1
    · simpa using h0.2
  · obtain ⟨z, rfl⟩ := surjectiveInProof_3 hF hΛ T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← latticeIff_2 hF hΛ, ← nsmul_eq_mul]
      change toAffinePoint_13 hF hΛ (p • z) = 0
      rw [map_nsmul]
      exact hT
    obtain ⟨ω, hω, eventuallyCurryIff⟩ := (hLatticeIff _).mp hz
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨![(m : ZMod p), ((-n : ℤ) : ZMod p)], heq _ _ ?_⟩
    have hz' : z = c * (((m : ℂ) - ((-n : ℤ) : ℂ) * τ) / p) := by
      rw [mul_div_assoc', eq_div_iff hPowLeJ_6, mul_comm z, eventuallyCurryIff, ← hmn]
      simp only [periodPair_3]
      push_cast
      ring
    rw [hz', ← mul_sub, hmul, elimCexpIff_2]
    simp

end Corollaries.LargeModPImage
