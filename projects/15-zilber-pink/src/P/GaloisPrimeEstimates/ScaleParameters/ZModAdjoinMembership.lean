module
public import P.GaloisPrimeEstimates.ScaleParameters.SubmoduleZMod2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

def submoduleZMod_67 {powIdentityMembership : ℕ} (adjoinMembership : ℕ) (L : MixedSampleSpace → ZMod powIdentityMembership) : MixedSampleSpace → ZMod adjoinMembership := fun ω => ((L ω).val : ZMod adjoinMembership)

def submoduleInProof_254 {powIdentityMembership : ℕ} (adjoinMembership v : ℕ) [NeZero v] (L : MixedSampleSpace → ZMod powIdentityMembership) : MixedSampleSpace → Fin v :=
  fun ω => ⟨((L ω).val / adjoinMembership) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩

theorem aEqB_26 {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (adjoinMembership : ℕ) {x y : ZMod powIdentityMembership} (h1 : x.val % adjoinMembership = y.val % adjoinMembership)
    (h2 : x.val / adjoinMembership = y.val / adjoinMembership) : x = y :=
  ZMod.val_injective _ (by rw [← Nat.mod_add_div x.val adjoinMembership, ← Nat.mod_add_div y.val adjoinMembership, h1, h2])

theorem adjoinMembershipLtV {a adjoinMembership v : ℕ} (hqA : 0 < adjoinMembership) (ha : a < adjoinMembership * v) : a / adjoinMembership < v :=
  (Nat.div_lt_iff_lt_mul hqA).2 (by rwa [mul_comm] at ha)

def zModAdjoinMembership {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (adjoinMembership v : ℕ) [NeZero adjoinMembership] [NeZero v] (h : adjoinMembership * v = powIdentityMembership) :
    ZMod powIdentityMembership ≃ ZMod adjoinMembership × Fin v :=
  Equiv.ofBijective
    (fun x => ((x.val : ZMod adjoinMembership), ⟨(x.val / adjoinMembership) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne v))⟩))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => by
      have hqA : 0 < adjoinMembership := Nat.pos_of_ne_zero (NeZero.ne adjoinMembership)
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have h1Impl := congrArg ZMod.val h1
      simp only [ZMod.val_natCast] at h1Impl
      rw [Nat.mod_eq_of_lt (adjoinMembershipLtV hqA (h ▸ ZMod.val_lt x)),
        Nat.mod_eq_of_lt (adjoinMembershipLtV hqA (h ▸ ZMod.val_lt y))] at h2
      exact aEqB_26 adjoinMembership h1Impl h2, by simp [ZMod.card, h]⟩)

theorem submoduleZModGt_7 {κ : Type} [Fintype κ] [DecidableEq κ] {powIdentityMembership : ℕ} [NeZero powIdentityMembership] (adjoinMembership v : κ → ℕ)
    [∀ k, NeZero (adjoinMembership k)] [∀ k, NeZero (v k)] (h : ∀ k, adjoinMembership k * v k = powIdentityMembership) (L : κ → MixedSampleSpace → ZMod powIdentityMembership)
    (hL : IsUniformLocal fun ω k => L k ω) :
    IsUniformLocal fun ω k => (submoduleZMod_67 (adjoinMembership k) (L k) ω, submoduleInProof_254 (adjoinMembership k) (v k) (L k) ω) := by
  exact ExportDependsOnTheory.submoduleIndep hL (Equiv.piCongrRight fun k => zModAdjoinMembership (adjoinMembership k) (v k) (h k))

theorem submoduleZModEqZMod_4 {K : Type} [Field K] (W : GaussianGeometry K) (P : ℕ) {powIdentityMembership adjoinMembership Ω v : ℕ} [NeZero adjoinMembership] [NeZero v]
    (hA : adjoinMembership * v = powIdentityMembership) (mvPowerSeriesPderiv : Ω ∣ adjoinMembership) (hValuePos_34 : 0 < Ω) (L : MixedSampleSpace → ZMod powIdentityMembership) :
    entropyFiltration W (fun ω => (((submoduleZMod_67 adjoinMembership L ω).val : ZMod P), (submoduleZMod_67 adjoinMembership L ω).val / Ω, submoduleInProof_254 adjoinMembership v L ω)) =
      entropyFiltration W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) := by
  subst hA
  obtain ⟨m, rfl⟩ := mvPowerSeriesPderiv
  have hpos : 0 < Ω * m := Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero (Ω * m * v) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hlt : ∀ ω, (L ω).val / (Ω * m) < v := fun ω => adjoinMembershipLtV hpos (ZMod.val_lt _)
  have hdivImpl : ∀ b : ℕ, b / Ω = b % (Ω * m) / Ω + m * (b / (Ω * m)) := fun b => by
    conv_lhs => rw [← Nat.mod_add_div b (Ω * m)]
    rw [show Ω * m * (b / (Ω * m)) = m * (b / (Ω * m)) * Ω by ring, Nat.add_mul_div_right _ _ hValuePos_34]
  have hcast : ∀ b : ℕ, (b : ZMod P) = ((b % (Ω * m) : ℕ) : ZMod P) + ((Ω * m : ℕ) : ZMod P) * ((b / (Ω * m) : ℕ) : ZMod P) :=
    fun b => by
      have e := congrArg (Nat.cast : ℕ → ZMod P) (Nat.mod_add_div b (Ω * m))
      push_cast at e ⊢
      linear_combination -e
  apply leAntisymmSetoidBoundEq
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, submoduleZMod_67, submoduleInProof_254, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hD⟩ := h
    have hq : (L ω).val / (Ω * m) = (L ω').val / (Ω * m) := by
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hD]
    refine ⟨?_, by rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, hD], by rw [hq]⟩
    have e1 := hcast (L ω).val
    have e2 := hcast (L ω').val
    rw [hq] at e1
    linear_combination e2 - e1 + hP
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true, submoduleZMod_67, submoduleInProof_254, ZMod.val_natCast, Fin.mk.injEq] at h ⊢
    obtain ⟨hP, hc, hr⟩ := h
    rw [Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at hr
    refine ⟨by rw [hcast (L ω).val, hcast (L ω').val, hP, hr], by rw [hdivImpl (L ω).val, hdivImpl (L ω').val, hc, hr]⟩

theorem zModIdentity_81 {K : Type} [Field K] (W : GaussianGeometry K) (P : ℕ) {powIdentityMembership Ω v' : ℕ} [NeZero powIdentityMembership]
    (hB : powIdentityMembership = Ω * v') (L : MixedSampleSpace → ZMod powIdentityMembership) :
    entropyFiltration W (fun ω => (((L ω).val : ZMod P), (L ω).val / Ω, (0 : Fin 1))) = entropyFiltration W (submoduleZMod_69 P Ω v' L) := by
  subst hB
  have hValuePos_34 : 0 < Ω := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hv0Impl : 0 < v' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (Ω * v')))
  have hlt : ∀ ω, (L ω).val / Ω < v' := fun ω => adjoinMembershipLtV hValuePos_34 (ZMod.val_lt _)
  apply leAntisymmSetoidBoundEq
  · intro ω ω' h
    simp only [submoduleZMod_69, pairVariables, submoduleInProof_2, lieLeNorm, submoduleZMod_21, Prod.mk.injEq, Int.cast_natCast] at h
    simp only [Prod.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    have h2 := congrArg ZMod.val h.2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ω), Nat.mod_eq_of_lt (hlt ω')] at h2
    exact h2
  · intro ω ω' h
    simp only [Prod.mk.injEq, and_true] at h
    simp only [submoduleZMod_69, pairVariables, submoduleInProof_2, lieLeNorm, submoduleZMod_21, Prod.mk.injEq, Int.cast_natCast]
    exact ⟨h.1, by rw [h.2]⟩

end ZeroFreeHalfPlane
