module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr
public import P.GaloisPrimeEstimates.PrimeFamilies.LamMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def DecCondition [NeZero m] (f : O → ZMod m) (τ : ℝ) (E : σ → MixedSampleSpace → ZMod m) (V : σ → MixedSampleSpace → O) : Prop :=
  IsUniformLocal (fun o α => E α o) ∧ ∀ α, eventProbability (fun o => E α o ≠ f (V α o)) ≤ τ

namespace CoeFnSymmMkSumEqAddSumSubtypeNeTheory

theorem decInProof {Γ Δ : Type} {Y : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    IsDeterminedBy Y Z :=
  fun ω ω' hz => by rw [h ω, h ω', hz]

abbrev TopGoodCutEqnData (D : Type) (j₀ : D) (n : ℕ) : Type := {j // j ≠ j₀} → ZMod n

def split (j₀ : D) (n : ℕ) : expIdentity D n ≃ ZMod n × TopGoodCutEqnData D j₀ n where
  toFun x := (x j₀, fun j => x j.1)
  invFun p j := if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp [j.2]

def toFunInvFun_11 {Γ Δ Λ : σ → Type} (e : ∀ α, Γ α × Δ α ≃ Λ α) :
    ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Λ α) where
  toFun p α := e α (p.1 α, p.2 α)
  invFun y := (fun α => ((e α).symm (y α)).1, fun α => ((e α).symm (y α)).2)
  left_inv p := by
    refine Prod.ext (funext fun α => ?_) (funext fun α => ?_) <;> simp
  right_inv y := by
    funext α
    simp

def zMod_164 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) {n : ℕ} (r : TopGoodCutEqnData D j₀ n) : ZMod m :=
  ρ (∑ j : {j // j ≠ j₀}, ((r j).val : ℤ) • b j.1)

def expIdentity_85 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × TopGoodCutEqnData D j₀ n)) : expIdentity D n :=
  (split j₀ n).symm ((((u⁻¹ * (p.1 - zMod_164 b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) : ℕ) : ZMod n), p.2.2)

theorem addLtN_3 [NeZero m] {n : ℕ} (a : ZMod m) (k : Fin (n / m)) : a.val + m * (k : ℕ) < n := by
  have h1 : a.val < m := ZMod.val_lt a
  have h2 : (k : ℕ) + 1 ≤ n / m := k.2
  calc a.val + m * (k : ℕ) < m + m * (k : ℕ) := by omega
    _ = m * ((k : ℕ) + 1) := by ring
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

theorem expIdentityEqZMod_2 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × TopGoodCutEqnData D j₀ n)) :
    (expIdentity_85 b ρ j₀ u n p j₀).val = (u⁻¹ * (p.1 - zMod_164 b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) := by
  simp only [expIdentity_85, split, Equiv.coe_fn_symm_mk, dite_true]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (addLtN_3 _ _)]

theorem expIdentityIdentity_13 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × TopGoodCutEqnData D j₀ n)) (j : {j // j ≠ j₀}) : expIdentity_85 b ρ j₀ u n p j.1 = p.2.2 j := by
  simp [expIdentity_85, split, j.2]

theorem injectiveExpIdentity [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (n : ℕ) : Function.Injective (expIdentity_85 b ρ j₀ u n) := by
  rintro ⟨e, k, r⟩ ⟨e', k', r'⟩ h
  have hr : r = r' := funext fun j => by
    have h1 := expIdentityIdentity_13 b ρ j₀ u n (e, k, r) j
    have h2 := expIdentityIdentity_13 b ρ j₀ u n (e', k', r') j
    rw [h] at h1
    exact h1.symm.trans h2
  subst hr
  have hvImpl := congrArg (fun x : expIdentity D n => (x j₀).val) h
  simp only [expIdentityEqZMod_2] at hvImpl
  set a := (u⁻¹ * (e - zMod_164 b ρ j₀ r) : ZMod m)
  set a' := (u⁻¹ * (e' - zMod_164 b ρ j₀ r) : ZMod m)
  have hm : 0 < m := NeZero.pos m
  have ha : a.val = a'.val := by
    have := congrArg (· % m) hvImpl
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have hk : (k : ℕ) = k' := by
    have := congrArg (· / m) hvImpl
    simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  have ha' : a = a' := ZMod.val_injective m ha
  have he : e = e' := by
    have := congrArg (fun x => (u : ZMod m) * x) ha'
    simp only [a, a', ← mul_assoc, Units.mul_inv, one_mul] at this
    exact sub_left_injective this
  rw [he, Fin.ext hk]

theorem expIdentityIdentity_14 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (hu : ρ (b j₀) = u) (n : ℕ) (p : ZMod m × (Fin (n / m) × TopGoodCutEqnData D j₀ n)) :
    ρ (lieLeNorm b (expIdentity_85 b ρ j₀ u n p)) = p.1 := by
  have hs : ∑ j : {j // j ≠ j₀}, (((expIdentity_85 b ρ j₀ u n p) j.1).val : ℤ) • b j.1 =
      ∑ j : {j // j ≠ j₀}, ((p.2.2 j).val : ℤ) • b j.1 :=
    Finset.sum_congr rfl fun j _ => by rw [expIdentityIdentity_13]
  unfold lieLeNorm
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, hs, map_add, expIdentityEqZMod_2, map_zsmul, hu, zsmul_eq_mul]
  change _ + zMod_164 b ρ j₀ p.2.2 = _
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, Units.mul_inv,
    one_mul, sub_add_cancel]

theorem xEqExpIdentity [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) {n : ℕ}
    [NeZero n] (x : expIdentity D n) (a : ZMod m) (k : Fin (n / m))
    (h : ((x j₀).val : ℤ) = (a.val : ℤ) + (m : ℤ) * ((k : ℕ) : ℤ)) :
    x = expIdentity_85 b ρ j₀ u n ((u : ZMod m) * a + zMod_164 b ρ j₀ (fun j => x j.1), k, fun j => x j.1) := by
  have h' : (x j₀).val = a.val + m * (k : ℕ) := by exact_mod_cast h
  apply (split j₀ n).injective
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [expIdentity_85, Equiv.apply_symm_apply, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    change x j₀ = _
    rw [← h', ZMod.natCast_zmod_val]
  · simp only [expIdentity_85, Equiv.apply_symm_apply]
    rfl

def zMod_26 (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ) :
    (ZMod m × Fin (n / m)) × TopGoodCutEqnData D j₀ n ≃ ZMod m × (Fin (n / m) × TopGoodCutEqnData D j₀ n) where
  toFun p := ((u : ZMod m) * p.1.1 + zMod_164 b ρ j₀ p.2, (p.1.2, p.2))
  invFun y := (((u⁻¹ : (ZMod m)ˣ) * (y.1 - zMod_164 b ρ j₀ y.2.2), y.2.1), y.2.2)
  left_inv p := by
    obtain ⟨⟨a, k⟩, r⟩ := p
    simp [← mul_assoc]
  right_inv y := by
    obtain ⟨e, k, r⟩ := y
    simp [← mul_assoc]

end CoeFnSymmMkSumEqAddSumSubtypeNeTheory

open CoeFnSymmMkSumEqAddSumSubtypeNeTheory in
theorem expIdentityBound_2 [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → MixedSampleSpace → expIdentity D (q α)}
    (hX : IsUniformLocal fun o α => X α o) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → MixedSampleSpace → ZMod m) (Q : (α : σ) → MixedSampleSpace → Θ α) (dec : (α : σ) → ZMod m × Θ α → expIdentity D (q α)),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α e θ, ρ (lieLeNorm b (dec α (e, θ))) = e) ∧
        IsUniformLocal (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, eventProbability (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  obtain ⟨j₀, hMulLeAdd⟩ := hρ
  set u := hMulLeAdd.unit
  have hu : ρ (b j₀) = (u : ZMod m) := hMulLeAdd.unit_spec.symm
  let φ := (toFunInvFun_11 fun α => (split j₀ (q α)).symm).symm
  let hSubmoduleZModEqLeAddLeft : MixedSampleSpace → ((α : σ) → expIdentity D (q α)) := fun o α => X α o
  let submoduleZMod_131 : MixedSampleSpace → ((α : σ) → ZMod (q α)) := fun o α => X α o j₀
  let mvPolynomialInProof_96 : MixedSampleSpace → ((α : σ) → TopGoodCutEqnData D j₀ (q α)) := fun o α j => X α o j.1
  have hφ : ∀ o, φ (hSubmoduleZModEqLeAddLeft o) = (submoduleZMod_131 o, mvPolynomialInProof_96 o) := fun o => rfl
  have pairInProof_27 : IsUniformLocal (pairVariables submoduleZMod_131 mvPolynomialInProof_96) := submoduleIndep hX φ
  obtain ⟨hLe_75, hUInclusion, hRLeJ⟩ := indepIff.1 pairInProof_27
  have hIndepIdentity_83 : Indep (pairVariables submoduleZMod_131 mvPolynomialInProof_96) Z :=
    hXZ.mono (decInProof (fun x => φ x) fun o => (hφ o).symm) (submoduleInjectiveSubmodule Z)
  have h1 : Indep Z (pairVariables mvPolynomialInProof_96 submoduleZMod_131) :=
    (hIndepIdentity_83.mono (decInProof (fun p => (p.2, p.1)) fun _ => rfl) (submoduleInjectiveSubmodule Z)).symm
  have hIndepIdentity_95 : Indep submoduleZMod_131 (pairVariables Z mvPolynomialInProof_96) := (Indep.elimInProof h1 hRLeJ.symm).1.symm
  have argumentInProof_18 : Loc (pairVariables Z mvPolynomialInProof_96) := locGt hZImpl hUInclusion.1 Prod.mk
  obtain ⟨E', Q', hGt_9, hind, hpr⟩ := expIdentityLePow hLe_75 argumentInProof_18 hIndepIdentity_95 hm
  let StrictMonoUnivCondition : MixedSampleSpace → ((α : σ) → ZMod m × Fin (q α / m)) := fun o α => (E' α o, Q' α o)
  let T : MixedSampleSpace → ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m) × ((α : σ) → Fin (q α / m)) :=
    fun o => ((fun α => submoduleZMod_131 o α), (fun α => E' α o), (fun α => Q' α o))
  have hIndepIdentity_85 : Indep StrictMonoUnivCondition mvPolynomialInProof_96 :=
    hind.mono (decInProof (fun t α => (t.2.1 α, t.2.2 α)) fun _ => rfl) (submoduleInjective_2 Z mvPolynomialInProof_96)
  have hMvPolynomialEqIndepIff : IsUniformLocal (pairVariables StrictMonoUnivCondition mvPolynomialInProof_96) := indepIff.2 ⟨hGt_9, hUInclusion, hIndepIdentity_85⟩
  have hTR : Indep (pairVariables T mvPolynomialInProof_96) Z := by
    have h2 : Indep T (pairVariables mvPolynomialInProof_96 Z) :=
      hind.mono (submoduleInjectiveSubmodule T) (decInProof (fun p => (p.2, p.1)) fun _ => rfl)
    have h3 : Indep mvPolynomialInProof_96 Z :=
      hXZ.mono (decInProof (fun x α j => x α j.1) fun _ => rfl) (submoduleInjectiveSubmodule Z)
    exact (Indep.elimInProof h2 h3).1
  let ψ := toFunInvFun_11 fun α => zMod_26 b ρ j₀ u (q α)
  refine ⟨fun α => Fin (q α / m) × TopGoodCutEqnData D j₀ (q α), fun α => inferInstance, fun α => inferInstance,
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩, 0)⟩,
    fun α o => (u : ZMod m) * E' α o + zMod_164 b ρ j₀ (mvPolynomialInProof_96 o α), fun α o => (Q' α o, mvPolynomialInProof_96 o α),
    fun α => expIdentity_85 b ρ j₀ u (q α), fun α => injectiveExpIdentity b ρ j₀ u (q α),
    fun α e θ => expIdentityIdentity_14 b ρ j₀ u hu (q α) (e, θ), ?_, ?_, fun α => ?_⟩
  · exact submoduleIndep hMvPolynomialEqIndepIff ψ
  · refine hTR.mono (decInProof (fun p => (φ.symm (p.1.1, p.2),
      fun α => (u : ZMod m) * p.1.2.1 α + zMod_164 b ρ j₀ (p.2 α), fun α => (p.1.2.2 α, p.2 α))) fun o => ?_)
      (submoduleInjectiveSubmodule Z)
    refine Prod.ext ?_ rfl
    exact (φ.symm_apply_apply (hSubmoduleZModEqLeAddLeft o)).symm
  · refine le_trans (measureRealMonoSubmoduleLe fun o hNeInProof => ?_) (hpr α)
    intro hB
    exact hNeInProof (xEqExpIdentity b ρ j₀ u (X α o) (E' α o) (Q' α o) hB)

end ZeroFreeHalfPlane.Field
