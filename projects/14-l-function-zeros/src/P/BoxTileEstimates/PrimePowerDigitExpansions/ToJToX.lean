module
public import P.BoxTileEstimates.PrimePowerDigitExpansions.Small

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

abbrev ZModCarrier_6 : Type := ZMod ((L.q₀ : ℕ) ^ L.b₀)
abbrev ZModZModCarrierCarrier : Type := ZMod ((L.q₀ : ℕ) ^ L.b₁)
abbrev IsCompactIsOpenCondition : Type := (k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))
abbrev TorsionValuationSubringCondition : Type := Fin L.N → L.ZModZModCarrierCarrier × L.ZModCarrier_6

def submoduleZModEqCol : MixedSampleSpace → L.IsCompactIsOpenCondition := fun ω k => L.X k ω

def MvPolynomialTotalDegreeCondition : MixedSampleSpace → L.TorsionValuationSubringCondition := fun ω j => (L.unpairPair j ω, L.ZcImpl j ω)

theorem addMonoidHomMkGt {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : MixedSampleSpace → Γ}
    (h : IsUniformLocal E) (f : Γ →+ Δ) (hf : Function.Surjective f) : IsUniformLocal fun ω => f (E ω) :=
  IsUniformLocal.comp h (cardEqFintypeCardCardSubtype f hf)

def zModCarrier_3 : L.IsCompactIsOpenCondition × L.ZModCarrier_6 × L.ZModZModCarrierCarrier × L.TorsionValuationSubringCondition →+ L.ZModCarrier_6 × L.ZModZModCarrierCarrier × L.TorsionValuationSubringCondition := AddMonoidHom.snd _ _

def toC : L.IsCompactIsOpenCondition × L.ZModCarrier_6 × L.ZModZModCarrierCarrier × L.TorsionValuationSubringCondition →+ L.TorsionValuationSubringCondition :=
  (AddMonoidHom.snd L.ZModZModCarrierCarrier L.TorsionValuationSubringCondition).comp ((AddMonoidHom.snd L.ZModCarrier_6 (L.ZModZModCarrierCarrier × L.TorsionValuationSubringCondition)).comp L.zModCarrier_3)

def toX : L.IsCompactIsOpenCondition × L.ZModCarrier_6 × L.ZModZModCarrierCarrier × L.TorsionValuationSubringCondition →+ L.IsCompactIsOpenCondition := AddMonoidHom.fst _ _

theorem valuationIdentityToX : IsUniformLocal (pairVariables L.submoduleZModEqCol L.MvPolynomialTotalDegreeCondition) :=
  addMonoidHomMkGt L.valuationIdentity_2 (L.toX.prod L.toC) (by rintro ⟨x, c⟩; exact ⟨(x, 0, 0, c), rfl⟩)

theorem valuationIdentityToX_2 : IsUniformLocal (pairVariables L.submoduleZModEqCol L.Z) :=
  addMonoidHomMkGt L.valuationIdentity_2 (L.toX.prod ((AddMonoidHom.fst L.ZModCarrier_6 (L.ZModZModCarrierCarrier × L.TorsionValuationSubringCondition)).comp L.zModCarrier_3))
    (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩)

theorem unpairPair_4 {j : ℕ} (hj : j < L.N) : IsUniformLocal (pairVariables (pairVariables L.submoduleZModEqCol (L.ZcImpl j)) (L.unpairPair j)) := by
  let toJ : L.IsCompactIsOpenCondition × L.ZModCarrier_6 × L.ZModZModCarrierCarrier × L.TorsionValuationSubringCondition →+ L.ZModZModCarrierCarrier × L.ZModCarrier_6 :=
    (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.ZModZModCarrierCarrier × L.ZModCarrier_6) ⟨j, hj⟩).comp L.toC
  exact addMonoidHomMkGt L.valuationIdentity_2 ((L.toX.prod ((AddMonoidHom.snd L.ZModZModCarrierCarrier L.ZModCarrier_6).comp toJ)).prod
    ((AddMonoidHom.fst L.ZModZModCarrierCarrier L.ZModCarrier_6).comp toJ))
    (by rintro ⟨⟨x, z⟩, r⟩; exact ⟨(x, 0, 0, Pi.single ⟨j, hj⟩ (r, z)), by simp [toJ, toC, zModCarrier_3, toX]⟩)

abbrev aevalIdentity_2 : ℕ := (L.q₀ : ℕ) ^ (2 * L.b - 1)
abbrev toJInProof_2 : ℕ := (L.q₀ : ℕ) ^ ((2 * L.b - 1) * L.n)
abbrev toJInProof : ℕ := (L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)

def ρ : ℤ := ∑ k ∈ Finset.range L.n, (L.aevalIdentity_2 : ℤ) ^ k

theorem prodGt_9 : (L.aevalIdentity_2 : ℤ) ^ L.n = (L.toJInProof_2 : ℤ) := by
  simp only [aevalIdentity_2, toJInProof_2]
  push_cast
  rw [← pow_mul]

theorem mulIdentity_921 : L.toJInProof = L.toJInProof_2 * L.B₀ := by
  simp only [toJInProof, toJInProof_2, B₀]
  rw [← pow_add]
  congr 1
  have h1 := L.oneLeB
  have h2 : L.n ≤ 2 * L.b * L.n := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul, one_mul]
  omega

theorem mulIdentity_955 : (L.toJInProof : ℤ) = (L.toJInProof_2 : ℤ) * (L.B₀ : ℤ) := by
  rw [L.mulIdentity_921]
  push_cast
  ring

theorem powDivisibility_30 : L.toJInProof_2 ∣ (L.q₀ : ℕ) ^ L.b₁ := by
  apply pow_dvd_pow
  have := L.hMulBound_13
  calc (2 * L.b - 1) * L.n ≤ 2 * L.b * L.n := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ L.b₁ := this

def zMod_140 (p : ZMod L.toJInProof_2 × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : ZMod L.toJInProof :=
  ((p.1.val + L.toJInProof_2 * p.2.val : ℕ) : ZMod L.toJInProof)

theorem addStrictBound_24 (p : ZMod L.toJInProof_2 × ZMod ((L.q₀ : ℕ) ^ L.b₀)) : p.1.val + L.toJInProof_2 * p.2.val < L.toJInProof := by
  rw [L.mulIdentity_921]
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  calc p.1.val + L.toJInProof_2 * p.2.val < L.toJInProof_2 + L.toJInProof_2 * p.2.val := by omega
    _ = L.toJInProof_2 * (p.2.val + 1) := by ring
    _ ≤ L.toJInProof_2 * L.B₀ := Nat.mul_le_mul_left _ h2

theorem injectiveZMod_8 : Function.Injective L.zMod_140 := by
  intro p p' h
  have hvImpl := congrArg ZMod.val h
  simp only [zMod_140] at hvImpl
  rw [ZMod.val_natCast_of_lt (L.addStrictBound_24 p), ZMod.val_natCast_of_lt (L.addStrictBound_24 p')] at hvImpl
  have hpos : 0 < L.toJInProof_2 := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : p.1.val = p'.1.val := by
    have := congrArg (· % L.toJInProof_2) hvImpl
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
  have h2 : p.2.val = p'.2.val := by
    have := congrArg (· / L.toJInProof_2) hvImpl
    simpa [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (ZMod.val_lt _)] using this
  exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)

def zMod_260 : ZMod L.toJInProof_2 × ZMod ((L.q₀ : ℕ) ^ L.b₀) ≃ ZMod L.toJInProof :=
  Equiv.ofBijective L.zMod_140 ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨L.injectiveZMod_8, by simp [ZMod.card, L.mulIdentity_921, B₀]⟩)

def zMod_223 : L.ZModZModCarrierCarrier →+ ZMod L.toJInProof_2 :=
  (AddMonoidHom.mulLeft (L.ρ : ZMod L.toJInProof_2)).comp (ZMod.castHom L.powDivisibility_30 (ZMod L.toJInProof_2)).toAddMonoidHom

theorem zModIdentity_249 (r : L.ZModZModCarrierCarrier) : L.zMod_223 r = ((L.ρ * (r.val : ℤ) : ℤ) : ZMod L.toJInProof_2) := by
  show (L.ρ : ZMod L.toJInProof_2) * (ZMod.castHom L.powDivisibility_30 (ZMod L.toJInProof_2)) r = _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem isUnitZMod_8 : IsUnit (L.ρ : ZMod L.toJInProof_2) := by
  rcases Nat.eq_zero_or_pos L.n with h | h
  · have h1 : L.toJInProof_2 = 1 := by simp [toJInProof_2, h]
    haveI : Subsingleton (ZMod     L.toJInProof_2) := by rw [h1]; infer_instance
    exact isUnit_of_subsingleton   _
  · obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
    have hρ : (L.ρ : ZMod L.toJInProof_2) =
        1 + (L.aevalIdentity_2 : ZMod L.toJInProof_2) * ∑ k ∈ Finset.range m, (L.aevalIdentity_2 : ZMod L.toJInProof_2) ^ k := by
      simp only [ρ]
      rw [show Finset.range L.n = Finset.range (m + 1) by rw [hm], Finset.sum_range_succ']
      push_cast
      rw [Finset.mul_sum]
      simp only [pow_succ, pow_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hρ]
    apply IsNilpotent.isUnit_one_add
    refine ⟨L.n, ?_⟩
    have hz : (L.aevalIdentity_2 : ZMod L.toJInProof_2) ^ L.n = 0 := by
      have h2 : (L.aevalIdentity_2 : ℕ) ^ L.n = L.toJInProof_2 := by simp only [aevalIdentity_2, toJInProof_2, ← pow_mul]
      rw [← Nat.cast_pow, h2, ZMod.natCast_self]
    rw [mul_pow, hz, zero_mul]

theorem surjectiveZMod_6 : Function.Surjective L.zMod_223 := by
  intro y
  obtain ⟨u, hu⟩ := L.isUnitZMod_8
  obtain ⟨r, hr⟩ := ZMod.ringHom_surjective (ZMod.castHom L.powDivisibility_30 (ZMod L.toJInProof_2)) (↑u⁻¹ * y)
  refine ⟨r, ?_⟩
  have : L.zMod_223 r = (L.ρ : ZMod L.toJInProof_2) * ZMod.castHom L.powDivisibility_30 (ZMod L.toJInProof_2) r := rfl
  rw [this, hr, ← hu]
  simp

def addBound_67 (r : L.ZModZModCarrierCarrier) : L.ZModCarrier_6 := ((L.ρ * (r.val : ℤ) / (L.toJInProof_2 : ℤ) : ℤ) : L.ZModCarrier_6)

def depInProof_52 : L.ZModZModCarrierCarrier × L.ZModCarrier_6 ≃ L.ZModZModCarrierCarrier × L.ZModCarrier_6 where
  toFun p := (p.1, p.2 + L.addBound_67 p.1)
  invFun p := (p.1, p.2 - L.addBound_67 p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem zModEqAevalIdentity_3 (r : L.ZModZModCarrierCarrier) (z : L.ZModCarrier_6) : L.zMod_140 (L.zMod_223 r, z + L.addBound_67 r) =
    ((L.ρ * (r.val : ℤ) + (L.aevalIdentity_2 : ℤ) ^ L.n * (z.val : ℤ) : ℤ) : ZMod L.toJInProof) := by
  set x := L.ρ * (r.val : ℤ) with hx
  have ha : ((L.zMod_223 r).val : ℤ) = x % L.toJInProof_2 := by rw [zModIdentity_249, ZMod.val_intCast]
  have hc : ((L.addBound_67 r).val : ℤ) = x / L.toJInProof_2 % L.B₀ := by
    rw [addBound_67, ZMod.val_intCast]
  have hz : (((z + L.addBound_67 r).val : ℕ) : ℤ) = ((z.val : ℤ) + x / L.toJInProof_2) % L.B₀ := by
    rw [ZMod.val_add, Int.natCast_mod, Nat.cast_add, hc]
    show ((z.val : ℤ) + x / L.toJInProof_2 % L.B₀) % (L.B₀ : ℤ) = _
    rw [Int.add_emod_emod]
  have hr : L.zMod_140 (L.zMod_223 r, z + L.addBound_67 r) =
      ((((L.zMod_223 r).val : ℤ) + (L.toJInProof_2 : ℤ) * (((z + L.addBound_67 r).val : ℕ) : ℤ) : ℤ) : ZMod L.toJInProof) := by
    simp [zMod_140]
  rw [hr, ha, hz, L.prodGt_9, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨((z.val : ℤ) + x / L.toJInProof_2) / L.B₀, ?_⟩
  rw [L.mulIdentity_955]
  have e1 := Int.emod_add_mul_ediv x (L.toJInProof_2 : ℤ)
  have e2 := Int.emod_add_mul_ediv ((z.val : ℤ) + x / L.toJInProof_2) (L.B₀ : ℤ)
  linear_combination (-1 : ℤ) * e1 - (L.toJInProof_2 : ℤ) * e2

def submoduleZMod_30 : MixedSampleSpace → (Fin L.N → ZMod L.toJInProof) :=
  fun ω j => ((L.ρ * lieLeNorm (L.unpairPair j) ω + (L.aevalIdentity_2 : ℤ) ^ L.n * lieLeNorm (L.ZcImpl j) ω : ℤ) : ZMod L.toJInProof)

theorem submoduleZMod_119 : IsDeterminedBy L.submoduleZMod_30 L.MvPolynomialTotalDegreeCondition := by
  intro ω ω' h
  funext j
  have := congrFun h j
  simp only [MvPolynomialTotalDegreeCondition, Prod.mk.injEq] at this
  simp only [submoduleZMod_30, lieLeNorm, this.1, this.2]

theorem submoduleZMod_108 (hC : IsUniformLocal L.MvPolynomialTotalDegreeCondition) : IsUniformLocal L.submoduleZMod_30 := by
  let univEvalGt := Equiv.piCongrRight fun _ : Fin L.N => L.depInProof_52
  let h2 : L.TorsionValuationSubringCondition →+ (Fin L.N → ZMod L.toJInProof_2 × L.ZModCarrier_6) :=
    Pi.addMonoidHom fun j => (L.zMod_223.prodMap (AddMonoidHom.id L.ZModCarrier_6)).comp
      (Pi.evalAddMonoidHom (fun _ : Fin L.N => L.ZModZModCarrierCarrier × L.ZModCarrier_6) j)
  have hs2Impl : Function.Surjective h2 := by
    intro d
    refine ⟨fun j => ((L.surjectiveZMod_6 (d j).1).choose, (d j).2), ?_⟩
    funext j
    show (L.zMod_223 (L.surjectiveZMod_6 (d j).1).choose, (d j).2) = d j
    rw [(L.surjectiveZMod_6 (d j).1).choose_spec]
  let equivPiCongrRight := Equiv.piCongrRight fun _ : Fin L.N => L.zMod_260
  have h1 := ExportDependsOnTheory.submoduleIndep hC univEvalGt
  have h3 := ExportDependsOnTheory.submoduleIndep (IsUniformLocal.comp h1 (cardEqFintypeCardCardSubtype h2 hs2Impl)) equivPiCongrRight
  convert h3 using 1
  funext ω j
  change _ = L.zMod_140 (L.zMod_223 (L.unpairPair j ω), L.ZcImpl j ω + L.addBound_67 (L.unpairPair j ω))
  rw [L.zModEqAevalIdentity_3]
  rfl

def matrixSubmodule (x : L.IsCompactIsOpenCondition) : ℤ := (∑ k : Fin L.n, (L.s : ℤ) ^ (k : ℕ) * ((x k).val : ℤ)) / (L.q₀ : ℤ) ^ L.n

def Yv (j : ℕ) : MixedSampleSpace → ZMod L.toJInProof :=
  fun ω => ((L.matrixSubmodule (L.submoduleZModEqCol ω) + L.ρ * lieLeNorm (L.unpairPair j) ω + (L.aevalIdentity_2 : ℤ) ^ L.n * lieLeNorm (L.ZcImpl j) ω : ℤ) : ZMod L.toJInProof)

theorem indepIffSubmoduleZModGt : IsUniformLocal (fun ω (j : Fin L.N) => L.Yv j ω) := by
  obtain ⟨-, hC, hi⟩ := indepIff.mp L.valuationIdentityToX
  have hT := L.submoduleZMod_108 hC
  have hiTImpl : Indep L.submoduleZMod_30 L.submoduleZModEqCol := hi.symm.mono L.submoduleZMod_119 fun _ _ h => h
  have := (Indep.mvPolynomialDvdAeval hT hiTImpl fun x => Equiv.addLeft fun _ : Fin L.N => ((L.matrixSubmodule x : ℤ) : ZMod L.toJInProof)).1
  convert this using 1
  funext ω j
  simp only [Yv, submoduleZMod_30, Equiv.coe_addLeft, Pi.add_apply]
  push_cast
  ring

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
