module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem finrankBoundEqZMod (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  show ((((E.w.linearIndependentMemSubmodule 1).repr (ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (X o)) j : ℤ)) : ZMod (E.P ^ r)) = _
  have h : ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) (X o) = (E.w.linearIndependentMemSubmodule 1).equivFun.symm (fun c => ((X o c).val : ℤ)) := by
    simp [ZeroFreeHalfPlane.Field.lieLeNorm, Module.Basis.equivFun_symm_apply]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Int.cast_natCast]

private theorem rLePow_6 (E : LocalResolutionData L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have h : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) :=
    hr.trans ((pow_le_pow_right₀ hZImpl (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

private theorem powEqTop_2 (E : LocalResolutionData L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) :
    E.P ^ r * E.localResolutionData r = E.top := by
  unfold LocalResolutionData.localResolutionData LocalResolutionData.top
  rw [← pow_add, Nat.add_sub_cancel' (rLePow_6 E hr)]

private def signType (m n N : ℕ) (x : ZMod m × ZMod n) : ZMod N := ((x.1.val + m * x.2.val : ℕ) : ZMod N)

private theorem bijectiveSignType {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    Function.Bijective (signType m n N) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · refine ⟨(((z.val : ℕ) : ZMod m), ((z.val / m : ℕ) : ZMod n)), ?_⟩
    have hz : z.val < N := ZMod.val_lt z
    have hq : z.val / m < n := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))]
      rw [mul_comm] at h
      omega
    simp only [signType, ZMod.val_natCast, Nat.mod_eq_of_lt hq, Nat.mod_add_div, ZMod.natCast_zmod_val]
  · simp [ZMod.card, h]

private def zMod_117 {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    ZMod m × ZMod n ≃ ZMod N :=
  Equiv.ofBijective _ (bijectiveSignType h)

private def expIdentity_170 (D : Type) {m n N : ℕ} [NeZero m] [NeZero n] [NeZero N] (h : m * n = N) :
    expIdentity D m × expIdentity D n ≃ expIdentity D N where
  toFun x := fun j => zMod_117 h (x.1 j, x.2 j)
  invFun z := (fun j => ((zMod_117 h).symm (z j)).1, fun j => ((zMod_117 h).symm (z j)).2)
  left_inv x := by
    ext j <;> simp
  right_inv z := by
    funext j
    simp

private theorem finrankBoundIdentity_41 (E : LocalResolutionData L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) :
    E.finrankBound r Ê = Ê := by
  funext o j
  rw [finrankBoundEqZMod, ZMod.natCast_zmod_val]

private theorem topEqExpIdentity (E : LocalResolutionData L) (r : ℕ) [NeZero (E.P ^ r)] (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
    (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (h : E.P ^ r * E.localResolutionData r = E.top) :
    E.submoduleExpIdentity_3 r Ê H E.top = fun ω => expIdentity_170 E.w.D h (Ê ω, H ω) := by
  funext ω j
  show (((E.finrankBound r Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod E.top) = _
  rw [finrankBoundIdentity_41]
  rfl

theorem expIdentityEqTop : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (r : ℕ) (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (H₁ H₂ : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (r : ℝ) ≤ E.Z ^ 3 →
      E.zModIdentity_15 r (E.submoduleExpIdentity_3 r Ê H₁ E.top) H₂ = E.submoduleExpIdentity_3 r Ê H₂ E.top := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (rLePow_6 E hr)
  have key : ∀ o j, E.finrankBound r (E.submoduleExpIdentity_3 r Ê H₁ E.top) o j = Ê o j := by
    intro o j
    rw [finrankBoundEqZMod]
    show ((((((E.finrankBound r Ê o j).val + E.P ^ r * (H₁ o j).val : ℕ) : ZMod E.top)).val : ℕ) : ZMod (E.P ^ r)) = _
    rw [ZMod.val_natCast, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd),
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, finrankBoundIdentity_41]
  funext o j
  show (((E.finrankBound r (E.submoduleExpIdentity_3 r Ê H₁ E.top) o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top) =
    (((E.finrankBound r Ê o j).val + E.P ^ r * (H₂ o j).val : ℕ) : ZMod E.top)
  rw [key, finrankBoundIdentity_41]

theorem topGt_5 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (r : ℕ) (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (H₁ H₂ : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (r : ℝ) ≤ E.Z ^ 3 →
      IsUniformLocal (fun ω => (Ê ω, H₁ ω, H₂ ω)) → IsUniformLocal (fun ω => (E.submoduleExpIdentity_3 r Ê H₁ E.top ω, H₂ ω)) := by
  refine ⟨0, fun E _ r Ê H₁ H₂ hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := powEqTop_2 E hr
  rw [topEqExpIdentity E r Ê H₁ h]
  let e : expIdentity E.w.D (E.P ^ r) × expIdentity E.w.D (E.localResolutionData r) × expIdentity E.w.D (E.localResolutionData r) ≃
      expIdentity E.w.D E.top × expIdentity E.w.D (E.localResolutionData r) :=
    { toFun := fun x => (expIdentity_170 E.w.D h (x.1, x.2.1), x.2.2)
      invFun := fun y => (((expIdentity_170 E.w.D h).symm y.1).1, ((expIdentity_170 E.w.D h).symm y.1).2, y.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  exact ExportDependsOnTheory.submoduleIndep hU e

theorem topInProof_20 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (r : ℕ) (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (r : ℝ) ≤ E.Z ^ 3 →
      IsUniformLocal (fun ω => (Ê ω, H ω)) → IsUniformLocal (E.submoduleExpIdentity_3 r Ê H E.top) := by
  refine ⟨0, fun E _ r Ê H hr hU => ?_⟩
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h := powEqTop_2 E hr
  rw [topEqExpIdentity E r Ê H h]
  exact ExportDependsOnTheory.submoduleIndep hU (expIdentity_170 E.w.D h)

theorem zModGt_27 {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] {A : MixedSampleSpace → α} {B C : MixedSampleSpace → β}
    {D : MixedSampleSpace → δ} (h : IsUniformLocal (fun ω => (A ω, B ω, C ω, D ω))) :
    IsUniformLocal (fun ω => ((A ω, B ω, C ω), D ω)) ∧ IsUniformLocal (fun ω => (A ω, B ω, C ω)) ∧
      IsUniformLocal (fun ω => (A ω, B ω)) ∧ IsUniformLocal (fun ω => (A ω, C ω)) ∧ IsUniformLocal D := by
  let e₁ : α × β × β × δ ≃ (α × β × β) × δ :=
    ⟨fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)), fun y => (y.1.1, y.1.2, y.2.1, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₃ : α × β × β × δ ≃ (α × β) × (β × δ) :=
    ⟨fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)), fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
      fun _ => rfl, fun _ => rfl⟩
  have h₁ : IsUniformLocal (fun ω => ((A ω, B ω, C ω), D ω)) := ExportDependsOnTheory.submoduleIndep h e₁
  have h₂ : IsUniformLocal (fun ω => ((A ω, B ω), (C ω, D ω))) := ExportDependsOnTheory.submoduleIndep h e₂
  have h₃ : IsUniformLocal (fun ω => ((A ω, C ω), (B ω, D ω))) := ExportDependsOnTheory.submoduleIndep h e₃
  exact ⟨h₁, ExportDependsOnTheory.submoduleSubmoduleHA (E' := D) h₁, ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω => (C ω, D ω)) h₂,
    ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω => (B ω, D ω)) h₃,
    ExportDependsOnTheory.submoduleHASubmodule (E := fun ω => (A ω, B ω, C ω)) h₁⟩

end ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory

end
