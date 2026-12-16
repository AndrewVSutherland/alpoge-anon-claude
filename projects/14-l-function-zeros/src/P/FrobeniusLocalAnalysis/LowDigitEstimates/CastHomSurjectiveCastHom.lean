module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.QBound


@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisTopTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ValLtCsSupOfNotBddAboveTheory
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def expIdentity_255 (a q : ℕ) {b : ℕ} (e : expIdentity D a) (h : expIdentity D b) : expIdentity D q :=
  fun k => (((e k).val + a * (h k).val : ℕ) : ZMod q)

def elimAlgebraMap_4 (q : ℕ) {s : ℕ} (w : expIdentity D s) : expIdentity D q := fun k => (((w k).val : ℕ) : ZMod q)

theorem powLtTop {a b x y : ℕ} (hx : x < a) (hy : y < b) : x + a * y < a * b := by
  calc x + a * y < a + a * y := Nat.add_lt_add_right hx _
    _ = a * (y + 1) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left _ hy

theorem expIdentity_292 {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q) (e : expIdentity D a) (h : expIdentity D b) (k : D) :
    (expIdentity_255 (D := D) a q e h k).val = (e k).val + a * (h k).val := by
  unfold expIdentity_255
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [← hab]
  exact powLtTop (ZMod.val_lt _) (ZMod.val_lt _)

theorem injectiveGtExpIdentity {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) :
    Function.Injective (fun p : expIdentity D a × expIdentity D b => expIdentity_255 (D := D) a q p.1 p.2) := by
  rintro ⟨e, h⟩ ⟨e', h'⟩ hEqImpl
  have hvImpl : ∀ k, (e k).val + a * (h k).val = (e' k).val + a * (h' k).val := fun k => by
    rw [← expIdentity_292 hab, ← expIdentity_292 hab]
    exact congrArg (fun f => (f k).val) hEqImpl
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have h1 : ∀ k, (e k).val = (e' k).val := fun k => by
    have := congrArg (· % a) (hvImpl k)
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have h2 : ∀ k, (h k).val = (h' k).val := fun k => by
    have := congrArg (· / a) (hvImpl k)
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  simp only [Prod.mk.injEq]
  exact ⟨funext fun k => ZMod.val_injective _ (h1 k), funext fun k => ZMod.val_injective _ (h2 k)⟩

def expIdentity_187 {a b q : ℕ} [NeZero a] [NeZero b] [NeZero q] (hab : a * b = q) : expIdentity D a × expIdentity D b ≃ expIdentity D q :=
  Equiv.ofBijective (fun p => expIdentity_255 a q p.1 p.2) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨injectiveGtExpIdentity hab, by simp [Fintype.card_prod, ZMod.card, ← mul_pow, hab]⟩)

theorem expIdentityEqAdd (bs : Module.Basis D ℤ O) {a b q : ℕ} [NeZero a] [NeZero b] (hab : a * b = q)
    (e : expIdentity D a) (h : expIdentity D b) : ZeroFreeHalfPlane.Field.lieLeNorm bs (expIdentity_255 a q e h) = ZeroFreeHalfPlane.Field.lieLeNorm bs e + (a : O) * ZeroFreeHalfPlane.Field.lieLeNorm bs h := by
  simp only [ZeroFreeHalfPlane.Field.lieLeNorm, expIdentity_292 hab, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [add_smul, mul_smul]
  simp only [zsmul_eq_mul, Int.cast_natCast]

variable {q s a b : ℕ} [NeZero q] [NeZero s] [NeZero a] [NeZero b]

def submoduleExpIdentity_22 (haq : a ∣ q) (hasImpl : a ∣ s) (d : expIdentity D q) (w : expIdentity D s) : expIdentity D a :=
  fun k => ZMod.castHom haq (ZMod a) (d k) + ZMod.castHom hasImpl (ZMod a) (w k)

theorem zModIdentity_321 {n : ℕ} [NeZero n] (h : a ∣ n) (y : ZMod n) :
    ZMod.castHom h (ZMod a) y = ((y.val : ℕ) : ZMod a) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def pairEqBase (haq : a ∣ q) (hasImpl : a ∣ s) :
    (expIdentity D q × expIdentity D s × expIdentity D b × expIdentity D b) →+ (expIdentity D a × expIdentity D b × expIdentity D b × (Unit → expIdentity D q)) :=
  AddMonoidHom.mk' (fun x => (submoduleExpIdentity_22 haq hasImpl x.1 x.2.1, x.2.2.1, x.2.2.2, fun _ => x.1)) (by
    intro x y
    ext <;> simp [submoduleExpIdentity_22, map_add] <;> abel)

theorem surjectiveInProof_52 (haq : a ∣ q) (hasImpl : a ∣ s) : Function.Surjective (pairEqBase (D := D) (b := b) haq hasImpl) := by
  rintro ⟨e, h1, h2, d⟩
  refine ⟨(d (), fun k => Classical.choose (ZMod.castHom_surjective hasImpl (e k - ZMod.castHom haq _ (d () k))),
    h1, h2), ?_⟩
  show (submoduleExpIdentity_22 haq hasImpl (d ()) _, h1, h2, fun _ => d ()) = (e, h1, h2, d)
  refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (Prod.ext rfl rfl))
  simp only [submoduleExpIdentity_22]
  rw [Classical.choose_spec (ZMod.castHom_surjective hasImpl (e k - ZMod.castHom haq _ (d () k)))]
  abel

def pairEqInt (haq : a ∣ q) (hasImpl : a ∣ s) (π : expIdentity D b × expIdentity D b →+ expIdentity D b) :
    (expIdentity D q × expIdentity D s × expIdentity D b × expIdentity D b) →+ (expIdentity D s × expIdentity D a × expIdentity D b) :=
  AddMonoidHom.mk' (fun x => (x.2.1, submoduleExpIdentity_22 haq hasImpl x.1 x.2.1, π x.2.2)) (by
    intro x y
    ext <;> simp [submoduleExpIdentity_22, map_add] <;> abel)

theorem surjectiveInProof_41 (haq : a ∣ q) (hasImpl : a ∣ s) (π : expIdentity D b × expIdentity D b →+ expIdentity D b)
    (hπ : Function.Surjective π) : Function.Surjective (pairEqInt (D := D) haq hasImpl π) := by
  rintro ⟨w, e, h⟩
  obtain ⟨hh, rfl⟩ := hπ h
  refine ⟨(fun k => Classical.choose (ZMod.castHom_surjective haq (e k - ZMod.castHom hasImpl _ (w k))), w, hh), ?_⟩
  show (w, submoduleExpIdentity_22 haq hasImpl _ w, π hh) = (w, e, π hh)
  simp only [Prod.mk.injEq, and_true, true_and]
  funext k
  simp only [submoduleExpIdentity_22]
  rw [Classical.choose_spec (ZMod.castHom_surjective haq (e k - ZMod.castHom hasImpl _ (w k)))]
  abel

def f3Impl : (expIdentity D q × expIdentity D s × expIdentity D b × expIdentity D b) →+ (expIdentity D s × expIdentity D q) :=
  AddMonoidHom.mk' (fun x => (x.2.1, x.1)) (by intro x y; rfl)

theorem surjectiveInProof_40 : Function.Surjective (f3Impl (D := D) (q := q) (s := s) (b := b)) := by
  rintro ⟨w, d⟩
  exact ⟨(d, w, 0, 0), rfl⟩

def submoduleGt_4 (haq : a ∣ q) (hasImpl : a ∣ s) (U : MixedSampleSpace → expIdentity D q × expIdentity D s × expIdentity D b × expIdentity D b) : MixedSampleSpace → expIdentity D a :=
  fun ω => submoduleExpIdentity_22 haq hasImpl (U ω).1 (U ω).2.1

def powIdentity_7 (haq : a ∣ q) (hasImpl : a ∣ s) (π : expIdentity D b × expIdentity D b →+ expIdentity D b)
    (U : MixedSampleSpace → expIdentity D q × expIdentity D s × expIdentity D b × expIdentity D b) : MixedSampleSpace → expIdentity D q :=
  fun ω => expIdentity_255 a q (submoduleGt_4 haq hasImpl U ω) (π (U ω).2.2)

def submoduleExpIdentity_5 (haq : a ∣ q) (hasImpl : a ∣ s) (π : expIdentity D b × expIdentity D b →+ expIdentity D b)
    (U : MixedSampleSpace → expIdentity D q × expIdentity D s × expIdentity D b × expIdentity D b) : MixedSampleSpace → expIdentity D q :=
  fun ω => powIdentity_7 haq hasImpl π U ω - elimAlgebraMap_4 q (U ω).2.1

theorem existsDifferentiableOnEval (bs : Module.Basis D ℤ O) (haq : a ∣ q) (hasImpl : a ∣ s) (hab : a * b = q)
    {U : MixedSampleSpace → expIdentity D q × expIdentity D s × expIdentity D b × expIdentity D b} (hU : IsUniformLocal U)
    (π : expIdentity D b × expIdentity D b →+ expIdentity D b) (hπ : Function.Surjective π) :
    IsUniformLocal (pairVariables (fun ω => (U ω).2.1) (powIdentity_7 haq hasImpl π U)) ∧
    IsUniformLocal (pairVariables (fun ω => (U ω).2.1) (submoduleExpIdentity_5 haq hasImpl π U)) ∧
    (∀ ω, ZeroFreeHalfPlane.Field.lieLeNorm bs (powIdentity_7 haq hasImpl π U ω) = ZeroFreeHalfPlane.Field.lieLeNorm bs (submoduleGt_4 haq hasImpl U ω) + (a : O) * ZeroFreeHalfPlane.Field.lieLeNorm bs (π (U ω).2.2)) ∧
    (∀ ω, expIdentity_2 bs a (ZeroFreeHalfPlane.Field.lieLeNorm bs (U ω).1) = expIdentity_2 bs a (ZeroFreeHalfPlane.Field.lieLeNorm bs (submoduleExpIdentity_5 haq hasImpl π U ω))) ∧
    eventProbability (fun ω => ZeroFreeHalfPlane.Field.lieLeNorm bs (powIdentity_7 haq hasImpl π U ω) ≠ ZeroFreeHalfPlane.Field.lieLeNorm bs (U ω).2.1 + 1 * ZeroFreeHalfPlane.Field.lieLeNorm bs (submoduleExpIdentity_5 haq hasImpl π U ω)) ≤
      Fintype.card D * s / q := by
  have h0 : IsUniformLocal (fun ω => ((U ω).2.1, submoduleGt_4 haq hasImpl U ω, π (U ω).2.2)) :=
    IsUniformLocal.comp hU (cardEqFintypeCardCardSubtype (pairEqInt haq hasImpl π) (surjectiveInProof_41 haq hasImpl π hπ))
  have hi : IsUniformLocal (pairVariables (fun ω => (U ω).2.1) (powIdentity_7 haq hasImpl π U)) :=
    submoduleIndep h0 ((Equiv.refl _).prodCongr (expIdentity_187 hab))
  have hii : IsUniformLocal (pairVariables (fun ω => (U ω).2.1) (submoduleExpIdentity_5 haq hasImpl π U)) :=
    submoduleIndep hi (Equiv.prodShear (Equiv.refl _) fun w => Equiv.subRight (elimAlgebraMap_4 q w))
  refine ⟨hi, hii, fun ω => expIdentityEqAdd bs hab _ _, fun ω => ?_, ?_⟩
  · rw [zModIdentity_2, zModIdentity_2]
    funext k
    rw [← zModIdentity_321 haq, ← zModIdentity_321 haq]
    have e1 : ZMod.castHom haq (ZMod a) (submoduleExpIdentity_5 haq hasImpl π U ω k) =
        ZMod.castHom haq (ZMod a) (powIdentity_7 haq hasImpl π U ω k) - ZMod.castHom hasImpl (ZMod a) ((U ω).2.1 k) := by
      show ZMod.castHom haq (ZMod a) (powIdentity_7 haq hasImpl π U ω k - elimAlgebraMap_4 q (U ω).2.1 k) = _
      rw [map_sub, zModIdentity_321 hasImpl]
      congr 1
      exact map_natCast _ _
    have e2 : ZMod.castHom haq (ZMod a) (powIdentity_7 haq hasImpl π U ω k) = submoduleGt_4 haq hasImpl U ω k := by
      show ZMod.castHom haq (ZMod a)
        ((((submoduleGt_4 haq hasImpl U ω k).val + a * ((π (U ω).2.2) k).val : ℕ) : ZMod q)) = _
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    rw [e1, e2]
    simp only [submoduleGt_4, submoduleExpIdentity_22]
    abel
  · obtain ⟨-, hValuationEqOne, hind⟩ := indepIff.1 hii
    have key := ZeroFreeHalfPlane.Field.addLeCard_2 bs hValuationEqOne (t := fun ω => ZeroFreeHalfPlane.Field.lieLeNorm bs (U ω).2.1)
      (hind.symm.mono (fun ω ω' h => h) (fun ω ω' h => congrArg (ZeroFreeHalfPlane.Field.lieLeNorm bs) h))
      (B := s) (fun ω => qBound_4 bs _)
    refine le_trans (le_of_eq ?_) key
    refine propextSubmoduleEq fun ω => ?_
    have hsh : expIdentity_3 bs (submoduleExpIdentity_5 haq hasImpl π U ω) (ZeroFreeHalfPlane.Field.lieLeNorm bs (U ω).2.1) = powIdentity_7 haq hasImpl π U ω := by
      funext k
      simp only [expIdentity_3, zModIdentity_2, Pi.add_apply, submoduleExpIdentity_5, Pi.sub_apply, elimAlgebraMap_4, sub_add_cancel]
    rw [hsh, one_mul, add_comm (ZeroFreeHalfPlane.Field.lieLeNorm bs (U ω).2.1)]

end ValLtCsSupOfNotBddAboveTheory

open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory in
theorem fieldIdentity : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.NumberFieldCloseLogHeightSetupData m r E.top →
      ∃ (D D₁ D₂ A₁ A₂ : MixedSampleSpace → expIdentity E.w.D E.top) (W : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData E.υ))
        (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r)) (H₁ H₂ : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
        IsUniformLocal (fun ω => (Ê ω, H₁ ω, H₂ ω, fun _ : Unit => D ω)) ∧ IsUniformLocal A₁ ∧ IsUniformLocal A₂ ∧
        eventProbability (fun ω => E.w.submoduleInProof_5 1 A₁ ω ≠ E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 H₁ ω) ≤ E.sc.τ / 4 ∧
        eventProbability (fun ω => E.w.submoduleInProof_5 1 A₂ ω ≠ E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 H₂ ω) ≤ E.sc.τ / 4 ∧
        IsUniformLocal D ∧ IsUniformLocal (pairVariables W D) ∧ IsUniformLocal (pairVariables W D₁) ∧ IsUniformLocal (pairVariables W D₂) ∧
        eventProbability (fun ω => E.finrankBound r D ω ≠ E.finrankBound r D₁ ω) ≤ E.sc.τ / 8 ∧
        eventProbability (fun ω => E.finrankBound r D ω ≠ E.finrankBound r D₂ ω) ≤ E.sc.τ / 8 ∧
        eventProbability (fun ω => E.w.submoduleInProof_5 1 A₁ ω ≠ E.w.submoduleInProof_5 1 W ω + 1 * E.w.submoduleInProof_5 1 D₁ ω) ≤ E.sc.τ / 8 ∧
        eventProbability (fun ω => E.w.submoduleInProof_5 1 A₂ ω ≠ E.w.submoduleInProof_5 1 W ω + 1 * E.w.submoduleInProof_5 1 D₂ ω) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, ?_⟩
  intro E hE m r a _ _ _ _ _ hS
  have hP1 : 1 < E.P := lt_of_lt_of_le (by norm_num) E.mBound
  have hexpImpl : r + E.υ * 2 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : E.P ^ r * E.Υ ^ 2 ≤ E.top := hS.2.1
    simp only [LocalResolutionData.Υ, LocalResolutionData.top] at h
    rw [← pow_mul, ← pow_add] at h
    exact (Nat.pow_le_pow_iff_right hP1).1 h
  have haq : E.P ^ r ∣ E.top := pow_dvd_pow _ (by omega)
  have hasImpl : E.P ^ r ∣ E.localResolutionData E.υ := pow_dvd_pow _ (by omega)
  have hab : E.P ^ r * E.localResolutionData r = E.top := by
    simp only [LocalResolutionData.localResolutionData, LocalResolutionData.top]
    rw [← pow_add]
    congr 1
    omega
  have hMulEqTop : E.localResolutionData E.υ * E.Υ = E.top := by
    simp only [LocalResolutionData.localResolutionData, LocalResolutionData.top, LocalResolutionData.Υ]
    rw [← pow_add]
    congr 1
    omega
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨U, -, -, hU, -⟩ := ArithmeticProofFramework.ResidueGeometry.finsuppIdentity
    (expIdentity E.w.D E.top × expIdentity E.w.D (E.localResolutionData E.υ) × expIdentity E.w.D (E.localResolutionData r) × expIdentity E.w.D (E.localResolutionData r)) ∅
  obtain ⟨hA1, hD1, hCastHomSurjective_2, hMetricIdentity, hw1⟩ :=
    ValLtCsSupOfNotBddAboveTheory.existsDifferentiableOnEval (E.w.linearIndependentMemSubmodule 1) haq hasImpl hab hU (AddMonoidHom.fst _ _) Prod.fst_surjective
  obtain ⟨hA2, hD2Impl, hHrestrict, hrestrict, hw2Impl⟩ :=
    ValLtCsSupOfNotBddAboveTheory.existsDifferentiableOnEval (E.w.linearIndependentMemSubmodule 1) haq hasImpl hab hU (AddMonoidHom.snd _ _) Prod.snd_surjective
  have hWD : IsUniformLocal (pairVariables (fun ω => (U ω).2.1) (fun ω => (U ω).1)) :=
    IsUniformLocal.comp hU (cardEqFintypeCardCardSubtype ValLtCsSupOfNotBddAboveTheory.f3Impl ValLtCsSupOfNotBddAboveTheory.surjectiveInProof_40)
  have hτ := E.sc.valuePos_2
  obtain ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, -, -, hPowBound_72, hMulEqLeSelfPow, -⟩, -⟩ := E.logBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hTBound_2 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hβ : E.sc.T ≤ E.g.β :=
    le_trans (by simpa using pow_le_pow_right₀ coefficientNormInProof hE.1) hPowBound_72
  have hBaseIdentity_4 : (1 : ℝ) ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (by simpa using pow_le_pow_right₀ hBaseIdentity_4 hE.1) hMulEqLeSelfPow
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    exact_mod_cast (Nat.lt_pow_self hP1).le
  have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
  have hdT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by linarith [E.pow_le]
  have hAlgebraMapIdentity_9 : 1 ≤ E.sc.τ * E.g.β := by
    have filterInProof_54 : 0 < E.g.β := by linarith
    have := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule filterInProof_54.le
    rwa [inv_mul_cancel₀ filterInProof_54.ne'] at this
  have hOneBound_29 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hPowBound_9
    simpa [LocalResolutionData.Υ] using this
  have h8Impl : 8 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ := by
    have hCastHomSurjective : 8 ≤ E.sc.lo := by nlinarith
    have h1 : E.sc.T ≤ E.sc.τ * (E.g.β * E.sc.T) := by nlinarith
    have h2 : E.sc.T * E.sc.lo ≤ E.sc.τ * E.sc.lo ^ 2 := by nlinarith
    nlinarith
  have hbound : (Fintype.card E.w.D : ℝ) * (E.localResolutionData E.υ : ℕ) / (E.top : ℕ) ≤ E.sc.τ / 8 := by
    have hs0 : (0 : ℝ) < (E.localResolutionData E.υ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hq : ((E.top : ℕ) : ℝ) = (E.localResolutionData E.υ : ℕ) * (E.Υ : ℕ) := by rw [← hMulEqTop]; push_cast; ring
    have hq0Impl : (0 : ℝ) < (E.top : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [div_le_iff₀ hq0Impl, hq]
    nlinarith [mul_le_mul_of_nonneg_left h8Impl hs0.le]
  refine ⟨fun ω => (U ω).1, ValLtCsSupOfNotBddAboveTheory.submoduleExpIdentity_5 haq hasImpl (AddMonoidHom.fst _ _) U,
    ValLtCsSupOfNotBddAboveTheory.submoduleExpIdentity_5 haq hasImpl (AddMonoidHom.snd _ _) U, ValLtCsSupOfNotBddAboveTheory.powIdentity_7 haq hasImpl (AddMonoidHom.fst _ _) U,
    ValLtCsSupOfNotBddAboveTheory.powIdentity_7 haq hasImpl (AddMonoidHom.snd _ _) U, fun ω => (U ω).2.1, ValLtCsSupOfNotBddAboveTheory.submoduleGt_4 haq hasImpl U,
    fun ω => (U ω).2.2.1, fun ω => (U ω).2.2.2,
    IsUniformLocal.comp hU (cardEqFintypeCardCardSubtype (ValLtCsSupOfNotBddAboveTheory.pairEqBase haq hasImpl) (ValLtCsSupOfNotBddAboveTheory.surjectiveInProof_52 haq hasImpl)),
    submoduleHASubmodule hA1, submoduleHASubmodule hA2, ?_, ?_, submoduleHASubmodule hWD, hWD, hD1, hD2Impl, ?_, ?_,
    hw1.trans hbound, hw2Impl.trans hbound⟩
  · rw [valueEqZero_26 fun ω h => h (hCastHomSurjective_2 ω)]; positivity
  · rw [valueEqZero_26 fun ω h => h (hHrestrict ω)]; positivity
  · rw [valueEqZero_26 fun ω h => h (hMetricIdentity ω)]; positivity
  · rw [valueEqZero_26 fun ω h => h (hrestrict ω)]; positivity

end ArtinLSeries.LocalResolutionData.IsGaloisTopTheory

end
