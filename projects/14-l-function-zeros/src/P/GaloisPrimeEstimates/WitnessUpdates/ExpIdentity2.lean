module
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ResidueGeometry

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def expIdentity_37 (s : ℕ) {N N₁ : ℕ} (x : expIdentity D N) (r : expIdentity D (N₁ / s)) : expIdentity D N₁ :=
  fun j => (((x j).val % s + s * (r j).val : ℕ) : ZMod N₁)

def expIdentity_36 (s : ℕ) {N N₁ : ℕ} (x : expIdentity D N) (r : expIdentity D (N₁ / s)) : expIdentity D (N / s) :=
  fun j => (((x j).val / s : ℕ) : ZMod (N / s)) - (((r j).val : ℕ) : ZMod (N / s))

private theorem sPos_2 {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : 0 < s :=
  Nat.pos_of_ne_zero fun h => NeZero.ne N₁ (Nat.eq_zero_of_zero_dvd (h ▸ hs₁))

private theorem valueNeZero_582 {s N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) : N₁ / s ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₁)) hs₁) (sPos_2 hs₁)).ne'

private theorem expIdentityEqAdd_3 {s N N₁ : ℕ} [NeZero N₁] (hs₁ : s ∣ N₁) (x : expIdentity D N) (r : expIdentity D (N₁ / s))
    (j : D) : (expIdentity_37 s x r j).val = (x j).val % s + s * (r j).val := by
  haveI : NeZero (N₁ / s) := ⟨valueNeZero_582 hs₁⟩
  have hs0 : 0 < s := sPos_2 hs₁
  have hr : (r j).val + 1 ≤ N₁ / s := (r j).val_lt
  have h1 : s * (r j).val + s ≤ N₁ := by
    calc s * (r j).val + s = s * ((r j).val + 1) := by ring
      _ ≤ s * (N₁ / s) := Nat.mul_le_mul_left _ hr
      _ = N₁ := Nat.mul_div_cancel' hs₁
  have h2 := Nat.mod_lt (x j).val hs0
  exact ZMod.val_natCast_of_lt (by linarith)

private theorem expIdentityEqSub {s N N₁ : ℕ} [NeZero N] (hs : s ∣ N) {x : expIdentity D N} {r : expIdentity D (N₁ / s)} {j : D}
    (h : (r j).val ≤ (x j).val / s) : (expIdentity_36 s x r j).val = (x j).val / s - (r j).val := by
  have hs0 : 0 < s := sPos_2 hs
  have hb : (x j).val / s < N / s :=
    (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (x j).val_lt)
  unfold expIdentity_36
  rw [← Nat.cast_sub h]
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hb)

private theorem bijectiveGtExpIdentity_4 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) :
    Function.Bijective fun p : expIdentity D N × expIdentity D (N₁ / s) => (expIdentity_37 s p.1 p.2, expIdentity_36 s p.1 p.2) := by
  have hs0 : 0 < s := sPos_2 hs
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨x, r⟩ ⟨x', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hr : ∀ j, r j = r' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [expIdentityEqAdd_3 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      simp only [expIdentityEqAdd_3 hs₁, em] at e1
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hs0 (Nat.add_left_cancel e1))
    have hrrImpl : r = r' := funext hr
    subst hrrImpl
    have hx : ∀ j, x j = x' j := by
      intro j
      have e1 := congrArg (fun y => (y j).val) h1
      have em : (x j).val % s = (x' j).val % s := by
        have := congrArg (· % s) e1
        simpa only [expIdentityEqAdd_3 hs₁, Nat.add_mul_mod_self_left, Nat.mod_mod] using this
      have e2 := congrFun h2 j
      simp only [expIdentity_36, sub_left_inj] at e2
      have hb : ∀ y : expIdentity D N, (y j).val / s < N / s := fun y =>
        (Nat.div_lt_iff_lt_mul hs0).2 (by rw [Nat.div_mul_cancel hs]; exact (y j).val_lt)
      have mvPolynomialInProof_20 := congrArg ZMod.val e2
      rw [ZMod.val_natCast_of_lt (hb x), ZMod.val_natCast_of_lt (hb x')] at mvPolynomialInProof_20
      apply ZMod.val_injective
      rw [← Nat.mod_add_div (x j).val s, ← Nat.mod_add_div (x' j).val s, em, mvPolynomialInProof_20]
    exact Prod.ext (funext hx) rfl
  · have key : N * (N₁ / s) = N₁ * (N / s) := by
      rw [← Nat.mul_div_assoc _ hs₁, ← Nat.mul_div_assoc _ hs, mul_comm]
    simp only [expIdentity, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    rw [← mul_pow, ← mul_pow, key]

private theorem zModBound_34 {N : ℕ} [NeZero N] (N₁ : ℕ) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun a : ZMod N => a.val < N₁) ≤ (N₁ : ℝ) / N := by
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  gcongr
  norm_cast
  calc _ ≤ (Finset.range N₁).card := by
        refine Finset.card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective N).injOn
        intro a ha
        simpa using ha
    _ = N₁ := Finset.card_range N₁

theorem expIdentityIdentity_6 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] (hs : s ∣ N) (hs₁ : s ∣ N₁)
    (x : expIdentity D N) (r : expIdentity D (N₁ / s)) (j : D) :
    (expIdentity_37 s x r j).val % s = (x j).val % s := by
  rw [expIdentityEqAdd_3 hs₁]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem expIdentityGt_16 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : MixedSampleSpace → expIdentity D N} {R₁ : MixedSampleSpace → expIdentity D (N₁ / s)} (hL : IsUniformLocal L)
    (hR : IsUniformLocal R₁) (indepInProof_39 : Indep L R₁) :
    IsUniformLocal (pairVariables (fun ω => expIdentity_37 s (L ω) (R₁ ω)) fun ω => expIdentity_36 s (L ω) (R₁ ω)) := by
  have hp : IsUniformLocal (pairVariables L R₁) := indepIff.mpr ⟨hL, hR, indepInProof_39⟩
  exact ExportDependsOnTheory.submoduleIndep hp (Equiv.ofBijective _ (bijectiveGtExpIdentity_4 (D := D) hs hs₁))

theorem expIdentityGt_11 {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)] [NeZero (N₁ / s)]
    (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : MixedSampleSpace → expIdentity D N} {R₁ : MixedSampleSpace → expIdentity D (N₁ / s)} (hL : IsUniformLocal L)
    (hR : IsUniformLocal R₁) (indepInProof_39 : Indep L R₁) {Θ : Type} {W : MixedSampleSpace → Θ} (hW : Indep (pairVariables L R₁) W) :
    IsUniformLocal (pairVariables (fun ω => expIdentity_37 s (L ω) (R₁ ω)) fun ω => expIdentity_36 s (L ω) (R₁ ω)) ∧
      Indep (pairVariables (fun ω => expIdentity_37 s (L ω) (R₁ ω)) fun ω => expIdentity_36 s (L ω) (R₁ ω)) W := by
  refine ⟨expIdentityGt_16 hs hs₁ hL hR indepInProof_39, Indep.mono hW (fun ω ω' h => ?_) (fun _ _ h => h)⟩
  simp only [Prod.mk.injEq] at h
  show (expIdentity_37 s (L ω) (R₁ ω), expIdentity_36 s (L ω) (R₁ ω)) = (expIdentity_37 s (L ω') (R₁ ω'), expIdentity_36 s (L ω') (R₁ ω'))
  rw [h.1, h.2]

theorem expIdentityLeCard_3 (b : Module.Basis D ℤ O) {s N N₁ : ℕ} [NeZero N] [NeZero N₁] [NeZero (N / s)]
    [NeZero (N₁ / s)] (hs : s ∣ N) (hs₁ : s ∣ N₁) {L : MixedSampleSpace → expIdentity D N} {R₁ : MixedSampleSpace → expIdentity D (N₁ / s)}
    (hL : IsUniformLocal L) (hR : IsUniformLocal R₁) (indepInProof_39 : Indep L R₁) :
    eventProbability (fun ω => lieLeNorm b (L ω) ≠ lieLeNorm b (expIdentity_37 s (L ω) (R₁ ω)) + (s : O) * lieLeNorm b (expIdentity_36 s (L ω) (R₁ ω))) ≤
      Fintype.card D * (N₁ : ℝ) / N := by
  have hsub : ∀ ω, lieLeNorm b (L ω) ≠ lieLeNorm b (expIdentity_37 s (L ω) (R₁ ω)) + (s : O) * lieLeNorm b (expIdentity_36 s (L ω) (R₁ ω)) →
      ∃ j, (L ω j).val < N₁ := by
    intro ω hNeInProof
    by_contra hcon
    push_neg at hcon
    refine hNeInProof ?_
    have hle : ∀ c, (R₁ ω c).val ≤ (L ω c).val / s := fun c =>
      ((R₁ ω c).val_lt.le.trans (Nat.div_le_div_right (hcon c)))
    simp only [lieLeNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [expIdentityEqAdd_3 hs₁, expIdentityEqSub hs (hle c)]
    have key : ((L ω c).val : O) = (((L ω c).val % s : ℕ) : O) + (s : O) * (((L ω c).val / s : ℕ) : O) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hle c), Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    linear_combination (b c) * key
  refine (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hsub).trans ?_
  have hU : ResidueGeometry.eventProbability (fun ω => ∃ j, (L ω j).val < N₁) ≤ ∑ j, ResidueGeometry.eventProbability (fun ω => (L ω j).val < N₁) := by
    unfold ResidueGeometry.eventProbability
    have : {ω | ∃ j, (L ω j).val < N₁} = ⋃ j, {ω | (L ω j).val < N₁} := by ext; simp
    rw [this]
    exact MeasureTheory.measureReal_iUnion_fintype_le _
  refine hU.trans ?_
  have hL' : IsUniformLocal (fun ω j => (fun j ω => L ω j) j ω) := hL
  have hcoord : ∀ j, ResidueGeometry.eventProbability (fun ω => (L ω j).val < N₁) ≤ (N₁ : ℝ) / N := by
    intro j
    rw [ExportDependsOnTheory.filterIdentityUnivGt ((iffCardSubmoduleIndep.mp hL').1 j) (fun a : ZMod N => a.val < N₁)]
    exact zModBound_34 N₁
  calc ∑ j, ResidueGeometry.eventProbability (fun ω => (L ω j).val < N₁) ≤ ∑ _j : D, (N₁ : ℝ) / N :=
        Finset.sum_le_sum fun j _ => hcoord j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ZeroFreeHalfPlane.Field
