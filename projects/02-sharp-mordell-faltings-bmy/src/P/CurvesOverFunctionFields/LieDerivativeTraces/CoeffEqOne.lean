import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Height

open Module LieDerivativeTraces
open scoped NNReal Classical

namespace LtAddOneIffSmulDivAssocTheory

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem powIff_6 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (n : ℤ) (D : EqnLocallyOpensToBaseData Ω F) (q : F) :
    q ∈ X.R n D ↔ ∀ P : PlaceImpl Ω F, P.oneLeFinrank (-(n * X.K P) - D P) q := by
  unfold Frame.R
  rw [hC.placeCondition Ω F]
  refine forall_congr' fun P => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [neg_add, sub_eq_add_neg]

omit [IrreducibleSubmoduleCondition Ω F] in
theorem iffFrame {P : PlaceImpl Ω F} {a a' : ℤ} {q : F} (h : a = a') : P.oneLeFinrank a q ↔ P.oneLeFinrank a' q := by
  rw [h]

theorem finsuppIffProdGt (hC : CardInjectiveSupportMonomialPrimes) (hAnalyticAtLeMax : PlaceValuationIdentityCondition_4) (X : Frame Ω F) (x : PlaceImpl Ω F) (n : ℤ)
    (E : EqnLocallyOpensToBaseData Ω F) (q : F) :
    q ∈ X.R n (-(E + Finsupp.single x 1)) ↔ q ∈ X.R n (-E) ∧ prodGt X n x.aevalIff_4 x (E x) q = 0 := by
  have hz := x.evalIdentity_6 hC.ratFunc_3
  obtain ⟨-, -, -, -, h5, -, -, -, h9Impl, -⟩ := hAnalyticAtLeMax Ω F X x x.aevalIff_4 hz
  have hx : x.oneLeFinrank (-(n * X.K x) - (-(E + Finsupp.single x 1) : EqnLocallyOpensToBaseData Ω F) x) q ↔
      x.oneLeFinrank (E x) (q / X.D x.aevalIff_4 ^ n) ∧ prodGt X n x.aevalIff_4 x (E x) q = 0 := by
    rw [iffFrame (a' := (E x + 1) - n * X.K x) (by simp; ring), h9Impl, h5, h5]
    unfold prodGt
    constructor
    · intro h
      exact ⟨fun l hl => h l (by omega), h (E x) (by omega)⟩
    · rintro ⟨h, h'⟩ l hl
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
      · exact h l hl
      · exact h'
  rw [powIff_6 hC, powIff_6 hC]
  constructor
  · intro h
    refine ⟨fun P => ?_, (hx.mp (h x)).2⟩
    by_cases hP : P = x
    · subst hP
      rw [iffFrame (a' := E P - n * X.K P) (by simp; ring), h9Impl]
      exact (hx.mp (h P)).1
    · have := h P
      rwa [iffFrame (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])] at this
  · rintro ⟨h, h'⟩ P
    by_cases hP : P = x
    · subst hP
      refine hx.mpr ⟨?_, h'⟩
      have := h P
      rwa [iffFrame (a' := E P - n * X.K P) (by simp; ring), h9Impl] at this
    · have := h P
      rwa [iffFrame (a' := -(n * X.K P) - (-E) P) (by simp [Ne.symm hP])]

theorem powIffFinsuppLe (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (n : ℤ) {E : EqnLocallyOpensToBaseData Ω F} (hE : 0 ≤ E) :
    X.R n (-E) ≤ X.R n 0 := by
  intro q hq
  rw [powIff_6 hC] at hq ⊢
  intro P
  have h1 := Finsupp.le_def.mp hE P
  exact P.leTransInProof (by simp at h1 ⊢; omega) (hq P)

theorem prodGtIdentity_6 (hC : CardInjectiveSupportMonomialPrimes) (hAnalyticAtLeMax : PlaceValuationIdentityCondition_4) (X : Frame Ω F) (x : PlaceImpl Ω F) (n i : ℤ) :
    ∃ l : F →ₗ[Ω] Ω, ∀ q, l q = prodGt X n x.aevalIff_4 x i q := by
  obtain ⟨h1, h2, -⟩ := hAnalyticAtLeMax Ω F X x x.aevalIff_4 (x.evalIdentity_6 hC.ratFunc_3)
  refine ⟨{ toFun := fun q => prodGt X n x.aevalIff_4 x i q, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro a a'
    simp only [prodGt, add_div]
    exact h1 _ _ _
  · intro c a
    simp only [prodGt, smul_div_assoc, RingHom.id_apply]
    exact h2 _ _ _

theorem prodGtNeZero (hC : CardInjectiveSupportMonomialPrimes) (hAnalyticAtLeMax : PlaceValuationIdentityCondition_4) (X : Frame Ω F) (x : PlaceImpl Ω F) (n : ℤ)
    (E : EqnLocallyOpensToBaseData Ω F) (hdegImpl : 2 * (genusImpl Ω F : ℤ) ≤ (n • X.K + -E).asIdealEqP) :
    ∃ u ∈ X.R n (-E), prodGt X n x.aevalIff_4 x (E x) u ≠ 0 := by
  by_contra hNeInProof
  push Not at hNeInProof
  have hnb := hC.ratFunc_14 Ω F (n • X.K + -E) x hdegImpl
  have heq : X.R n (-(E + Finsupp.single x 1)) = X.R n (-E) := by
    apply le_antisymm
    · intro q hq
      exact ((finsuppIffProdGt hC hAnalyticAtLeMax X x n E q).mp hq).1
    · intro q hq
      exact (finsuppIffProdGt hC hAnalyticAtLeMax X x n E q).mpr ⟨hq, hNeInProof q hq⟩
  have hd : n • X.K + -E - Finsupp.single x 1 = n • X.K + -(E + Finsupp.single x 1) := by
    rw [neg_add, ← add_assoc, sub_eq_add_neg]
  unfold Frame.R at heq
  rw [hd, heq] at hnb
  omega

theorem prodGtIdentity_10 (hC : CardInjectiveSupportMonomialPrimes) (hAnalyticAtLeMax : PlaceValuationIdentityCondition_4) (X : Frame Ω F) (x : PlaceImpl Ω F) {m : ℤ}
    {E : EqnLocallyOpensToBaseData Ω F} {u s : F} (hu : u ∈ X.R m (-E)) (hs : s ∈ X.R 3 0) :
    u * s ∈ X.R (m + 3) (-E) ∧
      prodGt X (m + 3) x.aevalIff_4 x (E x) (u * s) = prodGt X m x.aevalIff_4 x (E x) u * prodGt X 3 x.aevalIff_4 x 0 s := by
  have hz := x.evalIdentity_6 hC.ratFunc_3
  obtain ⟨-, -, -, -, -, -, -, h8Impl, h9Impl, -⟩ := hAnalyticAtLeMax Ω F X x x.aevalIff_4 hz
  have hD := X.valueNeZero_19 hC.ratFunc hC.frameCondition hC.derivationCondition x hz
  rw [powIff_6 hC] at hu hs
  refine ⟨?_, ?_⟩
  · rw [powIff_6 hC]
    intro P
    have := P.algebraMapInProof_3 hC.unfoldVAdd (hu P) (hs P)
    exact (iffFrame (by simp; ring)).mp this
  · have hu' : x.oneLeFinrank (E x) (u / X.D x.aevalIff_4 ^ m) :=
      (h9Impl m (E x) u).mp ((iffFrame (by simp; ring)).mp (hu x))
    have hs' : x.oneLeFinrank 0 (s / X.D x.aevalIff_4 ^ (3 : ℤ)) :=
      (h9Impl 3 0 s).mp ((iffFrame (by simp)).mp (hs x))
    have := h8Impl (E x) 0 _ _ hu' hs'
    rw [add_zero, div_mul_div_comm, ← zpow_add₀ hD] at this
    exact this

theorem coeffEqOne_9 (hC : CardInjectiveSupportMonomialPrimes) (hAnalyticAtLeMax : PlaceValuationIdentityCondition_4) (X : Frame Ω F) (x : PlaceImpl Ω F) (ν : ℤ → F → ℝ≥0)
    (hν : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, ∀ q' ∈ X.R 3 0, ν (n + 3) (q * q') ≤ ν n q * ν 3 q')
    {m : ℤ} (hm : 2 ≤ m) {E : EqnLocallyOpensToBaseData Ω F} (hE : 0 ≤ E) {u s : F} (hu : u ∈ X.R m (-E))
    (hs : s ∈ X.R 3 0) (j : ℕ) :
    u * s ^ j ∈ X.R (m + 3 * j) (-E) ∧
      prodGt X (m + 3 * j) x.aevalIff_4 x (E x) (u * s ^ j) = prodGt X m x.aevalIff_4 x (E x) u * prodGt X 3 x.aevalIff_4 x 0 s ^ j ∧
      ν (m + 3 * j) (u * s ^ j) ≤ ν m u * ν 3 s ^ j := by
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨k1Impl, k2Impl⟩ := prodGtIdentity_10 hC hAnalyticAtLeMax X x h1 hs
    have e1 : m + 3 * ((j + 1 : ℕ) : ℤ) = m + 3 * j + 3 := by push_cast; ring
    rw [e1, pow_succ, ← mul_assoc]
    refine ⟨k1Impl, by rw [k2Impl, h2, pow_succ, mul_assoc], ?_⟩
    calc ν (m + 3 * j + 3) (u * s ^ j * s) ≤ ν (m + 3 * j) (u * s ^ j) * ν 3 s :=
          hν _ (by omega) _ (powIffFinsuppLe hC X _ hE h1) _ hs
      _ ≤ ν m u * ν 3 s ^ j * ν 3 s := mul_le_mul_of_nonneg_right h3 zero_le
      _ = ν m u * ν 3 s ^ (j + 1) := by rw [pow_succ, mul_assoc]

end LtAddOneIffSmulDivAssocTheory

end Arithmetic.FunctionFieldCurves.Height
