module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem evalAddMonoidHomZModGt_9 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : MixedSampleSpace → ∀ α, ZMod (q α)} (hZImpl : IsUniformLocal Z) (α : τ) : IsUniformLocal fun o => Z o α := by
  have hb : SubmoduleCondition_3 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    cardEqFintypeCardCardSubtype _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact hZImpl.comp hb

private theorem cardBound_259 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : ContinuousDifferentiableCondition.degreeOfEqMinpoly P ≤ (s.card : ℝ) / n := by
  classical
  unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem famIdentity_7 (e : InjectiveElimCondition Unit Empty σ) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, FamImpl w (Γ α))
    (Z : MixedSampleSpace → ∀ α, Γ α) :
    (FamImpl.productSubmodules F).Y Z = (F (e.up ())).Y (fun o => Z o (e.up ())) ⊞₂ (F (e.lo ())).Y (fun o => Z o (e.lo ())) := by
  have hNeInProof : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset σ) = {e.up (), e.lo ()} := by
    ext α
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · left; rfl
      · right; rfl
    · exact x.elim
  show FamImpl.spanUniv_5 F Z = _
  unfold FamImpl.spanUniv_5
  rw [huniv, ArithmeticProofFramework.ResidueGeometry.LevelLift.spanIdentity_14 hNeInProof]

theorem addBound_428 (e : InjectiveElimCondition Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrixInProof_10 a Q α)] (ha : e.SignIdentityWittVectorCondition a Q) (ha2Impl : a ≤ 2) {wi : ℤ} (hw0 : 0 ≤ wi) {Hn T : ℝ}
    (expInProof_149 : 1 ≤ Hn) (hwH : (wi : ℝ) ≤ Hn) (hT : 1 ≤ T) (hQ : Hn * T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()))
    {X' : MixedSampleSpace → Box (e.matrixInProof_10 a Q)} (hX' : IsUniformLocal X') :
    IsUniformLocal (pairVariables (fun o => e.ex a wi (X' o) (e.up ())) (fun o => e.ex a wi (X' o) (e.lo ()))) ∧
      (∀ o, ((e.boxInProof_2 a (X' o) () : ℕ) : ZMod (Q (e.lo ()))) = e.ex a wi (X' o) (e.lo ())) ∧
      eventProbability (fun o => ((X' o (e.up ())).val : ℤ) ≠
        (a : ℤ) * (((e.ex a wi (X' o) (e.up ())).val : ℤ) + wi * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) +
          ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ 2 * (T ^ 4)⁻¹ ∧
      ∀ s : ℤ, 0 ≤ s → (s : ℝ) ≤ Hn →
        eventProbability (fun o => ((e.mvPolynomialDvdAeval s (e.ex a wi (X' o)) (e.up ())).val : ℤ) ≠
          ((e.ex a wi (X' o) (e.up ())).val : ℤ) + s * ((e.ex a wi (X' o) (e.lo ())).val : ℤ)) ≤ (T ^ 4)⁻¹ := by
  classical
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
  have hNeInProof : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have hsuImpl : e.symm (e.up ()) = Sum.inl ((), 0) := e.symm_apply_apply _
  have hslImpl : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  have hMatrixIdentity_154 : e.matrixInProof_10 a Q (e.up ()) = a * Q (e.up ()) := by simp [InjectiveElimCondition.matrixInProof_10, hsuImpl]
  have hMatrixIdentity_125 : e.matrixInProof_10 a Q (e.lo ()) = Q (e.lo ()) / a := by simp [InjectiveElimCondition.matrixInProof_10, hslImpl]
  have hBoxMatrix : ∀ X : Box (e.matrixInProof_10 a Q),
      e.ex a (n : ℤ) X (e.up ()) = ((e.boxInProof_8 a n X () : ℤ) : ZMod (Q (e.up ()))) := by
    intro X; simp [InjectiveElimCondition.ex, hsuImpl]
  have hBoxMatrix_2 : ∀ X : Box (e.matrixInProof_10 a Q),
      e.ex a (n : ℤ) X (e.lo ()) = ((e.boxInProof_2 a X () : ℕ) : ZMod (Q (e.lo ()))) := by
    intro X; simp [InjectiveElimCondition.ex, hslImpl]
  have hValuationEqLtOfLeOfNe : ∀ X : Box (e.matrixInProof_10 a Q), (X (e.lo ())).val < Q (e.lo ()) / a := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.lo ()))) hMatrixIdentity_125
  have hMulEqBy_170 : ∀ X : Box (e.matrixInProof_10 a Q), (X (e.up ())).val < a * Q (e.up ()) := by
    intro X; exact lt_of_lt_of_eq (ZMod.val_lt (X (e.up ()))) hMatrixIdentity_154
  have hlowImpl : ∀ X : Box (e.matrixInProof_10 a Q), e.boxInProof_2 a X () < Q (e.lo ()) := by
    intro X
    have hr : (X (e.up ())).val % a < a := Nat.mod_lt _ ha.1
    have hd : a * (Q (e.lo ()) / a) = Q (e.lo ()) := Nat.mul_div_cancel' (ha.2 ())
    have h1 : a * ((X (e.lo ())).val + 1) ≤ a * (Q (e.lo ()) / a) := Nat.mul_le_mul_left _ (hValuationEqLtOfLeOfNe X)
    rw [hd, Nat.mul_add, Nat.mul_one] at h1
    unfold InjectiveElimCondition.boxInProof_2
    linarith
  have hBoxMatrix_3 : ∀ X : Box (e.matrixInProof_10 a Q), (e.ex a (n : ℤ) X (e.lo ())).val = e.boxInProof_2 a X () := by
    intro X; rw [hBoxMatrix_2, ZMod.val_natCast, Nat.mod_eq_of_lt (hlowImpl X)]
  have hE : IsUniformLocal fun o => e.ex a (n : ℤ) (X' o) := hX'.comp (e.bijectiveBijectiveIffInjectiveAnd ha _)
  refine ⟨?_, fun o => (hBoxMatrix_2 (X' o)).symm, ?_, ?_⟩
  · let g : Box Q →+ ZMod (Q (e.up ())) × ZMod (Q (e.lo ())) :=
      (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.up ())).prod
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) (e.lo ()))
    have hg : SubmoduleCondition_3 g := cardEqFintypeCardCardSubtype g (by
      rintro ⟨y₁, y₂⟩
      refine ⟨Function.update (Function.update 0 (e.up ()) y₁) (e.lo ()) y₂, ?_⟩
      simp [g, hNeInProof])
    exact hE.comp hg
  · have key : ∀ X : Box (e.matrixInProof_10 a Q), ¬ ((X (e.up ())).val / a < (1 + n) * Q (e.lo ())) →
        ((X (e.up ())).val : ℤ) = (a : ℤ) * (((e.ex a (n : ℤ) X (e.up ())).val : ℤ) +
          (n : ℤ) * ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ)) + ((e.ex a (n : ℤ) X (e.lo ())).val : ℤ) := by
      intro X hX
      rw [not_lt] at hX
      have hx := hValuationEqLtOfLeOfNe X
      have hxl : (X (e.lo ())).val < Q (e.lo ()) := lt_of_lt_of_le hx (Nat.div_le_self _ _)
      have hdivImpl : (X (e.up ())).val / a < Q (e.up ()) := by
        rw [Nat.div_lt_iff_lt_mul ha.1, mul_comm]; exact hMulEqBy_170 X
      have valuationInProof_86 := hlowImpl X
      have hLe_49 : n * e.boxInProof_2 a X () ≤ n * Q (e.lo ()) := Nat.mul_le_mul_left _ valuationInProof_86.le
      have hsum : (X (e.lo ())).val + n * e.boxInProof_2 a X () < (X (e.up ())).val / a := by
        rw [Nat.add_mul, Nat.one_mul] at hX; linarith
      have hY0Impl : 0 ≤ e.boxInProof_8 a n X () := by
        unfold InjectiveElimCondition.boxInProof_8
        have : (((X (e.lo ())).val + n * e.boxInProof_2 a X () : ℕ) : ℤ) < (((X (e.up ())).val / a : ℕ) : ℤ) := by
          exact_mod_cast hsum
        simp only [Nat.cast_add, Nat.cast_mul] at this
        linarith
      have hDetIdentity_4 : e.boxInProof_8 a n X () < Q (e.up ()) := by
        unfold InjectiveElimCondition.boxInProof_8
        have : (((X (e.up ())).val / a : ℕ) : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast hdivImpl
        have h2 : (0 : ℤ) ≤ (n : ℤ) * (e.boxInProof_2 a X () : ℤ) := by positivity
        have h3 : (0 : ℤ) ≤ ((X (e.lo ())).val : ℤ) := by positivity
        linarith
      have hMvPolynomial_11 : ((e.ex a (n : ℤ) X (e.up ())).val : ℤ) = e.boxInProof_8 a n X () := by
        rw [hBoxMatrix, ZMod.val_intCast, Int.emod_eq_of_lt hY0Impl (by exact_mod_cast hDetIdentity_4)]
      rw [hMvPolynomial_11, hBoxMatrix_3 X]
      have hnatImpl := Nat.div_add_mod (X (e.up ())).val a
      have hz : (a : ℤ) * (((X (e.up ())).val / a : ℕ) : ℤ) + (((X (e.up ())).val % a : ℕ) : ℤ) =
          ((X (e.up ())).val : ℤ) := by exact_mod_cast hnatImpl
      unfold InjectiveElimCondition.boxInProof_8 InjectiveElimCondition.boxInProof_2
      simp only [Nat.cast_add, Nat.cast_mul]
      linear_combination -hz
    have hcoordEach_2 : (0 : ℝ) < T ^ 4 := by positivity
    have hLogBound_46 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
    have hn : (n : ℝ) ≤ Hn := by exact_mod_cast hwH
    have algebraMapInProof_162 : (0 : ℝ) ≤ Q (e.lo ()) := by positivity
    calc _ ≤ eventProbability (fun o => (X' o (e.up ())).val / a < (1 + n) * Q (e.lo ())) :=
          unfoldMeasureRealMonoLe_3 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun y : ZMod (e.matrixInProof_10 a Q (e.up ())) => y.val / a < (1 + n) * Q (e.lo ())) :=
          ExportDependsOnTheory.filterIdentityUnivGt (evalAddMonoidHomZModGt_9 hX' _) (fun y => y.val / a < (1 + n) * Q (e.lo ()))
      _ ≤ ((Finset.range ((1 + n) * Q (e.lo ()) * a)).card : ℝ) / (e.matrixInProof_10 a Q (e.up ()) : ℕ) :=
          cardBound_259 _ (fun y hy => Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ha.1).mp hy))
      _ ≤ 2 * (T ^ 4)⁻¹ := by
          rw [Finset.card_range, hMatrixIdentity_154]
          push_cast
          have hmainImpl : (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Q (e.up ()) := by
            have h1 : (1 + n : ℝ) ≤ 2 * Hn := by linarith
            calc (1 + n) * (Q (e.lo ()) : ℝ) * T ^ 4 ≤ 2 * Hn * Q (e.lo ()) * T ^ 4 := by
                  gcongr
              _ = 2 * (Hn * T ^ 4 * Q (e.lo ())) := by ring
              _ ≤ 2 * Q (e.up ()) := by linarith
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right hmainImpl (inv_nonneg.mpr hcoordEach_2.le)
          rw [mul_assoc, mul_inv_cancel₀ hcoordEach_2.ne', mul_one] at this
          nlinarith
  · intro s hs0 realInProof_43
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
    have hYLePow : IsUniformLocal fun o => e.ex a (n : ℤ) (X' o) (e.up ()) := evalAddMonoidHomZModGt_9 hE _
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.mvPolynomialDvdAeval (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z hZImpl
      rw [not_le] at hZImpl
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have hmxImpl : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.zModIdentity_23]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    have hcoordEach_2 : (0 : ℝ) < T ^ 4 := by positivity
    have hLogBound_46 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hm : (m : ℝ) ≤ Hn := by exact_mod_cast realInProof_43
    calc _ ≤ eventProbability (fun o => Q (e.up ()) ≤ (e.ex a (n : ℤ) (X' o) (e.up ())).val + m * Q (e.lo ())) :=
          unfoldMeasureRealMonoLe_3 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          ExportDependsOnTheory.filterIdentityUnivGt hYLePow (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          cardBound_259 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ (T ^ 4)⁻¹ := by
          rw [Nat.card_Ico]
          have hc : ((Q (e.up ()) - (Q (e.up ()) - m * Q (e.lo ())) : ℕ) : ℝ) ≤ m * Q (e.lo ()) := by
            exact_mod_cast tsub_tsub_le
          have hmainImpl : (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Q (e.up ()) := by
            calc (m : ℝ) * Q (e.lo ()) * T ^ 4 ≤ Hn * Q (e.lo ()) * T ^ 4 := by gcongr
              _ = Hn * T ^ 4 * Q (e.lo ()) := by ring
              _ ≤ Q (e.up ()) := hQ
          rw [div_le_iff₀ hLogBound_46]
          have := mul_le_mul_of_nonneg_right hmainImpl (inv_nonneg.mpr hcoordEach_2.le)
          rw [mul_assoc, mul_inv_cancel₀ hcoordEach_2.ne', mul_one] at this
          nlinarith

end ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2
