import P.PointedCurveHeights.MarkedCurveCells.TableLinear

open NumberField Module Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open Cone GenusImpl

private theorem sumsLog (sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition) {g n r r' : ℕ} {ε ε' B B' : ℝ}
    (h : MarkedHeightAt g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : MarkedHeightAt g n r' ε' B' := by
  intro F _ _ hF A χ S hA hχ hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (sumsImpl.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

private theorem sizeBound_2 {Q : System} {s s' : ℕ} (h : Q.CardNatAbsCondition s) (hs : s ≤ s') : Q.CardNatAbsCondition s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, Bounded s P → Bounded s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

private theorem bStrictBound {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem powBoundInProof_189 {G : ℕ → ℕ} (hG : ValuationCondition G) {b k : ℕ} (hk : k ≤ b + 2) : (b + 2) ^ k ≤ G b :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 b)

private theorem addLeMax {f : ℕ → ℕ} (hf : ∀ b, b < f b) (b k : ℕ) : b + k ≤ f^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := hf (f^[k] b)
    omega

private theorem powBoundInProof_6 {f : ℕ → ℕ} (hf : ∀ b, b < f b) {k k' : ℕ} (h : k ≤ k') (b : ℕ) :
    f^[k] b ≤ f^[k'] b :=
  Function.monotone_iterate_of_id_le (fun x => (hf x).le) h b

private theorem addLeJump {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 99 ≤ jump G b := by
  have h₁ := addLeMax (bStrictBound hG) b (G^[99] b)
  have h₂ := addLeMax (bStrictBound hG) b 99
  show b + 99 ≤ G^[G^[99] b] b
  omega

private theorem monotoneJump {G : ℕ → ℕ} (hG : ValuationCondition G) : Monotone (jump G) := by
  intro b b' h
  show G^[G^[99] b] b ≤ G^[G^[99] b'] b'
  exact ((hG.1.iterate _) h).trans (powBoundInProof_6 (bStrictBound hG) ((hG.1.iterate 99) h) b')

private theorem logLePow_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {g s : ℕ} (hg : g ≤ s) :
    G (jump G s) + jump G s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ jump (jump G) s := by
  have inc := bStrictBound hG
  have hJs := addLeJump hG s
  set J := jump G s with hJImpl
  set G₂ := G (G J) with hG₂
  have e₁ : 4 * g + 4 ≤ (J + 2) ^ 2 := by nlinarith
  have e₂ : (4 * g + 4) ^ 2 ≤ G J := (Nat.pow_le_pow_left e₁ 2).trans (by
    rw [← pow_mul]
    exact powBoundInProof_189 hG (by omega))
  have e₃ : (4 * g + 2) ^ 4 ≤ G J := by
    have : (4 * g + 2) ^ 4 ≤ ((J + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    refine this.trans ?_
    rw [← pow_mul]
    exact powBoundInProof_189 hG (by omega)
  have two : 2 ^ (4 * g + 4) ^ 2 ≤ G₂ := by
    set x := (4 * g + 4) ^ 2
    calc 2 ^ x ≤ (x + 2) ^ x := Nat.pow_le_pow_left (by omega) x
      _ ≤ G x := powBoundInProof_189 hG (by omega)
      _ ≤ G₂ := hG.1 e₂
  have fac : small g ≤ G₂ := by
    set y := (4 * g + 2) ^ 4
    calc small g = y.factorial := rfl
      _ ≤ y ^ y := Nat.factorial_le_pow y
      _ ≤ (y + 2) ^ y := Nat.pow_le_pow_left (by omega) y
      _ ≤ G y := powBoundInProof_189 hG (by omega)
      _ ≤ G₂ := hG.1 e₃
  have factorialBound : 3 * J + 1 ≤ G₂ := by
    have : (J + 2) ^ 2 ≤ G J := powBoundInProof_189 hG (by omega)
    have := inc (G J)
    nlinarith
  have one : G J ≤ G₂ := (inc _).le
  have three : G (jump G s) + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ G^[3] J := by
    have isIntegralLeNorm : G₂ * G₂ ≤ G G₂ := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_left (by omega) 2).trans (powBoundInProof_189 hG (by omega))
    have : J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ J * (3 * G₂) := Nat.mul_le_mul_left _ (by omega)
    calc G J + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ (3 * J + 1) * G₂ := by nlinarith
      _ ≤ G₂ * G₂ := Nat.mul_le_mul_right _ factorialBound
      _ ≤ G G₂ := isIntegralLeNorm
      _ = G^[3] J := rfl
  have four : G^[3] J ≤ jump G J := by
    show G^[3] J ≤ G^[G^[99] J] J
    have := addLeMax inc J 99
    exact powBoundInProof_6 inc (by omega) J
  have maximalIdealIdentity_2 : jump G J ≤ jump (jump G) s := by
    show (jump G)^[2] s ≤ (jump G)^[(jump G)^[99] s] s
    have hMvPolynomialEqK : ∀ b, b < jump G b := fun b => by have := addLeJump hG b; omega
    have := addLeMax hMvPolynomialEqK s 99
    exact powBoundInProof_6 hMvPolynomialEqK (by omega) s
  exact three.trans (four.trans maximalIdealIdentity_2)

theorem coreBGt_2 : ArithmeticGeneratorsCondition_25 := by
  intro coreInProof_3 existsMvPolynomialAeval_3 bGt formsImpl cellInProof_5 G hG height s g n pos hgn
  have hg : g ≤ s := le_of_add_le_left hgn
  have le : s ≤ jump G s := by have := addLeJump hG s; omega
  have h := cellInProof_5 g n (jump G s) (1 / ((jump G s : ℕ) + 1)) (G (jump G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := existsMvPolynomialAeval_3 G (jump G) ⟨hG, fun _ => le_rfl⟩ g n S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (sizeBound_2 size (monotoneJump hG hgn)) (bGt g n S Q co cell pos hQ)
      (formsImpl g n S Q co cell pos hQ)⟩
  refine sumsLog coreInProof_3.sumsImpl h le (by gcongr) ?_
  exact_mod_cast logLePow_2 hG hg

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
