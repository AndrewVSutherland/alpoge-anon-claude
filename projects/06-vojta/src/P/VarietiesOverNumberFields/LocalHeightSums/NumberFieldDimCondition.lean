import P.VarietiesOverNumberFields.LocalHeightSums.ExistsIsMaxOrderIndexSet
import P.VarietiesOverNumberFields.LocalHeightSums.NormLeBound
import P.VarietiesOverNumberFields.LocalHeightSums.SupportLeFinrank
import P.VarietiesOverNumberFields.PlacesAndVarieties.NormIdentityNormNonneg
import P.VarietiesOverNumberFields.PlacesAndVarieties.AdjoinInductionMem
import P.VarietiesOverNumberFields.PlacesAndVarieties.BasicOpenExistsBasicOpenLe
import P.VarietiesOverNumberFields.PlacesAndVarieties.SwapAbsurd
import P.VarietiesOverNumberFields.LocalHeightSums.LogCondition

noncomputable section
namespace Arithmetic.TowerBounds
open NumberField Module Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties

def NumberFieldPointCondition_9 {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) (D : V.Divisor)
    (f : Fin (q + 1) → V.K) (l : V.LocalHeight) (M N : ℕ+) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F) (i : Fin (q + 1)),
    P.pt ∈ (𝒜.U i).1 → P.pt ∉ D.supportIdentity_2 → (∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound M) →
      |l F P w + Real.log (w.norm (P.value (f i)))| ≤ Real.log (w.bound N)

def ModularGroupMaxCondition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s) (D : V.Divisor)
    (f : Fin (q + 1) → V.K) (l : V.LocalHeight) (M : ℕ+), D.IsWeilFunction l → (∀ i, D.EqnCondition_3 (𝒜.U i) (f i)) →
      ∃ N, ∀ N', NumberFieldPointCondition_9 𝒜 D f l M (N * N')

def NumberFieldDimCondition_7 (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s) (K D A : V.Divisor)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.CardNatAbsCondition g →
    K.RegAtEqnCondition (φ • Variety.dimInProof_4 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g K i (κ i)) →
    D.IsClosedPresheafCondition → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g D i (h i)) →
    A.AlgebraicIndependentDimCondition m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    P.pt ∉ K.supportIdentity_2 → P.pt ∉ D.supportIdentity_2 → P.pt ∉ A.supportIdentity_2 →
    Exceptional (G g) (P.value ∘ 𝒜.τ) ∨ Exceptional (e g j (finrank ℚ F)) (P.value ∘ 𝒜.τ) ∨
    ∀ (hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight) (S : Finset (Place k)) (N R : ℕ+), NumberFieldPointCondition_9 𝒜 K κ hXIdentity_3 (factorial (G g)) N →
      NumberFieldPointCondition_9 𝒜 D h logDiscr (factorial (G g)) N → NumberFieldPointCondition_9 𝒜 A a submoduleSubfield_3 (factorial (G g)) N →
      (∀ v ∈ S, v.norm ((R : ℕ) : k) ≠ 1) →
      hXIdentity_3.height P + logDiscr.height P ≤ logDiscr.heightOneSpectrumLog P S + 1 / (j + 1) * submoduleSubfield_3.height P +
        err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F +
          finrank ℚ k * (8 * Real.log (N : ℕ) + 2 * Real.log (R : ℕ))

theorem swapAbsurdPos : ModularGroupMaxCondition := fun k _ _ V q s 𝒜 D f l M hl hf => by
  obtain ⟨N, hN⟩ := ArithmeticCondition_9.normLeBound_2 normIdentityNormNonneg (swapAbsurd normIdentityNormNonneg
    (adjoinInductionMem normIdentityNormNonneg) basicOpenExistsBasicOpenLe) 𝒜 D l f hl hf M
  refine ⟨N, fun N' F _ _ _ P w i hU hD hb => (hN F P w i hU hD hb).trans ?_⟩
  have B := (normIdentityNormNonneg F).2.1 w
  have pos : 0 < w.bound N := one_pos.trans_le (B N N').1
  refine Real.log_le_log pos ?_
  rw [(B N N').2.1]
  exact le_mul_of_one_le_right pos.le (B N' N).1

theorem sumLeSubmoduleSubfield {α : Type} {b n submoduleZMod_8 mvPolynomialLam specInProof hXIdentity_3 logDiscr submoduleSubfield_3 : α → ℝ} {B C E ε : ℝ} (q : α → Prop)
    (isOpenMemTarget : ∀ l f : α → ℝ, f.support.Finite → (∀ w, |l w - f w| ≤ b w) → |∑ᶠ w, l w - ∑ᶠ w, f w| ≤ B)
    (hn : ∀ w, 0 ≤ n w) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) (addBound_20 : ∀ T : Finset α, (∀ w ∈ T, ¬ q w) → ∑ w ∈ T, n w ≤ C)
    (hK : submoduleZMod_8.support.Finite ∧ ∀ w, |hXIdentity_3 w - submoduleZMod_8 w| ≤ b w) (hD : mvPolynomialLam.support.Finite ∧ ∀ w, |logDiscr w - mvPolynomialLam w| ≤ b w)
    (hA : specInProof.support.Finite ∧ ∀ w, |submoduleSubfield_3 w - specInProof w| ≤ b w)
    (H : ∀ T : Finset α, ∑ᶠ w, submoduleZMod_8 w + ∑ᶠ w, mvPolynomialLam w ≤
      (∑ᶠ (w : α) (_ : w ∉ T), min (mvPolynomialLam w) (n w)) + ∑ w ∈ T, n w + ε * ∑ᶠ w, specInProof w + E) :
    ∑ᶠ w, hXIdentity_3 w + ∑ᶠ w, logDiscr w ≤ (∑ᶠ (w : α) (_ : q w), min (logDiscr w) (n w)) + ε * ∑ᶠ w, submoduleSubfield_3 w + E + (4 * B + C) := by
  classical
  have main := H (hD.1.toFinset.filter fun w => ¬ q w)
  have statement_eq_proof_type : (∑ᶠ (w : α) (_ : w ∉ hD.1.toFinset.filter fun w => ¬ q w), min (mvPolynomialLam w) (n w)) =
      ∑ᶠ (w : α) (_ : q w), min (mvPolynomialLam w) (n w) := finsum_congr fun w => by
    by_cases zero : mvPolynomialLam w = 0
    · simp [zero, min_eq_left (hn w)]
    · simp [zero]
  have count := isOpenMemTarget (fun w => ∑ᶠ _ : q w, min (logDiscr w) (n w)) (fun w => ∑ᶠ _ : q w, min (mvPolynomialLam w) (n w))
    (hD.1.subset fun w hw zero => hw (by simp [zero, min_eq_left (hn w)])) fun w => by
      by_cases hq : q w
      · simp only [hq, finsum_true]
        exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using hD.2 w)
      · simpa [hq] using (abs_nonneg _).trans (hD.2 w)
  have K := abs_le.1 (isOpenMemTarget _ _ hK.1 hK.2)
  have D := abs_le.1 (isOpenMemTarget _ _ hD.1 hD.2)
  have A := abs_le.1 (isOpenMemTarget _ _ hA.1 hA.2)
  have T := addBound_20 (hD.1.toFinset.filter fun w => ¬ q w) fun w hw => (Finset.mem_filter.1 hw).2
  have A' : ε * (∑ᶠ w, specInProof w - ∑ᶠ w, submoduleSubfield_3 w) ≤ B :=
    (mul_le_mul_of_nonneg_left (by linarith [A.1]) h₀).trans (mul_le_of_le_one_left (by linarith [A.1, A.2]) h₁)
  rw [statement_eq_proof_type] at main
  linarith [K.2, D.2, (abs_le.1 count).1]

theorem placeGtLog {F ι : Type} [Field F] [NumberField F] [Finite ι] (x : ι → F) (c : Place F → ι) :
    (fun w : Place F => -Real.log (w.norm (x (c w)))).support.Finite := by
  have one (y : F) : {w : Place F | Real.log (w.norm y) ≠ 0}.Finite := by
    by_cases zero : y = 0
    · refine Set.finite_empty.subset fun w hw => hw ?_
      rw [((normIdentityNormNonneg F).1 w y y).2.2.2.1.2 zero, Real.log_zero]
    · exact ((normIdentityNormNonneg F).2.2.1 y zero).1.subset fun w hw e => hw (by rw [e, Real.log_one])
  exact (Set.finite_iUnion fun i => one (x i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, neg_ne_zero.1 hw⟩

theorem maxNeOne {x : ℝ} (pos : 0 < x) (h : x < 1 ∨ x⁻¹ < 1) : max x x⁻¹ ≠ 1 := by
  rcases h with h | h
  · exact (lt_max_of_lt_right ((one_lt_inv₀ pos).2 h)).ne'
  · exact (lt_max_of_lt_left ((inv_lt_one₀ pos).1 h)).ne'

theorem boundNeOne {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] {w : Place F}
    {v : Place k} (above : w.LiesOver v) {R : ℕ+} (h : v.norm ((R : ℕ) : k) ≠ 1) : w.bound R ≠ 1 := by
  obtain ⟨-, inv, nonneg, zero, -⟩ := (normIdentityNormNonneg F).1 w ((R : ℕ) : F) 0
  refine maxNeOne (nonneg.lt_of_ne' fun e => Nat.cast_ne_zero.2 R.ne_zero (zero.1 e)) ?_
  refine (lt_or_gt_of_ne h).imp (fun lt => ?_) fun lt => ?_
  · simpa only [map_natCast] using (above _).2 lt
  · have small : v.norm ((R : ℕ) : k)⁻¹ < 1 := by
      rw [((normIdentityNormNonneg k).1 v _ 0).2.1]
      exact inv_lt_one_of_one_lt₀ lt
    simpa only [map_inv₀, map_natCast, inv] using (above _).2 small

theorem errInProof_3 {G : ℕ → ℕ} {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (powMemO : NumberFieldPointCondition G)
    (bound : NumberFieldDimCondition_8 e err) : NumberFieldDimCondition_7 G e err := by
  intro g j k _ _ V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F _ _ _ P all hAlgebraicClosureIdentity_3 valuationAeval_2 hRangeEmbedding
  refine (powMemO g k V q s 𝒜 size F P all).imp_right fun small => ?_
  refine (bound g j k V q s 𝒜 K D A φ κ h a m σ size h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ F P all).imp_right ?_
  intro H hXIdentity_3 logDiscr submoduleSubfield_3 S N R toAffinePoint_10 explicitBounds_10 iterateAttributeLe unit
  choose c hc using ArithmeticCondition_9.exists_isMaxOrderIndexSet 𝒜 P ⟨0, all 0⟩
  have close {E : V.Divisor} {f : Fin (q + 1) → V.K} {l : V.LocalHeight} (hl : NumberFieldPointCondition_9 𝒜 E f l (factorial (G g)) N)
      (off : P.pt ∉ E.supportIdentity_2) : (fun w : Place F => -Real.log (w.norm (P.value (f (c w))))).support.Finite ∧
        ∀ w, |l F P w - -Real.log (w.norm (P.value (f (c w))))| ≤ Real.log (w.bound N) :=
    ⟨placeGtLog (fun i => P.value (f i)) c, fun w => by
      rw [sub_neg_eq_add]
      exact hl F P w (c w) (all _) off (small w _ (hc w))⟩
  have main := sumLeSubmoduleSubfield (b := fun w : Place F => Real.log (w.bound N)) (n := fun w => w.logNorm)
    (C := 2 * finrank ℚ F * Real.log (R : ℕ)) (ε := 1 / (j + 1)) (fun w => ∀ v ∈ S, ¬ w.LiesOver v)
    (fun l f hf hl => (ArithmeticCondition_9.supportLeFinrank normIdentityNormNonneg N l f hf hl).2)
    (fun w => ((normIdentityNormNonneg F).2.1 w N N).2.2.1) (by positivity)
    (div_le_one_of_le₀ (by simp) (by positivity))
    (fun T hT => (Finset.sum_le_sum fun w hw => by
      obtain ⟨v, hvImpl, above⟩ : ∃ v ∈ S, w.LiesOver v :=
        by_contra fun no => hT w hw fun v hvImpl above => no ⟨v, hvImpl, above⟩
      exact ((normIdentityNormNonneg F).2.1 w R R).2.2.2 (boundNeOne above (unit v hvImpl))).trans
        (ArithmeticCondition_9.logLeFinrank_9 normIdentityNormNonneg R T))
    (close toAffinePoint_10 hAlgebraicClosureIdentity_3) (close explicitBounds_10 valuationAeval_2) (close iterateAttributeLe hRangeEmbedding) fun T => H c T hc
  have pos : (0 : ℝ) < finrank k F := Nat.cast_pos.2 finrank_pos
  have towerImpl : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    rw [← Nat.cast_mul, finrank_mul_finrank]
  unfold Variety.LocalHeight.height Variety.LocalHeight.heightOneSpectrumLog
  rw [← add_div, div_le_iff₀ pos]
  refine main.trans_eq ?_
  generalize err g j (finrank ℚ F) _ = E
  rw [towerImpl]
  field_simp
  ring

end Arithmetic.TowerBounds
