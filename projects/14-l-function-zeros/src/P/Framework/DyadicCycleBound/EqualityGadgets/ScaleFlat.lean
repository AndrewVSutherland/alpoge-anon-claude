module

public import P.Framework.DyadicCycleBound.EqualityGadgets.DPort
public import P.Framework.DyadicCycleBound.EqualityGadgets.SideRow
public import P.Framework.DyadicCycleBound.EqualityGadgets.NormLeSingle
import P.Framework.DyadicCycleBound.EqualityGadgets.OptionEquivLeftEqAeval
import P.Framework.DyadicCycleBound.EqualityGadgets.SomeCardFilterValLt
import P.Framework.DyadicCycleBound.EqualityGadgets.PairFilterLogUpdateCommData

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def SubmoduleLabCondition {l} (𝓜 : IntermediateFieldBaseSubmoduleSum l) (P : FrameFrameNormData) (k σ₁ a I n : ℕ) {submoduleInProof_23 : Type} [Fintype submoduleInProof_23]
    (f : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3) : Prop :=
  ∃ (R X Λ C submoduleInProof_49 : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C)
    (_ : Fintype submoduleInProof_49)
    (st : X → Λ → (R → F) → Option (Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)))
    (op : X → C → (R → F) → (Λ → submoduleInProof_6 l) → submoduleInProof_3)
    (lab : R → Option (ℕ × Bool)) (V : (R → F) → (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3), DepSubmoduleSubgroupEquivDepData P k f lab V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card submoduleInProof_49 ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, DecCardCondition (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, DecCardCondition (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.IsShiftedBaseInstance Λ (op v c κ)) ∧
    (∀ κ, ValuationCondition σ₁ lab κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : submoduleInProof_49 → submoduleInProof_6 l,
      adjoinEqTop (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → submoduleInProof_6 l, adjoinEqTop (∀ i, IsSaturatedImpl (Sum.elim x fun t => y t.1) (st v i κ) (w i)) *
        ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld : ℕ) : Prop :=
  ∀ (vanishingIdealMvPolynomial V : Val) (D i₀ l s I : ℕ) (p : AddMonoidAlgebraData), 0 < D → vanishingIdealMvPolynomial.Le V → vanishingIdealMvPolynomial.SubringLamCondition D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I →
      vanishingIdealMvPolynomial.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @RowSideCondition V D j p l s ∧ @SubmoduleCondition_16 V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : IntermediateFieldBaseSubmoduleSum l, card 𝓜.intermediateFieldInProof_6 ≤ card (@MatrixOverCondition vanishingIdealMvPolynomial) + a * I ∧ (∀ k, card (𝓜.NumberFieldFinrankCondition_4 k) ≤ vanishingIdealMvPolynomial.a + a) ∧
      (∀ k, @submoduleBinaryPolynomial V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : zMod T' × zMod l ≃+ zMod T) (Pl : Type) [Fintype Pl] (P : FrameFrameNormData),
        1 ≤ y →
        card Pl ≤ y → n = (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T' → (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.frameInProof.D → P.i₀ = i₀ → P.frameInProof.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.frameInProof.s ≤ P.h →
        p.SignIdentityWittVectorCondition P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (zMod T → Pl → F) → submoduleInProof_3, @subalgebraInProof_7 vanishingIdealMvPolynomial _ _ y f → SubmoduleLabCondition 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × zMod T' → submoduleInProof_6 l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma lab_9 {p : FrameFrameNormData} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → submoduleInProof_3}
    {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → submoduleInProof_3} (H : DepSubmoduleSubgroupEquivDepData p k f lab V)
    (he : ∀ κ x, CoeffSupportCondition 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.frameInProof.Flat p.i₀ (p.i₀ + (k + k')) p.h) : DepSubmoduleSubgroupEquivDepData p (k + k') f lab V := by
  induction k' with
  | zero => exact H
  | succ k' ih =>
    exact (ih (hF.intermediateFieldGt le_rfl (by omega) (by omega))).sumSmallGt (hF.intermediateFieldGt le_rfl (by omega) (by omega))
      fun κ x => (he κ x).mono le_rfl (by omega)

private lemma valDual {l D₀ finsuppAntidiagIffDegree z k k' km σ₁ valInProof_36 nR N K oneLeMulOfOneLeOfOneLe s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : IntermediateFieldBaseSubmoduleSum l}
    {vanishingIdealMvPolynomial : Val}
    {h : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial} {submoduleInProof_23 D : Type} [Fintype submoduleInProof_23] [Fintype D] {Γ : RealDepData (Fin z) z} {P : FrameFrameNormData}
    {p : AddMonoidAlgebraData}
    {f : (submoduleInProof_23 → submoduleInProof_6 l) → submoduleInProof_3}
    (H : submoduleInProof_10 ⟨relativeInequalityAtMono h D₀ finsuppAntidiagIffDegree, submoduleInProof_23, z, Γ, P, p, k, km, σ₁, valInProof_36, f⟩ 0 D nR N K oneLeMulOfOneLeOfOneLe s (B / 2 ^ I)
      ((B' / 2 ^ I) ^ 2))
    (hF : P.frameInProof.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n)
    (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I))
    (h5 : N + 4 * B' ≤ a * I * n)
    (h6Impl : 2 * B' ≤ a * n) : SubmoduleLabCondition 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, hX, -, ⟨R, Λ, _, _, cl, m, lab, V, hR, argInProof_14,
    ⟨C, _, st, op, hΛ, hC, hst, hopImpl, isIntegralInProof_181, hN, huqImpl, hV⟩, hm, -, hΨ⟩, flatInProof_19⟩ := H
  have heightLeFinrank : Γ.logHeightLeFinrank_2 0 = Γ.S + 1 := by simp [RealDepData.logHeightLeFinrank_2]
  rw [heightLeFinrank] at hΛ hC
  rw [le_div_iff₀ (by positivity)] at hX
  have hX2 : 2 ^ I * card X ≤ B := by exact_mod_cast (by linarith : (2 ^ I * card X : ℝ) ≤ B)
  have hs0 : Γ.logHeightLeFinrank_2 0 ≤ 2 ^ (a * I) := by omega
  have hz2 : z ^ 2 ≤ 2 ^ (a * I) := by omega
  have he : ∀ κ x, CoeffSupportCondition 0 (P.i₀ + k) (V κ x) := fun κ x => by
    rw [hV]
    exact CoeffSupportCondition.mprInProof fun a _ => (CoeffSupportCondition.inlMemInr fun v _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul
      (CoeffSupportCondition.inlMemInr fun j _ => (show RelativeInequalityAtCondition_3 𝓜 D₀ finsuppAntidiagIffDegree _ _ _ from isIntegralInProof_181 v j κ).2.1 _)).mul (SignTypeExactsCondition.adjoinEqTop _).epImpl
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance,
      inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => LatticeIndexCardCarrierCoordinate.submoduleInProof_242 π (m · · κ) (st · · κ) v i,
    fun v c κ => LatticeIndexCardCarrierCoordinate.submoduleInProof_274 π cl (m · · κ) (op · · κ) v c, lab, V, lab_9 argInProof_14 he k' hF,
    hR.trans h1,
    by simpa using (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hX2))).trans h2, hX2.trans h3,
    by simp; omega, by simp; omega, ?_, ?_, ?_, ?_, fun κ o => LatticeIndexCardCarrierCoordinate.submoduleEqInl _ _ _ (huqImpl κ o),
    fun κ t => LatticeIndexCardCarrierCoordinate.submoduleNeInr _ _ _ t, fun κ x => (hV κ x).trans (LatticeIndexCardCarrierCoordinate.valueImpl ..)⟩
  · rintro v (i | i)
    exacts [((hst v i).map fun o => o.map (·.map Sum.inl)).powLePowIffRightOneLtTwo hs0 hs0,
      ((hm i.1 _).map (LatticeIndexCardCarrierCoordinate.submoduleInProof_250 π submoduleInProof_23 v i)).powLePowIffRightOneLtTwo hz2 hs0]
  · rintro v (j | i)
    exacts [((hopImpl v j).map fun g (w : Λ ⊕ D × Bool × Fin z → submoduleInProof_6 l) => g (w ∘ Sum.inl)).powLePowIffRightOneLtTwo hs0 hs0,
        ((hm i.1 _).map (LatticeIndexCardCarrierCoordinate.submoduleInProof_278 cl (submoduleInProof_6 l) i)).powLePowIffRightOneLtTwo hz2 hs0]
  · rintro v (j | i) κ
    exacts [(RelativeInequalityAtCondition_3.supportEqAlgebraMap (show RelativeInequalityAtCondition_3 𝓜 D₀ finsuppAntidiagIffDegree _ _ _ from isIntegralInProof_181 v j κ)
      fun i => some (Sum.inl i : Λ ⊕ D × Bool × Fin z)).1, by
      show LatticeIndexCardCarrierCoordinate.submoduleInProof_278 cl (submoduleInProof_6 l) i _ = 1 ∨ 𝓜.IsShiftedBaseInstance _ (LatticeIndexCardCarrierCoordinate.submoduleInProof_278 cl (submoduleInProof_6 l) i _)
      unfold LatticeIndexCardCarrierCoordinate.submoduleInProof_278; split_ifs
      exacts [(RelativeInequalityAtCondition_3.eq (D := 0) (finsuppAntidiagIffDegree := 0) (i := 0) h _ _).1, .inl rfl]]
  · intro κ hκ
    have hl := sumLeB_4 (hΨ κ hκ) flatInProof_19
    have c1 := LatticeIndexCardCarrierCoordinate.finsuppLeCard (z := z) π cl (m · · κ) (st · · κ) (op · · κ)
    have c2 := LatticeIndexCardCarrierCoordinate.submoduleGt_26 (z := z) π (m · · κ) (st · · κ)
    rw [depIdentity_3, depIdentity_3] at c1
    rw [depIdentity_3] at c2
    refine ⟨(c1.trans (Nat.add_le_add (hN κ hκ) (Nat.mul_le_mul_left 4
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hl)))).trans h5, ?_⟩
    convert (Nat.mul_le_mul_left (2 ^ I) c2).trans
      (by rw [mul_left_comm]; omega : 2 ^ I * (2 * ∑ k, ∑ o, m k o κ) ≤ a * n)

private lemma measurableSetLeVolume {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ}
    (hD : 4 ≤ card D)
    (h : InjInjectivePadicValNatData hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a)
    (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} {vanishingIdealMvPolynomial : Val} (hM : RelativeInequalityAtSubmodule 𝓜 vanishingIdealMvPolynomial) {p : AddMonoidAlgebraData} {P : FrameFrameNormData}
    (hV : vanishingIdealMvPolynomial.SubringLamCondition P.frameInProof.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : vanishingIdealMvPolynomial.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (relativeInequalityAtMono hM P.frameInProof.D (2 * s)) p j)
    {T' T y n σ₁ : ℕ}
    (ε : zMod T' × zMod l ≃+ zMod T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ T') (hT : (vanishingIdealMvPolynomial.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T')
    (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.frameInProof.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.frameInProof.s ≤ P.h)
    (hp : p.SignIdentityWittVectorCondition P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (zMod T → Pl → F) → submoduleInProof_3}
    (hφ : @subalgebraInProof_7 vanishingIdealMvPolynomial _ _ y φ) :
    SubmoduleLabCondition 𝓜 P ((e + 1) * I) σ₁ a I n
      fun x : Pl × zMod T' → submoduleInProof_6 l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  have S := sqrtBound (d := card D) hI a1
  generalize 2 ^ ((c + 3) * I) = z at S
  haveI : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hY⟩ := logBound (α := vanishingIdealMvPolynomial.a + 3) a3 (by omega) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have f1 : c * I * B * z ≤ 2 ^ (a * I) * n := by rw [hB]; linarith [Nat.mul_le_mul_right n S.index]
  have f2 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.cells]
  have f3Impl : c * 2 ^ I * (z * σ₁) ≤ B := by
    rw [hB]; linarith [Nat.mul_le_mul_right σ₁ S.inlInProof_11, Nat.mul_le_mul_right (2 * n) hD]
  have f4 : card D * (B * z) ≤ 2 ^ (a * I) * n := by
    rw [hB]; linarith [Nat.mul_le_mul_right n S.tags]
  have ha2Impl : (5 * c + 1) * B ≤ a * n := by rw [hB]; linarith [Nat.mul_le_mul_right n a2]
  obtain ⟨Γ, hΓ, H⟩ := h I (existsSubalgebraSingle hM P.frameInProof.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _)
    _ _ _ _ _ _
    ⟨rfl, hF, hc, hp⟩ hg (show 0 + e * I ≤ (e + 1) * I by rw [Nat.succ_mul]; omega) (S.load _ hα) hY
    ((zero_add _).trans_le f1) f2 f3Impl (elimInr_14 hM (by omega) (hα.trans S.arity) hV hD ε hy hP hφ
      (by rw [hB, hn]))
  rw [← Nat.cast_mul] at H
  have key : B + c * I * B + 4 * (c * B) ≤ (5 * c + 1) * B * I := by
    obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
    linarith [Nat.zero_le (c * I' * B), Nat.zero_le (I' * B)]
  rw [show (e + 1) * I = 0 + e * I + I by ring] at hF ⊢
  exact valDual (h := hM) (z := z) (k' := I) (B' := c * B) H hF ((zero_add _).trans_le f1) f4
    (by linarith [Nat.zero_le (c * B)])
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hΓ _) _) _).trans S.last)
    (key.trans (by linarith [Nat.mul_le_mul_right I ha2Impl])) (by linarith [Nat.zero_le (c * B)])

theorem sMemEval (hR : EquivPermCondition_3) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G]
    (fl : G → Equiv.Perm (zMod k)) (β ld : ℕ),
    0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, hk⟩ := hR C
  refine ⟨n, k₀, fun k hk₀ G _ fl β ld hG hPolynomialDvdG hβ hLdNonneg => ?_⟩
  obtain ⟨D, _, c, f, e, hD, hS⟩ := hk k hk₀ G fl β ld hG hPolynomialDvdG hβ hLdNonneg
  refine ⟨(c + 3) * (2 * c + 2 * card D + 20) + (5 * c + 1) * (card D * 2) + (c + f) +
      (e + 1) * (16 + 3 * card (zMod k) ^ 2) +
      (16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (zMod k)))),
    e + 1, Nat.one_le_iff_ne_zero.2 (by positivity), by omega, ?_⟩
  intro vanishingIdealMvPolynomial V D₀ i₀ l s I p hFactorialIdentity hle hFilterIdentity hs hI hα hg
  obtain ⟨𝓜, hM, h1, h2, h3, h4⟩ := existsCardIntermediateField fl β ld hFactorialIdentity hle hs hg
  refine ⟨𝓜, h1.trans (Nat.add_le_add_left ?_ _), fun k => (h2 k).trans (by omega), h3, ?_⟩
  · rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (by omega)
  intro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ polynomialInProof_117 hi hF hc hp φ hφ
  subst hi
  exact measurableSetLeVolume hD hS (by omega) (by omega) (by omega) hM
    (fun t => ⟨(hFilterIdentity t).1, (hFilterIdentity t).2.1, fun v => ((hFilterIdentity t).2.2 v).trans (by exact_mod_cast polynomialInProof_117)⟩)
    hs hI hα
    (h4 _ polynomialInProof_117) ε hy hP hn hT hσ hF hc hp hφ

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
