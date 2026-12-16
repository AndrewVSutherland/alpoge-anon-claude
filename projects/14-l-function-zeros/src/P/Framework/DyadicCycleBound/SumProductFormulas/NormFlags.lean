module

public import P.Framework.DyadicCycleBound.SumProductFormulas.CutOutInWeight
import P.Framework.DyadicCycleBound.SumProductFormulas.Submodule3
import P.Framework.DyadicCycleBound.SumProductFormulas.InlEqSum

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (frameInProof : Frame) (h i : ℕ) : ℝ := 2 * (2 * (frameInProof.D * h) + 1) ^ i

section
variable {Z T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Z] [Fintype T]
structure EncArrTopEncData (D i c : ℕ) (n : ℝ) (L : hExpIdentityIdentity → EquivPermCondition_4 → Z → T → T → submoduleInProof_3) : Prop where
  epImpl : ∀ xl ofRealMulVec z tendstoGtCoeff tr, CoeffSupportCondition 0 i (L xl ofRealMulVec z tendstoGtCoeff tr)
  norm : ∀ xl ofRealMulVec, ∑ z, ∑ tendstoGtCoeff, ∑ tr, idealEqLog D (L xl ofRealMulVec z tendstoGtCoeff tr) ≤ 2 ^ c
  left : idealMvPowerSeries_6 n fun (p : hExpIdentityIdentity × T) (q : EquivPermCondition_4 × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : idealMvPowerSeries_6 n fun (p : hExpIdentityIdentity × Z × T) (q : EquivPermCondition_4 × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def submoduleInProof_485 (L : hExpIdentityIdentity → EquivPermCondition_4 → Z → T → T → submoduleInProof_3) (Φ : Z → T → T → submoduleInProof_3) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) : submoduleInProof_3 :=
  ∑ z, ∑ tendstoGtCoeff, ∑ tr, L xl ofRealMulVec z tendstoGtCoeff tr * Φ z tendstoGtCoeff tr
end

def CondSuccCondition {hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype EquivPermCondition_4] (s h k : ℕ) (r : ℝ) (A B : hExpIdentityIdentity → EquivPermCondition_4 → ℚ) : Prop :=
  ∃ TrdegOverCondition : Matrix hExpIdentityIdentity EquivPermCondition_4 ℚ, (TrdegOverCondition.rank : ℝ) ≤ r ∧ (∀ x y, |TrdegOverCondition x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, CoreCondition (2 * k / 2 ^ s) (A x y) (B x y + TrdegOverCondition x y)

namespace CondSuccCondition
variable {hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype EquivPermCondition_4] {s h k k' : ℕ} {r r' : ℝ} {A B C : hExpIdentityIdentity → EquivPermCondition_4 → ℚ}
lemma mono (H : CondSuccCondition s h k r A B) (e : r ≤ r') : CondSuccCondition s h k r' A B := by
  obtain ⟨TrdegOverCondition, h1, h2, h3⟩ := H
  exact ⟨TrdegOverCondition, h1.trans e, h2, h3⟩
lemma matrixZeroApply (hr : 0 ≤ r) (H : ∀ x y, CoreCondition (2 * k / 2 ^ s) (A x y) (B x y)) : CondSuccCondition s h k r A B :=
    by
  exact ⟨0, by simpa using hr, fun _ _ => by rw [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma of_eqImpl (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : CondSuccCondition s h k r A B := by
  exact matrixZeroApply hr fun x y => by rw [H]; exact CoreCondition.reflImpl (by positivity) _
lemma congr {A' B' : hExpIdentityIdentity → EquivPermCondition_4 → ℚ} (H : CondSuccCondition s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B'
    x y = B x y) :
    CondSuccCondition s h k r A' B' := by
  obtain ⟨TrdegOverCondition, h1, h2, h3⟩ := H
  exact ⟨TrdegOverCondition, h1, h2, fun x y => by rw [e, e']; exact h3 x y⟩
lemma trans (H : CondSuccCondition s h k r A B) (H' : CondSuccCondition s h k' r' B C) : CondSuccCondition s h (k + k') (r + r') A C := by
  obtain ⟨D1, r1, b1Impl, c1⟩ := H
  obtain ⟨D2, r2, b2Impl, c2⟩ := H'
  refine ⟨D1 + D2, ?_, fun x y => ?_, fun x y => ?_⟩
  · exact (Nat.cast_le.2 (rankBound_5 D1 D2)).trans (by push_cast; exact add_le_add r1 r2)
  · rw [Matrix.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := b1Impl x y
    have := b2Impl x y
    push_cast
    linarith
  · convert (c1 x y).trans ((c2 x y).elimSumSumType (D1 x y)) using 1
    all_goals first | (rw [Matrix.add_apply]; ring) | (push_cast; ring)
end CondSuccCondition

lemma Frame.frameBound (frameInProof : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : frameInProof.ρ h i ≤ frameInProof.ρ h j := by
  unfold Frame.ρ
  gcongr
  exact le_add_of_nonneg_left (by positivity)

section
variable {Z T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : hExpIdentityIdentity → EquivPermCondition_4 → Z → T
    → T → submoduleInProof_3}
  {Φ : Z → T → T → submoduleInProof_3}
lemma EncArrTopEncData.mono (H : EncArrTopEncData D i c n L) (e : i ≤ i') (e' : c ≤ c') : EncArrTopEncData D i' c' n L := by
  exact ⟨fun _ _ _ _ _ => (H.epImpl _ _ _ _ _).mono le_rfl e,
    fun xl ofRealMulVec => (H.norm xl ofRealMulVec).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma EncArrTopEncData.valueNonneg_3 (H : EncArrTopEncData D i c n L) : 0 ≤ n := by
  exact H.left.valueNonneg_3
private lemma EncArrTopEncData.finrankNonneg (H : EncArrTopEncData D i c n L) (frameInProof : Frame) (h j k : ℕ) :
    0 ≤ k * frameInProof.ρ h j * n * card T / 2 ^ frameInProof.Δ := by
  have := H.valueNonneg_3
  unfold Frame.ρ
  positivity
lemma EncArrTopEncData.submoduleInProof_477 (H : EncArrTopEncData D i c n L) (e : i ≤ i') (he : ∀ z a b, CoeffSupportCondition 0 i' (Φ z a b)) (xl ofRealMulVec) :
    CoeffSupportCondition 0 i' (submoduleInProof_485 L Φ xl ofRealMulVec) := by
  unfold submoduleInProof_485
  exact CoeffSupportCondition.mprInProof fun z _ => CoeffSupportCondition.mprInProof fun a _ => CoeffSupportCondition.mprInProof fun b _ => ((H.epImpl _ _ _ _ _).mono le_rfl e).mul
      (he z a b)
lemma EncArrTopEncData.submoduleLePow_14 (H : EncArrTopEncData D i c n L) (hn : ∀ z a b, idealEqLog D (Φ z a b) ≤ 2 ^ m) (xl ofRealMulVec) :
    idealEqLog D (submoduleInProof_485 L Φ xl ofRealMulVec) ≤ 2 ^ (c + m) := by
  unfold submoduleInProof_485
  refine ((sumBound_2 _ _).trans (sum_le_sum fun z _ => (sumBound_2 _ _).trans
    (sum_le_sum fun a _ => sumBound_2 _ _))).trans ?_
  have := sumLePow_7 (D := D) (L := fun a : Z × T × T => L xl ofRealMulVec a.1 a.2.1 a.2.2)
    (M := fun a (_ : Unit) => Φ a.1 a.2.1 a.2.2)
    (by simpa only [Fintype.sum_prod_type] using H.norm xl ofRealMulVec) fun a => by simpa using hn _ _ _
  simpa [Fintype.sum_prod_type] using this
private lemma submoduleEqSum_4 {Y : Type} [Fintype Y] (M G : Z → T → T → Y → submoduleInProof_3) (xl ofRealMulVec) :
    submoduleInProof_485 L (fun z a b => ∑ y, M z a b y * G z a b y) xl ofRealMulVec = ∑ q : (Z × T × T) × Y,
      L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 :=
          by
  simp only [submoduleInProof_485, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma EncArrTopEncData.normIdentity_13 {Y : Type} [Fintype Y] (H : EncArrTopEncData D i c n L) {M : Z → T → T → Y → submoduleInProof_3}
    (hn : ∀ z a b, ∑ y, idealEqLog D (M z a b y) ≤ 2 ^ m) (xl ofRealMulVec) : ∑ q : (Z × T × T) × Y,
      idealEqLog D (L xl ofRealMulVec q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact sumLePow_7 (L := fun a : Z × T × T => L xl ofRealMulVec a.1 a.2.1 a.2.2)
    (M := fun a y => M a.1 a.2.1 a.2.2 y) (by simpa only [Fintype.sum_prod_type] using H.norm xl ofRealMulVec)
    fun a => hn _ _ _
private lemma EncArrTopEncData.submoduleInProof_484 {n' : ℝ} (H : EncArrTopEncData D i c n L) (hl : idealMvPowerSeries_6 n' fun a (q : Z × T) => Φ q.1 a q.2)
    :
    idealMvPowerSeries_6 (n * n') (submoduleInProof_485 L Φ) := by
  refine ((H.left.mul (hl.comp Prod.snd Prod.snd)).mprInProof).congr fun x y => ?_
  simp only [submoduleInProof_485, Fintype.sum_prod_type]
  exact sum_comm
private lemma EncArrTopEncData.submoduleInProof_470 {n' : ℝ} (H : EncArrTopEncData D i c n L) (hr : idealMvPowerSeries_6 n' fun (q : Z × T) b => Φ q.1 q.2
    b) :
    idealMvPowerSeries_6 (n * n') (submoduleInProof_485 L Φ) := by
  refine ((H.right.mul (hr.comp Prod.snd Prod.snd)).mprInProof).congr fun x y => ?_
  simp only [submoduleInProof_485, Fintype.sum_prod_type]
private lemma EncArrTopEncData.matrixLePow_4 [Fintype hExpIdentityIdentity] [Fintype EquivPermCondition_4] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : EncArrTopEncData D i c n L) (hD
    : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, CoeffSupportCondition 0 i (Φ z a b)) (hn : ∀ z a b, idealEqLog D (Φ z a b) ≤ 2 ^ m) (hc : c +
        m ≤ h)
    (hw : idealMvPowerSeries_6 n' (submoduleInProof_485 L Φ)) :
    ((Matrix.of fun x y => comapBoundZeroLeOneLe H i (submoduleInProof_485 L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |comapBoundZeroLeOneLe H i (submoduleInProof_485 L Φ x y)| ≤ 2 ^ h := by
  have epImpl := fun x y => hL.submoduleInProof_477 le_rfl he x y
  have nb : ∀ x y, idealEqLog D (submoduleInProof_485 L Φ x y) ≤ 2 ^ h := fun x y =>
    (hL.submoduleLePow_14 hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => by exact_mod_cast (subPosCoeffSumLe hi (epImpl x y)).trans (nb x y)⟩
  have := matrixLePow_11 (RangeSubmoduleCondition H i) _ hw epImpl fun x y e he => finBound hD (nb x y) he
  push_cast at this
  exact this
end

section
variable {Z Z' T T' A hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D
    i c m : ℕ}
  {n : ℝ} {L : hExpIdentityIdentity → EquivPermCondition_4 → Z' → T' × T → T' × T → submoduleInProof_3} {M : Z' → T' → T' → A → submoduleInProof_3}
private def submoduleInProof_391 (L : hExpIdentityIdentity → EquivPermCondition_4 → Z' → T' × T → T' × T → submoduleInProof_3) (M : Z' → T' → T' → A → submoduleInProof_3)
    (r : Z' → T' → T' → A → Z) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) (z : Z) (a b : T) : submoduleInProof_3 :=
  submoduleInProof_270 (fun q : (Z' × T' × T') × A => L xl ofRealMulVec q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1
      q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma submoduleIdentity_133 (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → submoduleInProof_3) (xl ofRealMulVec) :
    submoduleInProof_485 L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl ofRealMulVec = submoduleInProof_485 (submoduleInProof_391 L M
        r) Φ xl ofRealMulVec := by
  refine (submoduleEqSum_4 (L := L) (fun z a b y => M z a.1 b.1 y) (fun z a b y => Φ (r z a.1 b.1 y) a.2
      b.2)
    xl ofRealMulVec).trans ?_
  rw [sumIdentity_112]
  conv_rhs => rw [submoduleInProof_485, sumIdentity_163]
  simp only [submoduleInProof_391, submoduleEqSum]

private lemma EncArrTopEncData.comapAlgebraMap (H : EncArrTopEncData D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, CoeffSupportCondition 0 i (M z a
    b y))
    (hn : ∀ z a b, ∑ y, idealEqLog D (M z a b y) ≤ 2 ^ m) : EncArrTopEncData D i (c + m) (card T' * n) (submoduleInProof_391 L M r) :=
        by
  refine ⟨fun xl ofRealMulVec z a b => submoduleInProof_267 (fun q => (H.epImpl _ _ _ _ _).mul (he _ _ _ _)) _ _, fun xl ofRealMulVec =>
      ?_, ?_, ?_⟩
  · unfold submoduleInProof_391
    rw [sumIdentity_163]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => submoduleLeSum_2 _ _).trans ?_
    have := H.normIdentity_13 (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl ofRealMulVec
    rw [sumIdentity_112] at this
    exact this
  · refine (idealMvPowerSeries_6.algebraMapIff fun t : T' => ((H.left.comp (fun x : hExpIdentityIdentity × T => (x.1, (t, x.2)))
      fun y : (EquivPermCondition_4 × Z × T) × (Z' × T' × A) => (y.1.1, y.2.1, (y.2.2.1, y.1.2.2))).zXCondition
      fun y => M y.2.1 t y.2.2.1 y.2.2.2 * adjoinEqTop (y.1.2.1 = r y.2.1 t y.2.2.1
          y.2.2.2)).xEqInr).congr
      fun x y => ?_
    simp only [submoduleInProof_391, submoduleInProof_270, Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  · refine (idealMvPowerSeries_6.algebraMapIff fun t : T' => ((H.right.swap.comp (fun y : EquivPermCondition_4 × T => (y.1, (t, y.2)))
      fun x : (hExpIdentityIdentity × Z × T) × (Z' × T' × A) => (x.1.1, x.2.1, (x.2.2.1, x.1.2.2))).zXCondition
      fun x => M x.2.1 x.2.2.1 t x.2.2.2 * adjoinEqTop (x.1.2.1 = r x.2.1 x.2.2.1 t
          x.2.2.2)).xEqInr.swap).congr
      fun x y => ?_
    simp only [submoduleInProof_391, submoduleInProof_270, Fintype.sum_prod_type]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end

def SubmoduleSpanCondition_3 (frameInProof : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → submoduleInProof_3) :
    Prop :=
  ∀ (hExpIdentityIdentity EquivPermCondition_4 : Type) [Fintype hExpIdentityIdentity] [Fintype EquivPermCondition_4] (n : ℝ) (L : hExpIdentityIdentity → EquivPermCondition_4 → Z → T → T → submoduleInProof_3), EncArrTopEncData frameInProof.D i c n L
      →
    CondSuccCondition frameInProof.s h k (k * frameInProof.ρ h (i + k) * n * card T / 2 ^ frameInProof.Δ)
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (submoduleInProof_485 L Φ xl ofRealMulVec)) fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + k) (submoduleInProof_485 L Φ' xl ofRealMulVec)

namespace SubmoduleSpanCondition_3
variable {frameInProof : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T]
    [Fintype T']
  {Φ Φ' hGt_14 : Z → T → T → submoduleInProof_3}
lemma reflImpl (Φ : Z → T → T → submoduleInProof_3) : SubmoduleSpanCondition_3 frameInProof h i 0 c Φ Φ := by
  intro _ _ _ _ _ _ _
  exact CondSuccCondition.of_eqImpl (by simp) fun _ _ => rfl
lemma mono (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (e : c' ≤ c) : SubmoduleSpanCondition_3 frameInProof h i k c' Φ Φ' := by
  intro _ _ _ _ n L hL
  exact H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ toAffinePoint_50} (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, toAffinePoint_50 z a b
    = Φ' z a b) :
    SubmoduleSpanCondition_3 frameInProof h i k c Ψ toAffinePoint_50 := by
  rwa [funext₃ e, funext₃ e']
lemma trans (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (H' : SubmoduleSpanCondition_3 frameInProof h (i + k) k' c Φ' hGt_14) : SubmoduleSpanCondition_3 frameInProof h i (k + k') c Φ hGt_14
    := by
  intro hExpIdentityIdentity EquivPermCondition_4 _ _ n L hL
  have h1 := H hExpIdentityIdentity EquivPermCondition_4 n L hL
  have h2 := H' hExpIdentityIdentity EquivPermCondition_4 n L (hL.mono (Nat.le_add_right _ _) le_rfl)
  rw [← add_assoc]
  refine (h1.trans h2).mono ?_
  have := hL.valueNonneg_3
  have := frameInProof.frameBound h (Nat.le_add_right (i + k) k')
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
lemma sumSmallGt {h'} (hF : frameInProof.Flat i (i + k) h') (he : ∀ z a b, CoeffSupportCondition 0 i (Φ z a b)) : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ :=
    by
  intro _ _ _ _ n L hL
  exact CondSuccCondition.of_eqImpl (hL.finrankNonneg frameInProof h _ k) fun x y => (frameIdentity_2 hF (hL.submoduleInProof_477 le_rfl he x
      y)).symm
lemma aevalEqEval {m h'} (hF : frameInProof.Flat i (i + 1) h') (hE : ∀ z a b, MatrixFinsuppCondition i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, CoeffSupportCondition 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, idealEqLog frameInProof.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m
        + frameInProof.s ≤ h') :
    SubmoduleSpanCondition_3 frameInProof h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  refine CondSuccCondition.matrixZeroApply (hL.finrankNonneg frameInProof h _ 1) fun x y => ?_
  have e : MatrixFinsuppCondition i (submoduleInProof_485 L Φ' x y) (submoduleInProof_485 L Φ x y) := by
    unfold submoduleInProof_485
    exact MatrixFinsuppCondition.mprInProof fun z _ => MatrixFinsuppCondition.mprInProof fun a _ => MatrixFinsuppCondition.mprInProof fun b _ => (MatrixFinsuppCondition.reflImpl _).mul (hE z a b)
  have := e.comapBoundZeroLeOneLe (H := frameInProof.H) 1
  rw [one_mul, one_mul] at this
  rw [← this]
  refine (trunc (s := frameInProof.s) (hL.submoduleInProof_477 (Nat.le_succ i) he x y) (hL.submoduleLePow_14 hn x y) ?_).mono ?_
  · rw [hF.2.2 i le_rfl (Nat.lt_succ_self i)]; omega
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    norm_num
lemma powerSeriesExpand {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : AddMonoidAlgebraData} (hF : frameInProof.Flat i (i + 1)
    h')
    (L : Z → T → T → Y → submoduleInProof_3) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → addMonoidAlgebra → submoduleInProof_3)
    (hL : ∀ z a b y, CoeffSupportCondition 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, idealEqLog frameInProof.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, ConstVarSaturationData frameInProof.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + frameInProof.s ≤ h') (hp : p.SignIdentityWittVectorCondition h' u σ) :
    SubmoduleSpanCondition_3 frameInProof h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, adjoinEqTop (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition σ st) * ∏ u, g z a b y u (st u) := by
  intro _ _ _ _ n IsOpenIsConnectedCondition hC
  obtain ⟨w1Impl, w2Impl, submoduleExpSym⟩ := hF.logPos le_rfl (Nat.lt_succ_self i)
  refine CondSuccCondition.matrixZeroApply (hC.finrankNonneg frameInProof h _ 1) fun x y => ?_
  rw [submoduleEqSum_4, submoduleEqSum_4]
  exact (sumCongrLeRflMap (fun q : (Z × T × T) × Y => IsOpenIsConnectedCondition x y q.1.1 q.1.2.1 q.1.2.2 * L q.1.1 q.1.2.1 q.1.2.2
      q.2)
    (fun q => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2) w1Impl w2Impl submoduleExpSym
    (fun q => (hC.epImpl _ _ _ _ _).mul (hL _ _ _ _)) (hC.normIdentity_13 hn x y) (fun q => hg _ _ _ _) hU
        (by omega) hp).mono
    (by simp)
lemma drop {m : ℕ} {endInProof_3 KillKillData : Z → T → T → submoduleInProof_3} (hF : frameInProof.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + endInProof_3 z a b + KillKillData z a b)
    (he : ∀ z a b, CoeffSupportCondition 0 i (Φ' z a b) ∧ CoeffSupportCondition 0 i (endInProof_3 z a b) ∧ CoeffSupportCondition 0 i (KillKillData z a b))
    (hn : ∀ z a b, idealEqLog frameInProof.D (endInProof_3 z a b) ≤ 2 ^ m ∧ idealEqLog frameInProof.D (KillKillData z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : idealMvPowerSeries_6 (card T / 2 ^ frameInProof.Δ) fun a (q : Z × T) => endInProof_3 q.1 a q.2)
    (hr : idealMvPowerSeries_6 (card T / 2 ^ frameInProof.Δ) fun (q : Z × T) b => KillKillData q.1 q.2 b) : SubmoduleSpanCondition_3 frameInProof h i 1 c Φ Φ' := by
  intro _ _ _ _ n L hL
  obtain ⟨l1, l2Impl⟩ := hL.matrixLePow_4 frameInProof.valuePos_26 hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1)
      hc
    (hL.submoduleInProof_484 hl)
  obtain ⟨r1, r2⟩ := hL.matrixLePow_4 frameInProof.valuePos_26 hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2)
      hc
    (hL.submoduleInProof_470 hr)
  refine ⟨Matrix.of (fun x y => comapBoundZeroLeOneLe frameInProof.H i (submoduleInProof_485 L endInProof_3 x y)) + Matrix.of fun x y => comapBoundZeroLeOneLe frameInProof.H i
      (submoduleInProof_485 L KillKillData x y),
    ?_, fun x y => ?_, fun x y => ?_⟩
  · have h3 : 0 ≤ n * (card T / 2 ^ frameInProof.Δ) := mul_nonneg hL.valueNonneg_3 (by positivity)
    calc _ ≤ ((Matrix.of fun x y => comapBoundZeroLeOneLe frameInProof.H i (submoduleInProof_485 L endInProof_3 x y)).rank : ℝ) +
          (Matrix.of fun x y => comapBoundZeroLeOneLe frameInProof.H i (submoduleInProof_485 L KillKillData x y)).rank := by
          exact_mod_cast rankBound_5 _ _
      _ ≤ _ := add_le_add l1 r1
      _ = frameInProof.ρ h i * (n * (card T / 2 ^ frameInProof.Δ)) := by unfold Frame.ρ; ring
      _ ≤ frameInProof.ρ h (i + 1) * (n * (card T / 2 ^ frameInProof.Δ)) :=
          mul_le_mul_of_nonneg_right (frameInProof.frameBound h (Nat.le_succ i)) h3
      _ = _ := by ring
  · rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (2 : ℚ) ^ h + 2 ^ h := add_le_add (l2Impl x y) (r2 x y)
      _ = _ := by push_cast; ring
  · have : submoduleInProof_485 L Φ x y = submoduleInProof_485 L Φ' x y + submoduleInProof_485 L endInProof_3 x y + submoduleInProof_485 L KillKillData x y := by
      simp only [submoduleInProof_485, e, mul_add, sum_add_distrib]
    dsimp only
    rw [frameIdentity_2 hF (hL.submoduleInProof_477 le_rfl (fun z a b => (he z a b).1) x y), this]
    simp only [comapBoundZeroLeOneLe, coeffSumIdentity_2, Matrix.add_apply, Matrix.of_apply, add_assoc]
    exact CoreCondition.reflImpl (by positivity) _
lemma comapAlgebraMap {A : Type} [Fintype A] {m : ℕ} (H : SubmoduleSpanCondition_3 frameInProof h i k (c + m) Φ Φ') (M : Z' → T' → T' → A →
    submoduleInProof_3)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, CoeffSupportCondition 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, idealEqLog frameInProof.D (M z a b y) ≤ 2 ^ m) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro _ _ _ _ n L hL
  have e : (k : ℝ) * frameInProof.ρ h (i + k) * n * card (T' × T) / 2 ^ frameInProof.Δ =
      k * frameInProof.ρ h (i + k) * (card T' * n) * card T / 2 ^ frameInProof.Δ := by
    rw [Fintype.card_prod]; push_cast; ring
  rw [e]
  exact (H _ _ _ _ (hL.comapAlgebraMap r he hn)).congr (fun x y => by rw [submoduleIdentity_133 r Φ])
    fun x y => by rw [submoduleIdentity_133 r Φ']
lemma frameGt (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (e : T' ≃ T) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro hExpIdentityIdentity EquivPermCondition_4 _ _ n L hL
  have hL' : EncArrTopEncData frameInProof.D i c n fun xl ofRealMulVec z a b => L xl ofRealMulVec z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.epImpl _ _ _ _ _, fun xl ofRealMulVec => Eq.trans_le (sum_congr rfl fun z _ => (sum_congr
        rfl fun a _ =>
      e.symm.sum_comp fun b => idealEqLog frameInProof.D (L xl ofRealMulVec z (e.symm a) b)).trans
      (e.symm.sum_comp fun a => ∑ b, idealEqLog frameInProof.D (L xl ofRealMulVec z a b))) (hL.norm xl ofRealMulVec),
      hL.left.comp (fun p : hExpIdentityIdentity × T => (p.1, e.symm p.2)) fun q : EquivPermCondition_4 × Z × T => (q.1, q.2.1, e.symm
          q.2.2),
      hL.right.comp (fun p : hExpIdentityIdentity × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : EquivPermCondition_4 × T => (q.1,
          e.symm q.2)⟩
  rw [Fintype.card_congr e]
  refine (H _ _ n _ hL').congr (fun x y => ?_) fun x y => ?_ <;> simp only [submoduleInProof_485] <;> congr 1 <;>
    exact sum_congr rfl fun z _ => Fintype.sum_equiv e _ _ fun a => Fintype.sum_equiv e _ _ fun b =>
        by simp
end SubmoduleSpanCondition_3

def aevalNeIdeal {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Γ] [Fintype subringMvPolynomial] {B : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T))
    (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (Lr : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3) (subalgebraMatrix : Fin B → Γ × O × O → T → T → submoduleInProof_3) (xl : hExpIdentityIdentity)
        (ofRealMulVec : EquivPermCondition_4) : submoduleInProof_3 :=
  ∑ γ, ∑ sg : Fin (B + 1) → subringMvPolynomial, Ll γ xl (sg 0) * Lr γ ofRealMulVec (sg (.last B)) *
    ∏ c, subalgebraMatrix c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg
        c.succ)).2

section
variable {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Γ] [Fintype subringMvPolynomial] [Fintype O] [Fintype T]
private def oneLeValuation (e : subringMvPolynomial ≃ O × T) (C : Γ × O × O → T → T → submoduleInProof_3) (γ : Γ) (s s' : subringMvPolynomial) : submoduleInProof_3 :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def submoduleInProof_447 (e : subringMvPolynomial ≃ O × T) (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (R : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3) (xl : hExpIdentityIdentity) (ofRealMulVec :
    EquivPermCondition_4)
    (z : Γ × O × O) (a b : T) : submoduleInProof_3 := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 ofRealMulVec (e.symm (z.2.2, b))

private lemma sumIdentity_373 {K : Type} [AddCommMonoid K] (e : subringMvPolynomial ≃ O × T) (G : Γ → subringMvPolynomial → subringMvPolynomial → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s
        s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

private lemma submoduleEqSum_2 (e : subringMvPolynomial ≃ O × T) (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (R : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3)
    (C : Γ × O × O → T → T → submoduleInProof_3) (xl ofRealMulVec) :
    submoduleInProof_485 (submoduleInProof_447 e Ll R) C xl ofRealMulVec = ∑ γ, ∑ s', (∑ s, Ll γ xl s * oneLeValuation e C γ s s') * R γ ofRealMulVec s' := by
  have := sumIdentity_373 e fun γ s s' => Ll γ xl s * R γ ofRealMulVec s' * oneLeValuation e C γ s s'
  simp only [oneLeValuation, Equiv.apply_symm_apply, Prod.mk.eta] at this
  simp only [submoduleInProof_485, submoduleInProof_447, oneLeValuation, sum_mul]
  rw [this]
  exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      by ring)

private lemma cardSubmodule_7 {D i g a b : ℕ} (e : subringMvPolynomial ≃ O × T) {Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3} {R : Γ → EquivPermCondition_4 → subringMvPolynomial →
    submoduleInProof_3}
    (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (R γ x s)) (n1 : ∀ γ x s, idealEqLog D (Ll γ x
        s) ≤ 2 ^ a)
    (n2Impl : ∀ γ x s, idealEqLog D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) :
    EncArrTopEncData D i (g + g + g + (a + b)) (card (Γ × O)) (submoduleInProof_447 e Ll R) := by
  refine ⟨fun _ _ z _ _ => (e1 _ _ _).mul (e2 _ _ _), fun xl ofRealMulVec => ?_,
    idealMvPowerSeries_6.index (fun (j : Γ × O) (p : hExpIdentityIdentity × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
      (fun q : EquivPermCondition_4 × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1,
          q.2.1.2.1),
    (idealMvPowerSeries_6.index (fun (j : Γ × O) (q : EquivPermCondition_4 × T) => R j.1 q.1 (e.symm (j.2, q.2)))
      (fun p : hExpIdentityIdentity × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
      fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _⟩
  refine (sumIdentity_373 e fun γ s s' => idealEqLog D (Ll γ xl s * R γ ofRealMulVec s')).trans_le ?_
  have := sumLePow_2 (D := D) (f := fun p : Γ × subringMvPolynomial × subringMvPolynomial => Ll p.1 xl p.2.1 * R p.1 ofRealMulVec p.2.2)
    (g := g + g + g) (m := a + b) (by
      rw [Fintype.card_prod, Fintype.card_prod]
      exact (Nat.mul_le_mul hΓ (Nat.mul_le_mul hS hS)).trans_eq (by ring))
    fun p => mulLePow_9 (n1 _ _ _) (n2Impl _ _ _)
  simpa only [Fintype.sum_prod_type] using this

private lemma frameGt_20 {frameInProof : Frame} [Fintype hExpIdentityIdentity] [Fintype EquivPermCondition_4] {B h i k c l m g : ℕ} (e : Fin B →
    (subringMvPolynomial ≃ O × T))
    (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (Lr : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3) (subalgebraMatrix submoduleSubalgebraMatrix_2 : Fin B → Γ × O × O → T → T → submoduleInProof_3)
    (H : ∀ j, SubmoduleSpanCondition_3 frameInProof h (i + j.1 * k) k c (subalgebraMatrix j) (submoduleSubalgebraMatrix_2 j))
    (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (Lr γ x s)) (e3Impl : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix
        j z a b))
    (e4 : ∀ j z a b, CoeffSupportCondition 0 (i + (j.1 + 1) * k) (submoduleSubalgebraMatrix_2 j z a b))
    (n1 : ∀ γ x s, idealEqLog frameInProof.D (Ll γ x s) ≤ 2 ^ l) (n2Impl : ∀ γ x s, idealEqLog frameInProof.D (Lr γ x s) ≤ 2 ^ m)
    (toNNRealSubmodule : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m) (powBoundInProof_3 : ∀ j z a b, idealEqLog frameInProof.D (submoduleSubalgebraMatrix_2 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    CondSuccCondition frameInProof.s h (B * k) (B * k * frameInProof.ρ h (i + B * k) * card Γ * card subringMvPolynomial / 2 ^ frameInProof.Δ)
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (∑ γ, ∑ s, Ll γ xl s * submoduleInProof_251 (fun j => oneLeValuation (e j) (subalgebraMatrix j) γ) (Lr γ
          ofRealMulVec) s))
      fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * submoduleInProof_251 (fun j => oneLeValuation (e j) (submoduleSubalgebraMatrix_2 j) γ) (Lr γ ofRealMulVec) s) := by
  induction B generalizing i l Ll with
  | zero => exact CondSuccCondition.of_eqImpl (by simp) fun _ _ => by simp [submoduleInProof_251]
  | succ B ih =>
    have hsg : card subringMvPolynomial = card O * card T := by rw [Fintype.card_congr (e 0), Fintype.card_prod]
    have hPowLePowLeft : ∀ z a b, CoeffSupportCondition 0 (i + k) (submoduleSubalgebraMatrix_2 0 z a b) := by simpa using e4 0
    have h0 := H 0 _ _ _ _ ((cardSubmodule_7 (e 0) (R := fun γ x => submoduleInProof_251 (fun j => oneLeValuation (e j.succ) (subalgebraMatrix
        j.succ) γ) (Lr γ x))
      e1 (fun γ x s => submoduleMatrix_94 (fun j _ _ => e3Impl _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => submoduleLePow_6 hS (fun j _ _ => toNNRealSubmodule _ _ _ _) (n2Impl γ x) s) hΓ hS).mono (Nat.le_add_right
          _ _)
      (by rw [add_one_mul] at hc; linarith))
    simp only [Fin.val_zero, zero_mul, add_zero] at h0
    have h1 := h0.congr (fun x y => by simp only [submoduleEqSum_2, submoduleEqMatrix_3])
      (A' := fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (∑ γ, ∑ s, Ll γ xl s * submoduleInProof_251 (fun j => oneLeValuation (e j) (subalgebraMatrix j) γ)
          (Lr γ ofRealMulVec) s))
      (B' := fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + k) (∑ γ, ∑ s', (∑ s, Ll γ xl s * oneLeValuation (e 0) (submoduleSubalgebraMatrix_2 0) γ s s')
          *
        submoduleInProof_251 (fun j => oneLeValuation (e j.succ) (subalgebraMatrix j.succ) γ) (Lr γ ofRealMulVec) s')) fun x y =>
            by simp only [submoduleEqSum_2]
    have ih' := ih (i := i + k) (l := g + l + m) (e := fun j => e j.succ) (subalgebraMatrix := fun j => subalgebraMatrix j.succ)
      (submoduleSubalgebraMatrix_2 := fun j => submoduleSubalgebraMatrix_2 j.succ) (Ll := fun γ x s' => ∑ s, Ll γ x s * oneLeValuation (e 0) (submoduleSubalgebraMatrix_2 0) γ s s')
      (fun j => by
        have := H j.succ
        rwa [Fin.val_succ, show i + (j.1 + 1) * k = i + k + j.1 * k by ring] at this)
      (fun γ x s' => CoeffSupportCondition.mprInProof fun s _ => ((e1 γ x s).mono le_rfl (Nat.le_add_right i k)).mul (hPowLePowLeft _ _
          _))
      (fun γ x s => (e2 γ x s).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => (e3Impl j.succ z a b).mono le_rfl (Nat.le_add_right i k))
      (fun j z a b => by
        have := e4 j.succ z a b
        rwa [Fin.val_succ, show i + (j.1 + 1 + 1) * k = i + k + (j.1 + 1) * k by ring] at this)
      (fun γ x s' => (sumBound_2 _ _).trans ((sumLePow_2 hS fun s =>
        mulLePow_9 (n1 γ x s) (powBoundInProof_3 0 _ _ _)).trans_eq (by rw [add_assoc])))
      (fun j => toNNRealSubmodule j.succ) (fun j => powBoundInProof_3 j.succ) (by rw [add_one_mul] at hc; linarith)
    rw [show i + (B + 1) * k = i + k + B * k by ring, show (B + 1) * k = k + B * k by ring]
    have hρ := frameInProof.frameBound h (Nat.le_add_right (i + k) (B * k))
    have hY : (k : ℝ) * frameInProof.ρ h (i + k) * ↑(card (Γ × O)) * card T / 2 ^ frameInProof.Δ ≤
        k * frameInProof.ρ h (i + k + B * k) * card Γ * card subringMvPolynomial / 2 ^ frameInProof.Δ :=
      calc _ = (k * (card Γ * card subringMvPolynomial) / 2 ^ frameInProof.Δ : ℝ) * frameInProof.ρ h (i + k) := by
            rw [Fintype.card_prod, hsg]; push_cast; ring
        _ ≤ (k * (card Γ * card subringMvPolynomial) / 2 ^ frameInProof.Δ : ℝ) * frameInProof.ρ h (i + k + B * k) := by gcongr
        _ = _ := by ring
    refine ((h1.trans ih').congr (fun _ _ => rfl) fun x y => by simp only [submoduleEqMatrix_3]).mono
      ((add_le_add hY le_rfl).trans_eq ?_)
    push_cast
    ring
end

theorem frameGt_6 {frameInProof : Frame} {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Γ] [Fintype subringMvPolynomial] [Fintype O] [Fintype
    T] [Fintype hExpIdentityIdentity]
    [Fintype EquivPermCondition_4] {B h i k c m g : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T)) (Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3) (Lr : Γ → EquivPermCondition_4
        → subringMvPolynomial → submoduleInProof_3)
    (subalgebraMatrix submoduleSubalgebraMatrix_2 : Fin B → Γ × O × O → T → T → submoduleInProof_3) (H : ∀ j, SubmoduleSpanCondition_3 frameInProof h (i + j.1 * k) k c (subalgebraMatrix j) (submoduleSubalgebraMatrix_2 j))
    (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (Lr γ x s)) (e3Impl : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix
        j z a b))
    (e4 : ∀ j z a b, CoeffSupportCondition 0 (i + (j.1 + 1) * k) (submoduleSubalgebraMatrix_2 j z a b))
    (n1 : ∀ γ x s, idealEqLog frameInProof.D (Ll γ x s) ≤ 2 ^ m) (n2Impl : ∀ γ x s, idealEqLog frameInProof.D (Lr γ x s) ≤ 2 ^ m)
    (toNNRealSubmodule : ∀ j z a b, idealEqLog frameInProof.D (subalgebraMatrix j z a b) ≤ 2 ^ m) (powBoundInProof_3 : ∀ j z a b, idealEqLog frameInProof.D (submoduleSubalgebraMatrix_2 j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    CondSuccCondition frameInProof.s h (B * k) (B * k * frameInProof.ρ h (i + B * k) * card Γ * card subringMvPolynomial / 2 ^ frameInProof.Δ)
      (fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H i (aevalNeIdeal e Ll Lr subalgebraMatrix xl ofRealMulVec))
      fun xl ofRealMulVec => comapBoundZeroLeOneLe frameInProof.H (i + B * k) (aevalNeIdeal e Ll Lr submoduleSubalgebraMatrix_2 xl ofRealMulVec) := by
  refine (frameGt_20 e Ll Lr subalgebraMatrix submoduleSubalgebraMatrix_2 H e1 e2 e3Impl e4 n1 n2Impl toNNRealSubmodule powBoundInProof_3 hΓ hS
    (le_trans (by rw [add_mul]; omega) hc)).congr (fun x y => ?_) fun x y => ?_ <;>
    simp only [aevalNeIdeal, ← lastEqSubmodule, oneLeValuation]

def logLeFinrank {R : Type} [Fintype R] (lab : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | lab r = some j ∧ κ r = 1}

structure FrameFrameNormData where
  frameInProof : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def DepSubmoduleSubgroupEquivDepData (p : FrameFrameNormData) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → submoduleInProof_3) (lab : R → Option (ℕ ×
    Bool))
    (V : (R → F) → X → submoduleInProof_3) : Prop :=
  (∀ r j, lab r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → submoduleInProof_3, (∀ x, CoeffSupportCondition 0 p.i₀ (L x)) →
    ∑ x, idealEqLog p.frameInProof.D (L x) ≤ 2 ^ p.c →
    CoreCondition (2 * k / 2 ^ p.frameInProof.s) (comapBoundZeroLeOneLe p.frameInProof.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (comapBoundZeroLeOneLe p.frameInProof.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace DepSubmoduleSubgroupEquivDepData
variable {p : FrameFrameNormData} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → submoduleInProof_3}
  {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → submoduleInProof_3}
lemma reflImpl (f : X → submoduleInProof_3) : DepSubmoduleSubgroupEquivDepData p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  simpa [logLeFinrank, adjoinEqTop] using CoreCondition.reflImpl le_rfl (comapBoundZeroLeOneLe p.frameInProof.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
lemma sumSmallGt (H : DepSubmoduleSubgroupEquivDepData p k f lab V) (hF : p.frameInProof.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, CoeffSupportCondition 0 (p.i₀ +
    k) (V κ x)) :
    DepSubmoduleSubgroupEquivDepData p (k + 1) f lab V := by
  refine ⟨fun r j hr => (H.1 r j hr).imp_right Nat.lt_succ_of_lt, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨w1Impl, w2Impl, submoduleExpSym⟩ := hF.logPos (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, addIdentity_139 w1Impl ?_ (w2Impl.trans submoduleExpSym)]
  · exact (H.2 Q hQ L hL hn).mono (by gcongr; omega)
  · exact CoeffSupportCondition.mprInProof fun x _ => ((hL x).mono le_rfl (Nat.le_add_right _ _)).mul
      (CoeffSupportCondition.mprInProof fun κ _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun q _ => he _ _))
private lemma elimEqLab {U B : Type} [Fintype U] [Fintype B] (lab : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    logLeFinrank (Sum.elim lab fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      logLeFinrank lab (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 :=
              by
  rcases j with ⟨j1Impl, j2Impl⟩
  simp only [logLeFinrank, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr]
  congr 1
  by_cases h : j1Impl = n
  · subst h; simp [ite_and, -sum_boole]
  · simp [h, Ne.symm h]
private lemma elimIffLab {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, lab r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, logLeFinrank (Sum.elim lab fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤
        σ) ↔
      (∀ j, ∑ q, logLeFinrank lab (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have h0 : ∀ q c, logLeFinrank lab (fun r => ω q (.inl r)) (n, c) = 0 := fun q c =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have hc : ∀ c, ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} = #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) =
      1} :=
    fun c => by simp only [card_filter, Fintype.sum_prod_type]
  simp only [elimEqLab, sum_add_distrib]
  constructor
  · intro H'
    refine ⟨fun j => le_self_add.trans (H' j), fun c => ?_⟩
    simpa [h0, hc] using H' (n, c)
  · rintro ⟨h1, h2⟩ ⟨j1Impl, j2Impl⟩
    by_cases hj : j1Impl = n
    · subst hj; simpa [h0, hc] using h2 j2Impl
    · simpa [hj] using h1 (j1Impl, j2Impl)
theorem polynomialIdentity_2 (H : DepSubmoduleSubgroupEquivDepData p k f lab V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t :
    AddMonoidAlgebraData}
    (hF : p.frameInProof.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → submoduleInProof_3) (I : (R → F) → X → A → U →
        Prop)
    (g : (R → F) → X → A → U → addMonoidAlgebra → submoduleInProof_3) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → submoduleInProof_3)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, adjoinEqTop (I κ x a u))
    (hM : ∀ κ x a, CoeffSupportCondition 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, idealEqLog p.frameInProof.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, ConstVarSaturationData p.frameInProof.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) *
        g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.frameInProof.s ≤ p.h) (ht : t.SignIdentityWittVectorCondition p.h
        (p.Q * u) p.σ) :
    DepSubmoduleSubgroupEquivDepData p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim lab fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω
          (.inr (u, b)) := by
  refine ⟨fun r j hr => ?_, fun Q _ hQ L hL hOneLeLog_2 => ?_⟩
  · rcases r with r | ⟨u, c | b⟩ <;> simp at hr
    · exact (H.1 r j hr).imp_right Nat.lt_succ_of_lt
    · subst hr; simp
  obtain ⟨w1Impl, w2Impl, submoduleExpSym⟩ := hF.logPos (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  have hl : ∀ r j, lab r = some j → j.1 < p.i₀ + k := fun r j h => (H.1 r j h).2
  have hS : ∀ (x : Q → X) (κ : Q → R → F) (α : Q → A),
      ∑ st : Q × U → addMonoidAlgebra, adjoinEqTop (CutOutInWeightCondition p.σ st) * ∏ v, g (κ v.1) (x v.1) (α v.1) v.2 (st v) =
        ∑ β : Q × U → Bool ⊕ B → F, adjoinEqTop (∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
          ∏ v, g' (κ v.1) (x v.1) (α v.1) v.2 (β v) := fun x κ α =>
    inlLeProd p.σ _ _ (fun v s => hg' _ _ _ _ s) fun v b => hz _ _ _ _ b
  have hO : ∀ x : Q → X, ∑ ω : Q → R ⊕ U × (Bool ⊕ B) → F,
      adjoinEqTop (∀ j, ∑ q, logLeFinrank (Sum.elim lab fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ =>
              none) (ω q) j
        ≤ p.σ) * ∏ q, ∑ a, M (fun r => ω q (.inl r)) (x q) a *
          ∏ u, g' (fun r => ω q (.inl r)) (x q) a u (fun b => ω q (.inr (u, b))) =
      ∑ κ : Q → R → F, ∑ β : Q × U → Bool ⊕ B → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ p.σ) * adjoinEqTop (∀ c,
          #{v : Q × U | β v (.inl c) = 1} ≤ p.σ) *
        ∑ α : Q → A, ∏ q, (M (κ q) (x q) (α q) * ∏ u, g' (κ q) (x q) (α q) u (β (q, u))) := fun x =>
            by
    rw [← inlEqSum_3]
    refine sum_congr rfl fun ω _ => ?_
    rw [elimIffLab hl, ← mulIdentity_11, ← sumIdentity_8]
  refine (CoreCondition.trans (ε' := 2 / 2 ^ p.frameInProof.s) (H.2 Q hQ L hL hOneLeLog_2) ?_).mono (le_of_eq
      (by push_cast; ring))
  convert sumCongrLeRflMap (D := p.frameInProof.D) (H := p.frameInProof.H) (s := p.frameInProof.s) (σ := p.σ) (u := p.Q * u) (c := p.c + p.Q
      * m)
      (p := t) (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * (adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (y.2.1 q)
          j ≤ p.σ) *
        ∏ q, M (y.2.1 q) (y.1 q) (y.2.2 q)))
      (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
      (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) w1Impl w2Impl submoduleExpSym
      (fun y => ((hL y.1).mono le_rfl (Nat.le_add_right _ _)).mul
        ((SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun q _ => hM _ _ _)))
      (by
        rw [Fintype.sum_prod_type]
        dsimp only
        refine sumLePow_7 (L := L) (M := fun x (z : (Q → R → F) × (Q → A)) =>
          adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (z.1 q) j ≤ p.σ) * ∏ q, M (z.1 q) (x q) (z.2 q)) hOneLeLog_2 fun x => ?_
        refine (sum_le_sum fun z _ => ?_).trans (prodLePow_2 (M := fun q κ a => M κ (x q) a) hQ
            fun q => hn (x q))
        exact mulLeCard.trans ((mul_le_of_le_one_left (valueNonneg _ _) (oneBound_3 _)).trans
            (prodBound _ _)))
      (fun y v => hg _ _ _ _) (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht using 2
  · simp only [hV, ← sumIdentity_8, prod_mul_distrib, mul_sum, Fintype.sum_prod_type,
      Fintype.prod_prod_type,
      mul_assoc]
  · simp only [Fintype.sum_prod_type, hS, hO, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun κ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_prod_type]
    ring
theorem rw (H : DepSubmoduleSubgroupEquivDepData p k f lab V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h
    c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → submoduleInProof_3) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, CoeffSupportCondition 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, idealEqLog p.frameInProof.D (M z a b y) ≤ 2 ^ m) (hc
        : c + m ≤ p.c) :
    SubmoduleSpanCondition_3 p.frameInProof h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, adjoinEqTop (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  intro _ _ _ _ n IsOpenIsConnectedCondition hC
  refine CondSuccCondition.matrixZeroApply (hC.finrankNonneg p.frameInProof h _ k) fun x y => ?_
  have := H.2 Q hQ (submoduleInProof_270 (fun q : (Z × T × T) × Y => IsOpenIsConnectedCondition x y q.1.1 q.1.2.1 q.1.2.2 * M q.1.1
      q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (submoduleInProof_267 (fun q => (hC.epImpl _ _ _ _ _).mul (he _ _ _ _)) _)
    ((submoduleLeSum_2 _ _).trans ((hC.normIdentity_13 hn x y).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [submoduleEqSum, submoduleEqSum] at this
  rwa [submoduleEqSum_4, submoduleEqSum_4]
end DepSubmoduleSubgroupEquivDepData

end
end ArithmeticProofFramework.DyadicCycleBound
