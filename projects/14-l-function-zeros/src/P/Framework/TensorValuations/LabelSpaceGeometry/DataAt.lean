module

public import P.Framework.TensorValuations.LabelSpaceGeometry.DifferentiableAtGt

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type} (G : IccMaxData P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def projIccZeroLeOne (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem mulGt_22 (r : ℝ) : projIccZeroLeOne r ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem rIdentity_13 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : projIccZeroLeOne r = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

theorem mulLeB_2 (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.aMemIntermediateField (p.1 n) (q.1 n) (projIccZeroLeOne r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hc := mulGt_22 r
  refine ⟨b + b', fun n => ?_⟩
  have h := addBound_157 G.toTensorValuation hc (G.hIccEqMul (p.1 n) (q.1 n) _ hc).1
    (G.hIccEqMul _ _ _ hc).2 z
  rw [G.orCommEq (p.1 n), G.orCommEq (q.1 n), G.orCommEq] at h
  have h0 := hb 0
  have h0Impl := hb' 0
  simp only [Nat.cast_zero, zero_mul] at h0 h0Impl
  nlinarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n, hc.1, hc.2,
    mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 (hb n)), mul_nonneg hc.1 (sub_nonneg.2 (hb' n))]

noncomputable def germInProof_5 (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.aMemIntermediateField (p.1 n) (q.1 n) (projIccZeroLeOne r), mulLeB_2 G z p q r⟩

theorem mulLeB (p : P) (t : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.aMemIntermediateField z p (projIccZeroLeOne (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [mulIdentity_108 G _ _ (mulGt_22 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.valueNonneg_14 _ _)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc (n : ℝ) * projIccZeroLeOne (t / n) ≤ n * |t / n| := mul_le_mul_of_nonneg_left (by
        rw [projIccZeroLeOne, Set.coe_projIcc]
        exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))) n.cast_nonneg
    _ = |t| := by rw [abs_div, Nat.abs_cast]; field_simp

noncomputable def mvPolynomialEqLam (p : P) (t : ℝ) : Germ G z :=
  ⟨fun n => G.aMemIntermediateField z p (projIccZeroLeOne (t / n)), mulLeB G z p t⟩

def dataAt (n : ℕ) : TensorValuation (Germ G z) :=
  (G.comapSubmodule fun p : Germ G z => p.1 n).evalIff n (Nat.cast_nonneg n)

theorem dataAtEqMul (n : ℕ) (p q : Germ G z) : (dataAt G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  simp [dataAt]

theorem iccDistinct {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈t⌉₊),
    Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)] with n hn h0
  exact ⟨Nat.cast_ne_zero.2 h0, div_nonneg ht n.cast_nonneg,
    div_le_one_of_le₀ (Nat.ceil_le.1 hn) n.cast_nonneg⟩

def SmulBoxSpanDisjointUnionRightData {Q : Type} (G₁ : TensorValuation Q) (mvPolynomialEqLam : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t →
    Tendsto (fun n : ℕ => n * G.d (G.aMemIntermediateField z p (s / n)) (G.aMemIntermediateField z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (mvPolynomialEqLam p s) (mvPolynomialEqLam p' t)))

theorem blowupImpl : ∃ (Q : Type) (G₁ : IccMaxData Q) (mvPolynomialEqLam : P → ℝ → Q), (∀ O, G.distLeAdd O → G₁.distLeAdd O) ∧
    (∀ x : LabelledTensor P, G₁.val { x with y := fun v => mvPolynomialEqLam (x.y v) 1 } ≤ G.val x) ∧
      SmulBoxSpanDisjointUnionRightData G z G₁.toTensorValuation mvPolynomialEqLam := by
  obtain ⟨F, hF, hmodImpl⟩ := TensorValuation.existsTendstoFilter (hyperfilter ℕ) (dataAt G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', .of_forall fun n => ?_⟩
    have h := G.addBound_12 (p.1 n) z (q.1 n)
    rw [G.orCommEq (p.1 n) z] at h
    rw [dataAtEqMul]
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n]
  have hd := TensorValuation.tendstoGt_3 hF
  refine ⟨Germ G z, ⟨F, germInProof_5 G z, fun p q r hr => ⟨tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul r).congr fun n => ?_), tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩⟩, mvPolynomialEqLam G z,
    fun O hO => hmodImpl O (.of_forall fun n => TensorValuation.distLeAdd.evalIff (hO.comapSubmodule _) _ _), fun x => ?_,
    fun p p' s t hs ht => (hd _ _).congr' ?_⟩
  · simp only [dataAtEqMul, germInProof_5, rIdentity_13 hr, (G.hIccEqMul _ _ r hr).1]; ring
  · simp only [dataAtEqMul, germInProof_5, rIdentity_13 hr, (G.hIccEqMul _ _ r hr).2]; ring
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [iccDistinct zero_le_one] with n ⟨hn, h1⟩
    have := G.evalLePow x.T (fun _ => z) x.y (fun v => G.aMemIntermediateField z (x.y v) (1 / n)) h1
      fun v => G.hIccEqMul _ _ _ h1
    rw [G.const x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at this
    show (n : ℝ) * G.val (labelledTensor x.T fun v => G.aMemIntermediateField z (x.y v) (projIccZeroLeOne (1 / n))) ≤ _
    rw [rIdentity_13 h1]
    refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq ?_
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
  · filter_upwards [iccDistinct hs, iccDistinct ht] with n hs' ht'
    rw [dataAtEqMul]
    show (n : ℝ) * G.d (G.aMemIntermediateField z p (projIccZeroLeOne (s / n))) (G.aMemIntermediateField z p' (projIccZeroLeOne (t / n))) = _
    rw [rIdentity_13 hs'.2, rIdentity_13 ht'.2]

namespace SmulBoxSpanDisjointUnionRightData
variable {G z} {Q : Type} {G₁ : TensorValuation Q} {mvPolynomialEqLam : P → ℝ → Q} (h : SmulBoxSpanDisjointUnionRightData G z G₁ mvPolynomialEqLam)
include h

theorem mulIdentity_261 (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (mvPolynomialEqLam p s) (mvPolynomialEqLam p t) = |s - t| * G.d z p :=
  tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [iccDistinct hs, iccDistinct ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    rw [mulIdentity_52 G _ _ hs' ht', ← sub_div, abs_div, Nat.abs_cast]
    field_simp))

theorem mulIdentity_276 (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (mvPolynomialEqLam p 0) (mvPolynomialEqLam p' t) = t * G.d z p' :=
  tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' (by
    filter_upwards [iccDistinct ht] with n ⟨hn, ht'⟩
    rw [zero_div, addBoundEq _ (leftMemIccZeroLeOneEq G z p), mulIdentity_108 G _ _ ht']
    field_simp))

theorem leOfTendstoZeroLeOneLe (p p' : P) : G₁.d (mvPolynomialEqLam p 1) (mvPolynomialEqLam p' 1) ≤ G.d p p' :=
  le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) (by
    filter_upwards [iccDistinct zero_le_one] with n ⟨hn, h1⟩
    exact (mul_le_mul_of_nonneg_left (mulBoundInProof_82 G z p p' h1) n.cast_nonneg).trans_eq
      (by field_simp))

theorem addIdentity_203 {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : G₁.d (mvPolynomialEqLam a s) (mvPolynomialEqLam b t) = s * G.d z a + t * G.d z b :=
  tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [iccDistinct hs, iccDistinct ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    have h1 := G.addBound_12 (G.aMemIntermediateField z a (s / n)) z (G.aMemIntermediateField z b (t / n))
    have h2 := G.addBound_12 a (G.aMemIntermediateField z a (s / n)) b
    have h3 := G.addBound_12 (G.aMemIntermediateField z a (s / n)) (G.aMemIntermediateField z b (t / n)) b
    rw [G.orCommEq _ z, mulIdentity_108 G _ _ hs', mulIdentity_108 G _ _ ht'] at h1
    rw [hab, G.orCommEq a, mulIdentity_118 G _ _ hs'] at h2
    rw [mulIdentity_118 G _ _ ht'] at h3
    rw [le_antisymm h1 (by linarith)]
    field_simp))

theorem powBoundInProof_286 (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.aMemIntermediateField z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (mvPolynomialEqLam q s) (mvPolynomialEqLam p t) ^ 2 ≤
      (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hr := ((((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hi))
    |>.mul_const ((t * G.d z p) ^ 2)).add
      ((((he.pow 2).mul hi).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const
    ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hr ?_).trans_eq (by ring)
  filter_upwards [iccDistinct hs, iccDistinct ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have cn := powBoundInProof_171 G z q hs' (G.aMemIntermediateField z p (t / n))
  rw [mulIdentity_108 G _ _ ht'] at cn
  calc _ = (n : ℝ) ^ 2 * G.d (G.aMemIntermediateField z q (s / n)) (G.aMemIntermediateField z p (t / n)) ^ 2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left cn (sq_nonneg _)
    _ = _ := by field_simp; ring

end SmulBoxSpanDisjointUnionRightData

end SubNonnegConvexOnTheory

end ArithmeticProofFramework
