module

public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import P.ResidueGeometry.UnipotentAveraging.PrimeFactorsBound
import P.ResidueGeometry.ScaleRegimes.IocFilter

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
structure Sc where
  J : ℝ
  lam : ℝ
namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
def subringMembership (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def erImpl (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def tiImpl (s : Sc) (c : ℕ) : ℝ := s.lam⁻¹ ^ c
def IntegralIdentityLogCondition (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
def algebraMapIdentity (s : Sc) (n C₀ : ℕ) : ℕ := ⌈s.J ^ ((n + 4) * C₀ + 20)⌉₊
def logSubIff (s : Sc) (n C₀ : ℕ) : ℝ := Real.log (s.algebraMapIdentity n C₀)
end Sc
def subIff_2 : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.IntegralIdentityLogCondition C}
theorem Sc.IntegralIdentityLogCondition.mono {C C' : ℕ} {s : Sc} (h : s.IntegralIdentityLogCondition C) (hC : C' ≤ C) : s.IntegralIdentityLogCondition C' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hC' : (C' : ℝ) ≤ C := by exact_mod_cast hC
  have hl : 1 ≤ s.lam := by
    refine le_trans ?_ h2
    rcases C.eq_zero_or_pos with rfl | h0
    · simp
    · exact one_le_pow₀ (le_trans (by exact_mod_cast h0) h1)
  refine ⟨hC'.trans h1, ?_, (pow_le_pow_right₀ hl hC).trans h3⟩
  rcases C'.eq_zero_or_pos with rfl | h0
  · simpa using hl
  · exact (pow_le_pow_right₀ (le_trans (by exact_mod_cast h0) (hC'.trans h1)) hC).trans h2
private theorem subIffGt : subIff_2.HasBasis (fun _ => True) fun C => {s : Sc | s.IntegralIdentityLogCondition C} :=
  hasBasis_iInf_principal fun a b =>
    ⟨max a b, fun _ h => h.mono (le_max_left _ _), fun _ h => h.mono (le_max_right _ _)⟩
theorem iffSubIffSubring {p : Sc → Prop} : (∀ᶠ s in subIff_2, p s) ↔ ∃ C, ∀ s : Sc, s.IntegralIdentityLogCondition C → p s := by
  simp [subIffGt.eventually_iff]
theorem subIff_20 (C : ℕ) : ∀ᶠ s : Sc in subIff_2, s.IntegralIdentityLogCondition C := iffSubIffSubring.2 ⟨C, fun _ h => h⟩
theorem evalEqDep (c : ℝ) : ∀ᶠ s : Sc in subIff_2, c ≤ s.t :=
  iffSubIffSubring.2 ⟨⌈c⌉₊, fun _ h => (Nat.le_ceil c).trans h.1⟩
private theorem powLeF {c x y : ℝ} {a : ℕ} (hc : c ≤ x) (hx : 0 ≤ x) (h : x ^ (a + 1) ≤ y) :
    c * x ^ a ≤ y :=
  ((mul_le_mul_of_nonneg_right hc (pow_nonneg hx a)).trans_eq (pow_succ' x a).symm).trans h
theorem aevalIdentity_9 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff_2, c * s.t ^ a ≤ s.lam := by
  filter_upwards [evalEqDep c, subIff_20 (a + 1)] with s h1 h2
  exact powLeF h1 (le_trans (by positivity) h2.1) h2.2.1
theorem cLeLam (c : ℝ) : ∀ᶠ s : Sc in subIff_2, c ≤ s.lam :=
  (aevalIdentity_9 c 0).mono fun s h => by simpa using h
theorem lamBound (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff_2, c * s.lam ^ a ≤ s.J := by
  filter_upwards [cLeLam c, subIff_20 (a + 1)] with s h1 h2
  exact powLeF h1 ((pow_nonneg (le_trans (by positivity) h2.1) _).trans h2.2.1) h2.2.2
theorem cBound (c : ℝ) : ∀ᶠ s : Sc in subIff_2, c ≤ s.J := (lamBound c 0).mono fun s h => by simpa using h
theorem lamBound_2 : ∀ᶠ s : Sc in subIff_2, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [subIff_20 2] with s ⟨h1, h2, h3⟩
  have h1Impl : (2 : ℝ) ≤ s.t := by simpa using h1
  exact ⟨h1Impl, by nlinarith, by nlinarith [show (1 : ℝ) ≤ s.lam by nlinarith]⟩
private theorem powBoundInProof_160 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a := by
  rw [show c * x ^ b * x⁻¹ ^ (a + b + 1) = c / x * x⁻¹ ^ a by
    simp only [inv_pow, pow_add, pow_one]; field_simp]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hx).2 hc)
theorem powBoundInProof_19 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff_2, c * s.t ^ b * s.erImpl (a + b + 1) ≤ s.erImpl a := by
  filter_upwards [evalEqDep c, lamBound_2] with s h1 h2
  exact powBoundInProof_160 (by linarith [h2.1]) h1 b a
theorem lamBound_4 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in subIff_2, c * s.lam ^ b * s.tiImpl (a + b + 1) ≤ s.tiImpl a := by
  filter_upwards [cLeLam c, lamBound_2] with s h1 h2
  exact powBoundInProof_160 (by linarith [h2.1, h2.2.1]) h1 b a
theorem mulBoundInProof_7 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in subIff_2, c * s.tiImpl 1 ≤ s.erImpl a := by
  filter_upwards [aevalIdentity_9 c a, lamBound_2] with s h1 h2
  simp only [Sc.erImpl, Sc.tiImpl, pow_one, inv_pow, ← div_eq_mul_inv]
  rwa [div_le_iff₀ (by linarith [h2.1, h2.2.1]), inv_mul_eq_div,
    le_div_iff₀ (pow_pos (by linarith [h2.1]) a)]
theorem oneLeLam_2 (a : ℕ) : ∀ᶠ s : Sc in subIff_2, 1 ≤ s.erImpl a * s.lam := by
  filter_upwards [aevalIdentity_9 1 a, lamBound_2] with s h1 h2
  rw [Sc.erImpl, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos (by linarith [h2.1]) a)]
  simpa using h1
private theorem antitoneStrictBound_2 {x : ℝ} (h : 1 ≤ x) : (∀ a, 0 < x⁻¹ ^ a) ∧ Antitone (x⁻¹ ^ ·) :=
  ⟨fun a => pow_pos (inv_pos.2 (by linarith)) a, fun _ _ hmn =>
    pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h) hmn⟩
theorem antitoneStrictBound :
    ∀ᶠ s : Sc in subIff_2, (∀ a, 0 < s.erImpl a) ∧ Antitone s.erImpl ∧ (∀ a, 0 < s.tiImpl a) ∧ Antitone s.tiImpl := by
  filter_upwards [lamBound_2] with s h
  exact ⟨(antitoneStrictBound_2 (by linarith [h.1])).1, (antitoneStrictBound_2 (by linarith [h.1])).2,
    (antitoneStrictBound_2 (by linarith [h.1, h.2.1])).1, (antitoneStrictBound_2 (by linarith [h.1, h.2.1])).2⟩
theorem mulLePow_2 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, 20 * s.t ≤ s.logSubIff n C₀ ∧
    s.logSubIff n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧
      (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.algebraMapIdentity n C₀ := by
  filter_upwards [lamBound_2, cBound (2 ^ (n + 3))] with s h1 h2
  have hJImpl : 2 ≤ s.J := by linarith [h1.1, h1.2.1, h1.2.2]
  have hK : 0 < s.J ^ ((n + 4) * C₀ + 20) := pow_pos (by linarith) _
  have hb : s.J ^ ((n + 4) * C₀ + 20) ≤ s.algebraMapIdentity n C₀ := Nat.le_ceil _
  refine ⟨?_, ?_, ?_⟩
  · calc 20 * s.t ≤ (((n + 4) * C₀ + 20 : ℕ) : ℝ) * s.t :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) (by linarith [h1.1])
      _ = Real.log (s.J ^ ((n + 4) * C₀ + 20)) := by rw [Real.log_pow]; rfl
      _ ≤ s.logSubIff n C₀ := Real.log_le_log hK hb
  · calc s.logSubIff n C₀ ≤ Real.log (s.J ^ ((n + 4) * C₀ + 20 + 1)) := by
          refine Real.log_le_log (hK.trans_le hb) ?_
          have : (s.algebraMapIdentity n C₀ : ℝ) < s.J ^ ((n + 4) * C₀ + 20) + 1 := Nat.ceil_lt_add_one hK.le
          rw [pow_succ]
          nlinarith [mul_le_mul_of_nonneg_left hJImpl hK.le, one_le_pow₀ (show 1 ≤ s.J by linarith)
            (n := (n + 4) * C₀ + 20)]
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow]; push_cast; ring_nf; rfl
  · calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * s.J ^ (C₀ * (n + 3) + 20) := by ring
      _ ≤ s.J ^ C₀ * s.J ^ (C₀ * (n + 3) + 20) := by
          gcongr
          exact h2.trans (le_self_pow₀ (by linarith) (by omega))
      _ = s.J ^ ((n + 4) * C₀ + 20) := by ring
      _ ≤ s.algebraMapIdentity n C₀ := hb
theorem existsAtTopLog {p : Sc → Prop} (h : ∀ᶠ s in subIff_2, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := iffSubIffSubring.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).bound one_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop (C + 2), eventually_ge_atTop 0]
    with J hJImpl hL hJ0Impl l hl1Impl hl2Impl
  have hL2 : (2 : ℝ) ≤ Real.log J := le_trans (by simp) hL
  have hlowImpl : Real.log J ^ C ≤ l := by
    refine le_trans ?_ hl1Impl
    rw [le_div_iff₀ two_pos]
    calc Real.log J ^ C * 2 ≤ Real.log J ^ C * Real.log J := by gcongr
      _ = Real.log J ^ (C + 1) := (pow_succ _ _).symm
      _ ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
  refine hC ⟨J, l⟩ ⟨by show (C : ℝ) ≤ Real.log J; linarith, hlowImpl, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C :=
      pow_le_pow_left₀ ((by positivity : (0 : ℝ) ≤ _).trans hlowImpl) hl2Impl C
    _ = Real.log J ^ (b * C) := (pow_mul _ _ _).symm
    _ ≤ J := (le_abs_self _).trans (by simpa [abs_of_nonneg hJ0Impl] using hJImpl)
def submoduleInProof_12 (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem submoduleInProof_12.injectiveGt_10 (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : submoduleInProof_12 C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem submoduleInProof_12.iccIffSubmodule {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : submoduleInProof_12 C₀ J, p.1.1 = q := by
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨⟨⟨p, hp⟩, h1, h2⟩, rfl⟩
    exact ⟨⟨h1, (Nat.le_floor_iff' hp.ne_zero).2 h2⟩, hp⟩
theorem submoduleInProof_12.adjoinIntegralClosure (C₀ : ℕ) (J : ℝ) : Finite (submoduleInProof_12 C₀ J) :=
  Finite.of_injective (β := (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime)
    (fun p => ⟨p.1.1, submoduleInProof_12.iccIffSubmodule.2 ⟨p, rfl⟩⟩)
    fun _ _ h => submoduleInProof_12.injectiveGt_10 C₀ J (congrArg Subtype.val h :)
instance (C₀ : ℕ) (J : ℝ) : Finite (submoduleInProof_12 C₀ J) := submoduleInProof_12.adjoinIntegralClosure C₀ J
def instProperSpaceMatrix (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem submoduleInProof_12.finrankLeNcard {C₀ : ℕ} {J : ℝ} (T : Finset (submoduleInProof_12 C₀ J)) : T.card ≤ instProperSpaceMatrix C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => submoduleInProof_12.iccIffSubmodule.2 ⟨p, rfl⟩)
    (submoduleInProof_12.injectiveGt_10 C₀ J).injOn
def EvalGtNcardCondition {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : submoduleInProof_12 C₀ J → Prop) : Prop :=
  ∃ supportLeLog : Finset ℕ, (supportLeLog.card : ℝ) ≤ ε * instProperSpaceMatrix C₀ J ∧ ∀ p : submoduleInProof_12 C₀ J, p.1.1 ∉ supportLeLog → Q p
namespace EvalGtNcardCondition
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : submoduleInProof_12 C₀ J → Prop}
theorem filterCondition (hε : 0 ≤ ε) (h : ∀ p, Q p) : EvalGtNcardCondition ε Q :=
  ⟨∅, by simpa using mul_nonneg hε (Nat.cast_nonneg (instProperSpaceMatrix C₀ J)), fun p _ => h p⟩
theorem mono (h : EvalGtNcardCondition ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : EvalGtNcardCondition ε' Q' :=
  let ⟨supportLeLog, hb, hq⟩ := h
  ⟨supportLeLog, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (hq p hp)⟩
theorem imageLeTrans (T : Finset (submoduleInProof_12 C₀ J)) (hT : (T.card : ℝ) ≤ ε * instProperSpaceMatrix C₀ J)
    (h : ∀ p ∉ T, Q p) : EvalGtNcardCondition ε Q :=
  ⟨T.image fun p => p.1.1, (Nat.cast_le.2 Finset.card_image_le).trans hT,
    fun p hp => h p fun hT' => hp (Finset.mem_image_of_mem _ hT')⟩
theorem depGt (h : EvalGtNcardCondition ε Q) (h' : EvalGtNcardCondition ε' Q') : EvalGtNcardCondition (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, hq⟩ := h
  obtain ⟨b', hb', hq'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · calc ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ (ε + ε') * instProperSpaceMatrix C₀ J := by rw [add_mul]; exact add_le_add hb hb'
  · simp only [Finset.mem_union, not_or] at hp
    exact ⟨hq p hp.1, hq' p hp.2⟩
theorem mulGt_4 {N : ℕ} {Q : Fin N → submoduleInProof_12 C₀ J → Prop} (h : ∀ i, EvalGtNcardCondition ε (Q i)) :
    EvalGtNcardCondition (N * ε) fun p => ∀ i, Q i p := by
  choose supportLeLog hb hq using h
  refine ⟨Finset.univ.biUnion supportLeLog, ?_,
    fun p hp i => hq i p fun h => hp (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)⟩
  calc ((Finset.univ.biUnion supportLeLog).card : ℝ) ≤ ∑ i, ((supportLeLog i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * instProperSpaceMatrix C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * instProperSpaceMatrix C₀ J := by simp; ring
theorem jLeFinrank (h : EvalGtNcardCondition ε Q) (hε : ε < 1) (hn : 0 < instProperSpaceMatrix C₀ J) : ∃ p, Q p := by
  obtain ⟨supportLeLog, hb, hq⟩ := h
  have : supportLeLog.card < instProperSpaceMatrix C₀ J := mod_cast hb.trans_lt (mul_lt_of_lt_one_left (mod_cast hn) hε)
  obtain ⟨q, hq', hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card this
  obtain ⟨p, rfl⟩ := submoduleInProof_12.iccIffSubmodule.1 hq'
  exact ⟨p, hq p hqb⟩
theorem ofFiniteSubmodule (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B)
    (hB : 2 * B ≤ ε * δ * instProperSpaceMatrix C₀ J) :
    EvalGtNcardCondition (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (submoduleInProof_12 C₀ J)
  set T := Finset.univ.filter fun p : submoduleInProof_12 C₀ J => δ < f p.1
  refine imageLeTrans T ?_ fun p hp => by simpa [T] using hp
  have key : (T.card : ℝ) * (δ / 2) ≤ B := calc
    (T.card : ℝ) * (δ / 2) = ∑ _p ∈ T, δ / 2 := by simp
    _ ≤ ∑ p ∈ T, f p.1 * Real.log (p.1 : ℕ) := Finset.sum_le_sum fun p hp => by
        have hf : δ < f p.1 := (Finset.mem_filter.1 hp).2
        have hl : Real.log 2 ≤ Real.log (p.1 : ℕ) :=
          Real.log_le_log two_pos (by exact_mod_cast p.1.2.two_le)
        nlinarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_left hl hδ.le]
    _ = ∑ q ∈ T.image (·.1), f q * Real.log (q : ℕ) :=
        (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
          fun _ _ _ _ => Subtype.ext).symm
    _ ≤ B := h _
  nlinarith
theorem coeffBound {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * instProperSpaceMatrix C₀ J) :
    EvalGtNcardCondition (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m :=
  ⟨m.natAbs.primeFactors, (UltrafilterTendstoAtTopRepData.primeFactorsBound (Int.natAbs_ne_zero.2 hm)).trans
      (by simpa using h),
    fun p hp hd => hp (Nat.mem_primeFactors.2
      ⟨p.1.2, Int.ofNat_dvd_left.1 hd, Int.natAbs_ne_zero.2 hm⟩)⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → submoduleInProof_12 C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀)
    (hε : 0 < ε) (hB : EvalGtNcardCondition ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ EvalGtNcardCondition (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (submoduleInProof_12 C₀ J)
  set G := Finset.univ.filter fun p : submoduleInProof_12 C₀ J => (𝔼 θ, f θ p) ≤ B
  obtain ⟨θ, h1, h2⟩ := UltrafilterTendstoAtTopRepData.mulBoundInProof_103 f₀ (fun θ => ∑ p ∈ G, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ (B := G.card * B) (by
      rw [Finset.expect_sum_comm]
      simpa using Finset.sum_le_sum fun p (hp : p ∈ G) =>
        (by simpa [G] using hp : (𝔼 θ, f θ p) ≤ B))
  refine ⟨θ, h1, ?_⟩
  rcases lt_or_ge B 0 with hB0 | hB0
  · exact hB.mono (by linarith) fun p hp =>
      absurd (Finset.expect_nonneg fun θ _ => h θ p) (by linarith)
  refine ((imageLeTrans (G.filter fun p : submoduleInProof_12 C₀ J => 3 * B / ε < f θ p) ?_
    (Q := fun p => (𝔼 θ, f θ p) ≤ B → f θ p ≤ 3 * B / ε) ?_).depGt hB).mono le_rfl
      fun p hp => hp.1 hp.2
  · refine UltrafilterTendstoAtTopRepData.filterLeM G _ (fun p _ => h θ p) (by positivity) (by positivity) ?_
    calc ∑ p ∈ G, f θ p ≤ 3 * (G.card * B) := h2
      _ ≤ 3 * (instProperSpaceMatrix C₀ J * B) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast submoduleInProof_12.finrankLeNcard G) hB0) (by norm_num)
      _ = 3 * B / ε * (ε * instProperSpaceMatrix C₀ J) := by field_simp
  · exact fun p hp hpB => by simpa [G, hpB] using hp
end EvalGtNcardCondition
theorem powBoundInProof_30 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, s.J ^ 9 ≤ instProperSpaceMatrix C₀ s.J := by
  filter_upwards [cBound (361 ^ 2)] with s hJImpl
  have hx : s.J ^ 10 ≤ s.J ^ C₀ := pow_le_pow_right₀ (le_trans (by norm_num) hJImpl) h
  have h2 : (2 : ℝ) ≤ s.J ^ C₀ :=
    le_trans (by linarith) ((le_self_pow₀ (le_trans (by norm_num) hJImpl) (by norm_num)).trans hx)
  refine (UltrafilterTendstoAtTopRepData.powLeIocFilter (n := ⌊s.J ^ C₀⌋₊) hJImpl (hx.trans ?_)).trans
    (Nat.cast_le.2 (Finset.card_le_card ?_))
  · linarith [Nat.lt_floor_add_one (s.J ^ C₀)]
  · intro q hq
    simp only [UltrafilterTendstoAtTopRepData.iocFilter, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    refine ⟨⟨Nat.ceil_le.2 ((Nat.lt_floor_add_one _).le.trans ?_), Nat.le_floor ?_⟩, hq.2⟩
    · exact_mod_cast Nat.succ_le_of_lt hq.1.1
    · calc (q : ℝ) ≤ (2 * ⌊s.J ^ C₀⌋₊ : ℕ) := by exact_mod_cast hq.1.2
        _ ≤ 2 * s.J ^ C₀ := by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ s.J ^ C₀)]
theorem valuePos_13 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, 0 < instProperSpaceMatrix C₀ s.J := by
  filter_upwards [powBoundInProof_30 h, lamBound_2] with s h1 h2
  exact_mod_cast (pow_pos (by linarith [h2.1, h2.2.1, h2.2.2]) 9).trans_le h1
end ArithmeticProofFramework.ResidueGeometry
