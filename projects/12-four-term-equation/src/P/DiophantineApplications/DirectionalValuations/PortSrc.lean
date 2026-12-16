import P.DiophantineApplications.DirectionalValuations.SrcEdge

noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Arithmetic.FourTermSeventhPowers
open Classical

namespace baseSubalgebra

def SrcSubMembershipConstSrcData {F : Type} [Field F] (T : Set F) (w w' : Valuation F Γ) : Prop :=
  ∃ len : ℝ, 0 < len ∧ ∀ g ∈ T, primrecSucc (w' g) = -primrecSucc (w g) ∧ logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g) ∧
    (w g ≤ 1 ↔ w' g ≤ 1)

theorem lenInProof_7 {F : Type} [Field F] {T : Set F} {w w' : Valuation F Γ} (h : SrcSubMembershipConstSrcData T w w') :
    SrcSubMembershipConstSrcData T w' w := by
  obtain ⟨len, hl, h⟩ := h
  refine ⟨len, hl, fun g hg => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h g hg
  refine ⟨by rw [h1]; ring, ?_, h3.symm⟩
  rw [h2, h1]
  push_cast
  ring

structure cardCharZero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D)
    (base : Set F) (T : A.I × PadicAlgCl p → Set F) (j : A.I) where
  V : Type
  finite : Finite V
  S : V → DualNumberInProof p (PadicAlgCl p) F D
  src : (Σ x, (S x).Dir) → A.I × PadicAlgCl p
  mvPolynomialEqLam : ∀ e, A.SubmoduleMatrixCondition_3 (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  edge : ∀ e e', Edge e e' → src e = src e' ∧ SrcSubMembershipConstSrcData (T (src e)) ((S e.1).w e.2) ((S e'.1).w e'.2)
  port : Bool → Σ x, (S x).Dir
  hSrcIdentity : ∀ b, src (port b) = (j, 0)
  link : ∀ b, (b = false → A.c j ≠ 0) → ∀ w, (A.H j).Germ b w →
    SrcSubMembershipConstSrcData (T (j, 0)) w ((S (port b).1).w (port b).2)
  kinds : ∀ e, (∃ e', Edge e e') ∨ (∃ b, (b = false → A.c j ≠ 0) ∧ e = port b) ∨
    A.HyperbolicNumberFieldCondition base (src e) ((S e.1).w e.2) ∨ A.PlacePrimrecSuccCondition_2 (T (src e)) (src e) ((S e.1).w e.2)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) (port true).1 x
  core : V → Prop
  up : ∀ x, (S x).Dir
  toFunInvFun : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ MeasureSubgroupEquivCondition (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = toFunInvFun e.1 b)
  hNeInProof_4 : ∀ b, (b = false → A.c j ≠ 0) →
    (¬ core (port b).1 ∧ (port b).2 = up (port b).1) ∨
    (A.c j ≠ 0 ∧ core (port b).1 ∧ MeasureSubgroupEquivCondition (S (port b).1) (port b).2 ∧
      A.drop (j, 0) ((S (port b).1).w (port b).2) ≤ 0 ∧ ∃ b', (port b).2 = toFunInvFun (port b).1 b')
  subCard : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, ∀ a, subalgebraInProof (A.c j) a → 0 < primrecSucc ((A.H j).u a (g / h)) →
    ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ a, subalgebraInProof (A.c j) a → (∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0) →
    ∃ e, src e = (j, a) ∧ A.PlacePrimrecSuccCondition_2 (T (j, a)) (j, a) ((S e.1).w e.2)

section Cut
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : GenIndexLocRedData l D) (j : A.I)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def SubmoduleMvPolynomialCondition (c a ρ : K) (o : Bool) : Prop := (subalgebraInProof c a ∨ a = 0) ∧ ρ ≠ 0 ∧
  if o then ‖ρ‖ < 1 ∧ ‖c‖ ≤ max ‖a‖ ‖ρ‖ else ‖ρ‖ ≤ 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖
def NumberFieldCloseLogHeightSetupData (a ρ : K) (o : Bool) (w : Valuation F Γ) : Prop := ∀ g, g ≠ 0 → ∃ ε > (0 : ℝ), ∀ σ, IntegralIdentityLogCondition (A.c j) a σ →
  (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) → |Real.log ‖σ‖ - Real.log ‖ρ‖| < ε →
  logLeNatAbs ((A.H j).v a σ g) = logLeNatAbs (w g) - primrecSucc (w g) * |Real.log ‖σ‖ - Real.log ‖ρ‖|

structure DualNumberDirTopPortData (a ρ : K) (pick : K → K) where
  S : DualNumberInProof p K F D
  isMaximalIffAlgebraMap : S.Dir → K
  top : S.Dir
  totalDegreeIffEval : K → S.Dir
  finsuppStrictBound : S.finsuppStrictBound = (A.H j).v a ρ
  side : ∀ d, NumberFieldCloseLogHeightSetupData A j (isMaximalIffAlgebraMap d) ρ (d = top) (S.w d) ∧ S.δ d = (A.H j).δ (isMaximalIffAlgebraMap d)
  hTopEqA : isMaximalIffAlgebraMap top = a
  hTopDistinct : ∀ b, ‖b - a‖ ≤ ‖ρ‖ → totalDegreeIffEval b ≠ top ∧ isMaximalIffAlgebraMap (totalDegreeIffEval b) = pick b
  all : ∀ d, d ≠ top → ‖isMaximalIffAlgebraMap d - a‖ ≤ ‖ρ‖ ∧ d = totalDegreeIffEval (isMaximalIffAlgebraMap d)

namespace dropBound_2

theorem multiplicativeIdentity {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem valuationIffComap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' ≤ primrecSucc γ) := by
  rw [multiplicativeIdentity h, multiplicativeIdentity h', WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_le_toLex, neg_le_neg_iff]
  simp [logLeNatAbs, primrecSucc]

theorem mulBoundInProof_5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by
  simp only [logLeNatAbs, one_ne_zero, ↓reduceDIte]
  rfl

theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  simp only [primrecSucc, one_ne_zero, ↓reduceDIte]
  rfl

theorem iffHoLtOrEq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = 0) (ho' : primrecSucc γ' = 0) :
    γ ≤ γ' ↔ logLeNatAbs γ ≤ logLeNatAbs γ' := by
  rw [valuationIffComap h h', ho, ho']
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩

theorem xEqY_2 {v : Valuation F Γ} {x y : F} (h : v (x / y - 1) < 1) : v x = v y := by
  have h1 : v (x / y) = 1 := by
    have := Valuation.map_add_eq_of_lt_right v (x := x / y - 1) (y := 1) (by simpa using h)
    simpa using this
  have hy : v y ≠ 0 := by
    intro hy
    rw [Valuation.zero_iff] at hy
    simp [hy] at h1
  rw [map_div₀] at h1
  exact (div_eq_one_iff_eq hy).1 h1

theorem aevalIdentity_16 {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h : r₁ < r₂) (h1 : r₂ ≤ 1) :
    ∃ x : K, r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by
  obtain ⟨π, hValueNeZero, primrecSuccPolynomial⟩ := NormedField.exists_norm_lt_one K
  have hr₂ : 0 < r₂ := h0.trans h
  have hq0Impl : 0 ≤ r₁ / r₂ := (div_pos h0 hr₂).le
  have hq : r₁ / r₂ < 1 := (div_lt_one hr₂).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hValueNeZero hq
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq π n.succ_pos
  have hynImpl : ‖y‖ ^ (n + 1) = ‖π‖ := by rw [← norm_pow, hy]
  have hs1 : ‖y‖ < 1 := by
    by_contra hc
    push_neg at hc
    have := one_le_pow₀ (n := n + 1) hc
    linarith
  have hsq : r₁ / r₂ < ‖y‖ := by
    by_contra hc
    push_neg at hc
    have h2 := pow_le_pow_left₀ (norm_nonneg y) hc (n + 1)
    have h3 : (r₁ / r₂) ^ (n + 1) ≤ (r₁ / r₂) ^ n := pow_le_pow_of_le_one hq0Impl hq.le (Nat.le_succ n)
    linarith
  have hs0 : 0 < ‖y‖ := hq0Impl.trans_lt hsq
  have ex : ∃ k : ℕ, ‖y‖ ^ k < r₂ := exists_pow_lt_of_lt_one hr₂ hs1
  refine ⟨y ^ Nat.find ex, ?_, by rw [norm_pow]; exact Nat.find_spec ex⟩
  have hk : Nat.find ex ≠ 0 := by
    intro hk
    have := Nat.find_spec ex
    rw [hk, pow_zero] at this
    linarith
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hminImpl : r₂ ≤ ‖y‖ ^ k := by
    have := Nat.find_min ex (m := k) (by omega)
    push_neg at this
    exact this
  rw [norm_pow, hk', pow_succ]
  have : r₁ / r₂ * r₂ = r₁ := div_mul_cancel₀ _ hr₂.ne'
  nlinarith

theorem isOpenMemTarget {c a ρ : K} {o : Bool} (h : SubmoduleMvPolynomialCondition c a ρ o) {m : ℝ} (hm : 0 < m) :
    ∃ σ, IntegralIdentityLogCondition c a σ ∧ (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) ∧
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < m := by
  obtain ⟨hinImpl, hρ, ho⟩ := h
  have kInProof : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  cases o
  · simp only [Bool.false_eq_true, ite_false] at ho ⊢
    set r₁ := max (‖ρ‖ * Real.exp (-m)) (if ‖c‖ < ‖ρ‖ then ‖c‖ else 0) with hr₁
    have h1 : 0 < r₁ := lt_max_of_lt_left (mul_pos kInProof (Real.exp_pos _))
    have he : Real.exp (-m) < 1 := by
      have := Real.exp_lt_exp.2 (show -m < 0 by linarith)
      simpa using this
    have h2 : r₁ < ‖ρ‖ := by
      refine max_lt (by nlinarith) ?_
      split_ifs with hc
      · exact hc
      · exact kInProof
    obtain ⟨σ, hs1, hs2Impl⟩ := aevalIdentity_16 (p := p) h1 h2 ho.1
    have algebraMapInProof_146 : 0 < ‖σ‖ := h1.trans hs1
    refine ⟨σ, ⟨hinImpl, norm_pos_iff.1 algebraMapInProof_146, hs2Impl.trans_le ho.1, ?_⟩, hs2Impl, ?_⟩
    · by_cases hc : ‖c‖ < ‖ρ‖
      · have : ‖c‖ ≤ r₁ := by
          rw [hr₁, ite_eq_left_iff.mpr (fun h' => absurd hc h')]
          exact le_max_right _ _
        exact lt_max_of_lt_right (this.trans_lt hs1)
      · have : ‖c‖ < ‖a‖ := by
          rcases lt_max_iff.1 ho.2 with h | h
          · exact h
          · exact absurd h hc
        exact lt_max_of_lt_left this
    · have hl : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log algebraMapInProof_146 hs2Impl
      have hl2Impl : Real.log (‖ρ‖ * Real.exp (-m)) < Real.log ‖σ‖ :=
        Real.log_lt_log (mul_pos kInProof (Real.exp_pos _)) ((le_max_left _ _).trans_lt hs1)
      rw [Real.log_mul kInProof.ne' (Real.exp_pos _).ne', Real.log_exp] at hl2Impl
      rw [abs_sub_lt_iff]
      constructor <;> linarith
  · simp only [ite_true] at ho ⊢
    have he : 1 < Real.exp m := by
      have := Real.exp_lt_exp.2 hm
      simpa using this
    have h2 : ‖ρ‖ < min 1 (‖ρ‖ * Real.exp m) := lt_min ho.1 (by nlinarith)
    obtain ⟨σ, hs1, hs2Impl⟩ := aevalIdentity_16 (p := p) kInProof h2 (min_le_left _ _)
    have algebraMapInProof_146 : 0 < ‖σ‖ := kInProof.trans hs1
    refine ⟨σ, ⟨hinImpl, norm_pos_iff.1 algebraMapInProof_146, hs2Impl.trans_le (min_le_left _ _), ?_⟩, hs1, ?_⟩
    · rcases hinImpl with ⟨-, hc0 | hca⟩ | rfl
      · rw [hc0, norm_zero]
        exact lt_max_of_lt_right algebraMapInProof_146
      · exact lt_max_of_lt_left hca
      · have := ho.2
        rw [norm_zero, max_eq_right (norm_nonneg _)] at this ⊢
        exact this.trans_lt hs1
    · have hl : Real.log ‖ρ‖ < Real.log ‖σ‖ := Real.log_lt_log kInProof hs1
      have hl2Impl : Real.log ‖σ‖ < Real.log (‖ρ‖ * Real.exp m) :=
        Real.log_lt_log algebraMapInProof_146 (hs2Impl.trans_le (min_le_right _ _))
      rw [Real.log_mul kInProof.ne' (Real.exp_pos _).ne', Real.log_exp] at hl2Impl
      rw [abs_sub_lt_iff]
      constructor <;> linarith

end dropBound_2

namespace dropBound_2

theorem valuationIdentity_5 {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : SubmoduleMvPolynomialCondition (A.c j) a ρ o)
    (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) {g : F} (hg : g ≠ 0) {α β δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ σ, IntegralIdentityLogCondition (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → logLeNatAbs ((A.H j).v a σ g) = α + β * Real.log ‖σ‖) :
    (primrecSucc (w g) : ℝ) = if o then -β else β := by
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨σ₁, ha₁, hs₁, hl₁⟩ := isOpenMemTarget (p := p) h (lt_min hε hδ)
  have hp₁ : 0 < ‖σ₁‖ := norm_pos_iff.2 ha₁.2.1
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hNeInProof : Real.log ‖σ₁‖ ≠ Real.log ‖ρ‖ := by
    intro he
    have := Real.log_injOn_pos (Set.mem_Ioi.2 hp₁) (Set.mem_Ioi.2 hρ) he
    cases o
    · simp only [Bool.false_eq_true, ite_false] at hs₁
      linarith
    · simp only [ite_true] at hs₁
      linarith
  have ht₁ : 0 < |Real.log ‖σ₁‖ - Real.log ‖ρ‖| := abs_pos.2 (sub_ne_zero.2 hNeInProof)
  obtain ⟨σ₂, ha₂, hs₂, hl₂⟩ := isOpenMemTarget (p := p) h ht₁
  have hp₂ : 0 < ‖σ₂‖ := norm_pos_iff.2 ha₂.2.1
  have e₁ := hs σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_left _ _))
  have f₁ := hf σ₁ ha₁ hs₁ (hl₁.trans_le (min_le_right _ _))
  have e₂ := hs σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_left _ _)))
  have f₂ := hf σ₂ ha₂ hs₂ (hl₂.trans (hl₁.trans_le (min_le_right _ _)))
  cases o
  · simp only [Bool.false_eq_true, ite_false] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖σ₁‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₁ hs₁
    have l₂ : Real.log ‖σ₂‖ < Real.log ‖ρ‖ := Real.log_lt_log hp₂ hs₂
    rw [abs_of_neg (sub_neg.2 l₁)] at e₁ hl₂
    rw [abs_of_neg (sub_neg.2 l₂)] at e₂ hl₂
    have key : (β - primrecSucc (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith
  · simp only [ite_true] at hs₁ hs₂ ⊢
    have l₁ : Real.log ‖ρ‖ < Real.log ‖σ₁‖ := Real.log_lt_log hρ hs₁
    have l₂ : Real.log ‖ρ‖ < Real.log ‖σ₂‖ := Real.log_lt_log hρ hs₂
    rw [abs_of_pos (sub_pos.2 l₁)] at e₁ hl₂
    rw [abs_of_pos (sub_pos.2 l₂)] at e₂ hl₂
    have key : (β + primrecSucc (w g)) * (Real.log ‖σ₁‖ - Real.log ‖σ₂‖) = 0 := by
      linear_combination f₁.symm.trans e₁ - f₂.symm.trans e₂
    rcases mul_eq_zero.1 key with k | k
    · linarith
    · linarith

theorem mono {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : SubmoduleMvPolynomialCondition (A.c j) a ρ o)
    (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) (g g' : F)
    (hle : ∀ σ, IntegralIdentityLogCondition (A.c j) a σ → (A.H j).v a σ g ≤ (A.H j).v a σ g') : w g ≤ w g' := by
  by_cases hg : g = 0
  · simp [hg]
  have hg0 : ∀ σ, (A.H j).v a σ g ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg
  by_cases hg' : g' = 0
  · obtain ⟨σ, ha, -, -⟩ := isOpenMemTarget (p := p) h one_pos
    have := hle σ ha
    rw [hg', map_zero, le_zero_iff] at this
    exact absurd this (hg0 σ)
  have hDivNeZeroDistinct : ∀ σ, (A.H j).v a σ g' ≠ 0 := fun σ => (Valuation.ne_zero_iff _).2 hg'
  obtain ⟨ε, hε, hs⟩ := hw g hg
  obtain ⟨ε', hε', hs'⟩ := hw g' hg'
  have key : ∀ m, 0 < m → ∃ t : ℝ, 0 < t ∧ t < m ∧
      logLeNatAbs (w g) - primrecSucc (w g) * t ≤ logLeNatAbs (w g') - primrecSucc (w g') * t := by
    intro m hm
    obtain ⟨σ, ha, hsdImpl, hl⟩ := isOpenMemTarget (p := p) h (lt_min hm (lt_min hε hε'))
    refine ⟨|Real.log ‖σ‖ - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 ?_),
      hl.trans_le (min_le_left _ _), ?_⟩
    · intro he
      have := Real.log_injOn_pos (Set.mem_Ioi.2 (norm_pos_iff.2 ha.2.1))
        (Set.mem_Ioi.2 (norm_pos_iff.2 h.2.1)) he
      cases o
      · simp only [Bool.false_eq_true, ite_false] at hsdImpl
        linarith
      · simp only [ite_true] at hsdImpl
        linarith
    · have hl' := hl.trans_le (min_le_right _ _)
      rw [← hs σ ha hsdImpl (hl'.trans_le (min_le_left _ _)),
        ← hs' σ ha hsdImpl (hl'.trans_le (min_le_right _ _)),
        ← iffHoLtOrEq (hg0 σ) (hDivNeZeroDistinct σ) ((A.H j).real _ _ _) ((A.H j).real _ _ _)]
      exact hle σ ha
  rw [valuationIffComap ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hg')]
  by_contra hn
  push_neg at hn
  obtain ⟨h1, h2⟩ := hn
  rcases h1.lt_or_eq with h1 | h1
  · set x : ℝ := (primrecSucc (w g) : ℝ) - primrecSucc (w g')
    set d := logLeNatAbs (w g) - logLeNatAbs (w g')
    have hd : 0 < d := sub_pos.2 h1
    obtain ⟨t, ht, htm, hk⟩ := key (d / (|x| + 1)) (div_pos hd (by positivity))
    rw [lt_div_iff₀ (by positivity)] at htm
    have : x * t ≤ |x| * t := mul_le_mul_of_nonneg_right (le_abs_self x) ht.le
    nlinarith
  · have h3 := h2 h1.symm
    obtain ⟨t, ht, -, hk⟩ := key 1 one_pos
    have h4 : ((primrecSucc (w g) : ℤ) : ℝ) < primrecSucc (w g') := by exact_mod_cast h3
    rw [h1] at hk
    nlinarith

theorem subIdentity_258 {a σ : K} (hσ : IntegralIdentityLogCondition (A.c j) a σ) :
    (A.H j).v a σ (A.z j - ι a) = (A.H j).v a σ (ι σ) := by
  have := (A.H j).algebraicIndependentIdentity a σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
    Polynomial.coeff_X_one, map_one] at this
  have hs : (A.H j).v a σ (ι σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact hσ.2.1
  rw [map_div₀] at this
  exact (div_eq_one_iff_eq hs).1 this

theorem logIdentity_207 (a σ t : K) : logLeNatAbs ((A.H j).v a σ (ι t)) = Real.log ‖t‖ := (A.H j).norm a σ t

end dropBound_2

namespace dropBound_2

theorem logIdentity_199 {a σ : K} (hσ : IntegralIdentityLogCondition (A.c j) a σ) :
    logLeNatAbs ((A.H j).v a σ (A.z j)) = Real.log (max ‖a‖ ‖σ‖) := by
  by_cases ha : a = 0
  · subst ha
    have := subIdentity_258 A j hσ
    rw [map_zero, sub_zero] at this
    rw [this, logIdentity_207, norm_zero, max_eq_right (norm_nonneg _)]
  have algebraMapInProof_146 : σ ≠ 0 := hσ.2.1
  have hsn : (A.H j).v a σ (ι σ) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact algebraMapInProof_146
  set b := a / σ with hb
  have hb0Impl : b ≠ 0 := div_ne_zero ha algebraMapInProof_146
  have hg := (A.H j).algebraicIndependentIdentity a σ hσ (Polynomial.X + Polynomial.C b)
  have e1 : Polynomial.aeval ((A.z j - ι a) / ι σ) (Polynomial.X + Polynomial.C b) =
      A.z j / ι σ := by
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, hb, map_div₀]
    rw [← add_div, sub_add_cancel]
  have hcf : ∀ n, (Polynomial.X + Polynomial.C b).coeff n =
      (if n = 1 then 1 else 0) + (if n = 0 then b else 0) := by
    intro n
    simp [Polynomial.coeff_X, Polynomial.coeff_C, eq_comm]
  have hsup : (Polynomial.X + Polynomial.C b).support.sup
      (fun n => (A.H j).v a σ (ι ((Polynomial.X + Polynomial.C b).coeff n))) =
      max ((A.H j).v a σ (ι b)) 1 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro n _
      rw [hcf]
      rcases n with _ | _ | n
      · simp
      · simp
      · simp
    · apply max_le
      · have h0 : (0 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simpa using hb0Impl
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          (ι ((Polynomial.X + Polynomial.C b).coeff n))) h0
        simpa [hcf] using this
      · have h1 : (1 : ℕ) ∈ (Polynomial.X + Polynomial.C b).support := by
          rw [Polynomial.mem_support_iff, hcf]
          simp
        have := Finset.le_sup (f := fun n => (A.H j).v a σ
          (ι ((Polynomial.X + Polynomial.C b).coeff n))) h1
        simpa [hcf] using this
  rw [e1, hsup, map_div₀] at hg
  have hbnImpl : (A.H j).v a σ (ι b) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero]
    exact hb0Impl
  have hCardEqLeAddRight : 0 < ‖σ‖ := norm_pos_iff.2 algebraMapInProof_146
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hNormNeNe_2 : ‖b‖ = ‖a‖ / ‖σ‖ := by rw [hb, norm_div]
  rcases le_total ‖a‖ ‖σ‖ with hle | hle
  · have hvImpl : (A.H j).v a σ (ι b) ≤ 1 := by
      rw [iffHoLtOrEq hbnImpl one_ne_zero ((A.H j).real _ _ _) normRightCongrRight, logIdentity_207, valueEqZero_15]
      apply Real.log_nonpos (norm_nonneg _)
      rw [hNormNeNe_2]
      exact div_le_one_of_le₀ hle hCardEqLeAddRight.le
    rw [max_eq_right hvImpl] at hg
    rw [(div_eq_one_iff_eq hsn).1 hg, logIdentity_207, max_eq_right hle]
  · have hvImpl : 1 ≤ (A.H j).v a σ (ι b) := by
      rw [iffHoLtOrEq one_ne_zero hbnImpl normRightCongrRight ((A.H j).real _ _ _), logIdentity_207, valueEqZero_15]
      apply Real.log_nonneg
      rw [hNormNeNe_2]
      exact (one_le_div hCardEqLeAddRight).2 hle
    rw [max_eq_left hvImpl, hb, map_div₀, map_div₀] at hg
    rw [div_left_inj' hsn] at hg
    rw [hg, logIdentity_207, max_eq_left hle]

end dropBound_2

namespace dropBound_2

theorem primrecSuccIdentity_32 {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : SubmoduleMvPolynomialCondition (A.c j) a ρ o)
    (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) :
    (primrecSucc (w (D (A.z j))) = 0 ∨ primrecSucc (w (D (A.z j))) = primrecSucc (w (A.z j - ι a))) ∧
      (A.c j ≠ 0 → a = 0 → primrecSucc (w (D (A.z j))) = primrecSucc (w (A.z j - ι a))) := by
  obtain ⟨κ, hκ, hst⟩ := A.dirInProof j
  have hρ : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hDz : D (A.z j) ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := isOpenMemTarget (p := p) h one_pos
    intro he
    have := hst a σ ha
    rw [he, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hL : ∀ σ, IntegralIdentityLogCondition (A.c j) a σ → logLeNatAbs ((A.H j).v a σ (D (A.z j))) =
      Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log (max ‖a‖ ‖σ‖) := by
    intro σ ha
    have e := xEqY_2 (hst a σ ha)
    have hNeInProof : (A.H j).v a σ (ι κ * if A.c j = 0 then 1 else A.z j) ≠ 0 := by
      rw [← e, Valuation.ne_zero_iff]
      exact hDz
    rw [map_mul] at hNeInProof
    rw [e, map_mul, mulBoundInProof_5 (left_ne_zero_of_mul hNeInProof) (right_ne_zero_of_mul hNeInProof), logIdentity_207]
    split_ifs
    · rw [map_one, valueEqZero_15]
    · rw [logIdentity_199 A j ha]
  have hz0Impl : A.z j - ι a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := isOpenMemTarget (p := p) h one_pos
    intro he
    have := subIdentity_258 A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero ι).2 ha.2.1)) this.symm
  have h1 := valuationIdentity_5 A j h hw hz0Impl (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [subIdentity_258 A j ha, logIdentity_207]; ring)
  have one : ∀ δ, 0 < δ → (∀ σ, IntegralIdentityLogCondition (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j ≠ 0 ∧ ‖a‖ ≤ ‖σ‖) →
      primrecSucc (w (D (A.z j))) = primrecSucc (w (A.z j - ι a)) := by
    intro δ hδ hσ
    have h2 := valuationIdentity_5 A j h hw hDz (α := Real.log ‖κ‖) (β := 1) hδ (fun σ ha hs hl => by
      obtain ⟨hc, hle⟩ := hσ σ ha hs hl
      rw [hL σ ha, max_eq_right hle]
      simp [hc])
    rw [← h1] at h2
    exact_mod_cast h2
  have zero : ∀ δ, 0 < δ → (∀ σ, IntegralIdentityLogCondition (A.c j) a σ → (if o then ‖ρ‖ < ‖σ‖ else ‖σ‖ < ‖ρ‖) →
      |Real.log ‖σ‖ - Real.log ‖ρ‖| < δ → A.c j = 0 ∨ ‖σ‖ ≤ ‖a‖) →
      primrecSucc (w (D (A.z j))) = 0 := by
    intro δ hδ hσ
    have h2 := valuationIdentity_5 A j h hw hDz (α := Real.log ‖κ‖ + if A.c j = 0 then 0 else Real.log ‖a‖)
      (β := 0) hδ (fun σ ha hs hl => by
        rw [hL σ ha]
        rcases hσ σ ha hs hl with hc | hle
        · simp [hc]
        · split_ifs
          · ring
          · rw [max_eq_left hle]
            ring)
    have : (primrecSucc (w (D (A.z j))) : ℝ) = 0 := by
      rw [h2]
      split_ifs <;> simp
    exact_mod_cast this
  by_cases hc : A.c j = 0
  · exact ⟨Or.inl (zero 1 one_pos fun _ _ _ _ => Or.inl hc), fun h' => absurd hc h'⟩
  by_cases ha0 : a = 0
  · have e := one 1 one_pos fun σ _ _ _ => ⟨hc, by rw [ha0, norm_zero]; exact norm_nonneg _⟩
    exact ⟨Or.inr e, fun _ _ => e⟩
  refine ⟨?_, fun _ h' => absurd h' ha0⟩
  have hap : 0 < ‖a‖ := norm_pos_iff.2 ha0
  rcases lt_trichotomy ‖a‖ ‖ρ‖ with hlt | heq | hgt
  · have differentiableOnEqExp : Real.log ‖a‖ < Real.log ‖ρ‖ := Real.log_lt_log hap hlt
    refine Or.inr (one _ (sub_pos.2 differentiableOnEqExp) fun σ ha _ hl => ⟨hc, ?_⟩)
    have hCardEqLeAddRight : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff hap hCardEqLeAddRight).1 (by linarith)).le
  · cases o
    · refine Or.inl (zero 1 one_pos fun σ _ hs _ => Or.inr ?_)
      simp only [Bool.false_eq_true, ite_false] at hs
      rw [heq]
      exact hs.le
    · refine Or.inr (one 1 one_pos fun σ _ hs _ => ⟨hc, ?_⟩)
      simp only [ite_true] at hs
      rw [heq]
      exact hs.le
  · have differentiableOnEqExp : Real.log ‖ρ‖ < Real.log ‖a‖ := Real.log_lt_log hρ hgt
    refine Or.inl (zero _ (sub_pos.2 differentiableOnEqExp) fun σ ha _ hl => Or.inr ?_)
    have hCardEqLeAddRight : 0 < ‖σ‖ := norm_pos_iff.2 ha.2.1
    rw [abs_sub_lt_iff] at hl
    exact ((Real.log_lt_log_iff hCardEqLeAddRight hap).1 (by linarith)).le

end dropBound_2

theorem dropBound_2 {a ρ : K} {o : Bool} {w : Valuation F Γ} (h : SubmoduleMvPolynomialCondition (A.c j) a ρ o) (hw : NumberFieldCloseLogHeightSetupData A j a ρ o w) :
    A.SubmoduleMatrixCondition_3 (j, a) w ∧ A.drop (j, a) w ≤ 1 ∧ (A.c j ≠ 0 → a = 0 → A.drop (j, a) w ≤ 0) ∧
      (o = true → A.drop (j, a) w ≤ 0) := by
  have hz0Impl : A.z j - ι a ≠ 0 := by
    obtain ⟨σ, ha, -, -⟩ := dropBound_2.isOpenMemTarget (p := p) h one_pos
    intro he
    have := dropBound_2.subIdentity_258 A j ha
    rw [he, map_zero] at this
    exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero ι).2 ha.2.1)) this.symm
  have h1 := dropBound_2.valuationIdentity_5 A j h hw hz0Impl (α := 0) (β := 1) one_pos
    (fun σ ha _ _ => by rw [dropBound_2.subIdentity_258 A j ha, dropBound_2.logIdentity_207]; ring)
  have hn1 : primrecSucc (w (A.z j - ι a)) = if o then -1 else 1 := by
    cases o
    · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
      exact_mod_cast h1
    · simp only [ite_true] at h1 ⊢
      exact_mod_cast h1
  obtain ⟨h2, h3⟩ := dropBound_2.primrecSuccIdentity_32 A j h hw
  have hd : A.drop (j, a) w = primrecSucc (w (A.z j - ι a)) - primrecSucc (w (D (A.z j))) := rfl
  refine ⟨⟨h.1, ?_, fun g g' hle => dropBound_2.mono A j h hw g g' hle⟩, ?_, ?_, ?_⟩
  · show Odd (primrecSucc (w (A.z j - ι a)))
    rw [hn1]
    cases o <;> decide
  · rw [hd]
    rcases h2 with e | e <;> rw [e] <;> cases o <;> simp [hn1]
  · intro hc ha
    rw [hd, h3 hc ha]
    simp
  · intro ho
    subst ho
    rw [hd]
    rcases h2 with e | e <;> rw [e] <;> simp [hn1]

theorem maxLtOfLtOfLe_2 {b : Bool} {w : Valuation F Γ} (hw : (A.H j).Germ b w) :
    NumberFieldCloseLogHeightSetupData A j 0 (if b then 1 else A.c j) (!b) w := by
  obtain ⟨hc, hw⟩ := hw
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hw g hg
  have hm0 : (0 : ℝ) < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm1 : max r (1 / 2) < (1 : ℝ) := max_lt hr1 (by norm_num)
  have hlm : Real.log (max r (1 / 2)) < 0 := Real.log_neg hm0 hm1
  refine ⟨-Real.log (max r (1 / 2)), by linarith, ?_⟩
  intro σ hσ hCardBound_12 hε
  have algebraMapInProof_146 : (0 : ℝ) < ‖σ‖ := norm_pos_iff.mpr hσ.2.1
  cases b with
  | true =>
    simp only [Bool.not_true, ite_true, norm_one, Real.log_one, sub_zero] at hCardBound_12 hε ⊢
    simp only [Bool.false_eq_true, ite_false] at hCardBound_12
    have differentiableOnEqExp : Real.log ‖σ‖ < 0 := Real.log_neg algebraMapInProof_146 hCardBound_12
    rw [abs_of_neg differentiableOnEqExp] at hε ⊢
    have hgt : max r (1 / 2) < ‖σ‖ := (Real.log_lt_log_iff hm0 algebraMapInProof_146).mp (by linarith)
    have h := hr σ hσ (by simpa using lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [ite_true] at h
    rw [h]
    ring
  | false =>
    have hc' : A.c j ≠ 0 := hc rfl
    have hc0 : (0 : ℝ) < ‖A.c j‖ := norm_pos_iff.mpr hc'
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at hCardBound_12 hε ⊢
    have differentiableOnEqExp : Real.log ‖A.c j‖ < Real.log ‖σ‖ := Real.log_lt_log hc0 hCardBound_12
    rw [abs_of_pos (by linarith)] at hε ⊢
    have hq0Impl : (0 : ℝ) < ‖A.c j‖ / ‖σ‖ := div_pos hc0 algebraMapInProof_146
    have algebraMapInProof_162 : Real.log (‖A.c j‖ / ‖σ‖) = Real.log ‖A.c j‖ - Real.log ‖σ‖ :=
      Real.log_div hc0.ne' algebraMapInProof_146.ne'
    have hgt : max r (1 / 2) < ‖A.c j‖ / ‖σ‖ :=
      (Real.log_lt_log_iff hm0 hq0Impl).mp (by rw [algebraMapInProof_162]; linarith)
    have h := hr σ hσ (by
      simp only [Bool.false_eq_true, ite_false, norm_div]
      exact lt_of_le_of_lt (le_max_left _ _) hgt)
    simp only [Bool.false_eq_true, ite_false, norm_div] at h
    rw [h, algebraMapInProof_162]
    ring


namespace baseInProof_18
open Polynomial

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem valueNeZero_93 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem multiplicativeEqR (x : ℝ) (k : ℤ) : logLeNatAbs (mk x k) = x := by
  unfold logLeNatAbs; rw [dif_neg (valueNeZero_93 x k)]; rfl

theorem primrecSuccIdentity_3 (x : ℝ) (k : ℤ) : primrecSucc (mk x k) = -k := by
  unfold primrecSucc; rw [dif_neg (valueNeZero_93 x k)]; rfl

theorem existsOfLexMultiplicative {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem multiplicativeIdentity {γ : Γ} (h : γ ≠ 0) : γ = mk (logLeNatAbs γ) (-primrecSucc γ) := by
  obtain ⟨x, k, rfl⟩ := existsOfLexMultiplicative h
  rw [multiplicativeEqR, primrecSuccIdentity_3, neg_neg]

theorem multiplicativeIff_2 {x y : ℝ} {k m : ℤ} : mk x k < mk y m ↔ x < y ∨ x = y ∧ k < m := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := multiplicativeEqR 0 0

theorem mulBoundInProof_5 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : logLeNatAbs (γ * δ) = logLeNatAbs γ + logLeNatAbs δ := by
  obtain ⟨x, k, rfl⟩ := existsOfLexMultiplicative hγ
  obtain ⟨y, m, rfl⟩ := existsOfLexMultiplicative hδ
  show logLeNatAbs (mk (x + y) (k + m)) = _
  rw [multiplicativeEqR, multiplicativeEqR, multiplicativeEqR]

theorem algebraMapEqOne_2 {u : Valuation F Γ} (hu : PlaceImpl K u) {t : K} (ht : t ≠ 0) : u (ι t) = 1 := by
  have h0 : u (ι t) ≠ 0 := (Valuation.ne_zero_iff u).2 ((_root_.map_ne_zero (algebraMap K F)).2 ht)
  rw [multiplicativeIdentity h0, hu.1, hu.2, neg_zero]; rfl

theorem algebraMapEqOne_4 {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : primrecSucc (u x) = 1) :
    u x ≠ 0 ∧ u x < 1 := by
  have h0 : u x ≠ 0 := by
    intro h; rw [h] at hx; simp [primrecSucc] at hx
  refine ⟨h0, ?_⟩
  rw [multiplicativeIdentity h0, hu.1, hx]
  show mk 0 (-1) < mk 0 0
  rw [multiplicativeIff_2]; right; exact ⟨rfl, by norm_num⟩

theorem subEqOne_16 {u : Valuation F Γ} (hu : PlaceImpl K u) {z : F} {a r : K}
    (ha : primrecSucc (u (z - ι a)) = 1) (hr : r ≠ a) : u (z - ι r) = 1 := by
  have h1 := (algebraMapEqOne_4 hu ha).2
  have h2 : u (ι (a - r)) = 1 := algebraMapEqOne_2 hu (sub_ne_zero.2 (Ne.symm hr))
  have e : z - ι r = (z - ι a) + ι (a - r) := by rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right u (by rw [h2]; exact h1), h2]

theorem prodEqCount {u : Valuation F Γ} (hu : PlaceImpl K u) {z : F} {a : K}
    (ha : primrecSucc (u (z - ι a)) = 1) (s : Multiset K) :
    u ((s.map fun r => z - ι r).prod) = u (z - ι a) ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, Multiset.count_cons]
    by_cases h : r = a
    · subst h; simp [pow_succ, mul_comm]
    · rw [subEqOne_16 hu ha h, if_neg (Ne.symm h), one_mul, add_zero]

theorem aevalEqLeadingCoeff_2 (z : F) (P : K[X]) :
    aeval z P = ι P.leadingCoeff * (P.roots.map fun r => z - ι r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro r _
  simp

theorem rootsBound {D' : Derivation K F F} {z : F} {c : K} (H : submoduleInProof_22 D' z c) {g : F} {P Q : K[X]}
    {a t : K} (ha : subalgebraInProof c a) (ht : ‖t‖ < 1)
    (hu : H.u a (g * aeval z Q / aeval z P - 1 - ι t) < 1) :
    aeval z P ≠ 0 ∧ aeval z Q ≠ 0 ∧ (H.u a g ≤ 1 → Q.roots.count a ≤ P.roots.count a) := by
  obtain ⟨hplImpl, subgroupZMod_3⟩ := H.place a ha
  have h1t : 1 + t ≠ 0 := by
    intro h0
    have : t = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at ht; exact lt_irrefl _ ht
  have hc1 := algebraMapEqOne_2 hplImpl h1t
  have he : H.u a (g * aeval z Q / aeval z P) = 1 := by
    rw [← hc1]; apply Valuation.map_eq_of_sub_lt
    rw [hc1, map_add, map_one, ← sub_sub]; exact hu
  have hNeInProof : g * aeval z Q / aeval z P ≠ 0 := by
    intro h0; rw [h0, map_zero] at he; exact zero_ne_one he
  have hP : aeval z P ≠ 0 := by intro h0; apply hNeInProof; rw [h0, div_zero]
  have hQ : aeval z Q ≠ 0 := by intro h0; apply hNeInProof; rw [h0, mul_zero, zero_div]
  refine ⟨hP, hQ, fun hg => ?_⟩
  have hP0 : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  have hAevalGtElim : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨h0, hlt⟩ := algebraMapEqOne_4 hplImpl subgroupZMod_3
  have ePImpl : H.u a (aeval z P) = H.u a (z - ι a) ^ P.roots.count a := by
    rw [aevalEqLeadingCoeff_2, map_mul, algebraMapEqOne_2 hplImpl (leadingCoeff_ne_zero.2 hP0), one_mul,
      prodEqCount hplImpl subgroupZMod_3]
  have eQImpl : H.u a (aeval z Q) = H.u a (z - ι a) ^ Q.roots.count a := by
    rw [aevalEqLeadingCoeff_2, map_mul, algebraMapEqOne_2 hplImpl (leadingCoeff_ne_zero.2 hAevalGtElim), one_mul,
      prodEqCount hplImpl subgroupZMod_3]
  have key : H.u a g * H.u a (z - ι a) ^ Q.roots.count a =
      H.u a (z - ι a) ^ P.roots.count a := by
    rw [← ePImpl, ← eQImpl, ← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have : H.u a (z - ι a) ^ P.roots.count a ≤ H.u a (z - ι a) ^ Q.roots.count a := by
    rw [← key]; exact mul_le_of_le_one_left zero_le' hg
  exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 h0) hlt).1 this

theorem normZeroAbsurdLt {D' : Derivation K F F} {z : F} {c : K} (H : submoduleInProof_22 D' z c) (a σ : K) {x y : K}
    (h : ‖x‖ < ‖y‖) : H.v a σ (ι x) < H.v a σ (ι y) := by
  have hy : y ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg x))
  have hy' : H.v a σ (ι y) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hy)
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]; exact zero_lt_iff.2 hy'
  have hx' : H.v a σ (ι x) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx)
  rw [multiplicativeIdentity hx', multiplicativeIdentity hy', H.norm, H.norm, H.real, H.real, multiplicativeIff_2]
  left; exact Real.log_lt_log (norm_pos_iff.2 hx) h

theorem subIdentity_306 {D' : Derivation K F F} {z : F} {c : K} (H : submoduleInProof_22 D' z c) {a σ : K}
    (h : IntegralIdentityLogCondition c a σ) : H.v a σ (z - ι a) = H.v a σ (ι σ) := by
  have hσ : ι σ ≠ 0 := (_root_.map_ne_zero _).2 h.2.1
  have e : aeval ((z - ι a) / ι σ) (C σ * X) = z - ι a := by
    rw [map_mul, aeval_C, aeval_X]; field_simp
  rw [← e, H.algebraicIndependentIdentity a σ h, support_C_mul_X h.2.1, Finset.sup_singleton]
  simp

theorem subNeLog {D' : Derivation K F F} {z : F} {c : K} (H : submoduleInProof_22 D' z c) {b σ : K}
    (h : IntegralIdentityLogCondition c b σ) (r : K) (hr : ‖r - b‖ < ‖σ‖ ∨ ‖σ‖ < ‖r - b‖) :
    H.v b σ (z - ι r) ≠ 0 ∧
      logLeNatAbs (H.v b σ (z - ι r)) = if ‖r - b‖ < ‖σ‖ then Real.log ‖σ‖ else Real.log ‖r - b‖ := by
  have e : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rcases hr with hr | hr
  · have hlt : H.v b σ (ι (b - r)) < H.v b σ (z - ι b) := by
      rw [subIdentity_306 H h]; apply normZeroAbsurdLt; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, subIdentity_306 H h, if_pos hr, H.norm]
    exact ⟨(Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 h.2.1), rfl⟩
  · have hlt : H.v b σ (z - ι b) < H.v b σ (ι (b - r)) := by
      rw [subIdentity_306 H h]; apply normZeroAbsurdLt; rwa [norm_sub_rev]
    rw [e, Valuation.map_add_eq_of_lt_right _ hlt, if_neg (not_lt.2 hr.le), H.norm,
      norm_sub_rev]
    have hn : ‖r - b‖ ≠ 0 := (lt_of_le_of_lt (norm_nonneg _) hr).ne'
    refine ⟨(Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ?_), rfl⟩
    rw [← norm_ne_zero_iff, norm_sub_rev]; exact hn

theorem prodDistinct_2 {D' : Derivation K F F} {z : F} {c : K} (H : submoduleInProof_22 D' z c) {b σ ρ : K}
    (h : IntegralIdentityLogCondition c b σ) (hNormBound_2 : ‖σ‖ < ‖ρ‖) (s : Multiset K)
    (hs : ∀ r ∈ s, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    H.v b σ ((s.map fun r => z - ι r).prod) ≠ 0 ∧
      logLeNatAbs (H.v b σ ((s.map fun r => z - ι r).prod)) =
        (s.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
          ((s.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
  induction s using Multiset.induction_on with
  | empty => simp [valueEqZero_15]
  | cons r s ih =>
    have ih := ih (fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr'))
    have hr := hs r (Multiset.mem_cons_self r s)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    by_cases hinImpl : ‖r - b‖ < ‖ρ‖
    · obtain ⟨h1, h2⟩ := subNeLog H h r (Or.inl (hr hinImpl))
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [mulBoundInProof_5 h1 ih.1, h2, ih.2, if_pos (hr hinImpl), Multiset.map_cons, Multiset.sum_cons,
        if_pos hinImpl, Multiset.filter_cons_of_pos (p := fun r => ‖r - b‖ < ‖ρ‖) _ hinImpl,
        Multiset.card_cons]
      push_cast; ring
    · have hout : ‖σ‖ < ‖r - b‖ := lt_of_lt_of_le hNormBound_2 (not_lt.1 hinImpl)
      obtain ⟨h1, h2⟩ := subNeLog H h r (Or.inr hout)
      refine ⟨mul_ne_zero h1 ih.1, ?_⟩
      rw [mulBoundInProof_5 h1 ih.1, h2, ih.2, if_neg (not_lt.2 hout.le), Multiset.map_cons,
        Multiset.sum_cons, if_neg hinImpl,
        Multiset.filter_cons_of_neg (p := fun r => ‖r - b‖ < ‖ρ‖) _ hinImpl]
      ring

theorem logIdentity_149 {D' : Derivation K F F} {z : F} {c : K} (H : submoduleInProof_22 D' z c) {g : F} {P Q : K[X]}
    {b σ ρ : K} (h : IntegralIdentityLogCondition c b σ) (hNormBound_2 : ‖σ‖ < ‖ρ‖) (g0Impl : g ≠ 0) (hP : aeval z P ≠ 0)
    (hQ : aeval z Q ≠ 0) (hvImpl : H.v b σ (g * aeval z Q / aeval z P - 1) < 1)
    (hs : ∀ r ∈ P.roots + Q.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) :
    logLeNatAbs (H.v b σ g) = Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
  have he : H.v b σ (g * aeval z Q / aeval z P) = 1 := by
    rw [← map_one (H.v b σ)]; apply Valuation.map_eq_of_sub_lt; rw [map_one]; exact hvImpl
  have key : H.v b σ g * H.v b σ (aeval z Q) = H.v b σ (aeval z P) := by
    rw [← map_mul]
    have : g * aeval z Q = (g * aeval z Q / aeval z P) * aeval z P := by field_simp
    rw [this, map_mul, he, one_mul]
  have size : ∀ R : K[X], aeval z R ≠ 0 → (∀ r ∈ R.roots, ‖r - b‖ < ‖ρ‖ → ‖r - b‖ < ‖σ‖) →
      logLeNatAbs (H.v b σ (aeval z R)) = Real.log ‖R.leadingCoeff‖ +
        (R.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
        ((R.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) * Real.log ‖σ‖ := by
    intro R hR hs'
    have hR0Impl : R ≠ 0 := by rintro rfl; exact hR (map_zero _)
    obtain ⟨h1, h2⟩ := prodDistinct_2 H h hNormBound_2 R.roots hs'
    have hl : H.v b σ (ι R.leadingCoeff) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hR0Impl))
    rw [aevalEqLeadingCoeff_2, map_mul, mulBoundInProof_5 hl h1, H.norm, h2]; ring
  have hg0 : H.v b σ g ≠ 0 := (Valuation.ne_zero_iff _).2 g0Impl
  have comapAlgebraMap_11 : H.v b σ (aeval z Q) ≠ 0 := (Valuation.ne_zero_iff _).2 hQ
  have e := congrArg logLeNatAbs key
  rw [mulBoundInProof_5 hg0 comapAlgebraMap_11, size P hP (fun r hr => hs r (Multiset.mem_add.2 (Or.inl hr))),
    size Q hQ (fun r hr => hs r (Multiset.mem_add.2 (Or.inr hr)))] at e
  linear_combination e

theorem bound (s : Multiset K) (b : K) {X : ℝ} (hX : 0 < X) :
    ∃ R : ℝ, 0 ≤ R ∧ R < X ∧ ∀ r ∈ s, ‖r - b‖ < X → ‖r - b‖ ≤ R := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, hX, by simp⟩
  | cons r s ih =>
    obtain ⟨R, h0, h1, h2⟩ := ih
    by_cases hr : ‖r - b‖ < X
    · refine ⟨max R ‖r - b‖, le_max_of_le_left h0, max_lt h1 hr, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact le_max_right _ _
      · exact le_max_of_le_left (h2 r' hr' hx)
    · refine ⟨R, h0, h1, fun r' hr' hx => ?_⟩
      rcases Multiset.mem_cons.1 hr' with rfl | hr'
      · exact absurd hx hr
      · exact h2 r' hr' hx

theorem aevalIdentity_16 {ρ : K} {R : ℝ} (h0 : 0 ≤ R) (h : R < ‖ρ‖) : ∃ σ : K, R < ‖σ‖ ∧ ‖σ‖ < ‖ρ‖ := by
  have hρ : 0 < ‖ρ‖ := lt_of_le_of_lt h0 h
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
  have ht : R / ‖ρ‖ < 1 := (div_lt_one hρ).2 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 ht
  have hn0Impl : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0Impl
    · rw [pow_zero] at hn; linarith
    · exact hn0Impl
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq x hn0Impl
  have hna : ‖a‖ ^ n = ‖x‖ := by rw [← norm_pow, ha]
  have ha1Impl : ‖a‖ < 1 := by
    by_contra hc; replace hc := not_lt.1 hc
    have := one_le_pow₀ (n := n) hc
    linarith
  have ha2Impl : R / ‖ρ‖ < ‖a‖ := by
    by_contra hc; replace hc := not_lt.1 hc
    have := pow_le_pow_left₀ (norm_nonneg a) hc n
    linarith
  refine ⟨ρ * a, ?_, ?_⟩
  · rw [norm_mul, mul_comm]; exact (div_lt_iff₀ hρ).1 ha2Impl
  · rw [norm_mul]
    calc ‖ρ‖ * ‖a‖ < ‖ρ‖ * 1 := by gcongr
      _ = ‖ρ‖ := mul_one _

end baseInProof_18


theorem baseInProof_18 {b ρ : K} {w : Valuation F Γ} (base : Set F) (h : SubmoduleMvPolynomialCondition (A.c j) b ρ false) (hw : NumberFieldCloseLogHeightSetupData A j b ρ false w)
    (hz : ∀ a, ‖a - b‖ < ‖ρ‖ → subalgebraInProof (A.c j) a ∧ ∀ g ∈ base, primrecSucc ((A.H j).u a g) = 0) : A.HyperbolicNumberFieldCondition base (j, b) w := by
  have kInProof : ρ ≠ 0 := h.2.1
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := norm_pos_iff.2 kInProof
  have h3 : ‖ρ‖ ≤ 1 ∧ ‖A.c j‖ < max ‖b‖ ‖ρ‖ := by simpa using h.2.2
  refine ⟨{a | ‖a - b‖ < ‖ρ‖}, fun a ha => hz a ha, fun g hg => ?_⟩
  by_cases g0Impl : g = 0
  · rw [g0Impl, map_zero]; simp [primrecSucc]
  obtain ⟨P, Q, hvImpl, hu⟩ := (A.H j).split g g0Impl
  have hbbImpl : ‖b - b‖ < ‖ρ‖ := by rw [sub_self, norm_zero]; exact hDominantModulusEqLtOfLeOfNe
  obtain ⟨t, ht, htu⟩ := hu b (hz b hbbImpl).1
  obtain ⟨hP, hQ, -⟩ := baseInProof_18.rootsBound (A.H j).tosubmoduleInProof_22 (hz b hbbImpl).1 ht htu
  have hle : (Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖) ≤
      (P.roots.filter fun r => ‖r - b‖ < ‖ρ‖) := by
    rw [Multiset.le_iff_count]; intro a
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with ha
    · obtain ⟨t', ht', hUpdateIdentity⟩ := hu a (hz a ha).1
      exact (baseInProof_18.rootsBound (A.H j).tosubmoduleInProof_22 (hz a ha).1 ht' hUpdateIdentity).2.2 (hg a ha)
    · exact le_rfl
  obtain ⟨ε, hε, hCardBound_12⟩ := hw g g0Impl
  obtain ⟨R, hR0Impl, hMulEqLeTrans_3, hR⟩ := baseInProof_18.bound (P.roots + Q.roots) b hDominantModulusEqLtOfLeOfNe
  set R2Impl := max R (max (‖ρ‖ * Real.exp (-ε)) (if ‖A.c j‖ < ‖ρ‖ then ‖A.c j‖ else 0)) with maxExp_7
  have hNormEqBy_58 : R2Impl < ‖ρ‖ := by
    refine max_lt hMulEqLeTrans_3 (max_lt ?_ ?_)
    · exact mul_lt_of_lt_one_right hDominantModulusEqLtOfLeOfNe (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hε))
    · split_ifs with hc
      · exact hc
      · exact hDominantModulusEqLtOfLeOfNe
  have hR2Impl : 0 ≤ R2Impl := le_max_of_le_left hR0Impl
  have key : ∀ σ : K, R2Impl < ‖σ‖ → ‖σ‖ < ‖ρ‖ →
      logLeNatAbs (w g) - primrecSucc (w g) * (Real.log ‖ρ‖ - Real.log ‖σ‖) =
      Real.log ‖P.leadingCoeff‖ - Real.log ‖Q.leadingCoeff‖ +
      (P.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum -
      (Q.roots.map fun r => if ‖r - b‖ < ‖ρ‖ then 0 else Real.log ‖r - b‖).sum +
      (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
        ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ)) * Real.log ‖σ‖ := by
    intro σ hσ hNormBound_2
    have hSpaceMvPolynomial : 0 < ‖σ‖ := lt_of_le_of_lt hR2Impl hσ
    have algebraMapInProof_146 : σ ≠ 0 := norm_pos_iff.1 hSpaceMvPolynomial
    have hadm : IntegralIdentityLogCondition (A.c j) b σ := by
      refine ⟨h.1, algebraMapInProof_146, lt_of_lt_of_le hNormBound_2 h3.1, ?_⟩
      by_cases hc : ‖A.c j‖ < ‖ρ‖
      · have : ‖A.c j‖ ≤ R2Impl := le_max_of_le_right (le_max_of_le_right (by rw [if_pos hc]))
        exact lt_max_of_lt_right (lt_of_le_of_lt this hσ)
      · rcases lt_max_iff.1 h3.2 with h4 | h4
        · exact lt_max_of_lt_left h4
        · exact absurd h4 hc
    have differentiableOnEqExp : Real.log ‖σ‖ < Real.log ‖ρ‖ := Real.log_lt_log hSpaceMvPolynomial hNormBound_2
    have hLogIdentity_3 : Real.log ‖ρ‖ - ε < Real.log ‖σ‖ := by
      have h5 : ‖ρ‖ * Real.exp (-ε) < ‖σ‖ :=
        lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hσ
      have h6Impl := Real.log_lt_log (by positivity) h5
      rw [Real.log_mul hDominantModulusEqLtOfLeOfNe.ne' (Real.exp_pos _).ne', Real.log_exp] at h6Impl
      linarith
    have hs := hCardBound_12 σ hadm (by simpa using hNormBound_2)
      (by rw [abs_sub_lt_iff]; constructor <;> linarith)
    rw [abs_of_neg (by linarith)] at hs
    have heightLeFinrank := baseInProof_18.logIdentity_149 (A.H j).tosubmoduleInProof_22 hadm hNormBound_2 g0Impl hP hQ (hvImpl b σ hadm)
      (fun r hr hinImpl => lt_of_le_of_lt (le_trans (hR r hr hinImpl) (le_max_left _ _)) hσ)
    linear_combination heightLeFinrank - hs
  obtain ⟨σ2, h2aImpl, h2b⟩ := baseInProof_18.aevalIdentity_16 hR2Impl hNormEqBy_58
  obtain ⟨σ1, h1a, h1b⟩ := baseInProof_18.aevalIdentity_16 hR2Impl h2aImpl
  have e1 := key σ1 h1a (h1b.trans h2b)
  have e2 := key σ2 h2aImpl h2b
  have hl : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log (lt_of_le_of_lt hR2Impl h1a) h1b
  have hmul : ((primrecSucc (w g) : ℝ) - (((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) -
      ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ))) *
      (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.1 hmul with h7 | h7
  · have h8Impl : ((Q.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) ≤
        ((P.roots.filter fun r => ‖r - b‖ < ‖ρ‖).card : ℝ) := by
      exact_mod_cast Multiset.card_le_card hle
    have h9Impl : (0 : ℝ) ≤ primrecSucc (w g) := by linarith
    exact_mod_cast h9Impl
  · linarith


namespace subalgebraDistinct_4

theorem valuationIffAsIdeal_3 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : 0 < primrecSucc γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  rw [← toLex_ofLex (Multiplicative.toAdd x), ← toLex_zero, Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨by simpa using hl, by simp; omega⟩

theorem valuationEqOne_11 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) (ho : primrecSucc γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_one, ofLex_zero]
  exact Prod.ext hl (by simp; omega)


theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  unfold primrecSucc
  split <;> rfl

theorem algebraMapEqOne_2 {u : Valuation F Γ} (hu : PlaceImpl K u) {s : K} (hs : s ≠ 0) : u (ι s) = 1 :=
  valuationEqOne_11 ((Valuation.ne_zero_iff u).mpr
    ((map_ne_zero_iff _ (algebraMap K F).injective).mpr hs)) (hu.1 _) (hu.2 s)

theorem aevalIdentity_173 {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} (hx : u x ≤ 1) (R : Polynomial K) :
    u (Polynomial.aeval x R) ≤ 1 := by
  induction R using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact (Valuation.map_add u _ _).trans (max_le hP hQ)
  | monomial n s =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    by_cases hs : s = 0
    · simp [hs]
    · rw [algebraMapEqOne_2 hu hs, one_mul]; exact pow_le_one' hx n

theorem polynomialEqOne_7 {u : Valuation F Γ} (hu : PlaceImpl K u) {x : F} {a : K}
    (hx : 0 < primrecSucc (u (x - ι a))) (P : Polynomial K) (hP : P.eval a ≠ 0) : u (Polynomial.aeval x P) = 1 := by
  have hlt : u (x - ι a) < 1 := by
    refine valuationIffAsIdeal_3 ?_ (hu.1 _) hx
    intro h; rw [h] at hx; simp [primrecSucc] at hx
  have hca : u (ι a) ≤ 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [algebraMapEqOne_2 hu ha]
  have hx1 : u x ≤ 1 := by
    have e : x = (x - ι a) + ι a := by ring
    rw [e]; exact (Valuation.map_add u _ _).trans (max_le hlt.le hca)
  have e := Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at e
  rw [← e, map_add, map_mul, Polynomial.aeval_C, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have finsuppSingle_53 : u ((x - ι a) * Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) < u (ι (P.eval a)) := by
    rw [algebraMapEqOne_2 hu hP, map_mul]
    calc u (x - ι a) * u (Polynomial.aeval x (P /ₘ (Polynomial.X - Polynomial.C a))) ≤ u (x - ι a) * 1 :=
          by gcongr; exact aevalIdentity_173 hu hx1 _
      _ = u (x - ι a) := mul_one _
      _ < 1 := hlt
  rw [u.map_add_eq_of_lt_left finsuppSingle_53, algebraMapEqOne_2 hu hP]

theorem subalgebraDistinct_6 {z : F} {c : K} (H : submoduleInProof_22 D z c) (g : F) :
    {a | subalgebraInProof c a ∧ primrecSucc (H.u a g) ≠ 0}.Finite := by
  by_cases hg : g = 0
  · convert Set.finite_empty
    ext a
    simp [hg, primrecSucc]
  obtain ⟨P, Q, -, hPQ⟩ := H.split g hg
  apply (P * Q).roots.toFinset.finite_toSet.subset
  rintro a ⟨ha, subgroupZMod_3⟩
  obtain ⟨t, ht, hut⟩ := hPQ a ha
  have hp := H.place a ha
  have ht1Impl : (1 + t : K) ≠ 0 := by
    intro h
    have h' : t = -1 := by linear_combination h
    rw [h', norm_neg, norm_one] at ht
    exact lt_irrefl _ ht
  have hq : H.u a (g * Polynomial.aeval z Q / Polynomial.aeval z P) = 1 := by
    have e : g * Polynomial.aeval z Q / Polynomial.aeval z P =
        (g * Polynomial.aeval z Q / Polynomial.aeval z P - 1 - ι t) + ι (1 + t) := by
      rw [map_add, map_one]; ring
    rw [e, (H.u a).map_add_eq_of_lt_right (by rwa [algebraMapEqOne_2 hp.1 ht1Impl]), algebraMapEqOne_2 hp.1 ht1Impl]
  have hP : Polynomial.aeval z P ≠ 0 := by
    intro h; rw [h, div_zero, map_zero] at hq; exact zero_ne_one hq
  have hQ : Polynomial.aeval z Q ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div, map_zero] at hq; exact zero_ne_one hq
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hAevalGtElim : Q ≠ 0 := by rintro rfl; simp at hQ
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hP0 hAevalGtElim),
    Polynomial.IsRoot.def, Polynomial.eval_mul]
  by_contra hNeInProof
  have hx : 0 < primrecSucc (H.u a (z - ι a)) := by rw [hp.2]; norm_num
  have h1 := polynomialEqOne_7 hp.1 hx P (left_ne_zero_of_mul hNeInProof)
  have h2 := polynomialEqOne_7 hp.1 hx Q (right_ne_zero_of_mul hNeInProof)
  rw [map_div₀, map_mul, h1, h2, mul_one, div_one] at hq
  exact subgroupZMod_3 (by rw [hq]; exact normRightCongrRight)

end subalgebraDistinct_4

theorem subalgebraDistinct_4 (base : Set F) (hb : base.Finite) :
    {a | subalgebraInProof (A.c j) a ∧ ∃ g ∈ base, primrecSucc ((A.H j).u a g) ≠ 0}.Finite := by
  refine (hb.biUnion fun g _ => subalgebraDistinct_4.subalgebraDistinct_6 (A.H j).tosubmoduleInProof_22 g).subset ?_
  rintro a ⟨ha, g, hg, subgroupZMod_3⟩
  exact Set.mem_biUnion hg ⟨ha, subgroupZMod_3⟩

theorem gNeNorm (c : K) (hc : ‖c‖ < 1) : ∃ g : K, g ≠ 0 ∧ ‖c‖ < ‖g‖ ∧ ‖g‖ < 1 := by
  have hp : ‖(p : K)‖ = 1 / (p : ℝ) := by
    rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
    simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpn : 0 < ‖(p : K)‖ := by rw [hp]; positivity
  have hplImpl : ‖(p : K)‖ < 1 := by rw [hp, div_lt_one (by linarith)]; exact hp1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖c‖ ^ n < ‖(p : K)‖ := exists_pow_lt_of_lt_one hpn hc
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq (p : K) (Nat.pos_of_ne_zero hn0Impl)
  have hgn : ‖g‖ ^ n = ‖(p : K)‖ := by rw [← norm_pow, hg]
  refine ⟨g, ?_, ?_, ?_⟩
  · rintro rfl
    rw [norm_zero, zero_pow hn0Impl] at hgn
    linarith
  · by_contra h
    have := pow_le_pow_left₀ (norm_nonneg g) (not_lt.1 h) n
    linarith
  · by_contra h
    have := one_le_pow₀ (n := n) (not_lt.1 h)
    linarith

theorem normIdentity_44 (c : K) (hc : ‖c‖ < 1) (R : Set K) (hR : R.Finite) : ∃ G : Finset K, (∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1) ∧
    (∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g') ∧ (∃ g ∈ G, ‖c‖ < ‖g‖) ∧
    ∀ r ∈ R, r ≠ 0 → ‖r‖ < 1 → ∃ g ∈ G, ‖g‖ = ‖r‖ := by
  obtain ⟨g0Impl, hg0, hcg, hg1⟩ := gNeNorm c hc
  let R' : Set K := {r | r ∈ R ∧ r ≠ 0 ∧ ‖r‖ < 1}
  have hR' : R'.Finite := hR.subset (fun r hr => hr.1)
  let N : Set ℝ := insert ‖g0Impl‖ ((fun r => ‖r‖) '' R')
  have hN : N.Finite := (hR'.image _).insert _
  let f : ℝ → K := fun t => if t = ‖g0Impl‖ then g0Impl else
    if h : ∃ r ∈ R', ‖r‖ = t then h.choose else 0
  have hf : ∀ t ∈ N, ‖f t‖ = t ∧ f t ≠ 0 ∧ ‖f t‖ < 1 := by
    intro t ht
    rcases ht with rfl | ⟨r, hr, rfl⟩
    · have e : f ‖g0Impl‖ = g0Impl := if_pos rfl
      rw [e]
      exact ⟨rfl, hg0, hg1⟩
    · have hex : ∃ r' ∈ R', ‖r'‖ = ‖r‖ := ⟨r, hr, rfl⟩
      by_cases h : ‖r‖ = ‖g0Impl‖
      · have e : f ‖r‖ = g0Impl := if_pos h
        rw [e]
        exact ⟨h.symm, hg0, hg1⟩
      · have e : f ‖r‖ = hex.choose := by simp only [f, if_neg h, dif_pos hex]
        obtain ⟨hm, hn⟩ := hex.choose_spec
        rw [e]
        exact ⟨hn, hm.2.1, hm.2.2⟩
  refine ⟨hN.toFinset.image f, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    have ht' := hN.mem_toFinset.1 ht
    exact ⟨(hf t ht').2.1, (hf t ht').2.2⟩
  · intro g hg g' hg' he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hg'
    rw [(hf t (hN.mem_toFinset.1 ht)).1, (hf t' (hN.mem_toFinset.1 ht')).1] at he
    rw [he]
  · have ht : ‖g0Impl‖ ∈ N := Set.mem_insert _ _
    refine ⟨f ‖g0Impl‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), ?_⟩
    rw [(hf _ ht).1]
    exact hcg
  · intro r hr hr0 hr1
    have ht : ‖r‖ ∈ N := Set.mem_insert_of_mem _ ⟨r, ⟨hr, hr0, hr1⟩, rfl⟩
    exact ⟨f ‖r‖, Finset.mem_image_of_mem f (hN.mem_toFinset.2 ht), (hf _ ht).1⟩
end Cut

end baseSubalgebra

end Arithmetic.PadicValuationGraphs
