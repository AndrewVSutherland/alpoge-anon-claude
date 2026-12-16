import P.DiophantineApplications.PadicValuationGraphs.IsCurveFunctionField

noncomputable section

namespace Arithmetic.PadicValuationGraphs

open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

namespace sigmaAnd

def mk (a : ℝ) (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def E (x : Γ) (s : ℝ) : ℝ := logLeNatAbs x + primrecSucc x * s

lemma valueNeZero_152 (a : ℝ) (n : ℤ) : mk a n ≠ 0 := WithZero.coe_ne_zero

lemma multiplicativeEqR (a : ℝ) (n : ℤ) : logLeNatAbs (mk a n) = a := by
  simp [logLeNatAbs, mk]

lemma primrecSuccIdentity_3 (a : ℝ) (n : ℤ) : primrecSucc (mk a n) = n := by
  simp [primrecSucc, mk]

lemma multiplicativeIdentity {x : Γ} (hx : x ≠ 0) : x = mk (logLeNatAbs x) (primrecSucc x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [logLeNatAbs, primrecSucc, mk, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  congr 1

lemma mulEqAdd_5 (a b : ℝ) (n m : ℤ) : mk a n * mk b m = mk (a + b) (n + m) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rfl

lemma iffWithZeroCoeLeCoe {a b : ℝ} {n m : ℤ} : mk a n ≤ mk b m ↔ a < b ∨ (a = b ∧ m ≤ n) := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex,
    neg_le_neg_iff]

lemma toLexIff {a b : ℝ} {n m : ℤ} : mk a n < mk b m ↔ a < b ∨ (a = b ∧ m < n) := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex,
    neg_lt_neg_iff]

lemma valuationEq : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl


lemma mulBoundInProof_5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y := by
  rw [multiplicativeIdentity hx, multiplicativeIdentity hy, mulEqAdd_5, multiplicativeEqR, multiplicativeEqR, multiplicativeEqR]

lemma primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  rw [multiplicativeIdentity hx, multiplicativeIdentity hy, mulEqAdd_5, primrecSuccIdentity_3, primrecSuccIdentity_3, primrecSuccIdentity_3]

lemma mulEqAdd_151 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) : E (x * y) s = E x s + E y s := by
  simp only [E, mulBoundInProof_5 hx hy, primrecSuccIdentity hx hy]; push_cast; ring

lemma invEqOfMulEqOneRightEq (a : ℝ) (n : ℤ) : (mk a n)⁻¹ = mk (-a) (-n) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [mulEqAdd_5, valuationEq]; simp

lemma subIdentity_67 {x : Γ} (hx : x ≠ 0) (s : ℝ) : E x⁻¹ s = - E x s := by
  rw [multiplicativeIdentity hx, invEqOfMulEqOneRightEq]; simp only [E, multiplicativeEqR, primrecSuccIdentity_3]; push_cast; ring

lemma iffUnfoldNegLeNegIff_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : primrecSucc x = primrecSucc y) : x ≤ y ↔ logLeNatAbs x ≤ logLeNatAbs y := by
  rw [multiplicativeIdentity hx, multiplicativeIdentity hy, iffWithZeroCoeLeCoe, multiplicativeEqR, multiplicativeEqR, h]
  constructor
  · rintro (h | ⟨h, -⟩) <;> linarith
  · intro h'; rcases h'.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩

lemma iffNotLe_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : primrecSucc x = primrecSucc y) : x < y ↔ logLeNatAbs x < logLeNatAbs y := by
  rw [← not_le, ← not_le, iffUnfoldNegLeNegIff_2 hy hx h.symm]

lemma iffSigmaAnd {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : primrecSucc x = primrecSucc y) : x = y ↔ logLeNatAbs x = logLeNatAbs y := by
  constructor
  · rintro rfl; rfl
  · intro h'; rw [multiplicativeIdentity hx, multiplicativeIdentity hy, h, h']

lemma nhdsWithinIio {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0), E x s < E y s := by
  rw [multiplicativeIdentity hx, multiplicativeIdentity hy, toLexIff] at h
  rcases h with h | ⟨h1, h2⟩
  · have hc : Filter.Tendsto (fun s : ℝ => (logLeNatAbs y - logLeNatAbs x) + ((primrecSucc y : ℝ) - primrecSucc x) * s)
        (nhds 0) (nhds ((logLeNatAbs y - logLeNatAbs x) + ((primrecSucc y : ℝ) - primrecSucc x) * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    have := hc.eventually_const_lt
      (show (0 : ℝ) < logLeNatAbs y - logLeNatAbs x + ((primrecSucc y : ℝ) - primrecSucc x) * 0 by simp; linarith)
    filter_upwards [nhdsWithin_le_nhds this] with s hs
    simp only [E]; linarith
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp only [E, h1]
    have : ((primrecSucc x : ℝ) - primrecSucc y) * s < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast sub_pos.mpr h2) hs
    nlinarith

lemma logInvEq {x : Γ} (hx : x ≠ 0) : logLeNatAbs x⁻¹ = - logLeNatAbs x := by
  rw [multiplicativeIdentity hx, invEqOfMulEqOneRightEq, multiplicativeEqR, multiplicativeEqR]

lemma primrecSuccIdentity_4 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = - primrecSucc x := by
  rw [multiplicativeIdentity hx, invEqOfMulEqOneRightEq, primrecSuccIdentity_3, primrecSuccIdentity_3]

lemma primrecSuccIdentity_2 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => rw [pow_zero, valuationEq, primrecSuccIdentity_3]; simp
  | succ n ih => rw [pow_succ, primrecSuccIdentity (pow_ne_zero _ hx) hx, ih]; push_cast; ring

def Val {p : ℕ} [Fact p.Prime] (γ : Γ) : Prop :=
  ∃ t : PadicAlgCl p, t ≠ 0 ∧ logLeNatAbs γ = Real.log ‖t‖

section
variable {p : ℕ} [Fact p.Prime]

lemma valInProof_15 {t : PadicAlgCl p} (ht : t ≠ 0) : Val (p := p) (mk (Real.log ‖t‖) 0) :=
  ⟨t, ht, multiplicativeEqR _ _⟩

lemma valuationEqOne : Val (p := p) 1 := ⟨1, one_ne_zero, by rw [valuationEq, multiplicativeEqR]; simp⟩

lemma algebraMapInProof_2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : Val (p := p) x) (h2 : Val (p := p) y) :
    Val (p := p) (x * y) := by
  obtain ⟨t, ht, e⟩ := h1
  obtain ⟨t', ht', e'⟩ := h2
  refine ⟨t * t', mul_ne_zero ht ht', ?_⟩
  rw [mulBoundInProof_5 hx hy, e, e', norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr ht')]

lemma eqOrNeInvZeroEq {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) : Val (p := p) x⁻¹ := by
  obtain ⟨t, ht, e⟩ := h1
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [logInvEq hx, e, norm_inv, Real.log_inv]⟩

lemma valuationEqUnder {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) (n : ℕ) : Val (p := p) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact valuationEqOne
  | succ n ih => rw [pow_succ]; exact algebraMapInProof_2 (pow_ne_zero _ hx) hx ih h1

lemma valSup (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → Γ) (h : ∀ n ∈ s, Val (p := p) (f n)) :
    Val (p := p) (s.sup f) := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup s hs f
  rw [e]; exact h i hi

end

section
variable {p : ℕ} [Fact p.Prime]

lemma padicAlgClPos : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

lemma padicAlgClLtOne : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [one_div, NNReal.coe_inv, NNReal.coe_natCast]
  exact inv_lt_one_of_one_lt₀ h1

lemma rLtNorm_2 (r : ℝ) (hr : r < 1) :
    ∃ σ : PadicAlgCl p, r < ‖σ‖ ∧ ‖σ‖ < 1 := by
  rcases le_or_gt r 0 with h0 | h0
  · exact ⟨p, lt_of_le_of_lt h0 padicAlgClPos, padicAlgClLtOne⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (padicAlgClPos (p := p)) hr
  have inlInr : N ≠ 0 := by
    rintro rfl; simp at hN; linarith [padicAlgClLtOne (p := p)]
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero inlInr)
  have hn : ‖σ‖ ^ N = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hσ]
  refine ⟨σ, ?_, ?_⟩
  · by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ (norm_nonneg σ) h N
    linarith
  · by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := N) h
    linarith [padicAlgClLtOne (p := p)]

variable (p) in
def filterPadicAlgCl : Filter (PadicAlgCl p) := Filter.comap (fun σ => ‖σ‖) (nhdsWithin 1 (Set.Iio 1))

instance : (filterPadicAlgCl p).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨r, hr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨σ, h1, h2⟩ := rLtNorm_2 (p := p) r hr
  exact ⟨σ, hsub ⟨h1, h2⟩⟩

lemma normStrictBound_20 {c : PadicAlgCl p} (hc : ‖c‖ < 1) : ∀ᶠ σ in filterPadicAlgCl p, ‖c‖ < ‖σ‖ ∧ ‖σ‖ < 1 :=
  Filter.Eventually.comap (Ioo_mem_nhdsLT hc) _

lemma filterGtLog : Filter.Tendsto (fun σ : PadicAlgCl p => Real.log ‖σ‖) (filterPadicAlgCl p)
    (nhdsWithin 0 (Set.Iio 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h
    exact h.comp (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds)
  · filter_upwards [normStrictBound_20 (c := (0 : PadicAlgCl p)) (by simp)] with σ hσ
    simp only [norm_zero] at hσ
    exact Real.log_neg hσ.1 hσ.2

lemma iffMinpolyRootSet (P : PadicAlgCl p → Prop) (h : ∀ᶠ σ in filterPadicAlgCl p, P σ) :
    ∃ r < 1, ∀ σ, r < ‖σ‖ → ‖σ‖ < 1 → P σ := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨r, hr, hsubImpl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  exact ⟨r, hr, fun σ h1 h2 => hsub (hsubImpl ⟨h1, h2⟩)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}

local notation "ι" => algebraMap (PadicAlgCl p) F

def idealMembership (b : Bool) (c σ : PadicAlgCl p) : PadicAlgCl p := if b then σ else c / σ

def evalEqZero_3 (H : submoduleInProof_22 D z c) (b : Bool) (σ : PadicAlgCl p) : Valuation F Γ := H.v 0 (idealMembership b c σ)

def twoNeZeroSub (b : Bool) (c : PadicAlgCl p) : Γ := if b then mk 0 1 else mk (Real.log ‖c‖) (-1)

lemma idealMembership_29 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖)
    (h2 : ‖σ‖ < 1) : IntegralIdentityLogCondition c 0 (idealMembership b c σ) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · cases b
    · exact div_ne_zero (hb rfl) hσ
    · exact hσ
  · cases b
    · simp only [idealMembership, Bool.false_eq_true, ite_false, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hσ)).mpr h1
    · exact h2
  · cases b
    · have hc : 0 < ‖c‖ := norm_pos_iff.mpr (hb rfl)
      simp only [idealMembership, Bool.false_eq_true, ite_false, norm_div, norm_zero]
      rw [lt_max_iff]; right
      rw [lt_div_iff₀ (norm_pos_iff.mpr hσ)]
      nlinarith
    · simp only [idealMembership, ite_true, norm_zero]
      exact lt_max_of_lt_right h1

lemma logIdentity_217 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖) :
    Real.log ‖idealMembership b c σ‖ = E (twoNeZeroSub b c) (Real.log ‖σ‖) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  cases b
  · simp only [idealMembership, twoNeZeroSub, Bool.false_eq_true, ite_false, norm_div, E, multiplicativeEqR, primrecSuccIdentity_3]
    rw [Real.log_div (norm_ne_zero_iff.mpr (hb rfl)) (norm_ne_zero_iff.mpr hσ)]
    push_cast; ring
  · simp [idealMembership, twoNeZeroSub, E, multiplicativeEqR, primrecSuccIdentity_3]

lemma aevalXSupportXEq (H : submoduleInProof_22 D z c) {ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (ι ρ) := by
  have h := H.algebraicIndependentIdentity 0 ρ hA X
  simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
    sub_zero] at h
  have hρ : H.v 0 ρ (ι ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hA.2.1)
  rw [map_div₀, div_eq_one_iff_eq hρ] at h
  exact h

lemma aevalEqSupport_22 (H : submoduleInProof_22 D z c) {ρ : PadicAlgCl p} (hA : IntegralIdentityLogCondition c 0 ρ) (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) = P.support.sup fun n => H.v 0 ρ (ι (P.coeff n) * z ^ n) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have hLamBound_4 : (ι ρ) ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h := H.algebraicIndependentIdentity 0 ρ hA (P.comp (C ρ * X))
  have e1 : aeval ((z - ι 0) / ι ρ) (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]; congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have e2 : (P.comp (C ρ * X)).support = P.support := by
    ext n; simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, hρ]
  rw [e1, e2] at h
  rw [h]
  refine Finset.sup_congr rfl fun n _ => ?_
  rw [comp_C_mul_X_coeff, map_mul, map_mul, map_pow, map_mul, map_pow, map_pow, aevalXSupportXEq H hA]

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def ValuationSubringAbsoluteValueData (g : F) (γ : Γ) : Prop :=
  g ≠ 0 ∧ γ ≠ 0 ∧ ∀ᶠ σ in filterPadicAlgCl p, logLeNatAbs (evalEqZero_3 H b σ g) = E γ (Real.log ‖σ‖)

include H hb in
lemma subIff_20 : ∀ᶠ σ in filterPadicAlgCl p, IntegralIdentityLogCondition c 0 (idealMembership b c σ) ∧ ‖c‖ < ‖σ‖ := by
  filter_upwards [normStrictBound_20 H.thin] with σ hσ
  exact ⟨idealMembership_29 hb hσ.1 hσ.2, hσ.1⟩

lemma valueNeZero_360 {σ : PadicAlgCl p} {g : F} (hg : g ≠ 0) : evalEqZero_3 H b σ g ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hg

lemma primrecSuccEqZero_30 (σ : PadicAlgCl p) (g : F) : primrecSucc (evalEqZero_3 H b σ g) = 0 := H.real _ _ g

lemma filterUpwardsEventuallyLt {g h : F} {γ γ' : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (hh : ValuationSubringAbsoluteValueData H b h γ')
    (hlt : γ < γ') : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ g < evalEqZero_3 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2, filterGtLog.eventually (nhdsWithinIio hg.2.1 hh.2.1 hlt)]
    with σ h1 h2 h3
  rw [iffNotLe_2 (valueNeZero_360 H hg.1) (valueNeZero_360 H hh.1) (by rw [primrecSuccEqZero_30, primrecSuccEqZero_30]), h1, h2]
  exact h3

lemma filterUpwardsEq {g h : F} {γ : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (hh : ValuationSubringAbsoluteValueData H b h γ) :
    ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ g = evalEqZero_3 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [iffSigmaAnd (valueNeZero_360 H hg.1) (valueNeZero_360 H hh.1) (by rw [primrecSuccEqZero_30, primrecSuccEqZero_30]), h1, h2]

lemma ltOrEqMonoLe {g h : F} {γ γ' : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (hh : ValuationSubringAbsoluteValueData H b h γ')
    (hle : γ ≤ γ') : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ g ≤ evalEqZero_3 H b σ h := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (filterUpwardsEventuallyLt H hg hh hlt).mono fun _ h => h.le
  · exact (filterUpwardsEq H hg hh).mono fun _ h => h.le

lemma ltTrichotomyAbsurdEq {g : F} {γ γ' : Γ} (h1 : ValuationSubringAbsoluteValueData H b g γ) (h2 : ValuationSubringAbsoluteValueData H b g γ') :
    γ = γ' := by
  rcases lt_trichotomy γ γ' with h | h | h
  · obtain ⟨σ, hσ⟩ := (filterUpwardsEventuallyLt H h1 h2 h).exists; exact absurd hσ (lt_irrefl _)
  · exact h
  · obtain ⟨σ, hσ⟩ := (filterUpwardsEventuallyLt H h2 h1 h).exists; exact absurd hσ (lt_irrefl _)

lemma logInProof_142 {t : PadicAlgCl p} (ht : t ≠ 0) :
    ValuationSubringAbsoluteValueData H b (ι t) (mk (Real.log ‖t‖) 0) := by
  refine ⟨(_root_.map_ne_zero _).mpr ht, valueNeZero_152 _ _, Filter.Eventually.of_forall fun σ => ?_⟩
  simp only [evalEqZero_3, H.norm, E, multiplicativeEqR, primrecSuccIdentity_3]; simp

include hb in
lemma keyLog_2 : ValuationSubringAbsoluteValueData H b z (twoNeZeroSub b c) := by
  have key : ∀ᶠ σ in filterPadicAlgCl p, logLeNatAbs (evalEqZero_3 H b σ z) = E (twoNeZeroSub b c) (Real.log ‖σ‖) := by
    filter_upwards [subIff_20 H hb] with σ hσ
    simp only [evalEqZero_3]; rw [aevalXSupportXEq H hσ.1, H.norm, logIdentity_217 hb hσ.2]
  refine ⟨?_, by unfold twoNeZeroSub; split <;> exact valueNeZero_152 _ _, key⟩
  rintro rfl
  obtain ⟨σ, hσ⟩ := (subIff_20 H hb).exists
  have := aevalXSupportXEq H hσ.1
  rw [map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hσ.1.2.1) this.symm

lemma mulNeZeroFilterUpwards {g h : F} {γ γ' : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (hh : ValuationSubringAbsoluteValueData H b h γ') :
    ValuationSubringAbsoluteValueData H b (g * h) (γ * γ') := by
  refine ⟨mul_ne_zero hg.1 hh.1, mul_ne_zero hg.2.1 hh.2.1, ?_⟩
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [map_mul, mulBoundInProof_5 (valueNeZero_360 H hg.1) (valueNeZero_360 H hh.1), h1, h2, mulEqAdd_151 hg.2.1 hh.2.1]

lemma invNeZeroFilterUpwards {g : F} {γ : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) : ValuationSubringAbsoluteValueData H b g⁻¹ γ⁻¹ := by
  refine ⟨inv_ne_zero hg.1, inv_ne_zero hg.2.1, ?_⟩
  filter_upwards [hg.2.2] with σ h1
  rw [map_inv₀, logInvEq (valueNeZero_360 H hg.1), h1, subIdentity_67 hg.2.1]

lemma oneNeZeroFilter : ValuationSubringAbsoluteValueData H b 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, Filter.Eventually.of_forall fun σ => ?_⟩
  rw [map_one, valuationEq]; simp [E, multiplicativeEqR, primrecSuccIdentity_3]

lemma powZeroSucc_2 {g : F} {γ : Γ} (hg : ValuationSubringAbsoluteValueData H b g γ) (n : ℕ) : ValuationSubringAbsoluteValueData H b (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact oneNeZeroFilter H
  | succ n ih => simp only [pow_succ]; exact mulNeZeroFilterUpwards H ih hg

lemma supInProof_5 {x : F} (s : Finset ℕ) (hs : s.Nonempty) (y : ℕ → F) (γ : ℕ → Γ)
    (hy : ∀ n ∈ s, ValuationSubringAbsoluteValueData H b (y n) (γ n))
    (hx : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x = s.sup fun n => evalEqZero_3 H b σ (y n)) :
    ValuationSubringAbsoluteValueData H b x (s.sup γ) := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s γ hs
  have hsup : s.sup γ = γ m := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  have logHeightLeFinrank : ∀ᶠ σ in filterPadicAlgCl p, ∀ n ∈ s, evalEqZero_3 H b σ (y n) ≤ evalEqZero_3 H b σ (y m) :=
    (Filter.eventually_all_finset s).mpr fun n hn =>
      ltOrEqMonoLe H (hy n hn) (hy m hm) (hmax n hn)
  have hxm : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x = evalEqZero_3 H b σ (y m) := by
    filter_upwards [hx, logHeightLeFinrank] with σ h1 h2
    rw [h1]
    exact le_antisymm (Finset.sup_le h2) (Finset.le_sup (f := fun n => evalEqZero_3 H b σ (y n)) hm)
  rw [hsup]
  refine ⟨?_, (hy m hm).2.1, ?_⟩
  · rintro rfl
    obtain ⟨σ, hσ⟩ := hxm.exists
    rw [map_zero] at hσ
    exact valueNeZero_360 H (hy m hm).1 hσ.symm
  · filter_upwards [hxm, (hy m hm).2.2] with σ h1 h2
    rw [h1, h2]

lemma valInProof_34 (hb : b = false → c ≠ 0) : Val (p := p) (twoNeZeroSub b c) := by
  cases b
  · exact ⟨c, hb rfl, by simp [twoNeZeroSub, multiplicativeEqR]⟩
  · exact ⟨1, one_ne_zero, by simp [twoNeZeroSub, multiplicativeEqR]⟩

lemma valueNeZero_400 : twoNeZeroSub b c ≠ 0 := by unfold twoNeZeroSub; split <;> exact valueNeZero_152 _ _

def subringInProof_22 (b : Bool) (c : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : Γ :=
  P.support.sup fun n => mk (Real.log ‖P.coeff n‖) 0 * twoNeZeroSub b c ^ n

include hb in
lemma aevalSubring {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : ValuationSubringAbsoluteValueData H b (aeval z P) (subringInProof_22 b c P) := by
  refine supInProof_5 H P.support (nonempty_support_iff.mpr hP) (fun n => ι (P.coeff n) * z ^ n) _
    (fun n hn => mulNeZeroFilterUpwards H (logInProof_142 H (Polynomial.mem_support_iff.mp hn))
      (powZeroSucc_2 H (keyLog_2 H hb) n)) ?_
  filter_upwards [subIff_20 H hb] with σ hσ
  exact aevalEqSupport_22 H hσ.1 P

include hb in
lemma valInProof_22 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : Val (p := p) (subringInProof_22 b c P) :=
  valSup _ (nonempty_support_iff.mpr hP) _ fun n hn =>
    algebraMapInProof_2 (valueNeZero_152 _ _) (pow_ne_zero _ valueNeZero_400)
      (valInProof_15 (Polynomial.mem_support_iff.mp hn)) (valuationEqUnder valueNeZero_400 (valInProof_34 hb) n)

include hb in
lemma existsVal_4 {g : F} (hg : g ≠ 0) : ∃ γ, ValuationSubringAbsoluteValueData H b g γ ∧ Val (p := p) γ := by
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨hValueNonneg_29, algebraMapInProof_146⟩ := (subIff_20 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ algebraMapInProof_146.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ algebraMapInProof_146.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hP : P ≠ 0 := by rintro rfl; simp at hPz
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with starProjectionInProof
  have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hu : ValuationSubringAbsoluteValueData H b u 1 := by
    refine ⟨hu0, one_ne_zero, ?_⟩
    filter_upwards [subIff_20 H hb] with σ hσ
    have h := h1 0 _ hσ.1
    have e : u = (u - 1) + 1 := by ring
    have h' : evalEqZero_3 H b σ u = 1 := by
      simp only [evalEqZero_3]
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]
    rw [h', valuationEq]; simp [E, multiplicativeEqR, primrecSuccIdentity_3]
  have hg' : g = u * aeval z P * (aeval z Q)⁻¹ := by
    rw [starProjectionInProof]; field_simp
  refine ⟨1 * subringInProof_22 b c P * (subringInProof_22 b c Q)⁻¹, ?_, ?_⟩
  · rw [hg']
    exact mulNeZeroFilterUpwards H (mulNeZeroFilterUpwards H hu (aevalSubring H hb hP)) (invNeZeroFilterUpwards H (aevalSubring H hb hQ))
  · have hP0 := (aevalSubring H hb hP).2.1
    have hAevalGtElim := (aevalSubring H hb hQ).2.1
    exact algebraMapInProof_2 (mul_ne_zero one_ne_zero hP0) (inv_ne_zero hAevalGtElim)
      (algebraMapInProof_2 one_ne_zero hP0 valuationEqOne (valInProof_22 hb hP)) (eqOrNeInvZeroEq hAevalGtElim (valInProof_22 hb hQ))

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def wfDvdMonoidComap (g : F) : Γ := if h : ∃ γ, ValuationSubringAbsoluteValueData H b g γ then h.choose else 0

include hb in
lemma existsValDiteTrue {g : F} (hg : g ≠ 0) : ValuationSubringAbsoluteValueData H b g (wfDvdMonoidComap H b g) := by
  have h : ∃ γ, ValuationSubringAbsoluteValueData H b g γ := let ⟨γ, h, _⟩ := existsVal_4 H hb hg; ⟨γ, h⟩
  simp only [wfDvdMonoidComap, h, dite_true]; exact h.choose_spec

lemma subfieldEqAevalIdentity : wfDvdMonoidComap H b 0 = 0 := by
  have : ¬ ∃ γ, ValuationSubringAbsoluteValueData H b 0 γ := fun ⟨_, h⟩ => h.1 rfl
  simp only [wfDvdMonoidComap, this, dite_false]

include hb in
lemma sigmaAndEq {g : F} {γ : Γ} (h : ValuationSubringAbsoluteValueData H b g γ) : wfDvdMonoidComap H b g = γ :=
  ltTrichotomyAbsurdEq H (existsValDiteTrue H hb h.1) h

include hb in
lemma zeroLeMapZeroLe {x y : F} (h : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x ≤ evalEqZero_3 H b σ y) :
    wfDvdMonoidComap H b x ≤ wfDvdMonoidComap H b y := by
  by_cases hx : x = 0
  · rw [hx, subfieldEqAevalIdentity]; exact zero_le
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero, le_zero_iff] at hσ
    exact absurd hσ (valueNeZero_360 H hx)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (filterUpwardsEventuallyLt H (existsValDiteTrue H hb hy) (existsValDiteTrue H hb hx) hc)).exists
  exact absurd h1 (not_le.mpr h2)

include hb in
lemma mapZeroAbsurdLt_4 {x y : F} (h : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x < evalEqZero_3 H b σ y) :
    wfDvdMonoidComap H b x < wfDvdMonoidComap H b y := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero] at hσ
    exact absurd hσ not_lt_zero
  by_cases hx : x = 0
  · rw [hx, subfieldEqAevalIdentity]; exact zero_lt_iff.mpr (existsValDiteTrue H hb hy).2.1
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (ltOrEqMonoLe H (existsValDiteTrue H hb hy) (existsValDiteTrue H hb hx) hc)).exists
  exact absurd h1 (not_lt.mpr h2)

include hb in
lemma filterEventuallyLe {x y : F} (h : wfDvdMonoidComap H b x ≤ wfDvdMonoidComap H b y) :
    ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x ≤ evalEqZero_3 H b σ y := by
  by_cases hx : x = 0
  · subst hx; exact Filter.Eventually.of_forall fun σ => by rw [map_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy; rw [subfieldEqAevalIdentity, le_zero_iff] at h; exact absurd h (existsValDiteTrue H hb hx).2.1
  exact ltOrEqMonoLe H (existsValDiteTrue H hb hx) (existsValDiteTrue H hb hy) h

variable (b) in
include hb in
def sigmaInProof : Valuation F Γ where
  toFun := wfDvdMonoidComap H b
  map_zero' := subfieldEqAevalIdentity H
  map_one' := sigmaAndEq H hb (oneNeZeroFilter H)
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg, subfieldEqAevalIdentity]
    by_cases hh : h = 0
    · simp [hh, subfieldEqAevalIdentity]
    exact sigmaAndEq H hb (mulNeZeroFilterUpwards H (existsValDiteTrue H hb hg) (existsValDiteTrue H hb hh))
  map_add_le_max' g h := by
    rcases le_total (wfDvdMonoidComap H b g) (wfDvdMonoidComap H b h) with hgh | hgh
    · refine le_trans (zeroLeMapZeroLe H hb ?_) (le_max_right _ _)
      filter_upwards [filterEventuallyLe H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le hσ le_rfl)
    · refine le_trans (zeroLeMapZeroLe H hb ?_) (le_max_left _ _)
      filter_upwards [filterEventuallyLe H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le le_rfl hσ)

lemma sigmaIdentity_5 (g : F) : sigmaInProof H b hb g = wfDvdMonoidComap H b g := rfl

lemma sigmaEqLog {t : PadicAlgCl p} (ht : t ≠ 0) : sigmaInProof H b hb (ι t) = mk (Real.log ‖t‖) 0 :=
  sigmaAndEq H hb (logInProof_142 H ht)

lemma sigmaIdentity_4 : sigmaInProof H b hb z = twoNeZeroSub b c := sigmaAndEq H hb (keyLog_2 H hb)

lemma sigmaEqSupport {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    sigmaInProof H b hb (aeval z P) = P.support.sup fun n => sigmaInProof H b hb (ι (P.coeff n)) * sigmaInProof H b hb z ^ n := by
  rw [sigmaIdentity_5, sigmaAndEq H hb (aevalSubring H hb hP), subringInProof_22]
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [sigmaEqLog H hb (Polynomial.mem_support_iff.mp hn), sigmaIdentity_4]

lemma primrecSuccNeZero_2 : primrecSucc (twoNeZeroSub b c) ≠ 0 := by
  unfold twoNeZeroSub; split <;> simp [primrecSuccIdentity_3]

lemma sigmaStrictBound {P Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0)
    (hle : sigmaInProof H b hb (aeval z P) ≤ sigmaInProof H b hb (aeval z Q)) :
    ∃ t, sigmaInProof H b hb (aeval z P - ι t * aeval z Q) < sigmaInProof H b hb (aeval z Q) := by
  set W := sigmaInProof H b hb with hW
  have hAevalEqZeroLtIff : W (aeval z Q) ≠ 0 := by
    rw [hW, sigmaIdentity_5, sigmaAndEq H hb (aevalSubring H hb hQ)]; exact (aevalSubring H hb hQ).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨0, by simpa using hlt⟩
  have hz : W z ≠ 0 := by rw [hW, sigmaIdentity_4]; exact valueNeZero_400
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Q.support
    (fun n => W (ι (Q.coeff n)) * W z ^ n) (nonempty_support_iff.mpr hQ)
  have hQj : W (aeval z Q) = W (ι (Q.coeff j)) * W z ^ j := by
    rw [hW, sigmaEqSupport H hb hQ]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun n => W (ι (Q.coeff n)) * W z ^ n) hj)
  have depBound_2 : ∀ R : (PadicAlgCl p)[X], ∀ n,
      W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z R) := by
    intro R n
    by_cases hn : R.coeff n = 0
    · rw [hn, map_zero, map_zero, zero_mul]; exact zero_le
    have hR : R ≠ 0 := by rintro rfl; simp at hn
    rw [hW, sigmaEqSupport H hb hR]
    exact Finset.le_sup (f := fun n => W (ι (R.coeff n)) * W z ^ n)
      (Polynomial.mem_support_iff.mpr hn)
  have hCoeffNePolynomial : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hpos : ∀ n : ℕ, 0 < W z ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hz)
  have hQc : 0 < W (ι (Q.coeff j)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hCoeffNePolynomial))
  set t := P.coeff j / Q.coeff j with adicAbvAddLeMax_2
  have ht : W (ι t) ≤ 1 := by
    have h1 := depBound_2 P j
    rw [heq, hQj, mul_le_mul_iff_left₀ (hpos j)] at h1
    have e : ι (P.coeff j) = ι t * ι (Q.coeff j) := by
      rw [← map_mul, adicAbvAddLeMax_2, div_mul_cancel₀ _ hCoeffNePolynomial]
    rw [e, map_mul] at h1
    have h2 : W (ι t) * W (ι (Q.coeff j)) ≤ 1 * W (ι (Q.coeff j)) := by rwa [one_mul]
    exact (mul_le_mul_iff_left₀ hQc).mp h2
  set R := P - C t * Q with maxInProof_118
  have toExtInProof_20 : aeval z R = aeval z P - ι t * aeval z Q := by
    simp [maxInProof_118, map_sub, map_mul, aeval_C]
  refine ⟨t, ?_⟩
  rw [← toExtInProof_20]
  by_cases hR0Impl : R = 0
  · rw [hR0Impl, map_zero, map_zero]; exact zero_lt_iff.mpr hAevalEqZeroLtIff
  have htermImpl : ∀ n ∈ R.support, W (ι (R.coeff n)) * W z ^ n < W (aeval z Q) := by
    intro n hn
    have hn' : R.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    have hcoefImpl : ι (R.coeff n) = ι (P.coeff n) - ι t * ι (Q.coeff n) := by
      rw [maxInProof_118, coeff_sub, coeff_C_mul, map_sub, map_mul]
    have hnj : n ≠ j := by
      rintro rfl; apply hn'
      rw [maxInProof_118, coeff_sub, coeff_C_mul, adicAbvAddLeMax_2, div_mul_cancel₀ _ hCoeffNePolynomial, sub_self]
    have hA : W (ι (P.coeff n)) * W z ^ n ≤ W (aeval z Q) := heq ▸ depBound_2 P n
    have hB : W (ι t * ι (Q.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [map_mul, mul_assoc]; exact le_trans (mul_le_of_le_one_left' ht) (depBound_2 Q n)
    have hle' : W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [hcoefImpl]
      rcases le_total (W (ι (P.coeff n))) (W (ι t * ι (Q.coeff n))) with h | h
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le h le_rfl))) hB
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le le_rfl h))) hA
    refine lt_of_le_of_ne hle' fun h => hnj ?_
    have hc0 : W (ι (R.coeff n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hn')
    have subgroupZMod_3 := congrArg primrecSucc h
    rw [hQj, primrecSuccIdentity hc0 (pow_ne_zero _ hz), primrecSuccIdentity hQc.ne' (pow_ne_zero _ hz),
      primrecSuccIdentity_2 hz, primrecSuccIdentity_2 hz, hW, sigmaEqLog H hb hn', sigmaEqLog H hb hCoeffNePolynomial, primrecSuccIdentity_3, primrecSuccIdentity_3,
      sigmaIdentity_4] at subgroupZMod_3
    have := primrecSuccNeZero_2 (b := b) (c := c)
    simp only [zero_add] at subgroupZMod_3
    exact_mod_cast mul_right_cancel₀ this subgroupZMod_3
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup R.support (nonempty_support_iff.mpr hR0Impl)
    (fun n => W (ι (R.coeff n)) * W z ^ n)
  rw [hW, sigmaEqSupport H hb hR0Impl, ← hW, e]
  exact htermImpl m hm

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

lemma sigmaBound {x y : F} (h : ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x ≤ evalEqZero_3 H b σ y) :
    sigmaInProof H b hb x ≤ sigmaInProof H b hb y := zeroLeMapZeroLe H hb h

lemma sigmaAndLe {x y : F} (h : sigmaInProof H b hb x ≤ sigmaInProof H b hb y) :
    ∀ᶠ σ in filterPadicAlgCl p, evalEqZero_3 H b σ x ≤ evalEqZero_3 H b σ y := filterEventuallyLe H hb h

lemma injectiveGt (g : F) (hg1 : sigmaInProof H b hb g ≤ 1) : ∃ t, sigmaInProof H b hb (g - ι t) < 1 := by
  set W := sigmaInProof H b hb with hW
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, map_zero, sub_zero, map_zero]; exact zero_lt_one' Γ⟩
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨hValueNonneg_29, algebraMapInProof_146⟩ := (subIff_20 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ algebraMapInProof_146.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ algebraMapInProof_146.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with starProjectionInProof
  have hu1 : W (u - 1) < 1 := by
    have := mapZeroAbsurdLt_4 H hb (x := u - 1) (y := 1)
      (by filter_upwards [subIff_20 H hb] with σ hσ; rw [map_one]; exact h1 0 _ hσ.1)
    exact lt_of_lt_of_eq this (sigmaAndEq H hb (oneNeZeroFilter H))
  have hu : W u = 1 := by
    have e : u = (u - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hg' : g = u * (aeval z P / aeval z Q) := by rw [starProjectionInProof]; field_simp
  have hPQ : W (aeval z P / aeval z Q) ≤ 1 := by rwa [hg', map_mul, hu, one_mul] at hg1
  have hAevalEqZeroLtIff : 0 < W (aeval z Q) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hQz)
  have hle : W (aeval z P) ≤ W (aeval z Q) := by
    rw [map_div₀] at hPQ
    have := (mul_le_mul_iff_left₀ hAevalEqZeroLtIff).mpr hPQ
    rwa [div_mul_cancel₀ _ hAevalEqZeroLtIff.ne', one_mul] at this
  obtain ⟨t, ht⟩ := sigmaStrictBound H hb hQ hle
  refine ⟨t, ?_⟩
  have e : g - ι t = (u - 1) * (aeval z P / aeval z Q) +
      (aeval z P - ι t * aeval z Q) * (aeval z Q)⁻¹ := by
    rw [hg']; field_simp; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ) hu1
  · rw [map_mul, map_inv₀, mul_inv_lt_iff₀ hAevalEqZeroLtIff, one_mul]; exact ht

end

end sigmaAnd


theorem sigmaAnd : RestrictIsOpenBaseSecData := by
  intro p _ F _ _ D l z c H b hb
  refine ⟨sigmaAnd.sigmaInProof H.tosubmoduleInProof_22 b hb, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, hr, hP⟩ := sigmaAnd.iffMinpolyRootSet _
      ((sigmaAnd.existsValDiteTrue H.tosubmoduleInProof_22 hb hg).2.2.and (sigmaAnd.subIff_20 H.tosubmoduleInProof_22 hb))
    refine ⟨r, hr, fun ρ hA hRStrictBound_2 => ?_⟩
    have hCBound_4 : ‖c‖ < ‖ρ‖ := by
      have := hA.2.2.2; rwa [norm_zero, max_eq_right (norm_nonneg ρ)] at this
    have kInProof : ρ ≠ 0 := hA.2.1
    have hσ1 : ‖if b then ρ else c / ρ‖ < 1 := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr kInProof)).mpr hCBound_4
      · exact hA.2.2.1
    have e : sigmaAnd.idealMembership b c (if b then ρ else c / ρ) = ρ := by
      cases b
      · simp [sigmaAnd.idealMembership, div_div_cancel₀ (hb rfl)]
      · simp [sigmaAnd.idealMembership]
    have h := (hP _ hRStrictBound_2 hσ1).1
    simp only [sigmaAnd.evalEqZero_3, e] at h
    rw [h]; rfl
  · have hap : ∀ᶠ σ in sigmaAnd.filterPadicAlgCl p,
        IsHomogeneousSubalgebraCondition p (sigmaAnd.evalEqZero_3 H.tosubmoduleInProof_22 b σ) (H.δ 0) := by
      filter_upwards [sigmaAnd.subIff_20 H.tosubmoduleInProof_22 hb] with σ hσ
      exact H.ap 0 _ hσ.1
    refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
    · rcases le_total (sigmaAnd.sigmaInProof H.tosubmoduleInProof_22 b hb g) (sigmaAnd.sigmaInProof H.tosubmoduleInProof_22 b hb h)
        with hgh | hgh
      · rw [max_eq_right hgh, ← map_mul]
        refine sigmaAnd.sigmaBound H.tosubmoduleInProof_22 hb ?_
        filter_upwards [hap, sigmaAnd.sigmaAndLe H.tosubmoduleInProof_22 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_right hσ, ← map_mul] at this
      · rw [max_eq_left hgh, ← map_mul]
        refine sigmaAnd.sigmaBound H.tosubmoduleInProof_22 hb ?_
        filter_upwards [hap, sigmaAnd.sigmaAndLe H.tosubmoduleInProof_22 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_left hσ, ← map_mul] at this
    · rw [← map_mul, ← map_mul]
      refine sigmaAnd.sigmaBound H.tosubmoduleInProof_22 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.mul g h
      rwa [← map_mul, ← map_mul] at this
    · rw [← map_mul]
      refine sigmaAnd.sigmaBound H.tosubmoduleInProof_22 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.prime
      rwa [← map_mul] at this
  · intro g
    by_cases hg : g = 0
    · refine ⟨0, ?_, by simp [hg]⟩
      rw [hg, map_zero]; simp [logLeNatAbs]
    · obtain ⟨γ, hγ, t, ht, e⟩ := sigmaAnd.existsVal_4 H.tosubmoduleInProof_22 hb hg
      refine ⟨t, ?_, by simp [ht, hg]⟩
      rw [sigmaAnd.sigmaIdentity_5, sigmaAnd.sigmaAndEq H.tosubmoduleInProof_22 hb hγ, e]
  · exact fun g hg => sigmaAnd.injectiveGt H.tosubmoduleInProof_22 hb g hg

end Arithmetic.PadicValuationGraphs
