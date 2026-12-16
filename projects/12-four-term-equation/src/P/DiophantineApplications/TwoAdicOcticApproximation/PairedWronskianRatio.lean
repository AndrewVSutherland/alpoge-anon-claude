import P.DiophantineApplications.TwoAdicResidueFields.AdjMemPair

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "ι" => algebraMap K F
local notation "A" => subringInProof_32 K t
local notation "T" => sumIffAeval K t

def pairedWronskianRatio (g : A) : ℝ := isUnitIffEval K t g
def subgroupEquiv (k : ℕ) (g : A) : Prop := (g : F) ∈ placeMax K t k
def toSubringInProof (c : K) (h : ‖c‖ ≤ 1) : A := ⟨ι c, (ofRealEqComapIdentity c).le.trans h⟩
variable {f g c : subringInProof_32 K t} {r s : ℝ} {j k : ℕ}
theorem toSubringInProof_4 (c : K) (h : ‖c‖ ≤ 1) : addSubgroupLam (toSubringInProof c h : A) := ⟨c, rfl⟩
theorem nonnegativeEqNorm (c : K) (h : ‖c‖ ≤ 1) : pairedWronskianRatio (toSubringInProof c h : A) = ‖c‖ := ofRealEqComapIdentity c
theorem isOfFinOrderLeSpan (g : A) : 0 ≤ pairedWronskianRatio g := valueNonneg_64 _
theorem succGt (g : A) : pairedWronskianRatio g ≤ 1 := g.2
theorem nonnegativeEqOne : pairedWronskianRatio (1 : A) = 1 := ackMembershipIdentity_3
theorem evalEqZero_25 : pairedWronskianRatio (0 : A) = 0 := integralIdentityEq
theorem nonnegativeIdentity (g : A) : pairedWronskianRatio (-g) = pairedWronskianRatio g := normIdentityLeAntisymmEq _
theorem primrecSuccNonneg_2 (g : A) (n : ℕ) : pairedWronskianRatio (g ^ n) = pairedWronskianRatio g ^ n := powIdentity_100 _ n
theorem nonnegativePos (h : g ≠ 0) : 0 < pairedWronskianRatio g := lt_of_not_ge fun a => h (Subtype.ext (gEqZero_8 a))
theorem nonnegativeNeZero (h : 0 < pairedWronskianRatio g) : g ≠ 0 := by rintro rfl; exact h.ne' evalEqZero_25
theorem primrecSuccNonneg_3 (f g : A) : pairedWronskianRatio (f * g) ≤ pairedWronskianRatio f * pairedWronskianRatio g := mulMemNonunits_2 _ _
theorem nonnegativeBound (f g : A) : pairedWronskianRatio (f * g) ≤ pairedWronskianRatio f := (primrecSuccNonneg_3 f g).trans (mul_le_of_le_one_right (isOfFinOrderLeSpan f) (succGt g))
theorem nonnegativeBound_3 (f g : A) : pairedWronskianRatio (f * g) ≤ pairedWronskianRatio g := mul_comm g f ▸ nonnegativeBound g f
theorem addGt_3 (a : pairedWronskianRatio f ≤ r) (b : pairedWronskianRatio g ≤ r) : pairedWronskianRatio (f + g) ≤ r := ad a b
theorem nonnegativeLtR (a : pairedWronskianRatio f < r) (b : pairedWronskianRatio g < r) : pairedWronskianRatio (f + g) < r := addLtR a b
theorem nonnegativeLeR (a : pairedWronskianRatio f ≤ r) (b : pairedWronskianRatio g ≤ r) : pairedWronskianRatio (f - g) ≤ r := constantCoeffEqAdd a b
theorem nonnegativeLtR_2 (a : pairedWronskianRatio f < r) (b : pairedWronskianRatio g < r) : pairedWronskianRatio (f - g) < r := subLtR a b
theorem nonnegativeIdentity_2 (a : pairedWronskianRatio (f - g) < pairedWronskianRatio g) : pairedWronskianRatio f = pairedWronskianRatio g := by
  refine le_antisymm (by simpa using addGt_3 a.le (le_refl (pairedWronskianRatio g))) (le_of_not_gt fun b => ?_)
  simpa using nonnegativeLtR_2 b a
theorem addSubgroupLam.primrecSuccNonneg_3 (h : addSubgroupLam c) (g : A) : pairedWronskianRatio (c * g) = pairedWronskianRatio c * pairedWronskianRatio g := by
  obtain ⟨k, e⟩ := h
  show isUnitIffEval K t (c * g) = isUnitIffEval K t c * isUnitIffEval K t g
  rw [e, placeEq, ofRealEqComapIdentity]
theorem addSubgroupLam.valuationStrictBound_2 (h : addSubgroupLam c) (h0 : c ≠ 0) (a : pairedWronskianRatio g < 1) : pairedWronskianRatio (c * g) < pairedWronskianRatio c := by
  rw [h.primrecSuccNonneg_3]; exact mul_lt_of_lt_one_right (nonnegativePos h0) a
theorem addSubgroupLam.nonnegativeLtOne (h : addSubgroupLam c) (a : pairedWronskianRatio (c * g) < pairedWronskianRatio c) : pairedWronskianRatio g < 1 := by
  rw [h.primrecSuccNonneg_3] at a; exact lt_of_not_ge fun b => a.not_ge (le_mul_of_one_le_right (isOfFinOrderLeSpan c) b)
theorem addSubgroupLam.existsCharZeroIsAlgClosed (a : addSubgroupLam f) : addSubgroupLam (-f) := by obtain ⟨c, a⟩ := a; exact ⟨-c, by simp [a]⟩
theorem addSubgroupLam.aevalIff : addSubgroupLam (0 : A) := ⟨0, by simp⟩
theorem addSubgroupLam.contDiffAtEqFderiv_2 (n : ℕ) [n.AtLeastTwo] : addSubgroupLam (OfNat.ofNat n : A) :=
  ⟨OfNat.ofNat n, by rw [map_ofNat]; exact map_ofNat (subringInProof_32 K t).subtype n⟩
theorem nonnegativeEqNorm_2 : pairedWronskianRatio (2 : A) = ‖(2 : K)‖ := by
  rw [← normIdentity_66 (t := t)]; exact congrArg _ (map_ofNat (subringInProof_32 K t).subtype 2)
theorem nonnegativeIdentity_4 (g : A) : ∃ c : A, addSubgroupLam c ∧ pairedWronskianRatio c = pairedWronskianRatio g := by
  obtain ⟨c, e⟩ := normIdentity_40 (K := K) (t := t) g
  exact ⟨toSubringInProof c (e ▸ g.2), toSubringInProof_4 _ _, (nonnegativeEqNorm _ _).trans e.symm⟩
theorem primrecSuccNonneg_4 (f g : A) : ∃ c : A, addSubgroupLam c ∧ pairedWronskianRatio c = max (pairedWronskianRatio f) (pairedWronskianRatio g) := by
  rcases max_choice (pairedWronskianRatio f) (pairedWronskianRatio g) with a | a <;> rw [a] <;> exact nonnegativeIdentity_4 _
theorem addSubgroupLam.mulIdentity_10 (h : addSubgroupLam c) (a : pairedWronskianRatio g ≤ pairedWronskianRatio c) : ∃ r, g = c * r ∧ (addSubgroupLam g → addSubgroupLam r) ∧ ∀ k, subgroupEquiv k g → subgroupEquiv k r := by
  rcases eq_or_ne c 0 with rfl | h0
  · have : g = 0 := Subtype.ext (gEqZero_8 (a.trans evalEqZero_25.le))
    exact ⟨g, by rw [this, mul_zero], id, fun _ => id⟩
  have p := nonnegativePos h0
  obtain ⟨k, e⟩ := h
  have e' : pairedWronskianRatio c = ‖k‖ := by rw [pairedWronskianRatio, e, ofRealEqComapIdentity]
  have mvPolynomialInProof : ι k ≠ 0 := e ▸ fun z => h0 (Subtype.ext z)
  refine ⟨⟨g / ι k, ?_⟩, Subtype.ext ?_, fun ⟨b, hb⟩ => ⟨b / k, ?_⟩, fun _ h => placeMax.evalLePow h k⟩
  · show isUnitIffEval K t _ ≤ 1
    rw [prodIdentity_29, ← e', div_le_one p]; exact a
  · show (g : F) = c * (g / ι k)
    rw [e, mul_div_cancel₀ _ mvPolynomialInProof]
  · show (g : F) / ι k = _
    rw [hb, map_div₀]
theorem addSubgroupLam.pNeNatDegree [IsAlgClosed K] (h : addSubgroupLam c) {n : ℕ} (hn : 0 < n) : ∃ r : A, addSubgroupLam r ∧ r ^ n = c := by
  obtain ⟨k, e⟩ := h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq k hn
  have : ‖b‖ ^ n ≤ 1 := by rw [← norm_pow, hb, ← ofRealEqComapIdentity (t := t), ← e]; exact c.2
  refine ⟨toSubringInProof b ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this), toSubringInProof_4 _ _, Subtype.ext ?_⟩
  show (ι b) ^ n = c
  rw [← map_pow, hb, e]
theorem subgroupEquiv.distBound_5 (h : addSubgroupLam c) : subgroupEquiv 0 c := by obtain ⟨k, e⟩ := h; rw [subgroupEquiv, e]; exact placeMax.c k
theorem subgroupEquiv.sumIffAeval : subgroupEquiv 1 T := placeMax.sumIffAeval
theorem subgroupEquiv.mono (a : subgroupEquiv j g) (e : j ≤ k) : subgroupEquiv k g := placeMax.mono a e
theorem subgroupEquiv.add (a : subgroupEquiv j f) (b : subgroupEquiv k g) : subgroupEquiv (max j k) (f + g) := placeMax.add a b
theorem subgroupEquiv.intermediateFieldGt (a : subgroupEquiv j f) (b : subgroupEquiv k g) : subgroupEquiv (max j k) (f - g) := placeMax.intermediateFieldGt a b
theorem subgroupEquiv.existsCharZeroIsAlgClosed (a : subgroupEquiv j f) : subgroupEquiv j (-f) := placeMax.existsCharZeroIsAlgClosed a
theorem subgroupEquiv.mul (a : subgroupEquiv j f) (b : subgroupEquiv k g) : subgroupEquiv (j + k) (f * g) := placeMax.mul a b
theorem subgroupEquiv.pow (a : subgroupEquiv j f) (n : ℕ) : subgroupEquiv (j * n) (f ^ n) := placeMax.pow a n
macro "cn" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | exact addSubgroupLam.aevalIff | apply addSubgroupLam.add | apply addSubgroupLam.intermediateFieldGt | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul | apply addSubgroupLam.pow | exact addSubgroupLam.contDiffAtEqFderiv_2 _))
macro "gg" : tactic => `(tactic| ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.existsCharZeroIsAlgClosed | apply subgroupEquiv.mul | apply subgroupEquiv.pow | exact subgroupEquiv.distBound_5 (addSubgroupLam.contDiffAtEqFderiv_2 _))); decide))

theorem KillingFormToSubmoduleCondition.z (R : KillingFormToSubmoduleCondition K t) (a : pairedWronskianRatio g < 1) (x : R.V) : R.ρ x g = 0 := (R.ker g).1 a x
theorem KillingFormToSubmoduleCondition.nz (R : KillingFormToSubmoduleCondition K t) (h : addSubgroupLam c) (a : pairedWronskianRatio c = 1) (x : R.V) : R.ρ x c ≠ 0 := fun z => (R.hOneStrictBound c h x z).ne a
theorem tailGt (hr : 0 < r) : ∃ (B : Type) (_ : CommRing B) (φ : A →+* B), ∀ g, φ g = 0 ↔ pairedWronskianRatio g < r :=
  ⟨A ⧸ idealInProof_4 K t r hr, inferInstance, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem aevalEqZero_4 (R : KillingFormToSubmoduleCondition K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → K) (i : Fin n) : ‖c i‖ ≤ isUnitIffEval K t (∑ i, ι (c i) * f i) := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => ‖c i‖
  refine (hm i).trans (le_of_not_gt fun b => ?_)
  have p : 0 < ‖c m‖ := (valueNonneg_64 _).trans_lt b
  have q : ∀ i, ‖c i / c m‖ ≤ 1 := fun i => by rw [norm_div, div_le_one p]; exact hm i
  have e : pairedWronskianRatio (∑ i, toSubringInProof _ (q i) * f i) < 1 := by
    have : ((∑ i, toSubringInProof _ (q i) * f i : A) : F) = (∑ i, ι (c i) * f i) / ι (c m) := by
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        show ι (c i / c m) * f i = _
        rw [map_div₀]; ring
    rw [pairedWronskianRatio, this, prodIdentity_29, div_lt_one p]; exact b
  have := R.z e x
  rw [map_sum] at this
  refine R.nz (toSubringInProof_4 _ (q m)) ?_ x (h _ (fun i => KillingFormToSubmoduleCondition.comapIdentity (toSubringInProof_4 _ (q i)) x) (by simpa only [map_mul] using this) m)
  rw [nonnegativeEqNorm, div_self (norm_pos_iff.1 p), norm_one]
theorem nonnegativeBound_9 (R : KillingFormToSubmoduleCondition K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → A) (hc : ∀ i, addSubgroupLam (c i)) (i : Fin n) : pairedWronskianRatio (c i) ≤ pairedWronskianRatio (∑ i, c i * f i) := by
  choose k hk using hc
  have := aevalEqZero_4 R f x h k i
  rw [pairedWronskianRatio, pairedWronskianRatio, hk, ofRealEqComapIdentity, AddSubmonoidClass.coe_finset_sum]
  simpa only [MulMemClass.coe_mul, hk] using this
theorem opt [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) (hS : Spec K t) (R : KillingFormToSubmoduleCondition K t) {n : ℕ} (f : Fin n → A)
    (hf : ∀ i, subgroupEquiv k (f i)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0) (hg : subgroupEquiv k g) :
    ∃ c : Fin n → A, (∀ i, addSubgroupLam (c i) ∧ pairedWronskianRatio (c i) ≤ pairedWronskianRatio g) ∧ ∀ (π s : A) (c' : Fin n → A), addSubgroupLam π → π ≠ 0 →
      g - ∑ i, c i * f i = π * s → (∀ i, addSubgroupLam (c' i)) → pairedWronskianRatio (s - ∑ i, c' i * f i) < 1 → pairedWronskianRatio s < 1 := by
  obtain ⟨c, hc⟩ := hS.opt k n (fun i => f i) g hg (fun i => ⟨hf i, sqrtBoundLeRfl (f i).2⟩)
    fun c a i => (aevalEqZero_4 R f x h c i).trans_lt (a.isUnitIffEval h2 one_pos)
  have b : ∀ i, ‖c i‖ ≤ pairedWronskianRatio g := fun i => le_of_not_gt fun a => by
    have p : 0 < ‖c i‖ := (isOfFinOrderLeSpan g).trans_lt a
    have := hc (c i) (fun j => -c j / c i) (leRflSqrtBound (by
      have : ((g : F) - ∑ j, ι (c j) * f j) / ι (c i) - ∑ j, ι (-c j / c i) * f j = g / ι (c i) := by
        simp only [map_div₀, map_neg, sub_div, Finset.sum_div, neg_div, neg_mul, Finset.sum_neg_distrib,
          div_mul_eq_mul_div]
        ring
      rw [this, prodIdentity_29, div_lt_one p]; exact a)) i
    rw [norm_div, norm_neg, div_self p.ne'] at this; exact this.false
  refine ⟨fun i => toSubringInProof (c i) ((b i).trans (succGt g)), fun i => ⟨toSubringInProof_4 _ _, (nonnegativeEqNorm _ _).le.trans (b i)⟩, ?_⟩
  rintro π s c' ⟨p, hp⟩ h0 e hc' a
  choose k hk using hc'
  have p0 : ι p ≠ 0 := hp ▸ fun z => h0 (Subtype.ext z)
  have e' : (g : F) - ∑ j, ι (c j) * f j = ι p * s := by
    have := congrArg Subtype.val e
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, hp] at this
    exact this
  have := hc p k (leRflSqrtBound (by
    rw [e', mul_div_cancel_left₀ _ p0]
    rw [pairedWronskianRatio, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum] at a
    simpa only [MulMemClass.coe_mul, hk] using a))
  have z : pairedWronskianRatio (∑ i, c' i * f i) < 1 := (R.ker _).2 fun x => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, R.z (g := c' i) (by rw [pairedWronskianRatio, hk, ofRealEqComapIdentity]; exact this i), zero_mul]
  simpa using nonnegativeLtR a z

end Arithmetic.TwoAdicEighthPowers
