import P.DiophantineApplications.TwoAdicResidueFields.Spec

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

class ValuationTacticClass (t : F) : Prop where
  ex : ∀ g, ∃ c : K, (∀ w ∈ valuationInProof K t, w g ≤ w (ι c)) ∧ ∃ w ∈ valuationInProof K t, w g = w (ι c)

variable {K} in
theorem Frame.comapIdentity_2 {D : Derivation K F F} {t : F} (Φ : Frame D t) : ValuationTacticClass K t := ⟨fun g => by
  haveI := Φ.finite
  haveI : Nonempty Φ.V := ⟨Φ.root⟩
  choose c hc using fun x => (Φ.S x).scale g
  obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖c x‖
  refine ⟨c x, fun w hw => ?_, _, Φ.algebraicIndependentIdentity x, hc x⟩
  obtain ⟨y, hy⟩ := Φ.gEqInl w hw
  exact (hy _ _).1 ((hc y).le.trans (((Φ.algebraicIndependentIdentity y).1 _ _).2 (hx y)))⟩

variable (t : F) [h : ValuationTacticClass K t]
def isUnitIffEval (g : F) : ℝ := ‖(h.ex g).choose‖
variable {K t}
theorem normIdentity_40 (g : F) : ∃ c : K, isUnitIffEval K t g = ‖c‖ := ⟨_, rfl⟩
theorem valueNonneg_64 (g : F) : 0 ≤ isUnitIffEval K t g := norm_nonneg _
theorem sqrtBound_5 {g : F} {c : K} : isUnitIffEval K t g ≤ ‖c‖ ↔ ∀ w ∈ valuationInProof K t, w g ≤ w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  exact ⟨fun a v hvImpl => (h1 v hvImpl).trans ((hvImpl.1 _ _).2 a), fun a => (hw.1 _ _).1 (e ▸ a w hw)⟩
theorem normIffValuation {g : F} {c : K} : isUnitIffEval K t g < ‖c‖ ↔ ∀ w ∈ valuationInProof K t, w g < w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  refine ⟨fun a v hvImpl => (h1 v hvImpl).trans_lt (lt_of_not_ge fun b => a.not_ge ((hvImpl.1 _ _).1 b)), fun a => ?_⟩
  exact lt_of_not_ge fun b => (a w hw).not_ge (e ▸ (hw.1 _ _).2 b)
theorem valuationIff_46 {g : F} : isUnitIffEval K t g ≤ 1 ↔ ∀ w ∈ valuationInProof K t, w g ≤ 1 := by simpa using sqrtBound_5 (g := g) (c := (1 : K))
theorem valuationIff_32 {g : F} : isUnitIffEval K t g < 1 ↔ ∀ w ∈ valuationInProof K t, w g < 1 := by simpa using normIffValuation (g := g) (c := (1 : K))
theorem ofRealEqComapIdentity (c : K) : isUnitIffEval K t (ι c) = ‖c‖ := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  exact le_antisymm (sqrtBound_5.2 fun _ _ => le_rfl) (le_of_not_gt fun a => (normIffValuation.1 a w hw).false)
theorem integralIdentityEq : isUnitIffEval K t 0 = 0 := by simpa using ofRealEqComapIdentity (t := t) (0 : K)
theorem ackMembershipIdentity_3 : isUnitIffEval K t 1 = 1 := by simpa using ofRealEqComapIdentity (t := t) (1 : K)
theorem normIdentity_66 : isUnitIffEval K t 2 = ‖(2 : K)‖ := by simpa [map_ofNat] using ofRealEqComapIdentity (t := t) (2 : K)
theorem gEqZero_8 {g : F} (e : isUnitIffEval K t g ≤ 0) : g = 0 := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  simpa using sqrtBound_5 (c := (0 : K)).1 (by simpa using e) w hw
theorem normIdentityLeAntisymmEq (g : F) : isUnitIffEval K t (-g) = isUnitIffEval K t g := by
  obtain ⟨c, e⟩ := normIdentity_40 (K := K) (t := t) g
  obtain ⟨c', e'⟩ := normIdentity_40 (K := K) (t := t) (-g)
  exact le_antisymm (e ▸ sqrtBound_5.2 fun w hw => by simpa using sqrtBound_5.1 e.le w hw)
    (e' ▸ sqrtBound_5.2 fun w hw => by simpa using sqrtBound_5.1 e'.le w hw)
theorem maxBound_6 (f g : F) : isUnitIffEval K t (f + g) ≤ max (isUnitIffEval K t f) (isUnitIffEval K t g) := by
  obtain ⟨c, e⟩ : ∃ c : K, max (isUnitIffEval K t f) (isUnitIffEval K t g) = ‖c‖ := by
    rcases max_choice (isUnitIffEval K t f) (isUnitIffEval K t g) with a | a <;> rw [a] <;> exact normIdentity_40 _
  rw [e]
  exact sqrtBound_5.2 fun w hw => w.map_add_le (sqrtBound_5.1 (e ▸ le_max_left _ _) w hw) (sqrtBound_5.1 (e ▸ le_max_right _ _) w hw)
theorem mulMemNonunits_2 (f g : F) : isUnitIffEval K t (f * g) ≤ isUnitIffEval K t f * isUnitIffEval K t g := by
  obtain ⟨c, e⟩ := normIdentity_40 (K := K) (t := t) f
  obtain ⟨c', e'⟩ := normIdentity_40 (K := K) (t := t) g
  rw [e, e', ← norm_mul]
  exact sqrtBound_5.2 fun w hw => by
    rw [map_mul, map_mul, map_mul]; exact mul_le_mul' (sqrtBound_5.1 e.le w hw) (sqrtBound_5.1 e'.le w hw)
theorem powIdentity_100 (f : F) (n : ℕ) : isUnitIffEval K t (f ^ n) = isUnitIffEval K t f ^ n := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex f).choose_spec
  show _ = ‖_‖ ^ n
  rw [← norm_pow]
  refine le_antisymm (sqrtBound_5.2 fun v hvImpl => ?_) (le_of_not_gt fun a => ?_)
  · rw [map_pow, map_pow, map_pow]; exact pow_le_pow_left' (h1 v hvImpl) n
  · have := normIffValuation.1 a w hw
    rw [map_pow, map_pow, map_pow, ← e] at this; exact this.false
theorem placeEq (c : K) (g : F) : isUnitIffEval K t (ι c * g) = ‖c‖ * isUnitIffEval K t g := by
  refine le_antisymm (by simpa [ofRealEqComapIdentity] using mulMemNonunits_2 (K := K) (t := t) (ι c) g) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using valueNonneg_64 _
  · have := mulMemNonunits_2 (K := K) (t := t) (ι c⁻¹) (ι c * g)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, ofRealEqComapIdentity, norm_inv] at this
    rwa [← le_inv_mul_iff₀ (norm_pos_iff.2 hc)]
theorem prodIdentity_29 (c : K) (g : F) : isUnitIffEval K t (g / ι c) = isUnitIffEval K t g / ‖c‖ := by
  rw [div_eq_inv_mul, ← map_inv₀, placeEq, norm_inv, div_eq_inv_mul]
theorem oneBound_82 : isUnitIffEval K t t ≤ 1 := valuationIff_46.2 fun w hw => by
  have := hw.2 Polynomial.X
  simp at this; exact this.le
theorem sqrtBoundLeRfl {g : F} {r : ℝ} (a : isUnitIffEval K t g ≤ r) : Le K t g r := fun w hw _ hc => sqrtBound_5.1 (a.trans hc) w hw
theorem leRflSqrtBound {g : F} {r : ℝ} (a : isUnitIffEval K t g < r) : LtImpl K t g r := ⟨_, a, sqrtBoundLeRfl le_rfl⟩
theorem Le.isUnitIffEval {g : F} {c : K} (a : Le K t g ‖c‖) : isUnitIffEval K t g ≤ ‖c‖ := sqrtBound_5.2 fun w hw => a w hw c le_rfl
theorem Le.derivativeInProof_2 {g : F} (a : Le K t g 1) : TwoAdicEighthPowers.isUnitIffEval K t g ≤ 1 := by simpa using Le.isUnitIffEval (c := (1 : K)) (by simpa using a)

omit h in
theorem unitMapOne [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {x : ℝ} (hx : x < 1) : ∃ u : K, x ≤ ‖u‖ ∧ ‖u‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx
  have n0 : n ≠ 0 := by rintro rfl; norm_num at hn
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (Nat.pos_of_ne_zero n0)
  have e : ‖u‖ ^ n = 1 / 2 := by rw [← norm_pow, hu, h2]
  exact ⟨u, (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (e ▸ hn)).le,
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [e]; norm_num)⟩
theorem Le.maxBound_2 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (a : Le K t g r) :
    TwoAdicEighthPowers.isUnitIffEval K t g ≤ max r 0 := by
  by_contra b
  obtain ⟨c, e⟩ := normIdentity_40 (K := K) (t := t) g
  rw [e, not_le, max_lt_iff] at b
  obtain ⟨u, u1, primrecGtUnpair⟩ := unitMapOne h2 ((div_lt_one b.2).2 b.1)
  have := sqrtBound_5.2 fun w hw => a w hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ b.2).1 u1)
  rw [e, norm_mul] at this; nlinarith [b.2]
theorem LtImpl.isUnitIffEval [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (hr : 0 < r) (a : LtImpl K t g r) :
    TwoAdicEighthPowers.isUnitIffEval K t g < r := by
  obtain ⟨r', h1, h3⟩ := a
  exact (h3.maxBound_2 h2).trans_lt (max_lt h1 hr)
omit h in
theorem mvPolynomialEqNorm_4 (h2 : ‖(2 : K)‖ = 1 / 2) {c : K} (hc : c ^ 16 = 2) (m : ℕ) (q : ℝ) (hq : q = m / 16) :
    mvPolynomialInProof_3 q = ‖c ^ m‖ := by
  have e : ‖c‖ = (2 : ℝ) ^ (-(1 / 16 : ℝ)) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : 16 ≠ 0)).1 ?_
    rw [← norm_pow, hc, h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [norm_pow, e, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mvPolynomialInProof_3, hq]; congr 1; ring

theorem ad {f g : F} {r : ℝ} (a : isUnitIffEval K t f ≤ r) (b : isUnitIffEval K t g ≤ r) : isUnitIffEval K t (f + g) ≤ r := (maxBound_6 f g).trans (max_le a b)
theorem addLtR {f g : F} {r : ℝ} (a : isUnitIffEval K t f < r) (b : isUnitIffEval K t g < r) : isUnitIffEval K t (f + g) < r :=
  (maxBound_6 f g).trans_lt (max_lt a b)
theorem constantCoeffEqAdd {f g : F} {r : ℝ} (a : isUnitIffEval K t f ≤ r) (b : isUnitIffEval K t g ≤ r) : isUnitIffEval K t (f - g) ≤ r := by
  rw [sub_eq_add_neg]; exact ad a (by rwa [normIdentityLeAntisymmEq])
theorem subLtR {f g : F} {r : ℝ} (a : isUnitIffEval K t f < r) (b : isUnitIffEval K t g < r) : isUnitIffEval K t (f - g) < r := by
  rw [sub_eq_add_neg]; exact addLtR a (by rwa [normIdentityLeAntisymmEq])
theorem matrixIdentity_5 {f g : F} {r s : ℝ} (a : isUnitIffEval K t f ≤ r) (b : isUnitIffEval K t g ≤ s) : isUnitIffEval K t (f * g) ≤ r * s :=
  (mulMemNonunits_2 f g).trans (mul_le_mul a b (valueNonneg_64 _) ((valueNonneg_64 _).trans a))
theorem finrankEqSubmodule {f : F} {r : ℝ} (a : isUnitIffEval K t f ≤ r) (n : ℕ) : isUnitIffEval K t (f ^ n) ≤ r ^ n := by
  rw [powIdentity_100]; exact pow_le_pow_left₀ (valueNonneg_64 _) a n

variable (K t)
def subringInProof_32 : Subring F where
  carrier := {g | isUnitIffEval K t g ≤ 1}
  mul_mem' a b := by simpa using matrixIdentity_5 a b
  one_mem' := ackMembershipIdentity_3.le
  add_mem' a b := ad a b
  zero_mem' := integralIdentityEq.le.trans zero_le_one
  neg_mem' a := (normIdentityLeAntisymmEq _).le.trans a
def idealInProof_4 (r : ℝ) (hr : 0 < r) : Ideal (subringInProof_32 K t) where
  carrier := {g | isUnitIffEval K t g < r}
  add_mem' a b := addLtR a b
  zero_mem' := integralIdentityEq.le.trans_lt hr
  smul_mem' c x a := lt_of_le_of_lt (by simpa using matrixIdentity_5 c.2 (le_refl (isUnitIffEval K t (x : F)))) a
variable {K t}
theorem idealIff_3 {r : ℝ} {hr : 0 < r} {g : subringInProof_32 K t} : g ∈ idealInProof_4 K t r hr ↔ isUnitIffEval K t g < r := Iff.rfl

omit h
theorem placeMax.c (c : K) : ι c ∈ placeMax K t 0 := fun u hu => by
  rcases eq_or_ne (u (ι c)) 0 with e | e
  · simp [e]
  · have a := hu.1 (ι c); have b := hu.2 c
    obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 e
    rw [← hx] at a b ⊢
    simp [logLeNatAbs, primrecSucc] at a b
    have : x = 1 := by
      apply Multiplicative.toAdd.injective; apply ofLex.injective; ext <;> simp [a, b]
    simp [this]
theorem placeMax.mono {g : F} {j k : ℕ} (a : g ∈ placeMax K t j) (e : j ≤ k) : g ∈ placeMax K t k :=
  fun u hu => (a u hu).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem placeMax.sumIffAeval : t ∈ placeMax K t 1 := fun u _ => by simp
theorem placeMax.ackMembership : (1 : F) ∈ placeMax K t 0 := fun u _ => by simp
theorem placeMax.mul {f g : F} {j k : ℕ} (a : f ∈ placeMax K t j) (b : g ∈ placeMax K t k) : f * g ∈ placeMax K t (j + k) :=
  fun u hu => by rw [map_mul, pow_add]; exact mul_le_mul' (a u hu) (b u hu)
theorem placeMax.pow {f : F} {j : ℕ} (a : f ∈ placeMax K t j) (n : ℕ) : f ^ n ∈ placeMax K t (j * n) :=
  fun u hu => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (a u hu) n
theorem placeMax.add {f g : F} {j k : ℕ} (a : f ∈ placeMax K t j) (b : g ∈ placeMax K t k) : f + g ∈ placeMax K t (max j k) :=
  fun u hu => u.map_add_le (placeMax.mono a (le_max_left _ _) u hu) (placeMax.mono b (le_max_right _ _) u hu)
theorem placeMax.intermediateFieldGt {f g : F} {j k : ℕ} (a : f ∈ placeMax K t j) (b : g ∈ placeMax K t k) : f - g ∈ placeMax K t (max j k) :=
  fun u hu => u.map_sub_le (placeMax.mono a (le_max_left _ _) u hu) (placeMax.mono b (le_max_right _ _) u hu)
theorem placeMax.existsCharZeroIsAlgClosed {f : F} {j : ℕ} (a : f ∈ placeMax K t j) : -f ∈ placeMax K t j := fun u hu => by simpa using a u hu
theorem placeMax.evalLePow {f : F} {j : ℕ} (a : f ∈ placeMax K t j) (c : K) : f / ι c ∈ placeMax K t j := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact placeMax.mul a (placeMax.c _)
theorem placeMax.contDiffAtEqFderiv_2 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ placeMax K t 0 := by
  simpa [map_ofNat] using placeMax.c (t := t) (OfNat.ofNat n : K)

macro "addGtCard" : tactic => `(tactic| ((with_reducible apply placeMax.mono); (focus (repeat' with_reducible first | assumption | exact placeMax.sumIffAeval | exact placeMax.c _ | exact placeMax.ackMembership | apply placeMax.add | apply placeMax.intermediateFieldGt | apply placeMax.existsCharZeroIsAlgClosed | apply placeMax.evalLePow | apply placeMax.mul | apply placeMax.pow | exact placeMax.contDiffAtEqFderiv_2 _)); decide))

example (s : F) (c : K) (hs : s ∈ placeMax K t 1) : ι c ^ 2 * s * t ^ 2 + 3 * (s - 1) / ι c ∈ placeMax K t 3 := by addGtCard

end Arithmetic.TwoAdicEighthPowers
