import Mathlib
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleConditionCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusDivisibility
open Matrix PureShimura.matrixInProof_3

open IsLocalRing in
theorem maximalIdealIffNorm {p : ℕ} [Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (a : V) : a ∈ maximalIdeal V ↔ ‖j a‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  have ha : ‖j a‖ ≤ 1 := (hV a).1 a.2
  constructor
  · intro hu
    by_contra hlt
    have h1 : ‖j a‖ = 1 := le_antisymm ha (not_lt.1 hlt)
    have ha0 : (a : ℂ) ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero] at h1; exact zero_ne_one h1
    have hb : (a : ℂ)⁻¹ ∈ V := (hV _).2 (by rw [map_inv₀, norm_inv, h1, inv_one])
    exact hu (IsUnit.of_mul_eq_one ⟨_, hb⟩ (Subtype.ext (by simp [ha0])))
  · rintro hlt ⟨u, hu⟩
    have hb : ‖j ((u⁻¹ : Vˣ) : V)‖ ≤ 1 := (hV _).1 (u⁻¹ : Vˣ).1.2
    have hm : ((u : V) : ℂ) * ((u⁻¹ : Vˣ) : V) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    have := congrArg (fun t => ‖j t‖) hm
    simp only [map_mul, norm_mul, map_one, norm_one] at this
    rw [hu] at this
    have h0 : 0 ≤ ‖j ((u⁻¹ : Vˣ) : V)‖ := norm_nonneg _
    nlinarith [norm_nonneg (j (a : ℂ))]

open IsLocalRing Polynomial in
theorem residueEqZero_7 {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (z : V) : ∃ (d : ℕ) (a : ℕ → ℕ),
      residue V z ^ d + ∑ i ∈ Finset.range d, (a i : ResidueField V) * residue V z ^ i = 0 := by
  obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (j z) one_pos
  have hz : ‖j z‖ ≤ 1 := (hV z).1 z.2
  have hw1 : ‖(w : ℂ_[p])‖ ≤ 1 := by
    rw [dist_eq_norm] at hw
    have := IsUltrametricDist.norm_add_le_max (j z) ((w : ℂ_[p]) - j z)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this.trans (max_le hz hw.le)
  have hwA : ‖w‖ ≤ 1 := by rwa [← PadicComplex.norm_extends]
  set f := minpoly ℚ_[p] w with hfdefImpl
  have hint : IsIntegral ℚ_[p] w := Algebra.IsIntegral.isIntegral w
  have hf : f.Monic := minpoly.monic hint
  have hsvImpl : spectralValue f = ‖w‖ := PadicAlgCl.spectralNorm_eq p w
  have hcoefImpl : ∀ n, ‖f.coeff n‖ ≤ 1 := by
    intro n
    rcases lt_trichotomy n f.natDegree with h | h | h
    · have h1 := le_ciSup (spectralValueTerms_bddAbove f) n
      rw [spectralValueTerms_of_lt_natDegree f h] at h1
      change _ ≤ spectralValue f at h1
      rw [hsvImpl] at h1
      by_contra hc
      have hpos : (0 : ℝ) < 1 / ((f.natDegree : ℝ) - n) := by
        have : (n : ℝ) < f.natDegree := by exact_mod_cast h
        exact one_div_pos.2 (by linarith)
      have := Real.one_lt_rpow (not_le.1 hc) hpos
      linarith
    · rw [h, hf.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]; exact zero_le_one
  set ι : ℚ_[p] →+* ℂ := (j.symm : ℂ_[p] →+* ℂ).comp (algebraMap ℚ_[p] ℂ_[p]) with hι
  have hMapNeZeroIffDistinct_5 : ∀ c, ‖j (ι c)‖ = ‖c‖ := by
    intro c; simp only [hι, RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact norm_algebraMap' ℂ_[p] c
  set w' : ℂ := j.symm (w : ℂ_[p]) with hw'
  have hHwIdentity_2 : w' ∈ V := (hV _).2 (by rw [hw', RingEquiv.apply_symm_apply]; exact hw1)
  have hzw : residue V z = residue V ⟨w', hHwIdentity_2⟩ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, maximalIdealIffNorm j V hV]
    change ‖j ((z : ℂ) - w')‖ < 1
    rw [map_sub, hw', RingEquiv.apply_symm_apply, ← dist_eq_norm]; exact hw
  have hcVImpl : ∀ n, ι (f.coeff n) ∈ V := fun n => (hV _).2 (by rw [hMapNeZeroIffDistinct_5]; exact hcoefImpl n)
  have oneLeExpExp : ∑ i ∈ Finset.range (f.natDegree + 1), ι (f.coeff i) * w' ^ i = 0 := by
    have h0 := minpoly.aeval ℚ_[p] w
    have h1 := congrArg ((j.symm : ℂ_[p] →+* ℂ).comp (algebraMap (PadicAlgCl p) ℂ_[p])) h0
    rw [map_zero, aeval_def, hom_eval₂, eval₂_eq_sum_range] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  have hRangeIdentity_38 : ∑ i ∈ Finset.range (f.natDegree + 1), (⟨ι (f.coeff i), hcVImpl i⟩ : V) * ⟨w', hHwIdentity_2⟩ ^ i = 0 := by
    apply Subtype.ext; simpa using oneLeExpExp
  have happ : ∀ n, ∃ a : ℕ, residue V ⟨ι (f.coeff n), hcVImpl n⟩ = (a : ResidueField V) := by
    intro n
    let c' : ℤ_[p] := ⟨f.coeff n, hcoefImpl n⟩
    obtain ⟨a, -, ha⟩ := PadicInt.exists_mem_range c'
    refine ⟨a, ?_⟩
    rw [← map_natCast (residue V), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, maximalIdealIffNorm j V hV]
    rw [mem_maximalIdeal, PadicInt.mem_nonunits] at ha
    change ‖j (ι (f.coeff n) - (a : ℂ))‖ < 1
    rw [← map_natCast ι a, ← map_sub, hMapNeZeroIffDistinct_5]
    have e : ((c' - a : ℤ_[p]) : ℚ_[p]) = f.coeff n - a := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast]
    rw [PadicInt.norm_def, e] at ha
    exact ha
  choose a ha using happ
  refine ⟨f.natDegree, a, ?_⟩
  have h2 := congrArg (residue V) hRangeIdentity_38
  rw [map_zero, map_sum, Finset.sum_range_succ] at h2
  simp only [map_mul, map_pow, ← hzw, ha] at h2
  rw [← h2, add_comm]
  congr 1
  have : residue V ⟨ι (f.coeff f.natDegree), hcVImpl _⟩ = 1 := by
    rw [← map_one (residue V)]; congr 1; apply Subtype.ext; simp [hf.coeff_natDegree]
  rw [← ha, this, one_mul]

open IsLocalRing Polynomial in
theorem powEqX {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) (x : ResidueField V) : ∃ e : ℕ, 0 < e ∧ x ^ p ^ e = x := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, maximalIdealIffNorm j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  letI : Algebra (ZMod p) (ResidueField V) := (ZMod.castHom dvd_rfl (ResidueField V)).toAlgebra
  obtain ⟨z, rfl⟩ := residue_surjective x
  obtain ⟨d, a, sumBound⟩ := residueEqZero_7 j V hV z
  have hdegImpl : degree (∑ i : Fin d, C ((a i : ℕ) : ZMod p) * X ^ (i : ℕ)) < d :=
    degree_sum_fin_lt _
  have hint : IsIntegral (ZMod p) (residue V z) := by
    refine ⟨_, monic_X_pow_add hdegImpl, ?_⟩
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum, ← sumBound]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_natCast]
  set y := residue V z
  haveI := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite (IntermediateField.adjoin (ZMod p) {y}) := Module.finite_of_finite (ZMod p)
  letI : Fintype (IntermediateField.adjoin (ZMod p) {y}) := Fintype.ofFinite _
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := IntermediateField.adjoin (ZMod p) {y})
  rw [ZMod.card] at hcard
  refine ⟨Module.finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {y}), Module.finrank_pos, ?_⟩
  have h1 := FiniteField.pow_card (⟨y, IntermediateField.mem_adjoin_simple_self (ZMod p) y⟩ :
    IntermediateField.adjoin (ZMod p) {y})
  rw [hcard] at h1
  exact congrArg Subtype.val h1


open IsLocalRing in
theorem charPResidueField_2 {p : ℕ} [hp : Fact p.Prime] (j : ℂ ≃+* ℂ_[p]) (V : ValuationSubring ℂ)
    (hV : ∀ x, x ∈ V ↔ ‖j x‖ ≤ 1) : CharP (ResidueField V) p := by
  have hp0 : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (residue V), residue_eq_zero_iff, maximalIdealIffNorm j V hV]
    change ‖j (p : ℂ)‖ < 1
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 hp0

open Polynomial in
theorem cIdentity_79 {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] (c : K) (hc : c ^ p = c) :
    ∃ n : ℕ, (n : K) = c := by
  classical
  by_contra hNeInProof
  simp only [not_exists] at hNeInProof
  have : ExpChar K p := ExpChar.prime hp.out
  have hP0 : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp.out.one_lt
  have hdegImpl : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp.out.one_lt
  have hinj : Set.InjOn (fun n : ℕ => (n : K)) (Finset.range p : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < p := Finset.mem_range.1 ha
    have hb' : b < p := Finset.mem_range.1 hb
    have h1 := (CharP.natCast_eq_natCast K p).1 hab
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
  have hS : insert c ((Finset.range p).image (fun n : ℕ => (n : K))) ⊆ (X ^ p - X : K[X]).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hc
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      have := map_natCast (frobenius K p) n
      rwa [frobenius_def] at this
  have hcard : (insert c ((Finset.range p).image (fun n : ℕ => (n : K)))).card = p + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn hinj, Finset.card_range]
    intro hmem
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hmem
    exact hNeInProof n hn
  have := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

theorem powEqX_2 {K : Type} [CommRing K] {p e : ℕ} (x : K) (hx : x ^ p ^ e = x) (m : ℕ) :
    x ^ p ^ (e * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem powEqX_3 {K : Type} [CommRing K] {p : ℕ} (hx : ∀ x : K, ∃ e, 0 < e ∧ x ^ p ^ e = x)
    (s : Finset K) : ∃ e, 0 < e ∧ ∀ x ∈ s, x ^ p ^ e = x := by
  classical
  refine Finset.induction_on s ⟨1, one_pos, by simp⟩ ?_
  intro a s _ ih
  obtain ⟨e, he, hs⟩ := ih
  obtain ⟨f, hf, ha⟩ := hx a
  refine ⟨e * f, Nat.mul_pos he hf, fun x hx' => ?_⟩
  rcases Finset.mem_insert.1 hx' with rfl | hx'
  · rw [mul_comm]; exact powEqX_2 x ha e
  · exact powEqX_2 x (hs x hx') f

def ringHomInProof_4 {A : Type} [CommRing A] (f : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | n + 1 => f.comp (ringHomInProof_4 f n)

theorem ringHomIdentity_14 {A : Type} [CommRing A] (f : A →+* A) (a b : ℕ) :
    (ringHomInProof_4 f a).comp (ringHomInProof_4 f b) = ringHomInProof_4 f (a + b) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show (f.comp (ringHomInProof_4 f a)).comp (ringHomInProof_4 f b) = f.comp (ringHomInProof_4 f (a + b))
    rw [RingHom.comp_assoc, ih]

theorem ringHomIdentity_15 {A B : Type} [CommRing A] [CommRing B] (f : A →+* A) (f' : B →+* B) (g : A →+* B)
    (h : g.comp f = f'.comp g) (n : ℕ) : g.comp (ringHomInProof_4 f n) = (ringHomInProof_4 f' n).comp g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show g.comp (f.comp (ringHomInProof_4 f n)) = (f'.comp (ringHomInProof_4 f' n)).comp g
    rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, ih, RingHom.comp_assoc]

theorem ringHomEqPow_2 {K : Type} [CommRing K] (p : ℕ) [ExpChar K p] (n : ℕ) (x : K) :
    ringHomInProof_4 (frobenius K p) n x = x ^ p ^ n := by
  induction n with
  | zero => simp [ringHomInProof_4]
  | succ n ih =>
    show frobenius K p (ringHomInProof_4 (frobenius K p) n x) = _
    rw [ih, frobenius_def, ← pow_mul, pow_succ]

def mvPolynomialInProof_825 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial ι A :=
  ∏ i ∈ Finset.range n, MvPolynomial.map (ringHomInProof_4 f i) h

theorem mvPolynomialIdentity_453 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) (a b : ℕ) :
    mvPolynomialInProof_825 f h (a + b) = mvPolynomialInProof_825 f h a * MvPolynomial.map (ringHomInProof_4 f a) (mvPolynomialInProof_825 f h b) := by
  unfold mvPolynomialInProof_825
  rw [Finset.prod_range_add, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, ringHomIdentity_14]

theorem mvPolynomialEqH {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) :
    mvPolynomialInProof_825 f h 1 = h := by
  unfold mvPolynomialInProof_825
  rw [Finset.prod_range_one]
  exact MvPolynomial.map_id h

theorem mvPolynomialIsHomogeneous_40 {A : Type} [CommRing A] {ι : Type} (f : A →+* A) (h : MvPolynomial ι A) {k : ℕ}
    (hh : h.IsHomogeneous k) (n : ℕ) : (mvPolynomialInProof_825 f h n).IsHomogeneous (n * k) := by
  have := MvPolynomial.IsHomogeneous.prod (Finset.range n) (fun i => MvPolynomial.map (ringHomInProof_4 f i) h)
    (fun _ => k) (fun i _ => hh.map _)
  simpa [mvPolynomialInProof_825] using this

theorem mvPolynomialIdentity_351 {A B : Type} [CommRing A] [CommRing B] {ι : Type} (f : A →+* A) (f' : B →+* B)
    (g : A →+* B) (hc : g.comp f = f'.comp g) (h : MvPolynomial ι A) (n : ℕ) :
    MvPolynomial.map g (mvPolynomialInProof_825 f h n) = mvPolynomialInProof_825 f' (MvPolynomial.map g h) n := by
  unfold mvPolynomialInProof_825
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPolynomial.map_map, MvPolynomial.map_map, ringHomIdentity_15 f f' g hc]

theorem mvPolynomialIdentity_414 {V : ValuationSubring ℂ} {n : ℕ} (x : Fin n → V) (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval (fun j => (x j : ℂ)) g = ((MvPolynomial.eval x g : V) : ℂ) := by
  have := MvPolynomial.eval₂_comp_left (algebraMap V ℂ) (RingHom.id V) x g
  rw [RingHom.comp_id] at this
  rw [MvPolynomial.aeval_def]
  exact this.symm

theorem mvPolynomialIdentity_637 {V : ValuationSubring ℂ} {n : ℕ} (a : Fin n → ℂ) (ha : ∀ l, a l ∈ V)
    (g : MvPolynomial (Fin n) V) :
    MvPolynomial.aeval a g = ((MvPolynomial.eval (fun l => (⟨a l, ha l⟩ : V)) g : V) : ℂ) :=
  mvPolynomialIdentity_414 (fun l => (⟨a l, ha l⟩ : V)) g

theorem mvPolynomialIdentity_451 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (x : Fin n → A)
    (g : MvPolynomial (Fin n) A) :
    f (MvPolynomial.eval x g) = MvPolynomial.eval (fun l => f (x l)) (MvPolynomial.map f g) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left f (RingHom.id A) x g
  rw [RingHom.comp_id] at this
  exact this

theorem yMemSubmoduleSubmodule_3 {D : Dt} (c y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) : y ∈ D.submoduleSubmodule ⊤ c := by
  refine ⟨hy, ?_⟩
  show y - c ∈ Submodule.span ℝ (isAdicCompleteIdeal '' ((⊤ : CoeffConstantZeroCondition D.n) : Set (MatrixMvPolynomialCondition D.n ℚ)))
  rw [pi_eq_sum_univ (y - c)]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, Submodule.mem_top, ?_⟩)
  funext j
  simp only [isAdicCompleteIdeal]
  split_ifs <;> simp

section frobeniusInProof
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} {v : valuationSubringInProof p}
open IsLocalRing

theorem matrixIff_53 (g : MvPolynomial (Fin (C.r 3)) v.V) (y : MatrixMvPolynomialCondition D.n ℝ) :
    matrixInProof_3.subfieldInProof_2 v C g y ↔ ∃ i, ∃ hi : matrixInProof_3.HasDerivAtCondition v C i y, MvPolynomial.eval (fun l => residue v.V ⟨_, hi.2.2.1 l⟩)
      (MvPolynomial.map (residue v.V) g) ≠ 0 := by
  constructor
  · rintro ⟨i, hi, hvImpl⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      mvPolynomialIdentity_637 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff] at hvImpl
    rw [← mvPolynomialIdentity_451 (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact hvImpl
  · rintro ⟨i, hi, hNeInProof⟩
    refine ⟨i, hi, ?_⟩
    have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      mvPolynomialIdentity_637 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    rw [e1, ← v.V.valuation_eq_one_iff]
    rw [← mvPolynomialIdentity_451 (residue v.V) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, Ne, residue_eq_zero_iff,
      mem_maximalIdeal, mem_nonunits_iff, not_not] at hNeInProof
    exact hNeInProof

theorem matrixSubfield_4 (g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V) (y : MatrixMvPolynomialCondition D.n ℝ) (h : matrixInProof_3.subfieldInProof_2 v C (g₁ * g₂) y) :
    matrixInProof_3.subfieldInProof_2 v C g₁ y ∧ matrixInProof_3.subfieldInProof_2 v C g₂ y := by
  obtain ⟨i, hi, hNeInProof⟩ := (matrixIff_53 _ _).1 h
  rw [map_mul, map_mul] at hNeInProof
  exact ⟨(matrixIff_53 _ _).2 ⟨i, hi, left_ne_zero_of_mul hNeInProof⟩, (matrixIff_53 _ _).2 ⟨i, hi, right_ne_zero_of_mul hNeInProof⟩⟩

theorem matrixSubfield_3 {g₁ g₂ : MvPolynomial (Fin (C.r 3)) v.V}
    (hm : MvPolynomial.map (residue v.V) g₁ = MvPolynomial.map (residue v.V) g₂) (y : MatrixMvPolynomialCondition D.n ℝ)
    (h : matrixInProof_3.subfieldInProof_2 v C g₁ y) : matrixInProof_3.subfieldInProof_2 v C g₂ y := by
  rw [matrixIff_53] at h ⊢
  rw [← hm]
  exact h

theorem memOfValuationLeOnePowMemMem {σ : ℂ ≃+* ℂ} (hσ : v.ValuationValuationSubringCondition σ) {x : ℂ} (hx : x ∈ v.V) : σ x ∈ v.V := by
  have h1 : σ x - x ^ p ∈ v.V := v.V.mem_of_valuation_le_one _ (hσ x hx).le
  have h2 : x ^ p ∈ v.V := pow_mem hx p
  simpa using add_mem h1 h2

def toFunMapOne_20 {σ : ℂ ≃+* ℂ} (hσ : v.ValuationValuationSubringCondition σ) : v.V →+* v.V where
  toFun x := ⟨σ x, memOfValuationLeOnePowMemMem hσ x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[simp] theorem frobeniusEq {σ : ℂ ≃+* ℂ} (hσ : v.ValuationValuationSubringCondition σ) (x : v.V) : ((toFunMapOne_20 hσ x : v.V) : ℂ) = σ x := rfl

theorem residueIdentity_9 {σ : ℂ ≃+* ℂ} (hσ : v.ValuationValuationSubringCondition σ) (x : v.V) :
    residue v.V (toFunMapOne_20 hσ x) = residue v.V x ^ p := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]
  have := hσ x x.2
  simpa using this

theorem existsMatrixSubfield {σ : ℂ ≃+* ℂ} (hσ : v.ValuationValuationSubringCondition σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (g : MvPolynomial (Fin (C.r 3)) v.V) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : matrixInProof_3.subfieldInProof_2 v C g y) :
    ∃ y', matrixInProof_3.subfieldInProof_2 v C (MvPolynomial.map (toFunMapOne_20 hσ) g) y' := by
  obtain ⟨i, hi, hvImpl⟩ := hy
  have hex := C.ex 3 σ (by norm_num) (dvd_refl 3) hζ
  obtain ⟨y', u, hM, hExpSymNonneg⟩ := hex.1 y hi.1
  obtain ⟨-, hy', s, hs, hθ⟩ := hex.2 y y' u hM hExpSymNonneg
  have hr : ∀ l, C.θ 3 y' l / C.θ 3 y' i = σ (C.θ 3 y l / C.θ 3 y i) := by
    intro l
    rw [hθ, map_div₀]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hs
  have hunit : ∀ z : v.V, v.V.valuation (z : ℂ) = 1 → v.V.valuation (σ z) = 1 := by
    intro z hz
    have hu : IsUnit z := (v.V.valuation_eq_one_iff z).2 hz
    have := (v.V.valuation_eq_one_iff (toFunMapOne_20 hσ z)).1 (hu.map (toFunMapOne_20 hσ))
    simpa using this
  refine ⟨y', i, ⟨hy', ?_, ?_, ?_⟩, ?_⟩
  · rw [hθ]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hs ((map_ne_zero σ).2 hi.2.1)
  · intro l; rw [hr]; exact memOfValuationLeOnePowMemMem hσ (hi.2.2.1 l)
  · obtain ⟨T, hT, coefficientNormInProof⟩ := hi.2.2.2
    refine ⟨T, hT, fun l hl => ?_⟩
    rw [hr]; exact hunit ⟨_, hi.2.2.1 l⟩ (coefficientNormInProof l hl)
  · have e1 : MvPolynomial.aeval (fun l => C.θ 3 y l / C.θ 3 y i) g =
        ((MvPolynomial.eval (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g : v.V) : ℂ) :=
      mvPolynomialIdentity_637 (fun l => C.θ 3 y l / C.θ 3 y i) hi.2.2.1 g
    have e2 : MvPolynomial.aeval (fun l => C.θ 3 y' l / C.θ 3 y' i) (MvPolynomial.map (toFunMapOne_20 hσ) g) =
        ((MvPolynomial.eval (fun l => toFunMapOne_20 hσ (⟨_, hi.2.2.1 l⟩ : v.V))
          (MvPolynomial.map (toFunMapOne_20 hσ) g) : v.V) : ℂ) := by
      have := mvPolynomialIdentity_414 (fun l => toFunMapOne_20 hσ (⟨_, hi.2.2.1 l⟩ : v.V)) (MvPolynomial.map (toFunMapOne_20 hσ) g)
      have hfunImpl : (fun l => C.θ 3 y' l / C.θ 3 y' i) =
          fun l => ((toFunMapOne_20 hσ (⟨_, hi.2.2.1 l⟩ : v.V) : v.V) : ℂ) := funext fun l => hr l
      rw [← this, hfunImpl]
    rw [e2, ← mvPolynomialIdentity_451 (toFunMapOne_20 hσ) (fun l => (⟨_, hi.2.2.1 l⟩ : v.V)) g, frobeniusEq]
    rw [e1] at hvImpl
    exact hunit _ hvImpl

theorem mvPolynomialMatrix_12 {σ : ℂ ≃+* ℂ} (hσ : v.ValuationValuationSubringCondition σ) (hζ : σ (C.ζ 3) = C.ζ 3) (n : ℕ) :
    ∀ (g : MvPolynomial (Fin (C.r 3)) v.V) (y : MatrixMvPolynomialCondition D.n ℝ), matrixInProof_3.subfieldInProof_2 v C g y →
      ∃ y', matrixInProof_3.subfieldInProof_2 v C (MvPolynomial.map (ringHomInProof_4 (toFunMapOne_20 hσ) n) g) y' := by
  induction n with
  | zero =>
    intro g y hy
    refine ⟨y, ?_⟩
    show matrixInProof_3.subfieldInProof_2 v C (MvPolynomial.map (RingHom.id _) g) y
    rw [MvPolynomial.map_id]; exact hy
  | succ n ih =>
    intro g y hy
    obtain ⟨y1Impl, h1⟩ := ih g y hy
    obtain ⟨y2, h2⟩ := existsMatrixSubfield hσ hζ _ y1Impl h1
    refine ⟨y2, ?_⟩
    rw [MvPolynomial.map_map] at h2
    exact h2

theorem existsMatrixSubfield_2 {r m : ℕ} {c : MatrixMvPolynomialCondition D.n ℝ} {σ : ℂ ≃+* ℂ} (hσ : v.ValuationValuationSubringCondition σ) (hζ : σ (C.ζ 3) = C.ζ 3)
    (hD : matrixInProof_3.OverValuationCondition_2 v C r m c ⊤) {k : ℕ} (h : MvPolynomial (Fin (C.r 3)) v.V) (hh : h.IsHomogeneous k)
    (y₀ : MatrixMvPolynomialCondition D.n ℝ) (hy₀ : matrixInProof_3.subfieldInProof_2 v C h y₀) (j : ℕ) :
    ∃ y, matrixInProof_3.subfieldInProof_2 v C (mvPolynomialInProof_825 (toFunMapOne_20 hσ) h (2 ^ j)) y := by
  induction j with
  | zero => exact ⟨y₀, by rw [pow_zero, mvPolynomialEqH]; exact hy₀⟩
  | succ j ih =>
    obtain ⟨y1Impl, h1⟩ := ih
    obtain ⟨y2, h2⟩ := mvPolynomialMatrix_12 hσ hζ (2 ^ j) _ y1Impl h1
    have hk := mvPolynomialIsHomogeneous_40 (toFunMapOne_20 hσ) h hh (2 ^ j)
    obtain ⟨i1Impl, hi1, hu1⟩ := h1
    obtain ⟨i2Impl, hi2Impl, hu2⟩ := h2
    obtain ⟨-, α, -, -, -, -, h3⟩ := hD (2 ^ j * k) _ _ hk (hk.map (ringHomInProof_4 (toFunMapOne_20 hσ) (2 ^ j)))
      ⟨y1Impl, yMemSubmoduleSubmodule_3 c y1Impl hi1.1, ⟨i1Impl, hi1, hu1⟩⟩ ⟨y2, yMemSubmoduleSubmodule_3 c y2 hi2Impl.1, ⟨i2Impl, hi2Impl, hu2⟩⟩
    rw [pow_succ, mul_two, mvPolynomialIdentity_453]
    exact ⟨_, h3⟩

end frobeniusInProof

open IsLocalRing in
theorem hfactCharP : ValuationSubringIsHomogeneous_2 := by
  rintro D C p v r m c σ hC hσ hζ hD k h hh ⟨y₀, hy₀⟩
  classical
  obtain ⟨u, ⟨hfactImpl, j, hj⟩, hu⟩ := hC
  have := hfactImpl
  have hV : ∀ x, x ∈ v.V ↔ ‖j x‖ ≤ 1 := fun x => (hu x).trans (by rw [hj])
  have : CharP (ResidueField v.V) p := charPResidueField_2 j v.V hV
  have : ExpChar (ResidueField v.V) p := ExpChar.prime hfactImpl.out
  have hcomm : (residue v.V).comp (toFunMapOne_20 hσ) = (frobenius (ResidueField v.V) p).comp (residue v.V) := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_def]
    exact residueIdentity_9 hσ x
  have hb0Impl : MvPolynomial.map (residue v.V) h ≠ 0 := by
    intro h0
    obtain ⟨i, hi, hNeInProof⟩ := (matrixIff_53 h y₀).1 hy₀
    rw [h0, map_zero] at hNeInProof
    exact hNeInProof rfl
  obtain ⟨e, he, uniformPoints⟩ := powEqX_3 (powEqX j v.V hV)
    ((MvPolynomial.map (residue v.V) h).support.image fun d => (MvPolynomial.map (residue v.V) h).coeff d)
  have hfix : MvPolynomial.map (ringHomInProof_4 (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) =
      MvPolynomial.map (residue v.V) h := by
    ext d
    rw [MvPolynomial.coeff_map, ringHomEqPow_2]
    by_cases hd : (MvPolynomial.map (residue v.V) h).coeff d = 0
    · rw [hd, zero_pow (pow_ne_zero _ hfactImpl.out.ne_zero)]
    · exact uniformPoints _ (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 hd))
  have hQb : MvPolynomial.map (residue v.V) (mvPolynomialInProof_825 (toFunMapOne_20 hσ) h e) =
      mvPolynomialInProof_825 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e :=
    mvPolynomialIdentity_351 _ _ _ hcomm h e
  have hAevalEqDerivation : MvPolynomial.map (frobenius (ResidueField v.V) p)
      (mvPolynomialInProof_825 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
      mvPolynomialInProof_825 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e := by
    have h1 : mvPolynomialInProof_825 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        (∏ i ∈ Finset.range e, MvPolynomial.map (ringHomInProof_4 (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h)) *
        MvPolynomial.map (ringHomInProof_4 (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) := by
      unfold mvPolynomialInProof_825; exact Finset.prod_range_succ' _ _
    have h2 : mvPolynomialInProof_825 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) (e + 1) =
        mvPolynomialInProof_825 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e *
        MvPolynomial.map (ringHomInProof_4 (frobenius (ResidueField v.V) p) e) (MvPolynomial.map (residue v.V) h) := by
      unfold mvPolynomialInProof_825; exact Finset.prod_range_succ _ _
    have h3 : MvPolynomial.map (frobenius (ResidueField v.V) p)
        (mvPolynomialInProof_825 (frobenius (ResidueField v.V) p) (MvPolynomial.map (residue v.V) h) e) =
        ∏ i ∈ Finset.range e, MvPolynomial.map (ringHomInProof_4 (frobenius (ResidueField v.V) p) (i + 1))
          (MvPolynomial.map (residue v.V) h) := by
      unfold mvPolynomialInProof_825
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [MvPolynomial.map_map]
      rfl
    have h4 : MvPolynomial.map (ringHomInProof_4 (frobenius (ResidueField v.V) p) 0) (MvPolynomial.map (residue v.V) h) =
        MvPolynomial.map (residue v.V) h := MvPolynomial.map_id _
    rw [h3]
    rw [h1, h4, hfix] at h2
    exact mul_right_cancel₀ hb0Impl h2
  have hfp : ∀ d, ∃ n : ℕ, (n : ResidueField v.V) =
      (MvPolynomial.map (residue v.V) (mvPolynomialInProof_825 (toFunMapOne_20 hσ) h e)).coeff d := by
    intro d
    apply cIdentity_79
    have := congrArg (fun q => q.coeff d) hAevalEqDerivation
    rw [MvPolynomial.coeff_map, frobenius_def] at this
    rw [hQb]
    exact this
  choose nn hnn using hfp
  obtain ⟨h', hh'⟩ : ∃ h' : MvPolynomial (Fin (C.r 3)) ℤ, h' =
      ∑ d ∈ (mvPolynomialInProof_825 (toFunMapOne_20 hσ) h e).support, MvPolynomial.monomial d (nn d : ℤ) := ⟨_, rfl⟩
  have hcoefImpl : ∀ d, h'.coeff d = if d ∈ (mvPolynomialInProof_825 (toFunMapOne_20 hσ) h e).support then (nn d : ℤ) else 0 := by
    intro d
    rw [hh', MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have multinomialInProof_2 := mvPolynomialIsHomogeneous_40 (toFunMapOne_20 hσ) h hh e
  have hExpEqMulLeOfLeOneRight : h'.IsHomogeneous (e * k) := by
    intro d hd
    rw [hcoefImpl] at hd
    split_ifs at hd with hm
    · exact multinomialInProof_2 (MvPolynomial.mem_support_iff.1 hm)
    · exact absurd rfl hd
  have hred : MvPolynomial.map (residue v.V) (h'.map (Int.castRingHom v.V)) =
      MvPolynomial.map (residue v.V) (mvPolynomialInProof_825 (toFunMapOne_20 hσ) h e) := by
    ext d
    simp only [MvPolynomial.coeff_map]
    rw [hcoefImpl]
    split_ifs with hd
    · have := hnn d
      rw [MvPolynomial.coeff_map] at this
      rw [← this]
      simp
    · rw [MvPolynomial.notMem_support_iff.1 hd]
      simp
  obtain ⟨y1Impl, hy1⟩ := existsMatrixSubfield_2 hσ hζ hD h hh y₀ hy₀ e
  have hle : e ≤ 2 ^ e := e.lt_two_pow_self.le
  rw [← Nat.add_sub_cancel' hle, mvPolynomialIdentity_453] at hy1
  have hQ1Impl := (matrixSubfield_4 _ _ _ hy1).1
  refine ⟨e * k, h', hExpEqMulLeOfLeOneRight, ⟨y1Impl, matrixSubfield_3 hred.symm y1Impl hQ1Impl⟩, fun y hy => ?_⟩
  have hQ := matrixSubfield_3 hred y hy
  rw [← Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.2 he.ne'), mvPolynomialIdentity_453, mvPolynomialEqH] at hQ
  exact (matrixSubfield_4 _ _ _ hQ).1

end PureShimura.FrobeniusDivisibility
