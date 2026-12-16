import P.IntegralShimuraModels.IntegralExpansions.UniformBounds
import P.IntegralShimuraModels.IntegralExpansions.MvPowerSeriesA
import P.IntegralShimuraModels.AutomorphicGradedModel.SubtypeApplyValuationLeOneIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences
open Polynomial PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

section
variable {L : Type} [Field L] {O : ValuationSubring L}
theorem existsCastSubmatrix (P Q : L[X]) (hP : ∀ i, P.coeff i ∈ O) (hQ : ∀ i, Q.coeff i ∈ O) (h : ∀ i, O.valuation ((P * Q).coeff i) < 1) :
    (∀ i, O.valuation (P.coeff i) < 1) ∨ ∀ i, O.valuation (Q.coeff i) < 1 := by
  obtain ⟨P, rfl⟩ := (mem_lifts (f := O.subtype) P).1 ((lifts_iff_coeff_lifts P).2 fun i => ⟨⟨_, hP i⟩, rfl⟩)
  obtain ⟨Q, rfl⟩ := (mem_lifts (f := O.subtype) Q).1 ((lifts_iff_coeff_lifts Q).2 fun i => ⟨⟨_, hQ i⟩, rfl⟩)
  have k : ∀ R : O[X], (∀ i, O.valuation ((R.map O.subtype).coeff i) < 1) ↔ R.map (IsLocalRing.residue O) = 0 := fun R => by
    simp only [Polynomial.ext_iff, coeff_map, coeff_zero, valuationEqOne_14]; rfl
  rw [← Polynomial.map_mul, k, Polynomial.map_mul] at h
  rw [k, k]; exact mul_eq_zero.1 h
theorem detNeAlgebraMap {x : L} (h : x ∈ O) (n : ¬ O.valuation x < 1) : O.valuation x = 1 := (le1Impl h).eq_of_not_lt n
theorem oMembership_3 {x : L} (h : O.valuation x = 1) : x ∈ O := (O.valuation_le_one_iff x).1 h.le
theorem qNeAeval {x y : L} (h : x ∈ O) (h' : O.valuation y < 1) : O.valuation (x * y) < 1 := mul_comm y x ▸ small h' h
theorem valuationIdentity_14 {x y : L} (h : x ∈ O) (h' : y ∈ O) (e : O.valuation (x * y) = 1) : O.valuation x = 1 ∧ O.valuation y = 1 :=
  ⟨detNeAlgebraMap h fun n => (small n h').ne e, detNeAlgebraMap h' fun n => (qNeAeval h n).ne e⟩
theorem valuationIdentity_26 {x y : L} (h : O.valuation x = 1) : O.valuation (x * y) = O.valuation y := by rw [map_mul, h, one_mul]
theorem yMemO {x y : L} (h : O.valuation x = 1) (k : x * y ∈ O) : y ∈ O := (O.valuation_le_one_iff y).1 (valuationIdentity_26 h ▸ le1Impl k)
end

theorem valuationLtOne_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (D : Derivation R S S) (t : S) (h : D t = 1) (N : ℕ) (u : ∀ k < N, k ≠ 0 → IsUnit (k : S))
    (c : Fin N → S) (hc : ∀ a, D (c a) = 0) (e : ∑ a, c a * t ^ a.1 = 0) : ∀ a, c a = 0 := by
  induction N with
  | zero => exact fun a => a.elim0
  | succ N ih =>
    have := ih (fun k a => u k (by omega)) (fun a => (a.1 + 1 : ℕ) * c a.succ) (fun a => by simp [hc]) (by
      have := congrArg D e
      simp only [Fin.sum_univ_succ, map_add, map_sum, Derivation.leibniz, hc, Derivation.leibniz_pow, h, smul_zero, add_zero, map_zero,
        Fin.val_zero, zero_smul, zero_add, Fin.val_succ, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero] at this
      exact (Finset.sum_congr rfl fun a _ => by ring).trans this)
    have z : ∀ a : Fin N, c a.succ = 0 := fun a => (u _ (by omega) (by omega)).mul_right_eq_zero.1 (this a)
    exact Fin.cases (by simpa [Fin.sum_univ_succ, z] using e) z
theorem valueEqZero_69 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : ℕ) (u : ∀ k < p, k ≠ 0 → IsUnit (k : S)) (n : ℕ)
    (D : Fin n → Derivation R S S)
    (t : Fin n → S) (h : ∀ i j, D i (t j) = if i = j then 1 else 0) (c : (Fin n → Fin p) → S) (hc : ∀ i a, D i (c a) = 0)
    (e : ∑ a, c a * ∏ i, t i ^ (a i).1 = 0) : ∀ a, c a = 0 := by
  induction n with
  | zero => exact fun a => by rw [Fintype.sum_subsingleton _ a] at e; simpa using e
  | succ n ih =>
    have := valuationLtOne_2 (D 0) (t 0) (by simp [h]) p u (fun b => ∑ a : Fin n → Fin p, c (Fin.cons b a) * ∏ i, t i.succ ^ (a i).1) (fun b => by
      rw [map_sum]; refine Finset.sum_eq_zero fun a _ => ?_
      rw [Derivation.leibniz, hc, smul_zero, add_zero, Finset.prod_induction _ (D 0 · = 0) (fun a b x y => by simp [x, y]) (by simp)
        fun i _ => by simp [h, (Fin.succ_ne_zero i).symm], smul_zero]) (by
      rw [← e, ← (Fin.consEquiv fun _ => Fin p).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by simp [Fin.consEquiv, Fin.prod_univ_succ]; ring)
    intro a
    rw [← Fin.cons_self_tail a]
    exact ih (fun i => D i.succ) (fun i => t i.succ) (fun i j => by simp [h]) _ (fun i b => hc _ _) (this (a 0)) _
open MvPowerSeries in
theorem residueEqZero_2 {σ : Type} [Finite σ] {V : ValuationSubring ℂ} {F : MvPowerSeries σ ℂ} (h0 : MvPowerSeries.constantCoeff F ∈ V)
    (h : ∀ G, subringInProof_21 V G → MvPowerSeries.constantCoeff G = MvPowerSeries.constantCoeff F →
      ∃ U, subringInProof_21 V ((G - F) * U) ∧ V.valuation (MvPowerSeries.constantCoeff U) = 1) : subringInProof_21 V F := by
  classical
  let G : MvPowerSeries σ ℂ := fun a => if F a ∈ V then F a else 0
  have g : subringInProof_21 V G := fun a => show (if F a ∈ V then F a else 0) ∈ V by split_ifs with k; exacts [k, zero_mem _]
  obtain ⟨U, a, b⟩ := h G g (if_pos h0)
  suffices ∀ i, MvPowerSeries.coeff i (G - F) = 0 from fun i => sub_eq_zero.1 ((map_sub _ G F).symm.trans (this i)) ▸ g i
  intro i
  induction i using WellFoundedLT.induction with | ind i ih =>
  have := a i
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (i, 0) (fun q k n => by
    have k : q.1 + q.2 = i := by simpa using k
    rw [ih q.1 ((k ▸ le_self_add : q.1 ≤ i).lt_of_ne fun z => n (Prod.ext z (by simpa [z] using k))), zero_mul]) (by simp), mul_comm] at this
  have k : MvPowerSeries.coeff i F ∈ V := by simpa using sub_mem (g i) (yMemO b this)
  exact (map_sub _ G F).trans (sub_eq_zero.2 (if_pos k))

variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w : ValuationSubring T.Ω} {A H : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : valuationSubringArithmeticAction T}
abbrev co (f : T.R) (k : ℕ) : T.R := (T.gam f).coeff k
theorem fEqRange (f : T.R) : f = ∑ k ∈ Finset.range ((T.gam f).natDegree + 1), co f k := (gamEqF f).symm.trans (by simp [eval_eq_sum_range])
theorem valuationLtOne_43 {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L} (h : ∀ k, O.valuation (ψ (co f k)) < 1) :
    O.valuation (ψ f) < 1 := by rw [fEqRange f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun k _ => h k
theorem valuationEqOne_100 {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L} (h : ∀ k, ψ (co f k) ∈ O) (u : O.valuation (ψ f) = 1) :
    ∃ k, O.valuation (ψ (co f k)) = 1 := by_contra fun n => (valuationLtOne_43 ψ fun k => valuationLtOne_10 (h k) fun e => n ⟨k, e⟩).ne u
theorem coeffEqConstantCoeff_3 (d : T.matrixInProof_16 j f) (a : T.R) (k : ℕ) : co (a * f) (k + j) = co a k * f := by
  simp only [co, map_mul, gamEqMonomial d, coeff_mul_monomial]
theorem matrixMembership_10 {ι : Type} (t : Finset ι) {a : ι → T.R} (h : ∀ i ∈ t, T.matrixInProof_16 j (a i)) : T.matrixInProof_16 j (∑ i ∈ t, a i) := fun u x => by
  simp only [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i k => h i k u x
theorem matrixMembership_11 {ι : Type} (t : Finset ι) {a : ι → T.R} {d : ι → ℕ} (h : ∀ i ∈ t, T.matrixInProof_16 (d i) (a i)) : T.matrixInProof_16 (∑ i ∈ t, d i) (∏ i ∈ t, a i) :=
  fun u x => by
    simp only [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i k => h i k u x
theorem totalDegreeLeA_2 {f' : T.R} (h : T.matrixInProof_16 j f) (h' : T.matrixInProof_16 j f') : T.matrixInProof_16 j (f - f') := fun u x => by
  simp only [map_sub, mul_sub]; exact congrArg₂ _ (h u x) (h' u x)
theorem matrixAlgebraMap_4 (c : AlgebraicNumbersImpl) (h : T.matrixInProof_16 j f) : T.matrixInProof_16 j (algebraMap AlgebraicNumbersImpl T.R c * f) := by simpa using totalDegreeLeC (matrixAlgebraMap c) h
theorem matrixInProof_301 (i : m.κ) (k : ℕ) : T.matrixInProof_16 k (m.z i ^ k) := by simpa using diagonalIdentity (m.z1Impl i) k
theorem wMemSubmodule (h : A ≤ H) (a : f ∈ T.aevalEqU H) : f ∈ T.aevalEqU A := fun g k => a g (h k)
theorem fMemBot : f ∈ T.aevalEqU ⊥ := fun g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
theorem submoduleMembership_18 : f ∈ m.B V ⊥ ↔ IsIntegral (m.A V ⊤) f := m.valuationBound_12.trans (and_iff_right fMemBot)
theorem constantZeroImpl (h : f ∈ m.B V A) : f ∈ m.B V ⊥ := submoduleMembership_18.2 (m.valuationBound_12.1 h).2
theorem mvPowerSeries_11 (a : γ ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ γ f ∈ m.B V ⊥ := submoduleMembership_18.2 (m.isIntegralInProof_41 a (m.valuationBound_12.1 h).2)
theorem wMembership_2 (u : m.valuationInProof V w) (h : f ∈ m.B V A) : T.ι f ∈ w := u.int (m.valuationBound_12.1 h).2
theorem grw (u : m.valuationInProof V w) (i : f ∈ m.B V A) (h : w.valuation (T.ι f) < 1) (k : ℕ) : w.valuation (T.ι (co f k)) < 1 := by
  let S := integralClosure (m.A V ⊤) T.R
  have c : ∀ (b : S) k, T.ι (co b.1 k) ∈ w := fun b k => wMembership_2 u (AlgebraicNumbersMatrixIntermediate.gamMembership (submoduleMembership_18.2 b.2) k)
  obtain ⟨q, -, e⟩ := distLeAdd.T.valuationLtOne_4 (T.ι.comp (S.val : S →+* T.R)) w fun b => u.int b.2
  let q' : Ideal S :=
    { carrier := {b | ∀ k, w.valuation (T.ι (co b.1 k)) < 1}
      zero_mem' := fun k => by simp [co]
      add_mem' := fun a b k => by simpa [co] using w.valuation.map_add_lt (a k) (b k)
      smul_mem' := fun a b r k => by
        simp only [co, smul_eq_mul, MulMemClass.coe_mul, map_mul, coeff_mul, map_sum]
        exact w.valuation.map_sum_lt one_ne_zero fun t _ => qNeAeval (c a _) (r _) }
  haveI : q'.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun n => by simpa [co] using n 0, fun {a b} n => show (∀ k, w.valuation (T.ι (co a.1 k)) < 1) ∨ ∀ k, w.valuation (T.ι (co b.1 k)) < 1 by
    simpa only [coeff_map] using existsCastSubmatrix ((T.gam a.1).map T.ι) ((T.gam b.1).map T.ι) (fun k => coeff_map T.ι k ▸ c a k)
      (fun k => coeff_map T.ι k ▸ c b k) fun k => by rw [← Polynomial.map_mul, ← map_mul, coeff_map]; exact n k⟩
  by_contra n
  refine (Ideal.under_lt_under_of_integral_mem_sdiff (R := m.A V ⊤) (I := q') (J := q) (x := ⟨f, (m.valuationBound_12.1 i).2⟩)
    (fun b r => (e b).2 (valuationLtOne_43 T.ι r)) ⟨(e _).2 h, fun r => n (r k)⟩ (integralClosure.isIntegral _)).not_ge fun a r => ?_
  refine (Ideal.span_le.2 ?_ : m.aevalIdentity_2 V ⊤ ≤ q'.comap _) ((u a).2.1 ((e _).1 r))
  rintro a ⟨b, l, r⟩ k
  show w.valuation (T.ι (co a.1 k)) < 1
  rw [r, co, gamEqMonomial (matrixAlgebraMap b), coeff_monomial]
  split_ifs; exacts [(u.valuationIff_11 b).2 l, by simp]
theorem algebraMapMemJ (G : TwoFamGenSymData m V p) (le : A ≤ m.Γ) (u : m.valuationInProof V w) (a : f ∈ T.aevalEqU A) (h : T.ι f ∈ w) :
    ∃ e ∈ m.B V A, w.valuation (T.ι e) = 1 ∧ e * f ∈ m.B V A := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨e, b, r, c, d, k⟩ := G.detLog le u a (subgroupRingAut A).one_mem one_ne_zero (by simpa using h)
  exact ⟨e, b, d, k ▸ mul_mem c (one_mem _)⟩
theorem evalLePow_2 (G : TwoFamGenSymData m V p) (le : A ≤ m.Γ) (u : m.valuationInProof V w) (a : f ∈ T.aevalEqU A) (h : T.ι f ∈ w) (d : T.matrixInProof_16 j f) :
    ∃ k, ∃ e ∈ m.B V A, T.matrixInProof_16 k e ∧ w.valuation (T.ι e) = 1 ∧ e * f ∈ m.B V A := by
  obtain ⟨e, b, c, r⟩ := algebraMapMemJ G le u a h
  obtain ⟨k, t⟩ := valuationEqOne_100 T.ι (fun k => wMembership_2 u (AlgebraicNumbersMatrixIntermediate.gamMembership b k)) c
  exact ⟨k, _, AlgebraicNumbersMatrixIntermediate.gamMembership b k, matrixGam e k, t, coeffEqConstantCoeff_3 d e k ▸ AlgebraicNumbersMatrixIntermediate.gamMembership r _⟩
theorem valuationLtOne_91 (G : TwoFamGenSymData m V p) (u : m.valuationInProof V w) (c : ∀ k, T.ι (co f k) ∈ w) (h : w.valuation (T.ι f) < 1) (k : ℕ) :
    w.valuation (T.ι (co f k)) < 1 := by
  obtain ⟨e, b, d, r⟩ := algebraMapMemJ G bot_le u fMemBot (constantCoeffIff h)
  have := existsCastSubmatrix ((T.gam e).map T.ι) ((T.gam f).map T.ι) (fun k => coeff_map T.ι k ▸ wMembership_2 u (AlgebraicNumbersMatrixIntermediate.gamMembership b k)) (fun k => coeff_map T.ι k ▸ c k)
    fun k => by rw [← Polynomial.map_mul, ← map_mul, coeff_map]; exact grw u r (by rw [map_mul, valuationIdentity_26 d]; exact h) k
  simp only [coeff_map] at this
  exact this.resolve_left (fun n => (valuationLtOne_43 T.ι n).ne d) k
def mapDomainEqDegree {L : Type} [CommRing L] (ψ : T.R →+* L) (μ : L) : T.R →+* L := (eval₂RingHom ψ μ).comp (T.gam : T.R →+* T.R[X])
theorem powIdentity_112 {L : Type} [CommRing L] (ψ : T.R →+* L) (μ : L) (d : T.matrixInProof_16 j f) : mapDomainEqDegree ψ μ f = ψ f * μ ^ j := by simp [mapDomainEqDegree, gamEqMonomial d]
theorem matrixInProof_237 (b : PbImpl s g Φ) : T.matrixInProof_16 j (Φ f) ↔ T.matrixInProof_16 j f := by
  refine ⟨fun h u x => ?_, fun h u x => ?_⟩
  · simpa only [b _ f, T.mvPolynomialNeAeval, smul_inv_smul, smul_comm s u] using h u (g⁻¹ • s⁻¹ • x)
  · simp only [b _ f, T.mvPolynomialNeAeval, smul_comm s u]; exact h u _
theorem mulIdentity_114 (b : PbImpl s g Φ) (γ : T.G) (f : T.R) : Φ (T.ρ (g * γ * g⁻¹) f) = T.ρ γ (Φ f) := fIdentity_2 fun x => by
  simp only [b _ _, smulInvSmulMulIdentityEq, T.mvPolynomialNeAeval, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
theorem subEqZeroMatrixMembershipEq (b : PbImpl s g Φ) (h : f ∈ T.aevalEqU A) : Φ f ∈ T.aevalEqU (H ⊓ cjImpl g A) := fun γ k => by rw [← mulIdentity_114 b]; exact congrArg Φ (h _ k.2)
theorem coeffMatrixEq (b : PbImpl s g Φ) (f : T.R) (k : ℕ) : co (Φ f) k = Φ (co f k) :=
  (congrArg (coeff · k) (gamIdentity_25 (Φ : T.R →+* T.R) (fun _ _ => (matrixInProof_237 b).2) f)).trans (coeff_map _ _)
theorem algEquivTransApply (b : PbImpl s g Φ) (β : T.G) : PbImpl s β (Φ.trans (T.ρ (β⁻¹ * g))) := fun x f => by
  simp only [AlgEquiv.trans_apply, smulInvSmulMulIdentityEq, b _ _, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
theorem reflInProof_2 (g : T.G) : PbImpl 1 g (T.ρ g⁻¹) := fun x f => by rw [smulInvSmulMulIdentityEq, inv_inv, one_smul]
theorem mulAssocSubgroupMem (o : A ∈ T.Op) (g : T.G) : cjImpl g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, k, rfl⟩; simpa [Subgroup.mem_comap, mul_assoc] using k)
theorem subringMembership_14 (g : T.G) : m.Γ ⊓ cjImpl g m.Γ ∈ T.Op := (T.up _ m.op.1).2.1 _ (mulAssocSubgroupMem m.op.1 g)

abbrev PosLinMonLinData (H A : Subgroup T.G) := H ⧸ A.subgroupOf H
theorem haveISubgroupOf_2 (le : H ≤ m.Γ) (o : A ∈ T.Op) : Finite (PosLinMonLinData H A) :=
  haveI : (A.subgroupOf H).FiniteIndex := ⟨fun e => m.op.2 A o (Subgroup.relIndex_eq_zero_of_le_right le e)⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem outIdentity_4 (a : f ∈ T.aevalEqU A) (γ : H) : T.ρ (γ : PosLinMonLinData H A).out f = T.ρ γ f := by
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) γ
  rw [e]; exact (mulIdentity_26 _ _ _).trans (congrArg _ (a _ t.2))
theorem outEqF (a : f ∈ T.aevalEqU A) : T.ρ ((1 : H) : PosLinMonLinData H A).out f = f := (outIdentity_4 a 1).trans (by simp)
theorem outIdentity (a : f ∈ T.aevalEqU A) (γ : H) (q : PosLinMonLinData H A) : T.ρ γ (T.ρ q.out f) = T.ρ (γ • q).out f := by
  rw [← MulAction.Quotient.coe_smul_out, outIdentity_4 a]; exact (mulIdentity_26 _ _ f).symm
theorem matIdentity [Fintype (PosLinMonLinData H A)] (a : f ∈ T.aevalEqU A) : ∑ q : PosLinMonLinData H A, T.ρ q.out f ∈ T.aevalEqU H := fun γ k => by
  rw [map_sum]; exact Fintype.sum_equiv (MulAction.toPerm (⟨γ, k⟩ : H)) _ _ (outIdentity a ⟨γ, k⟩)
theorem outMembership [Fintype (PosLinMonLinData H A)] (a : f ∈ T.aevalEqU A) (n : ℕ) : (∏ q : PosLinMonLinData H A, (X + C (T.ρ q.out f))).coeff n ∈ T.aevalEqU H := fun γ k => by
  refine (coeff_map (T.ρ γ : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)
  rw [Polynomial.map_prod]
  exact Fintype.prod_equiv (MulAction.toPerm (⟨γ, k⟩ : H)) _ _ fun q => by simp [← outIdentity a ⟨γ, k⟩ q]
theorem transitionMapImpl (le : H ≤ m.Γ) (b : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L}
    (i : ∀ a ∈ m.B V ⊥, ψ a ∈ O) (u : O.valuation (ψ f) = 1) : ∃ h ∈ m.B V H, O.valuation (ψ h) = 1 ∧ (∀ j, T.matrixInProof_16 j f → ∃ k, T.matrixInProof_16 k h) ∧
      ∀ J : AddSubmonoid T.R, (∀ γ ∈ H, ∀ a ∈ m.B V ⊥, T.ρ γ f * a ∈ J) → h ∈ J := by
  classical
  obtain ⟨A, o, a⟩ := T.idealMembership_2 f
  haveI := haveISubgroupOf_2 le o
  haveI := Fintype.ofFinite (PosLinMonLinData H A)
  let r : PosLinMonLinData H A → T.R := fun q => T.ρ q.out f
  have normLeC : ∀ q, r q ∈ m.B V ⊥ := fun q => mvPowerSeries_11 (le q.out.2) b
  let P := ∏ q, (X + C (r q))
  have finsuppAntidiagIffDegree : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have derivationSubmodule : P.natDegree = Finset.univ.card (α := PosLinMonLinData H A) := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]; simp
  have c : ∀ k < P.natDegree, P.coeff k = _ := fun k l => Finset.prod_X_add_C_coeff Finset.univ r (derivationSubmodule ▸ l.le)
  have cbImpl : ∀ k < P.natDegree, P.coeff k ∈ m.B V ⊥ := fun k l => c k l ▸ sum_mem fun t _ => prod_mem fun q _ => normLeC q
  have e : P.eval (-f) = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ((1 : H) : PosLinMonLinData H A)) (by simp [r, outEqF a])
  rw [eval_eq_sum_range, Finset.sum_range_succ, finsuppAntidiagIffDegree.coeff_natDegree, one_mul] at e
  obtain ⟨k, l, v⟩ : ∃ k < P.natDegree, O.valuation (ψ (P.coeff k)) = 1 := by_contra fun n => by
    have := O.valuation.map_sum_lt (s := Finset.range P.natDegree) (f := fun k => ψ (P.coeff k * (-f) ^ k)) one_ne_zero fun k l => by
      have l := Finset.mem_range.1 l
      rw [map_mul]; exact small (valuationLtOne_10 (i _ (cbImpl k l)) fun z => n ⟨k, l, z⟩) (i _ (pow_mem (neg_mem b) k))
    rw [← map_sum, eq_neg_of_add_eq_zero_left e] at this
    simp [u] at this
  refine ⟨_, m.valuationBound_12.2 ⟨outMembership a k, submoduleMembership_18.1 (cbImpl k l)⟩, v, fun j d => ⟨(Finset.univ.card (α := PosLinMonLinData H A) - k) * j, c k l ▸ matrixMembership_10 _ fun t z => ?_⟩,
    fun J h => c k l ▸ sum_mem fun t z => ?_⟩
  · simpa [(Finset.mem_powersetCard.1 z).2] using matrixMembership_11 t (d := fun _ => j) (a := r) fun _ _ => matrixInProof_130 d
  · obtain ⟨q, y⟩ := Finset.card_pos.1 ((Finset.mem_powersetCard.1 z).2 ▸ Nat.sub_pos_of_lt (derivationSubmodule ▸ l) : 0 < t.card)
    rw [← Finset.mul_prod_erase t r y]
    exact h _ q.out.2 _ (prod_mem fun q _ => normLeC q)
def addSubmonoidInProof_10 {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) : AddSubmonoid T.R where
  carrier := {a | O.valuation (ψ a) < 1}
  zero_mem' := by simp
  add_mem' a b := by simpa using O.valuation.map_add_lt a b
theorem aevalEqZero_2 (G : TwoFamGenSymData m V p) (u : m.valuationInProof V w) (b : f ∈ m.B V ⊥) (h : ∀ γ ∈ m.Γ, w.valuation (T.ι (T.ρ γ f)) < 1) {x : T.X}
    (k : m.Pt V x) : V.valuation (T.ev x f) < 1 := by_contra fun n => by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨a, c, d, -, e⟩ := transitionMapImpl le_rfl b (T.ev x : T.R →+* ℂ) (fun _ => AlgebraicNumbersMatrixIntermediate.vMembership_2 k.1) (detNeAlgebraMap (AlgebraicNumbersMatrixIntermediate.vMembership_2 k.1 b) n)
  exact (AlgebraicNumbersMatrixIntermediate.aevalIdentityEqMvPolynomial k.1 ((u ⟨a, G.fderivIdentity (m.valuationBound_12.1 c).1 (m.valuationBound_12.1 c).2⟩).2.1
    (e (addSubmonoidInProof_10 T.ι w) fun γ l y z => show w.valuation _ < 1 by rw [map_mul]; exact small (h γ l) (wMembership_2 u z)))).ne d
theorem rel (G : TwoFamGenSymData m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.aevalEqU A ∧ T.matrixInProof_16 j (y i))
    (n : A.relIndex m.Γ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.matrixInProof_16 k (c i).1) ∧ (∃ i, c i ∉ m.aevalIdentity_2 V ⊤) ∧
      ∑ i, (c i).1 * y i = 0 := by
  classical
  obtain ⟨-, _, _, _, -, G⟩ := G
  haveI := haveISubgroupOf_2 (m := m) le_rfl o
  haveI := Fintype.ofFinite (PosLinMonLinData m.Γ A)
  obtain ⟨c, e, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent T.R fun i (q : PosLinMonLinData m.Γ A) => T.ρ q.out (y i) =>
    n.not_ge (l.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨κ, _, t, ⟨l, t1⟩, t2⟩ := m.norm (C (c i))
  simp only [map_C, ← map_prod, C_inj] at t1 t2
  replace t2 := t2 0
  rw [coeff_C_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), t1] at t2
  set ν := ∏ x ∈ Finset.univ.erase l, (T.ρ (t x) : T.R →+* T.R) (c i)
  have hValuePos_28 : ν ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => (map_ne_zero_iff _ (T.ρ (t x)).injective).2 c0
  obtain ⟨N, lv, b⟩ := m.intCard fun i => c i * ν
  haveI := haveISubgroupOf_2 (m := m) le_rfl lv.op
  haveI := Fintype.ofFinite (PosLinMonLinData m.Γ N)
  let d := fun i => ∑ q : PosLinMonLinData m.Γ N, T.ρ q.out (c i * ν)
  have d0 : d i ≠ 0 := by
    rw [show d i = _ from Finset.sum_congr rfl fun q _ => t2 _ q.out.2]; simp [c0, hValuePos_28]
  have e : ∑ i, d i * y i = 0 := by
    simp only [d, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    have := congrArg (fun u => T.ρ q.out (ν * u)) (congrFun e (q.out⁻¹ : m.Γ))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outIdentity_4 (a _).1, Finset.mul_sum, map_sum, map_mul, Pi.zero_apply, map_zero,
      mul_zero, Subgroup.coe_inv, fIdentity_3] at this ⊢
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans this
  obtain ⟨k, mvPolynomialInProof⟩ : ∃ k, co (d i) k ≠ 0 := by_contra fun z => d0 ((fEqRange _).trans (Finset.sum_eq_zero fun k _ => by_contra fun u => z ⟨k, u⟩))
  choose x v v1 v2 using fun i => G.mvPolynomialEqSubtype (gamMembership_2 (matIdentity (b i)) k)
  obtain ⟨l, analyticAtInProof, l1⟩ := evalIff V (fun i => (x i : ℂ)) ⟨i, fun z => mvPolynomialInProof ((v2 i).trans (by rw [show x i = 0 from Subtype.ext z, zero_smul]))⟩
  have x0 : x l ≠ 0 := fun z => analyticAtInProof (by simp [z])
  have v3 : ∀ i, algebraMap AlgebraicNumbersImpl T.R (x i / x l) * (v i).1 = algebraMap AlgebraicNumbersImpl T.R (x l)⁻¹ * co (d i) k := fun i => by
    rw [show co (d i) k = _ from v2 i, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_eq_div]
  refine ⟨k, fun i => ⟨_, m.supportedMembership (c := x i / x l) (by simpa using l1 i)⟩ * v i, fun i => (v3 i).symm ▸ matrixAlgebraMap_4 _ (matrixGam _ k),
    ⟨l, fun z => v1 l ?_⟩, ?_⟩
  · convert z; exact Subtype.ext (by simp [x0])
  have := congrArg (co · (k + j)) e
  simp only [co, map_sum, finsetSum_coeff, map_zero, coeff_zero] at this
  simp only [MulMemClass.coe_mul, v3, mul_assoc, ← Finset.mul_sum, ← coeffEqConstantCoeff_3 (a _).2, co, this, mul_zero]

end PureShimura.FrobeniusCongruences
