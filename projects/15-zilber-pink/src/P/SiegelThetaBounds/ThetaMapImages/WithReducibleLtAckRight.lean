import P.SiegelThetaBounds.ThetaMapImages.SubmoduleConditionTorsionPoints
import P.SiegelThetaBounds.ThetaMapImages.BasNatCastMem
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.IdealMvPolynomialCondition_6
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds.hMap_9 PureShimura.H PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory
open SiegelOptimalBounds hiding matrixInProof_46
open SiegelModularVarieties.IntegralClosureBounds hiding PbImpl mvPolynomialInProof_87 mvPolynomialIdentity_57 mvPolynomialMemA

theorem monoLam_3 {j X a : ℕ} (h : Le j X a) : Le (j + 5) X (rtImpl a) :=
  (Le.pow (j := j + 3) ((h.add (Le.mvPolynomialOfNat (a := 2) (by decide))).mono (by omega)) (Le.mvPolynomialOfNat (a := 3) (by decide))).lamInProof_2 (by
    unfold rtImpl; nlinarith [Nat.zero_le a, Nat.zero_le (a * a)])
theorem expIdentity_5 {X a : ℕ} (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) (h : Le 99 X a := by
    repeat' first
      | exact SiegelOptimalBounds.Le.subInProof_2 le_rfl | exact SiegelOptimalBounds.Le.subInProof_2 (by assumption) | exact SiegelOptimalBounds.Le.mvPolynomialOfNat (by decide)
      | with_reducible apply PureShimuraBounds.IdealMvPolynomialCondition_6.monoLam_3 | with_reducible apply SiegelOptimalBounds.Le.pow | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.add | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial | exact SiegelOptimalBounds.Le.subInProof_2 (by omega)) : a ≤ E 1 X :=
  integralBoundEqMin hX h
theorem singleIdentity : ContainsSpecialLinearCharZero := fun j R _ h => (ackBound_12 (lt_ack_right 5 R).le j).trans (ack_le_ack (Nat.le_succ 5) (h.trans
  ((ackBound_12 (lt_ack_right 5 R).le 1).trans ((ack_succ_right_le_ack_succ_left 5 (R + 1)).trans (ack_mono_right 6 (lt_ack_right 6 R))))))
theorem rBound_3 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) k R
theorem addIdentity_4 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem reindexFromBlocks {X : ℕ} (h : SiegelOptimalBounds.ContainsSpecialLinearImpl X) : 9 ≤ X := le_trans (by norm_num) h

def valuationSubringInProof (j X : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j X c ∧ addSubgroupInProof_6 c f
namespace valuationSubringInProof
variable {j j' X a : ℕ} {f f' : ℕ → ℕ}
theorem const (a : ℕ) (h : a ≤ X := by omega) : valuationSubringInProof 0 X fun _ => a := ⟨a, .subInProof_2 h, .const a⟩
theorem idImpl : valuationSubringInProof 0 X fun P => P := ⟨1, .ackBound, .idImpl⟩
theorem mul (h : valuationSubringInProof j X f) (h' : valuationSubringInProof j' X f') : valuationSubringInProof (max j j' + 1) X fun P => f P * f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, (a.mono (le_max_left _ _)).add (c.mono (le_max_right _ _)), b.mul d⟩
theorem add (h : valuationSubringInProof j X f) (h' : valuationSubringInProof j' X f') : valuationSubringInProof (max j j' + 1) X fun P => f P + f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, ((a.mono (le_max_left _ _)).max (c.mono (le_max_right _ _))).add .ackBound, b.add d⟩
theorem pow (h : valuationSubringInProof j X f) (n : ℕ) (l : n ≤ X := by omega) : valuationSubringInProof (j + 1) X fun P => f P ^ n :=
  let ⟨_, a, b⟩ := h; ⟨_, a.mul (.subInProof_2 l), b.pow n⟩
theorem rtImpl (h : valuationSubringInProof j X f) : valuationSubringInProof (j + 2) X fun P => hMap_9.rtImpl (f P) :=
  let ⟨_, a, b⟩ := h
  ⟨_, ((a.max (.mvPolynomialOfNat (a := 2) (by decide))).add .ackBound).mul (.mvPolynomialOfNat (a := 3) (by decide)), fun P l => le_trans
    (by unfold hMap_9.rtImpl; nlinarith [Nat.zero_le (f P), Nat.zero_le (f P * f P)]) (((b.add (.const 2)).pow 3) P l)⟩
theorem ex (h : valuationSubringInProof j X f) (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) (l : j ≤ 99 := by decide) : ∀ P, 2 ≤ P → f P ≤ P ^ E 1 X := fun P p =>
  let ⟨_, a, b⟩ := h; (b P p).trans (Nat.pow_le_pow_right (by omega) (integralBoundEqMin hX (a.mono l)))
end valuationSubringInProof

variable {σ τ K L : Type} [Field K] [Field L] {T : σ → L} {a b : L} {X Y : ℕ} {f : MvPolynomial σ ℤ}
theorem matrixMvPolynomial_17 : hMap_9.matrixInProof_9 (0 : MvPolynomial σ ℤ) Y := by simpa using matrixMvPolynomial_8 (τ := σ) (Nat.zero_le _)
theorem matrixMvPolynomial_19 : hMap_9.matrixInProof_9 (1 : MvPolynomial σ ℤ) Y := by simpa using matrixMvPolynomial_8 (τ := σ) (n := 1) Nat.one_le_two_pow
theorem matrixMvPolynomial_9 {c : ℤ} (h : c.natAbs ≤ Y) : hMap_9.matrixInProof_9 (C c : MvPolynomial σ ℤ) Y := (submoduleInProof_10.C c).mono (Nat.zero_le _) (by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h.trans Nat.lt_two_pow_self.le)
theorem matrixMonomial {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, hMap_9.matrixInProof_9 (f i) Y) (c : s.card ≤ 2 ^ X) :
    hMap_9.matrixInProof_9 (∑ i ∈ s, f i) (X + Y) := fun t ρ u v => by
  rw [map_sum]
  refine (norm_sum_le_of_le _ fun i m => h i m t ρ u v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_add 2, mul_assoc]
  exact mul_le_mul (powBoundInProof_710 c) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (Nat.le_add_left _ _)) (by positivity))
    (by positivity) (by positivity)
theorem submoduleMemCard {ι : Type} {f : ι → MvPolynomial σ ℤ} (s : Finset ι) (h : ∀ i ∈ s, hMap_9.matrixInProof_9 (f i) Y) :
    hMap_9.matrixInProof_9 (∏ i ∈ s, f i) (s.card * Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrixMvPolynomial_19 (σ := σ) (Y := 0)
  | insert i s m ih =>
    rw [Finset.prod_insert m, Finset.card_insert_of_notMem m, Nat.succ_mul, add_comm]
    exact matrixInProof_99 (h i (Finset.mem_insert_self _ _)) (ih fun j n => h j (Finset.mem_insert_of_mem n))
theorem matrixRename (e : σ → τ) (h : hMap_9.matrixInProof_9 f Y) : hMap_9.matrixInProof_9 (rename e f) Y := fun t ρ u v => aeval_rename e t f ▸ h _ ρ u fun _ => v _
theorem mulMemNonunits {p q : Polynomial (MvPolynomial σ ℤ)} (h : MonicNatDegreeCondition_2 p X) (h' : MonicNatDegreeCondition_2 q Y) : MonicNatDegreeCondition_2 (p * q) (2 * (X + Y)) := by
  have d := Polynomial.natDegree_mul_le.trans (add_le_add h.2.1 h'.2.1)
  refine ⟨h.1.mul h'.1, by omega, fun k => ?_⟩
  obtain l | l := lt_or_ge (X + Y) k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt l)]; exact matrixMvPolynomial_17
  · rw [Polynomial.coeff_mul, two_mul]
    exact matrixMonomial (fun i _ => matrixInProof_99 (h.2.2 _) (h'.2.2 _)) (by
      rw [Finset.Nat.card_antidiagonal]; exact (Nat.succ_le_succ l).trans Nat.lt_two_pow_self)
theorem subringInProof_5.mono (h : subringInProof_5 T a X) (l : X ≤ Y) : subringInProof_5 T a Y := h.imp fun _ h => ⟨natDegreeScaleRoots h.1 l, h.2⟩
theorem subringInProof_5.up (h : subringInProof_5 T a X) (k : ℕ) : subringInProof_5 T a (E k X) := h.mono (rBound k X)
theorem subringInProof_5.inrFIff (h : subringInProof_5 T a X) : a ∈ subringInProof_15 T := let ⟨p, u, e⟩ := h; subringIffIsIntegralElem.2 ⟨p, u.1, e⟩
theorem adjoinIffIdeal (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) (h : hMap_9.matrixInProof_9 f X) : subringInProof_5 T (aeval T f) X := ⟨Polynomial.X - Polynomial.C f, ⟨Polynomial.monic_X_sub_C f,
  (Polynomial.natDegree_X_sub_C f).le.trans (by have := reindexFromBlocks hX; omega), fun k => by
    rcases k with _ | _ | k
    · intro t ρ u v; simpa using h t ρ u v
    · simpa using matrixMvPolynomial_19 (σ := σ) (Y := X)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using matrixMvPolynomial_17 (σ := σ) (Y := X)⟩, by simp [mvPolynomialInProof_8]⟩
theorem subringInProof_151 (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) (i : σ) : subringInProof_5 T (T i) X := by
  simpa using adjoinIffIdeal (T := T) hX (matrixInProof_46 (matrixMvPolynomial_2 i) (by have := reindexFromBlocks hX; omega))
theorem subringInProof_105 (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) : subringInProof_5 T 0 X := by simpa using adjoinIffIdeal (T := T) hX matrixMvPolynomial_17
theorem subringInProof_168 (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) {n : ℕ} (h : n ≤ X) : subringInProof_5 T n X := by simpa using adjoinIffIdeal (T := T) hX (matrixMvPolynomial_9 (c := n) h)
theorem subringInProof_5.supportEqAlgebraMap {T' : τ → L} (h : subringInProof_5 T a X) (e : σ → τ) (r : ∀ i, T' (e i) = T i) : subringInProof_5 T' a X := by
  obtain ⟨p, u, z⟩ := h
  refine ⟨p.map (rename e).toRingHom, ⟨u.1.map _, Polynomial.natDegree_map_le.trans u.2.1, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]; exact matrixRename e (u.2.2 k)
  · rw [Polynomial.eval₂_map, ← z]; congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [mvPolynomialInProof_8, r]
theorem lead (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ X) (h : ∀ k, hMap_9.matrixInProof_9 (q.coeff k) X)
    (e : q.eval₂ (mvPolynomialInProof_8 T) a = 0) : subringInProof_5 T (mvPolynomialInProof_8 T q.leadingCoeff * a) (E 1 X) := by
  obtain z | z := Nat.eq_zero_or_pos q.natDegree
  · rw [Polynomial.eq_C_of_natDegree_eq_zero z, Polynomial.eval₂_C] at e
    rw [Polynomial.leadingCoeff, z, e, zero_mul]; exact subringInProof_105 (hX.E 1)
  refine ⟨q.integralNormalization, ⟨Polynomial.monic_integralNormalization (Polynomial.ne_zero_of_natDegree_gt z),
    (Polynomial.natDegree_eq_of_degree_eq Polynomial.degree_integralNormalization).le.trans (d.trans (rBound 1 X)), fun k => ?_⟩,
    by rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul z, e, mul_zero]⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  exacts [matrixMvPolynomial_19, matrixInProof_46 (matrixInProof_99 (h k) (matrixInProof_265 (h _) _)) (expIdentity_5 hX)]
theorem cardEqNatDegree {p : Polynomial (MvPolynomial σ ℤ)} (h : MonicNatDegreeCondition_2 p X) (T : σ → L) :
    ∃ R : Finset L, R.card ≤ X ∧ ∀ b, b ∈ R ↔ p.eval₂ (mvPolynomialInProof_8 T) b = 0 := by
  classical
  exact ⟨(p.map (mvPolynomialInProof_8 T)).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (Polynomial.natDegree_map_le.trans h.2.1)), fun b => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (h.1.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]⟩
theorem cardEqZero_2 (s : Finset L) (h : ∀ a ∈ s, subringInProof_5 T a X) : ∃ p, MonicNatDegreeCondition_2 p (4 ^ s.card * X) ∧ ∀ a ∈ s, p.eval₂ (mvPolynomialInProof_8 T) a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨Polynomial.monic_one, by simp, fun k => by rw [Polynomial.coeff_one]; split_ifs; exacts [matrixMvPolynomial_19, matrixMvPolynomial_17]⟩, by simp⟩
  | insert a s m ih =>
    obtain ⟨p, u, e⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, v, z⟩ := ih fun b n => h b (Finset.mem_insert_of_mem n)
    refine ⟨p * q, natDegreeScaleRoots (mulMemNonunits u v) ?_, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [Polynomial.eval₂_mul, e, zero_mul],
      fun b n => by rw [Polynomial.eval₂_mul, z b n, mul_zero]⟩⟩
    rw [Finset.card_insert_of_notMem m, pow_succ]
    nlinarith [Nat.le_mul_of_pos_left X (pow_pos four_pos s.card)]

variable [Fintype σ] [CharZero K] [IsAlgClosed K] [CharZero L] [IsAlgClosed L]
theorem evalIdentity_344 {x : σ → K} (hx : IsTranscendenceBasis ℚ x) (φ : subringInProof_12 x →+* L) {w : τ → K} (hw : ∀ i, w i ∈ subringInProof_12 x)
    {p : Polynomial (MvPolynomial τ ℤ)} (finsuppAntidiagIffDegree : p.Monic) (e : p.eval₂ (mvPolynomialInProof_8 fun i => val φ (w i)) a = 0) :
    ∃ b ∈ subringInProof_12 x, p.eval₂ (mvPolynomialInProof_8 w) b = 0 ∧ val φ b = a := by
  obtain ⟨b, h1, h2, h3⟩ := (submoduleInProof_66.canonicalHeights_2 σ K x hx L).2 φ (p.map (mvPolynomialInProof_8 w)) a (finsuppAntidiagIffDegree.map _) (coeffEqSupport_3 _ hw p) (Eq.trans (by
    rw [finsuppAntidiagIffDegree.natDegree_map, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; exact congrArg (· * _) (mvPolynomialIdentity_3 φ hw _)) e)
  exact ⟨b, h1, (Polynomial.eval_map _ _).symm.trans h2, h3⟩
theorem subringTotalDegree (hT : IsTranscendenceBasis ℚ T) (h : PowLePowRightOneLeTwoCondition T a Y) (d : asIdealEqP T a ≤ Y) : subringInProof_5 T a ((Y + 1) * Y) := by
  obtain ⟨p, finsuppAntidiagIffDegree, n, e, c⟩ := ForAllDataInProof.submoduleSubgroup σ L T hT a h.1
  exact ⟨p, ⟨finsuppAntidiagIffDegree, n.le.trans (d.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), fun k => (c Y _ (powBoundInProof_73 _) h k).mono
    (Nat.mul_le_mul_right _ (by omega)) (by rw [← pow_succ', ← pow_mul]; exact logHeightLeLog (Nat.mul_le_mul_left _ d))⟩,
    by rw [← Polynomial.eval_map, e, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
theorem mulIdentityCard : SubringComapIdentityCondition := by
  intro σ τ L _ _ _ _ _ T w a X ν hX c hValuePos_28 hν hw ⟨q, hq, e⟩
  replace hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X := hX
  classical
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : σ → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := nMembership_2 ℚ (Fintype.card σ)
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, _, by
      convert (isTranscendenceBasis_equiv (Fintype.equivFin σ)).2 hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := (submoduleInProof_66.canonicalHeights_2 σ K x hx L).1 T
  choose p hp epImpl using hw
  choose u u1 primrecGtUnpair wittVector using fun i => evalIdentity_344 hx φ (aMembershipSubringMembershipMem x) (hp i).1 (a := ν * w i) (by rw [_root_.funext hφ]; exact epImpl i)
  have nu : ∀ i, (ν : K) * (u i / ν) = u i := fun i => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hValuePos_28.ne')
  have mvPolynomialEqEval_3 : ∀ i, u i / ν ∈ subringInProof_12 x := fun i => aMembership_10 hValuePos_28 (by rw [nu]; exact u1 i)
  obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ := evalIdentity_344 hx φ mvPolynomialEqEval_3 hq.1 (a := a) (by
    rwa [show (fun i => val φ (u i / ν)) = w from _root_.funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 hValuePos_28.ne') (by
      rw [← wittVector i, ← padicValNatIdentity φ, ← algebraMapInProof_2 φ (natCast_mem _ _) (mvPolynomialEqEval_3 i), nu])])
  have z := natAbsSubgroup hx (natDegreeScaleRoots hq (yBound_3 X)) hValuePos_28 ((hν.trans (yBound_3 X)).trans Nat.lt_two_pow_self.le) (fun i => by
    rw [nu]
    simpa using natAbsSubgroup hx (hp i) one_pos Nat.one_le_two_pow (fun i => by
      simpa using (SiegelModularVarieties.IntegralClosureBounds.HsImpl.existsArithmeticAbelianHeights i).mono (show 1 ≤ X by omega) (powBoundInProof_73 X)) (primrecGtUnpair i)) b2Impl
  choose S s1 s2 using fun i => cardEqNatDegree (hp i) x
  obtain ⟨R, r1, r2⟩ := fixedFieldMemIcc (T := x) (w := fun i => u i / ν) (W := (Finset.univ.biUnion S).image (· / ν)) (fun g i =>
    Finset.mem_image.2 ⟨g (u i), Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (s2 i _).2 (by
      have := U.evalIdentity_102 (g : K →+* K) (p := p i) (u := x) (a := u i)
      rwa [primrecGtUnpair, map_zero, show (fun i => (g : K →+* K) (x i)) = x from _root_.funext fun i => g.commutes ⟨_, intermediateFieldSubsetAdjoinMem x i⟩] at this)⟩,
      by simp⟩) hq
  have d := (cardBound_53 hx (a := ν ^ rtImpl X * b) (R := R.image (ν ^ rtImpl X * ·)) fun g => Finset.mem_image.2 ⟨_, r2 g b b2Impl, by simp⟩).trans
    (Finset.card_image_le.trans (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans
      (Finset.card_biUnion_le_card_mul _ _ X fun i _ => s1 i)) _))))
  rw [Finset.card_univ] at d
  obtain ⟨P, p1, p2⟩ := (subringTotalDegree hx (monoLeRfl z (Nat.le_add_right _ _)) (d.trans (Nat.le_add_left _ _))).mono (expIdentity_5 hX)
  have := SubringClassBasTheory.valuationEqOne_18 φ (aMembershipSubringMembershipMem x) (aMembership_6 z.1) p2
  rw [_root_.funext hφ, algebraMapInProof_2 φ (pow_mem (natCast_mem _ _) _) b1Impl, valuationEqUnder φ (natCast_mem _ _), padicValNatIdentity, b3Impl] at this
  exact ⟨P, p1, this⟩
section
variable (hX : SiegelOptimalBounds.ContainsSpecialLinearImpl X)
include hX
theorem subringInProof_5.algebraicIndependentEqZero [Fintype τ] {w : τ → L} (h : subringInProof_5 w a X) (c : Fintype.card τ ≤ X) (hw : ∀ i, subringInProof_5 T (w i) X) : subringInProof_5 T a (E 1 X) := by
  simpa using mulIdentityCard σ τ L T w a X 1 hX c one_pos (by have := reindexFromBlocks hX; omega) (by simpa using hw) h
theorem starIdentity (h : subringInProof_5 T a X) (h' : subringInProof_5 T b X) {f : MvPolynomial Bool ℤ} (p : hMap_9.matrixInProof_9 f X) : subringInProof_5 T (aeval (cond · a b) f) (E 1 X) :=
  (adjoinIffIdeal hX p).algebraicIndependentEqZero hX (by have := reindexFromBlocks hX; rw [Fintype.card_bool]; omega) (Bool.forall_bool.2 ⟨h', h⟩)
theorem subringInProof_5.mul (h : subringInProof_5 T a X) (h' : subringInProof_5 T b X) : subringInProof_5 T (a * b) (E 1 X) := by
  simpa using starIdentity hX h h' (matrixInProof_46 (matrixInProof_99 (matrixMvPolynomial_2 true) (matrixMvPolynomial_2 false)) (by have := reindexFromBlocks hX; omega))
theorem subringInProof_5.intermediateFieldGt (h : subringInProof_5 T a X) (h' : subringInProof_5 T b X) : subringInProof_5 T (a - b) (E 1 X) := by
  simpa using starIdentity hX h h' (matrixInProof_46 (matrixAck (matrixMvPolynomial_2 true) (matrixMvPolynomial_2 false)) (by have := reindexFromBlocks hX; omega))
theorem subringInProof_5.natDegreeNeEval (h : subringInProof_5 T a X) (h' : subringInProof_5 T b X) (c d : ℤ) (u : c.natAbs ≤ X) (v : d.natAbs ≤ X) : subringInProof_5 T (c * a - d * b) (E 1 (E 1 X)) := by
  simpa using starIdentity (hX.E 1) (h.up 1) (h'.up 1) (matrixInProof_46 (matrixAck (matrixInProof_99 (matrixMvPolynomial_9 u) (matrixMvPolynomial_2 true)) (matrixInProof_99 (matrixMvPolynomial_9 v) (matrixMvPolynomial_2 false))) (expIdentity_5 hX))
theorem mulIdentity_10 (s : Finset L) (c : s.card ≤ X) (h : ∀ a ∈ s, subringInProof_5 T a X) :
    ∃ F, F ≠ 0 ∧ hMap_9.matrixInProof_9 F (E 1 X) ∧ ∀ a ∈ s, subringInProof_5 T (mvPolynomialInProof_8 T F / a) (E 1 (E 1 X)) := by
  classical
  choose! F subfieldInProof_4 hcoordEach NumberFieldLamCondition using fun a (m : a ∈ s) => show ∃ F, F ≠ 0 ∧ hMap_9.matrixInProof_9 F X ∧ subringInProof_5 T (mvPolynomialInProof_8 T F / a) (E 1 X) by
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨1, one_ne_zero, matrixMvPolynomial_19, by rw [div_zero]; exact subringInProof_105 (hX.E 1)⟩
    obtain ⟨p, u, e⟩ := h a m
    have := invertibleOfNonzero a0
    have v : ∀ k, hMap_9.matrixInProof_9 (p.reverse.coeff k) X := fun k => by rw [Polynomial.coeff_reverse]; exact u.2.2 _
    exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 (Polynomial.reverse_eq_zero.not.2 u.1.ne_zero), v _, by
      rw [div_eq_mul_inv, ← invOf_eq_inv]
      exact lead hX ((Polynomial.reverse_natDegree_le p).trans u.2.1) v ((Polynomial.eval₂_reverse_eq_zero_iff _ a p).2 e)⟩
  refine ⟨∏ a ∈ s, F a, Finset.prod_ne_zero_iff.2 subfieldInProof_4, matrixInProof_46 (submoduleMemCard s hcoordEach) (expIdentity_5 hX), fun a m => ?_⟩
  have := (Finset.card_erase_le (a := a)).trans c
  rw [← Finset.mul_prod_erase s F m, map_mul, mul_div_right_comm]
  exact (NumberFieldLamCondition a m).mul (hX.E 1) (adjoinIffIdeal (hX.E 1) (matrixInProof_46 (submoduleMemCard _ fun b n => hcoordEach b (Finset.mem_of_mem_erase n)) (expIdentity_5 hX)))
theorem evalEqZero_28 {ι : Type} [Fintype ι] {a : ι → L} (c : Fintype.card ι ≤ X) (h : ∀ i, subringInProof_5 T (a i) X) :
    ∃ p, MonicNatDegreeCondition_2 p (E 1 X) ∧ ∀ i, p.eval₂ (mvPolynomialInProof_8 T) (a i) = 0 := by
  classical
  obtain ⟨p, u, e⟩ := cardEqZero_2 (Finset.univ.image a) (Finset.forall_mem_image.2 fun i _ => h i)
  have := (Finset.card_image_le (s := Finset.univ) (f := a)).trans c
  exact ⟨p, natDegreeScaleRoots u (expIdentity_5 hX), fun i => e _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩
end
theorem idealEqLog : PtsTailGtCondition := fun _ _ _ _ _ _ _ _ hX => ⟨fun _ _ => lead hX, fun s c h =>
  ⟨(cardEqZero_2 s h).imp fun _ u => ⟨natDegreeScaleRoots u.1 (expIdentity_5 hX), u.2⟩, mulIdentity_10 hX s c h⟩⟩

end PureShimuraBounds.IdealMvPolynomialCondition_6
