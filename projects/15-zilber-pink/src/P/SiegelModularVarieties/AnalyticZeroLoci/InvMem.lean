import P.SiegelModularVarieties.AnalyticZeroLoci.ZeroLocusAnalyticAt
import P.SiegelModularVarieties.TangentSpaceHeights.UltrafilterNumberFieldPosGermDataModule

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.IsPrimeMvPolynomialCondition
open Matrix MvPolynomial Function
open OptimalSubvarieties.ThetaGaloisOrbits (polynomialIdentity_3)
variable {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {s : ℕ}

section
variable (L : Set K)
def subringPadicAlgCl : Subalgebra ℚ K := (aeval (Subtype.val : L → K)).range
def mNePolynomial (a : K) : MvPolynomial L ℚ := invFun (aeval (R := ℚ) (Subtype.val : L → K)) a
variable {L}
def ev (y : L → F) (a : K) : F := aeval y (mNePolynomial L a)
def Pt (y : L → F) : Prop := ∀ P : MvPolynomial L ℚ, aeval (Subtype.val : L → K) P = 0 → aeval y P = 0
variable {y : L → F} {a b : K}
lemma aevalEqA_2 (h : a ∈ subringPadicAlgCl L) : aeval Subtype.val (mNePolynomial L a) = a := invFun_eq h
lemma rangeIffCoeff (h : a ∈ L) : a ∈ subringPadicAlgCl L := ⟨X ⟨a, h⟩, aeval_X _ _⟩
lemma Pt.mNePolynomial (h : Pt y) (P : MvPolynomial L ℚ) : ev y (aeval Subtype.val P) = aeval y P :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ (by rw [map_sub, aevalEqA_2 (a := aeval Subtype.val P) ⟨P, rfl⟩, sub_self])))
lemma Pt.val (h : Pt y) (a : L) : ev y a.1 = y a := by simpa using h.mNePolynomial (X a)
lemma Pt.comp (h : Pt y) {σ : Type} {x : σ → K} (m : ∀ i, x i ∈ subringPadicAlgCl L) (G : MvPolynomial σ ℚ) :
    ev y (aeval x G) = aeval (fun i => ev y (x i)) G := by
  have := polynomialIdentity_3 (aeval (R := ℚ) (Subtype.val : L → K)) (fun i => IsPrimeMvPolynomialCondition.mNePolynomial L (x i)) G
  simp only [aevalEqA_2 (m _)] at this
  rw [show aeval x G = _ from this, h.mNePolynomial]
  exact (polynomialIdentity_3 (aeval y) _ G).symm
lemma Pt.mul (h : Pt y) (ha : a ∈ subringPadicAlgCl L) (hb : b ∈ subringPadicAlgCl L) : ev y (a * b) = ev y a * ev y b := by
  have := h.mNePolynomial (IsPrimeMvPolynomialCondition.mNePolynomial L a * IsPrimeMvPolynomialCondition.mNePolynomial L b)
  rwa [map_mul, map_mul, aevalEqA_2 ha, aevalEqA_2 hb] at this
lemma Pt.inlIdentity_2 (h : Pt y) {σ : Type} [Fintype σ] {x x' : σ → K} (m : ∀ i, x i ∈ subringPadicAlgCl L) (m' : ∀ i, x' i ∈ subringPadicAlgCl L) :
    ev y (∑ i, x i * x' i) = ∑ i, ev y (x i) * ev y (x' i) := by
  have := h.mNePolynomial (∑ i, IsPrimeMvPolynomialCondition.mNePolynomial L (x i) * IsPrimeMvPolynomialCondition.mNePolynomial L (x' i))
  simp only [map_sum, map_mul, aevalEqA_2 (m _), aevalEqA_2 (m' _)] at this
  exact this
lemma Pt.det (h : Pt y) {M : Matrix (Fin s) (Fin s) K} (m : ∀ i j, M i j ∈ subringPadicAlgCl L) :
    ev y M.det = (of fun i j => ev y (M i j)).det := by
  have := h.comp (x := fun p : Fin s × Fin s => M p.1 p.2) (fun p => m _ _) (mvPolynomialX _ _ ℚ).det
  rw [AlgHom.map_det, AlgHom.map_det, mvPolynomialX_mapMatrix_aeval] at this
  exact this.trans (congrArg Matrix.det (mvPolynomialX_mapMatrix_aeval ℚ (of fun i j => ev y (M i j))))
end

structure subringInProof_34 (R : Subalgebra ℚ K) (v : K → ℝ) : Prop where
  nn : ∀ a, 0 ≤ v a
  zero : v 0 = 0
  one : v 1 = 1
  neg : v (-1) = 1
  mul : ∀ a ∈ R, ∀ b ∈ R, v (a * b) = v a * v b
lemma Pt.polynomialMvPolynomial_3 {L : Set K} {y : L → F} (h : Pt y) (u : AbsoluteValue F ℝ) : subringInProof_34 (subringPadicAlgCl L) fun a => u (ev y a) :=
  ⟨fun _ => u.nonneg _, by simpa using h.mNePolynomial 0, by simpa using congrArg u (h.mNePolynomial 1), by simpa using congrArg u (h.mNePolynomial (-1)),
    fun a ha b hb => by rw [h.mul ha hb, map_mul]⟩
variable {R : Subalgebra ℚ K} {v : K → ℝ}
lemma subringInProof_34.inlMemInr (V : subringInProof_34 R v) {ι : Type} (t : Finset ι) {x : ι → K} (m : ∀ i, x i ∈ R) : v (∏ i ∈ t, x i) = ∏ i ∈ t, v (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using V.one
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, V.mul _ (m i) _ (prod_mem fun i _ => m i), ih]
lemma subringInProof_34.pow (V : subringInProof_34 R v) {a : K} (m : a ∈ R) (n : ℕ) : v (a ^ n) = v a ^ n := by
  simpa using V.inlMemInr (Finset.range n) fun _ => m
lemma subringInProof_34.fderivIdentity (V : subringInProof_34 R v) {a : K} (m : a ∈ R) (m' : a⁻¹ ∈ R) : v a⁻¹ = (v a)⁻¹ := by
  by_cases h : a = 0
  · simp [h, V.zero]
  exact eq_inv_of_mul_eq_one_right (by rw [← V.mul _ m _ m', mul_inv_cancel₀ h, V.one])

variable (δ : Fin s → Derivation ℚ K K)
def rangeNatDegree_2 (x : Fin s → K) : K := (of fun a b => δ a (x b)).det
def pderivEqTotalDegree (x : Fin s → K) (b : Fin s) (q : K) : K := rangeNatDegree_2 δ (update x b q) / rangeNatDegree_2 δ x
def finrankEqSubmodule (x : Fin s → K) : List (Fin s) → K → K
  | [], q => q
  | b :: l, q => pderivEqTotalDegree δ x b (finrankEqSubmodule x l q)
def Ls (L₀ : Set K) : ℕ → Set K
  | 0 => L₀
  | n + 1 => Ls L₀ n ∪ Set.image2 (fun x x' => rangeNatDegree_2 δ x / rangeNatDegree_2 δ x') {x | ∀ a, x a ∈ Ls L₀ n} {x | ∀ a, x a ∈ Ls L₀ n}
structure mvPolynomialInProof_2 (L₀ : Set K) (w : Fin s → K) : Prop where
  fin : L₀.Finite
  inv : ∀ a ∈ L₀, a⁻¹ ∈ L₀
  mem : ∀ a, w a ∈ L₀
  dual : (of fun a b => δ a (w b)) = 1
def Top (L₀ : Set K) (v : K → ℝ) (n : ℕ) (x : Fin s → K) : Prop := (∀ a, x a ∈ Ls δ L₀ n ∧ v (x a) ≤ 1) ∧
  ∀ x' : Fin s → K, (∀ a, x' a ∈ Ls δ L₀ n) → v (rangeNatDegree_2 δ x') ≤ v (rangeNatDegree_2 δ x) * ∏ a, max 1 (v (x' a)) ^ 2
variable {δ} {L₀ : Set K} {w x x' : Fin s → K} {n : ℕ} {q : K}
lemma mono : Monotone (Ls δ L₀) := monotone_nat_of_le_succ fun _ => Set.subset_union_left
lemma presheafMemLocalRing (h : ∀ a, x a ∈ Ls δ L₀ n) (h' : ∀ a, x' a ∈ Ls δ L₀ n) : rangeNatDegree_2 δ x / rangeNatDegree_2 δ x' ∈ Ls δ L₀ (n + 1) :=
  .inr ⟨x, h, x', h', rfl⟩
lemma updateMembership_5 (h : ∀ a, x a ∈ Ls δ L₀ n) (hq : q ∈ Ls δ L₀ n) (b a : Fin s) : update x b q a ∈ Ls δ L₀ n := by
  rw [update_apply]; split_ifs; exacts [hq, h a]
lemma pderivMemSupported (h : ∀ a, x a ∈ Ls δ L₀ n) (hq : q ∈ Ls δ L₀ n) (b : Fin s) : pderivEqTotalDegree δ x b q ∈ Ls δ L₀ (n + 1) :=
  presheafMemLocalRing (updateMembership_5 h hq b) h
lemma powMemSubmodule (h : ∀ a, x a ∈ Ls δ L₀ n) (hq : q ∈ Ls δ L₀ n) : ∀ l, finrankEqSubmodule δ x l q ∈ Ls δ L₀ (n + l.length)
  | [] => hq
  | b :: l => pderivMemSupported (fun a => mono (Nat.le_add_right _ _) (h a)) (powMemSubmodule h hq l) b
lemma colEqFderiv (h : rangeNatDegree_2 δ x ≠ 0) (b : Fin s) (q : K) : pderivEqTotalDegree δ x b q = ((of fun a b => δ a (x b))⁻¹ *ᵥ fun a => δ a q) b := by
  have := congrFun (det_smul_inv_mulVec_eq_cramer (of fun a b => δ a (x b)) (fun a => δ a q) h.isUnit) b
  rw [pderivEqTotalDegree, div_eq_iff h, mul_comm]
  refine Eq.trans (congrArg det ?_) this.symm
  ext a c
  rw [updateCol_apply, of_apply, update_apply]; split_ifs <;> rfl
lemma matrixGeneralLinearGroup (p : Fin s → Prop) [DecidablePred p] (x : Fin s → K) :
    rangeNatDegree_2 δ x = (∏ a, if p a then -1 * x a ^ 2 else 1) * rangeNatDegree_2 δ fun a => if p a then (x a)⁻¹ else x a := by
  rw [rangeNatDegree_2, rangeNatDegree_2, ← det_mul_row]
  refine congrArg det (Matrix.ext fun a b => ?_)
  simp only [of_apply]
  split_ifs
  · simpa using (δ a).leibniz_inv (x b)⁻¹
  · rw [one_mul]
lemma Top.le (t : Top δ L₀ v n x) (h : ∀ a, x' a ∈ Ls δ L₀ n ∧ v (x' a) ≤ 1) : v (rangeNatDegree_2 δ x') ≤ v (rangeNatDegree_2 δ x) := by
  simpa [max_eq_left (h _).2] using t.2 x' fun a => (h a).1

variable (S : mvPolynomialInProof_2 δ L₀ w)
include S
lemma mvPolynomialInProof_2.powLeAck : ∀ n, (Ls δ L₀ n).Finite
  | 0 => S.fin
  | n + 1 => (mvPolynomialInProof_2.powLeAck n).union ((Set.Finite.pi' fun _ => mvPolynomialInProof_2.powLeAck n).image2 _ (Set.Finite.pi' fun _ => mvPolynomialInProof_2.powLeAck n))
lemma mvPolynomialInProof_2.inv' : ∀ n, ∀ a ∈ Ls δ L₀ n, a⁻¹ ∈ Ls δ L₀ n
  | 0, a, h => S.inv a h
  | n + 1, a, .inl h => .inl (mvPolynomialInProof_2.inv' n a h)
  | _ + 1, _, .inr ⟨_, h, _, h', e⟩ => by rw [← e, inv_div]; exact presheafMemLocalRing h' h
lemma mvPolynomialInProof_2.mem' (n : ℕ) (a : Fin s) : w a ∈ Ls δ L₀ n := mono n.zero_le (S.mem a)
lemma mvPolynomialInProof_2.ackMembership : rangeNatDegree_2 δ w = 1 := by rw [rangeNatDegree_2, S.dual, det_one]
lemma mvPolynomialInProof_2.supportedMembership_3 (h : ∀ a, x a ∈ Ls δ L₀ n) : rangeNatDegree_2 δ x ∈ Ls δ L₀ (n + 1) := by
  simpa [S.ackMembership] using presheafMemLocalRing h (S.mem' n)
lemma mvPolynomialInProof_2.kaehlerDifferentialMembership (hq : q ∈ Ls δ L₀ n) (a : Fin s) : δ a q ∈ Ls δ L₀ (n + 1) := by
  have := pderivMemSupported (S.mem' n) hq a
  rwa [colEqFderiv (S.ackMembership.trans_ne one_ne_zero), S.dual, inv_one, one_mulVec] at this
lemma mvPolynomialInProof_2.mulOneDualGt (h : rangeNatDegree_2 δ x ≠ 0) : (of fun b a => pderivEqTotalDegree δ x b (w a)) = (of fun a b => δ a (x b))⁻¹ := by
  rw [← mul_one (of fun a b => δ a (x b))⁻¹, ← S.dual]
  ext b a
  exact colEqFderiv h b _
lemma mvPolynomialInProof_2.posDefInProof_2 (h : rangeNatDegree_2 δ x ≠ 0) (b : Fin s) (q : K) : pderivEqTotalDegree δ x b q = ∑ a, pderivEqTotalDegree δ x b (w a) * δ a q := by
  rw [colEqFderiv h, ← S.mulOneDualGt h]; rfl
variable (V : subringInProof_34 R v) (hR : ∀ a ∈ Ls δ L₀ (n + 1), a ∈ R)
include V
lemma mvPolynomialInProof_2.aIdentity (t : Top δ L₀ v n x) : 0 < v (rangeNatDegree_2 δ x) := (V.nn _).lt_of_ne fun e => by
  have := t.2 w (S.mem' n)
  rw [← e, S.ackMembership, V.one, zero_mul] at this
  linarith
include hR
lemma mvPolynomialInProof_2.prodIdentity_23 (p : Fin s → Prop) [DecidablePred p] (h : ∀ a, x a ∈ Ls δ L₀ n) :
    (∀ a, (if p a then (x a)⁻¹ else x a) ∈ Ls δ L₀ n) ∧
    v (rangeNatDegree_2 δ x) = (∏ a, if p a then v (x a) ^ 2 else 1) * v (rangeNatDegree_2 δ fun a => if p a then (x a)⁻¹ else x a) := by
  have m : ∀ a, (if p a then (x a)⁻¹ else x a) ∈ Ls δ L₀ n := fun a => by split_ifs; exacts [S.inv' n _ (h a), h a]
  have r := fun a => hR _ (.inl (h a))
  have m' : ∀ a, (if p a then -1 * x a ^ 2 else 1) ∈ R := fun a => by
    split_ifs; exacts [mul_mem (neg_mem (one_mem R)) (pow_mem (r a) 2), one_mem R]
  refine ⟨m, ?_⟩
  rw [matrixGeneralLinearGroup p x, V.mul _ (prod_mem fun a _ => m' a) _ (hR _ (S.supportedMembership_3 m)), V.inlMemInr _ m']
  refine congrArg (· * _) (Finset.prod_congr rfl fun a _ => ?_)
  split_ifs
  · rw [V.mul _ (neg_mem (one_mem R)) _ (pow_mem (r a) 2), V.neg, one_mul, V.pow (r a)]
  · exact V.one
lemma mvPolynomialInProof_2.small (hq : q ∈ Ls δ L₀ n) : v (if 1 < v q then q⁻¹ else q) ≤ 1 := by
  split_ifs with c
  · rw [V.fderivIdentity (hR _ (.inl hq)) (hR _ (.inl (S.inv' n _ hq)))]; exact inv_le_one_of_one_le₀ c.le
  · exact not_lt.1 c
lemma mvPolynomialInProof_2.top : ∃ x, Top δ L₀ v n x := by
  have f := fun (x : Fin s → K) (h : ∀ a, x a ∈ Ls δ L₀ n) => S.prodIdentity_23 V hR (fun a => 1 < v (x a)) h
  obtain ⟨x, hx, valuationBound⟩ := Set.exists_max_image {x : Fin s → K | ∀ a, x a ∈ Ls δ L₀ n ∧ v (x a) ≤ 1} (fun x => v (rangeNatDegree_2 δ x))
    ((Set.Finite.pi' fun _ => S.powLeAck n).subset fun x h a => (h a).1)
    ⟨_, fun a => ⟨(f w (S.mem' n)).1 a, S.small V hR (S.mem' n a)⟩⟩
  refine ⟨x, hx, fun x' h => ?_⟩
  rw [(f x' h).2, mul_comm]
  refine mul_le_mul (valuationBound _ fun a => ⟨(f x' h).1 a, S.small V hR (h a)⟩) (Finset.prod_congr rfl fun a _ => ?_).le
    (Finset.prod_nonneg fun a _ => by split_ifs <;> positivity) (V.nn _)
  split_ifs with c
  exacts [by rw [max_eq_right c.le], by rw [max_eq_left (not_lt.1 c), one_pow]]
lemma mvPolynomialInProof_2.supportMemIdeal {j : ℕ} (t : Top δ L₀ v j x) (t' : Top δ L₀ v n x') (hq : q ∈ Ls δ L₀ j) (q1Impl : v q ≤ 1) :
    ∀ l : List (Fin s), j + l.length ≤ n → v (finrankEqSubmodule δ x l q) ≤ (v (rangeNatDegree_2 δ x') / v (rangeNatDegree_2 δ x)) ^ 3 ^ l.length := by
  intro l hl
  have m := fun a => mono ((Nat.le_add_right _ _).trans hl) (t.1 a).1
  have p := S.aIdentity V t
  have o : 1 ≤ v (rangeNatDegree_2 δ x') / v (rangeNatDegree_2 δ x) := (one_le_div p).2 (t'.le fun a => ⟨m a, (t.1 a).2⟩)
  induction l with
  | nil => exact (q1Impl.trans o).trans_eq (pow_one _).symm
  | cons b l ih =>
    have hl' : j + l.length ≤ n := (Nat.le_succ _).trans hl
    have u := updateMembership_5 m (mono hl' (powMemSubmodule (fun a => (t.1 a).1) hq l)) b
    have := t'.2 _ u
    rw [Finset.prod_eq_single b (fun a _ c => by rw [update_of_ne c, max_eq_left (t.1 a).2, one_pow]) (by simp),
      update_self] at this
    rw [finrankEqSubmodule, pderivEqTotalDegree, div_eq_mul_inv, V.mul _ (hR _ (S.supportedMembership_3 u)) _ (hR _ (S.inv' _ _ (S.supportedMembership_3 m))),
      V.fderivIdentity (hR _ (S.supportedMembership_3 m)) (hR _ (S.inv' _ _ (S.supportedMembership_3 m))), List.length_cons, pow_succ, pow_mul, pow_succ']
    refine (mul_le_mul_of_nonneg_right this (inv_pos.2 p).le).trans ?_
    rw [mul_right_comm, ← div_eq_mul_inv]
    exact mul_le_mul (le_self_pow₀ o (by positivity)) (pow_le_pow_left₀ (by positivity) (max_le (one_le_pow₀ o) (ih hl')) 2)
      (by positivity) (by positivity)

end PureShimura.Z.IsPrimeMvPolynomialCondition
