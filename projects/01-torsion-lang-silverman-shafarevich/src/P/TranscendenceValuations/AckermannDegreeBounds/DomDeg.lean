import P.TranscendenceValuations.AckermannDegreeBounds.Rel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.K
open MvPolynomial Module
open FunctionFieldHeights (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan Over valueGroupInProof)
open ValuationHeightToolkit.D ValuationHeightToolkit.aLeCard Set
variable {N L W c₀ p₀ : ℕ}
theorem powBoundInProof_11 (h : 2 ≤ W) {a b : ℕ} (k : a ≤ b) : W ^ a ≤ W ^ b := Nat.pow_le_pow_right (by omega) k
theorem singleEqMul (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a < c ∧ b < c) : x + y ≤ W ^ c := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt k.1)
  have := p.trans (powBoundInProof_11 h (Nat.le_of_lt_succ k.1))
  have := q.trans (powBoundInProof_11 h (Nat.le_of_lt_succ k.2))
  rw [pow_succ]; nlinarith
theorem ofIsomorphicEquiv (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a + b ≤ c) : x * y ≤ W ^ c :=
  (Nat.mul_le_mul p q).trans ((pow_add W a b).ge.trans (powBoundInProof_11 h k))
theorem univIdentitySupIdentityEq (h : 2 ≤ W) {x a b c : ℕ} (p : x ≤ W ^ a) (k : a * b ≤ c) : x ^ b ≤ W ^ c :=
  (Nat.pow_le_pow_left p b).trans ((pow_mul W a b).ge.trans (powBoundInProof_11 h k))
theorem powBoundInProof_461 (h : 2 ≤ W) {a : ℕ} (k : 1 ≤ a) : 2 ≤ W ^ a := h.trans (Nat.le_self_pow (by omega) W)
namespace AddMonoidAlgebraCondition
variable (w : AddMonoidAlgebraCondition N L W c₀ p₀) {I : Type} (cc : I → w.μ.X → AlgebraicClosureCarrier) (ε : ℝ)
def aevalMemSubmodule_2 (j : ℕ) (t : Fin (w.n j)) : (Fin N → AlgebraicClosureCarrier) → AlgebraicClosureCarrier := fderivEqAdd (w.f' j) (w.A j t) (w.m j)
def submoduleResidueField (j : ℕ) : subalgebraInProof_9 N := fun a b => ∀ t i, w.μ.equivPerm_2 (cc i) (w.aevalMemSubmodule_2 j t) a b ≤ ε
def subringInProof_13 (j n : ℕ) : subalgebraInProof_9 N := fun a b => (∃ a₀ b₀, w.Dg a₀ b₀ ∧ a = fixedFieldMemIcc w.f 0 a₀ j) ∧ SubringLamCondition w.f' j n b ∧
  computableGt_8 (fixedFieldMemIcc w.f' j b n) ≤ w.U + w.U ∧ ∀ i < n, w.submoduleResidueField cc ε (j + i) (fixedFieldMemIcc w.f j a i) (fixedFieldMemIcc w.f' j b i)
def DenArithmeticActionCondition : Prop := ∀ j < L, ∀ a₀ b₀, w.Dg a₀ b₀ → ∀ y y', den (w.f' j) y ≠ 0 → den (w.f' j) y' ≠ 0 →
  arithmeticActionImpl (w.f' j) y = arithmeticActionImpl (w.f' j) y' → w.submoduleResidueField cc ε j (fixedFieldMemIcc w.f 0 a₀ j) y → w.submoduleResidueField cc ε j (fixedFieldMemIcc w.f 0 a₀ j) y' → y = y'
structure BsImpl [Fintype I] (e : ℕ) : Prop where
  s : mvPowerSeries_3 w.f L W w.U
  s' : mvPowerSeries_3 w.f' L W w.U
  e1 : c₀ + 2 ≤ e
  mem : ∀ i x, cc i x ∈ w.E
  card : W ^ c₀ * Fintype.card I ≤ W ^ e
  submoduleEqM : w.DenArithmeticActionCondition cc (1 / (W ^ e : ℕ) + 1 / (W ^ e : ℕ))
theorem degPowMem (h : 2 ≤ W) {j : ℕ} (hj : j < L) (t) {e : ℕ} (he : c₀ + 2 ≤ e) :
    ExpExpSymCondition w.E (W ^ e) (w.aevalMemSubmodule_2 j t) (detIsHomogeneous (w.f' j) 0 ^ w.m j) :=
  have d := w.deg j hj
  have k := w.ringHomDFunLike j hj
  ⟨w.A j t, (k.2.2.2 t).1, pow_mem (S := subringMvPolynomial_6 w.E _) (bindExacts d.2.2.2 0) _, (k.2.2.2 t).2.trans (powBoundInProof_11 h (by omega)),
    (totalDegree_pow _ _).trans (ofIsomorphicEquiv h k.2.1 ((aevalLeP _ _).trans (d.2.2.1.trans_le d.2.1)) he),
    fun y _ => by rw [map_pow]; exact congrArg (_ / · ^ _) (evalIdentity_41 _ _ y).symm⟩
theorem hU2Impl (h : 2 ≤ W) {e : ℕ} (he : c₀ + 1 ≤ e) : w.U + w.U ≤ w.θ * (W ^ e : ℕ) := by
  have t : 0 < w.θ := pos_of_mul_pos_left (one_pos.trans_le (w.hU.1.trans w.hU.2)) (by positivity)
  have : ((W ^ c₀ + W ^ c₀ : ℕ) : ℝ) ≤ (W ^ e : ℕ) := Nat.cast_le.2 (singleEqMul h le_rfl le_rfl ⟨he, he⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this t.le)
  push_cast; linarith [w.hU.2]
theorem existsHaveIFin_2 (hq : NumberFieldCondition_11) (mulIdentity_5 : ExceptionalGeneralPositionCondition) (detMatrix : DistIdentityFiniteDimensional) (h : 2 ≤ W) (hp : W ^ c₀ ≤ p₀) :
    ∃ (I : Type) (_ : Fintype I) (cc : I → w.μ.X → AlgebraicClosureCarrier), w.BsImpl cc (8 * (c₀ + 2)) := by
  haveI := w.fin
  have u := w.hU2Impl h (e := c₀ + 2) (by omega)
  have u1 := w.hU.1
  have ModelSpecCondition : 4 ≤ W ^ (c₀ + 2) := ofIsomorphicEquiv h (powBoundInProof_461 h le_rfl) (powBoundInProof_461 h le_rfl) (by omega)
  obtain ⟨cc, c1, c2⟩ := transcendentalEqDetLog mulIdentity_5 detMatrix w.μ w.hFinrankBound_2.2 N ModelSpecCondition (by linarith)
  refine ⟨_, _, cc, ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => ⟨(w.deg j k).1, (w.deg j k).2.1⟩, fun j k a => (w.cr j k a).1⟩,
    ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => (w.deg j k).2.2.1 ▸ ⟨(w.deg j k).1, (w.deg j k).2.1⟩,
      fun j k a => (w.cr j k a).2⟩, by omega, c1, ofIsomorphicEquiv h le_rfl ((Fintype.card_fin _).trans_le (singleEqMul h (ofIsomorphicEquiv h
        (powBoundInProof_461 h le_rfl) (univIdentitySupIdentityEq h le_rfl le_rfl) le_rfl) (pow_zero W).ge (c := 4 * c₀ + 10) (by omega))) (by omega),
    fun j hj a₀ b₀ d y y' n n' e k k' => ?_⟩
  obtain ⟨-, o, d⟩ := w.dg _ _ d
  obtain ⟨-, -, d1, d2, d3⟩ := d j hj.le
  have o := o j hj
  rw [zero_add] at o
  have le : 1 / ((W ^ (8 * (c₀ + 2)) : ℕ) : ℝ) + 1 / (W ^ (8 * (c₀ + 2)) : ℕ) ≤ 1 / ((W ^ (c₀ + 2) : ℕ) : ℝ) ^ 7 := by
    have p : (4 : ℝ) ≤ (W ^ (c₀ + 2) : ℕ) := by exact_mod_cast ModelSpecCondition
    rw [mul_comm 8, pow_mul, Nat.cast_pow _ 8, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ 7]
    nlinarith [pow_pos (show (0 : ℝ) < (W ^ (c₀ + 2) : ℕ) by linarith) 7]
  obtain ⟨x, hx⟩ := c2 (Fin (w.n j) × Bool) Finset.univ (fun p => w.aevalMemSubmodule_2 j p.1) _ _ (fun p => cond p.2 y' y)
    (by simpa using ofIsomorphicEquiv h (w.ringHomDFunLike j hj).1 (powBoundInProof_461 h le_rfl) (by omega)) d2 fun p _ =>
      ⟨div_mem (evalMemE ((w.ringHomDFunLike j hj).2.2.2 _).1 fun l => (d1 l).2) (pow_mem ((congrArg (· ∈ w.E) (evalIdentity_41 _ 0 _)).mp
        (evalMemE (bindExacts (w.deg j hj).2.2.2 0) fun l => (d1 l).2)) _), div_ne_zero (d3 hj _).1 (pow_ne_zero _ o),
        (d3 hj _).2.trans (by linarith), fun i => le_trans (by rcases p with ⟨t, _ | _⟩; exacts [k t i, k' t i]) le⟩
  exact (w.ringHomDFunLike j hj).2.2.1 _ (w.μ.sumLeMul x) (fun m a b => w.μ.int x m a (b.trans hp)) y y' n n' e fun t =>
    ⟨_, hx (t, false) (Finset.mem_univ _), hx (t, true) (Finset.mem_univ _)⟩
variable {w cc ε} {j n : ℕ} {a b : Fin N → AlgebraicClosureCarrier}
theorem subringInProof_13.left (h : w.subringInProof_13 cc ε j n a b) (k : j + n ≤ L) : SubringLamCondition w.f j n a ∧ computableGt_8 (fixedFieldMemIcc w.f j a n) ≤ w.U + w.U := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, -⟩ := h
  obtain ⟨o, -, d⟩ := w.dg _ _ d
  have := o.shift k
  have e := (d _ k).1
  rw [addIdentity_466] at e
  rw [zero_add] at this e
  exact ⟨this, by linarith [w.hU.1]⟩
theorem subringInProof_13.shift (s : mvPowerSeries_3 w.f' L W w.U) (h : w.subringInProof_13 cc ε j n a b) (k : j + n ≤ L) {i t : ℕ} (l : i + t ≤ n) :
    w.subringInProof_13 cc ε (j + i) t (fixedFieldMemIcc w.f j a i) (fixedFieldMemIcc w.f' j b i) := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, o, e, c⟩ := h
  refine ⟨⟨a₀, b₀, d, by rw [addIdentity_466, zero_add]⟩, o.shift l, ?_, fun u hu => ?_⟩
  · rw [← addIdentity_466]; exact s.inlLeExp (zero_le_one.trans s.one) k o e l
  · rw [← addIdentity_466 (j := j), ← addIdentity_466 (j := j), add_assoc]; exact c _ (by omega)
theorem subringInProof_13.le (s : mvPowerSeries_3 w.f' L W w.U) (h : w.subringInProof_13 cc ε j n a b) (k : j + n ≤ L) {t : ℕ} (l : t ≤ n) : w.subringInProof_13 cc ε j t a b :=
  h.shift s k (i := 0) (by omega)
theorem valuationBoundIdentity_39 (w : AddMonoidAlgebraCondition N L W c₀ p₀) (k : j + n ≤ L) : (valuationBound_10 w.f' j n).d = (valuationBound_10 w.f j n).d :=
  valuationBoundIdentity_34 fun i _ => (w.deg _ (by omega)).2.2.1
end AddMonoidAlgebraCondition
theorem addIdentity_752 {f : ℕ → FunctionFieldHeights.EncPrimrecCondition AlgebraicClosureCarrier N} {j n : ℕ} {b b' : Fin N → AlgebraicClosureCarrier} (e : arithmeticActionImpl (f j) b = arithmeticActionImpl (f j) b')
    (d : den (f j) b' ≠ 0) (o : SubringLamCondition f j (n + 1) b) : SubringLamCondition f j (n + 1) b' ∧ fixedFieldMemIcc f j b' (n + 1) = fixedFieldMemIcc f j b (n + 1) := by
  have k : ∀ t, fixedFieldMemIcc f j b' (t + 1) = fixedFieldMemIcc f j b (t + 1) := fun t => by
    induction t with
    | zero => exact e.symm
    | succ t ih => exact congrArg (arithmeticActionImpl _) ih
  refine ⟨fun i hi => ?_, k n⟩
  cases i with
  | zero => exact d
  | succ i => rw [k]; exact o _ hi
def TendstoFilterCondition (N e n κ m : ℕ) : Prop := ∀ L W c₀ p₀ (w : AddMonoidAlgebraCondition N L W c₀ p₀) (I : Type) [Fintype I] (cc : I → w.μ.X → AlgebraicClosureCarrier), w.BsImpl cc e →
  ∀ j, j + n ≤ L → matrixCardIdentity (AevalNormCondition (w.subringInProof_13 cc (1 / (W ^ e : ℕ)) j n) (W ^ κ)) m
theorem oneBound_274 (g1 : submonoidInProof) (int : MvPolynomialTopCondition_49) (dom : IsAlgClosedDenCondition) (deg : BinaryPolynomialIsAlgClosedCondition) (fix : CharZeroIsAlgClosedCondition) (evalInProof_2 : MatrixDetCondition_7) {e n κ m : ℕ} (hm : N ≤ m) (hκ : 1 ≤ κ)
    (H : TendstoFilterCondition N e n κ (m + 1)) : ∃ n' κ', 1 ≤ κ' ∧ TendstoFilterCondition N e n' κ' m := by
  obtain ⟨c₁, g1⟩ := existsSubalgebraTop g1 N
  obtain ⟨c₂, nb⟩ := elimDistinct_4 deg dom fix N
  obtain ⟨c₃, evalInProof_2⟩ := totalDegreeDistinct evalInProof_2 N
  obtain ⟨c₄, co⟩ := denNeZero_3 int dom N
  obtain ⟨a, singleIdentity⟩ : ∃ a, a = κ * c₂ + 1 := ⟨_, rfl⟩
  obtain ⟨n₁, en⟩ : ∃ a, a = e * c₃ := ⟨_, rfl⟩
  obtain ⟨t, etaleLam⟩ : ∃ t, t = κ + e + 2 * (n₁ + 1) * c₃ + 4 := ⟨_, rfl⟩
  refine ⟨a + n + (n₁ + 1), t * c₄ + t + 2 * a + 1 + κ * c₁ + 1, by omega, fun L W c₀ p₀ w I _ cc B j hj Ω _ _ _ ξ η i o => ?_⟩
  haveI := w.fin
  have h := B.s.two
  have T2Impl := powBoundInProof_461 h hκ
  by_contra! r
  replace r : ((m + 1 : ℕ) : ℕ∞) ≤ finrankLeMinpoly AlgebraicClosureCarrier (Sum.elim ξ η) := Order.add_one_le_of_lt r
  have H := H L W c₀ p₀ w I cc B
  have g0Impl := g1 _ (W ^ (t * c₄ + t + 2 * a + 1)) _ _ Ω ξ η T2Impl ((H j (by omega)).top i (o.valuationBound_4 (fun _ _ p => p.le B.s' hj
    (by omega)) (powBoundInProof_11 h (by omega))) r) (fun _ _ p => p.le B.s' hj (by omega))
    (o.valuationBound_4 (fun _ _ p => p) (singleEqMul h le_rfl (univIdentitySupIdentityEq h le_rfl le_rfl) (by omega)))
  obtain ⟨oneMemPow, powBoundInProof⟩ := g0Impl.subalgebraSubring fun _ _ p => ⟨(p.left hj).1, p.2.1⟩
  have subMembership : ∀ s ≤ a, BinaryPolynomialTotalDegreeCondition_2 (fixedFieldMemIcc w.f j ξ s) (fixedFieldMemIcc w.f' j η s) (W ^ (t * c₄ + t)) (w.subringInProof_13 cc _ (j + s) (n + (n₁ + 1))) ∧
      AlgebraicIndependentIntermediate (fixedFieldMemIcc w.f j ξ s) ∧ ((m + 1 : ℕ) : ℕ∞) ≤ finrankLeMinpoly AlgebraicClosureCarrier (Sum.elim (fixedFieldMemIcc w.f j ξ s) (fixedFieldMemIcc w.f' j η s)) ∧
      Top (AevalNormCondition (w.subringInProof_13 cc (1 / (W ^ e : ℕ)) (j + s) n) (W ^ κ)) (Sum.elim (fixedFieldMemIcc w.f j ξ s) (fixedFieldMemIcc w.f' j η s)) := fun s hs => by
    have l : s ≤ a + n + (n₁ + 1) := by omega
    have g := BinaryPolynomialTotalDegreeCondition_2.push (w.valuationBoundIdentity_39 (j := j) (n := s) (by omega)) (g0Impl.mono (fun _ _ p => p) (ofIsomorphicEquiv h le_rfl (ofIsomorphicEquiv h
      (powBoundInProof_461 h le_rfl) (B.s.powLeValuationBound (by omega)).2 le_rfl) (a := t * c₄ + t) (by omega))) (oneMemPow.le l).valuationBound_10.1 (powBoundInProof.le l).valuationBound_10.1
      (P' := w.subringInProof_13 cc _ (j + s) (n + (n₁ + 1))) fun x y p => ⟨((p.left hj).1.le l).valuationBound_10.1, (p.2.1.le l).valuationBound_10.1, by
        rw [((p.left hj).1.le l).valuationBound_10.2, (p.2.1.le l).valuationBound_10.2]; exact p.shift B.s' hj (by omega)⟩
    rw [(oneMemPow.le l).valuationBound_10.2, (powBoundInProof.le l).valuationBound_10.2] at g
    have i' := iffAlgebraicIndependentMatroidIndep.2 ((iffAlgebraicIndependentMatroidIndep.1 i).trans (matroidERkMonoLe (rangeInclusion_9 dom (oneMemPow.le l))))
    have r' := r.trans (matroidERkMonoLe (rangeInclusion_8 (rangeInclusion_9 dom (oneMemPow.le l)) (rangeInclusion_9 dom (powBoundInProof.le l))))
    exact ⟨g, i', r', (H _ (by omega)).top i' (g.mono (fun _ _ p => p.le B.s' (by omega) (by omega))
      (powBoundInProof_11 h (by omega))).on r'⟩
  obtain ⟨s, hs, η', y1Impl, y2, hRLeY⟩ := nb _ _ w.f w.f' j a Ω ξ η T2Impl (fun _ h => h.1) (oneMemPow.le (by omega)) (powBoundInProof.le (by omega))
    (subMembership a le_rfl).2.2.2 (lt_of_lt_of_le (by norm_cast; omega) (subMembership a le_rfl).2.2.1)
    ((univIdentitySupIdentityEq h le_rfl le_rfl).trans_lt ((Nat.pow_lt_pow_right h (by omega)).trans_le (B.s'.powLeValuationBound (by omega)).1))
  obtain ⟨g, i', -, evalEqSuccAbove⟩ := subMembership s hs.le
  have hPowBoundIdentity := powBoundInProof s (by omega)
  have l1 : j + s + (n₁ + 1) ≤ L := by omega
  have l2Impl : j + s + (n + (n₁ + 1)) ≤ L := by omega
  have expLeNorm : j + s < L := by omega
  replace g := g.mono (fun _ _ p => p.le B.s' l2Impl (Nat.le_add_left _ n)) le_rfl
  have d := B.s.powLeValuationBound l1
  have d' := univIdentitySupIdentityEq h d.2 (b := c₃) le_rfl
  have e1 := B.e1
  have smImpl : ∀ x y, w.subringInProof_13 cc (1 / (W ^ e : ℕ)) (j + s) (n₁ + 1) x y → subringInProof_5 (valuationBound_10 w.f (j + s) (n₁ + 1)) (w.U + w.U) x :=
    fun x y p => B.s.smImpl l1 (p.left l1).1 (p.left l1).2
  obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := evalInProof_2 _ _ _ _ w.μ _ _ Ω _ _ (W ^ e) _ (1 / (W ^ e : ℕ)) (Fin (w.n (j + s)) × I) (fun p => cc p.2)
    (fun p => w.aevalMemSubmodule_2 _ p.1) (powBoundInProof_461 h (by omega)) ((univIdentitySupIdentityEq h le_rfl (by omega)).trans d.1) (w.valuationBoundIdentity_39 l1)
    (w.hFinrankBound_2.1.trans (Nat.le_self_pow (by omega) W)) (by linarith [w.hU.1]) (w.hU2Impl h (by omega)) i'
    (fun p => ⟨_, w.degPowMem h expLeNorm p.1 e1, by rw [map_pow, evalIdentity_41]; exact pow_ne_zero _ hPowBoundIdentity⟩)
    (g.mono (fun x y p => ⟨smImpl x y p, B.s'.smImpl l1 p.2.1 p.2.2.1, fun u => p.2.2.2 0 (by omega) u.1 u.2⟩)
      (d'.trans (powBoundInProof_11 h (by omega))))
  rw [Fintype.card_prod, Fintype.card_fin] at q1Impl
  obtain ⟨ρ, r1, r2, addBound⟩ := co (W ^ t) _ _ Ω _ _ η' q (powBoundInProof_461 h (by omega)) (fun _ p => p.1.trans (powBoundInProof_11 h (by omega)))
    (singleEqMul h (q1Impl.trans (ofIsomorphicEquiv h ((Nat.mul_le_mul_right _ (w.ringHomDFunLike _ expLeNorm).1).trans B.card) d' le_rfl))
      (ofIsomorphicEquiv h (powBoundInProof_461 h le_rfl) (B.s'.deg _ expLeNorm).2 le_rfl) (by omega)) evalEqSuccAbove hPowBoundIdentity y1Impl y2 hRLeY q2Impl
  obtain ⟨x, y, p, k1Impl, k2Impl⟩ := g ρ (r1.trans (univIdentitySupIdentityEq h le_rfl (by omega))) r2
  obtain ⟨y', z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof⟩ := addBound x y k1Impl k2Impl (p.2.1 0 (by omega))
  obtain ⟨connInProof_2, hDistB⟩ := addIdentity_752 connInProof finCasesExacts p.2.1
  have := q3Impl x y' z2Impl powMemAddSubmonoid (smImpl x y p) (B.s'.smImpl l1 connInProof_2 (hDistB ▸ p.2.2.1))
  obtain ⟨⟨a₀, b₀, dg, rfl⟩, p1, -, p2⟩ := p
  exact z1Impl (B.submoduleEqM _ expLeNorm a₀ b₀ dg y y' (p1 0 (by omega)) finCasesExacts connInProof
    (fun u v => (p2 0 (by omega) u v).trans (le_add_of_nonneg_right (by positivity))) fun u v => this (u, v)).symm
theorem l2Impl (g1 : submonoidInProof) (int : MvPolynomialTopCondition_49) (dom : IsAlgClosedDenCondition) (deg : BinaryPolynomialIsAlgClosedCondition) (fix : CharZeroIsAlgClosedCondition) (evalInProof_2 : MatrixDetCondition_7) (N e : ℕ) :
    ∃ n κ, 1 ≤ κ ∧ TendstoFilterCondition N e n κ N := by
  have : ∀ t ≤ N, ∃ n κ, 1 ≤ κ ∧ TendstoFilterCondition N e n κ (N + t) := fun t ht => by
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨0, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ η _ _ => by simpa using cardBound_26 (Sum.elim ξ η)⟩
    | of_succ t _ ih =>
      obtain ⟨n, κ, a, b⟩ := ih
      exact oneBound_274 g1 int dom deg fix evalInProof_2 (by omega) a b
  exact this 0 N.zero_le

end ProjectiveDynamics.K
